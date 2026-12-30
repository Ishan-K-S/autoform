"""`autoform setup`: install the external toolchains from the pinned mirror, in user space.

Everything autoform needs that pip cannot provide -- a JDK, Joern, Lean via elan, the
Lean package sources, and (with --machine) the machine-code wheels -- is downloaded from
ONE place: the GitHub Release named by `toolchains.json`'s `mirror`. The installer never
contacts the upstream publishers; the mirror job (scripts/mirror_toolchains.py) is the only
code that does, and it refuses any file whose hash differs from the published digest.

No `sudo`, no shell-profile edits. Everything lands under the user's home and is found
again by `tool_environment()`, so the user never has to export a PATH variable.

    autoform setup             show the plan and ask once
    autoform setup --yes       no prompt
    autoform setup --dry-run   show the plan and stop
"""
import hashlib
import json
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import zipfile
from pathlib import Path, PurePosixPath

# Where JDKs usually live. Homebrew's openjdk is keg-only, so it is never on PATH.
SYSTEM_JAVA_GLOBS = ('/opt/homebrew/opt/openjdk*', '/usr/local/opt/openjdk*',
                     '/Library/Java/JavaVirtualMachines/*/Contents/Home', '/usr/lib/jvm/*')
MIN_JAVA = 17          # Joern runs on 17+; the mirror ships Temurin 21 (what CI tests)
ELAN_TOOLCHAIN_DIR = re.compile(r'[/:]')


class SetupError(Exception):
    """A failure the user can act on; the message says how."""


# ---------------------------------------------------------------- platform and layout

def detect_platform(system=None, machine=None):
    system = (system or sys.platform).lower()
    machine = (machine or platform.machine()).lower()
    arch = 'arm64' if machine in ('arm64', 'aarch64') else 'x86_64' if machine in ('x86_64', 'amd64') else None
    if system == 'darwin' and arch:
        return f'macos-{arch}'
    if system.startswith('linux') and arch:
        return f'linux-{arch}'
    raise SetupError(f'unsupported platform {system}/{machine}: autoform runs on macOS and Linux '
                     f'(x86_64 or arm64); see docs/install.md')


class Layout:
    """Where things go. Every path can be moved with an environment variable."""

    def __init__(self, env=None):
        env = os.environ if env is None else env
        self.home = Path(env.get('AUTOFORM_HOME') or Path.home() / '.autoform')
        self.elan_home = Path(env.get('ELAN_HOME') or Path.home() / '.elan')
        self.joern_home = Path(env.get('JOERN_HOME') or Path.home() / 'joern')
        self.jdk = self.home / 'jdk'
        self.bin = self.home / 'bin'
        self.cache = self.home / 'cache'
        self.python = self.home / 'python'
        self.venv = self.home / 'venv'

    def lake_packages(self, fingerprint):
        return self.home / 'lake-packages' / fingerprint

    def java_home(self):
        """JAVA_HOME of the installed Temurin, whose layout differs on macOS."""
        mac = self.jdk / 'Contents' / 'Home'
        return mac if (mac / 'bin' / 'java').is_file() else self.jdk


def load_pins(env=None):
    """The pin file shipped in the package; AUTOFORM_TOOLCHAINS_JSON overrides it for tests."""
    env = os.environ if env is None else env
    override = env.get('AUTOFORM_TOOLCHAINS_JSON')
    if override:
        return json.loads(Path(override).read_text())
    from autoform import cli
    import io
    try:
        with zipfile.ZipFile(io.BytesIO(cli.runtime_payload())) as archive:
            return json.loads(archive.read('toolchains.json'))
    except (KeyError, ValueError, OSError):
        pass
    checkout = Path(__file__).resolve().parents[2] / 'toolchains.json'
    if checkout.is_file():
        return json.loads(checkout.read_text())
    raise SetupError('toolchains.json is missing from this package; reinstall autoform-lean')


# ---------------------------------------------------------------- finding what is already there

def java_major(java, env=None):
    """Major version of a `java` executable, or None if it does not run."""
    try:
        result = subprocess.run([str(java), '-version'], capture_output=True, text=True, timeout=60, env=env)
    except (OSError, subprocess.SubprocessError):
        return None
    if result.returncode != 0:
        return None          # macOS /usr/bin/java is a stub that exits non-zero without a JDK
    match = re.search(r'version "(\d+)(?:\.(\d+))?', (result.stderr or '') + (result.stdout or ''))
    if not match:
        return None
    major = int(match.group(1))
    return int(match.group(2)) if major == 1 and match.group(2) else major


def java_candidates(layout, env):
    """Every place a usable JDK is commonly found, installed-by-us first."""
    seen = []

    def add(home):
        home = Path(home)
        if (home / 'bin' / 'java').is_file() and home not in seen:
            seen.append(home)

    add(layout.java_home())
    if env.get('JAVA_HOME'):
        add(env['JAVA_HOME'])
    on_path = shutil.which('java', path=env.get('PATH', ''))
    if on_path:
        add(Path(on_path).resolve().parent.parent)
    for pattern in SYSTEM_JAVA_GLOBS:
        base = Path(pattern).parent
        for path in sorted(base.glob(Path(pattern).name), reverse=True) if base.is_dir() else ():
            add(path / 'libexec' / 'openjdk.jdk' / 'Contents' / 'Home' if (path / 'libexec').is_dir() else path)
    return seen


def find_java(layout, env):
    """(java_home, major) of the newest usable JDK, or (None, None)."""
    best = (None, None)
    for home in java_candidates(layout, env):
        major = java_major(home / 'bin' / 'java', env)
        if major and major >= MIN_JAVA and (best[1] is None or major > best[1]):
            best = (home, major)
    return best


def has_greadlink(env, layout):
    return shutil.which('greadlink', path=env.get('PATH', '')) is not None or (layout.bin / 'greadlink').is_file()


def tool_environment(env=None):
    """`env` with every tool autoform installed (or can find) made reachable.

    Joern's launcher shell scripts need `greadlink` on macOS and a JDK on PATH; elan's
    proxies live in ~/.elan/bin; Homebrew's openjdk is keg-only and never on PATH. None of
    that should be the user's problem, so it is resolved here, once, for every subprocess.
    """
    env = dict(os.environ if env is None else env)
    layout = Layout(env)
    front = []
    front.append(str(layout.elan_home / 'bin'))      # harmless when absent; elan's proxies live here
    java_home, _ = find_java(layout, env)
    if java_home is not None:
        env.setdefault('JAVA_HOME', str(java_home))
        if not shutil.which('java', path=env.get('PATH', '')) or java_major(
                shutil.which('java', path=env.get('PATH', '')), env) is None:
            front.append(str(java_home / 'bin'))
    if (layout.bin / 'greadlink').is_file() and shutil.which('greadlink', path=env.get('PATH', '')) is None:
        front.append(str(layout.bin))
    if layout.joern_home.is_dir() and 'JOERN_HOME' not in env:
        env['JOERN_HOME'] = str(layout.joern_home)
    env['PATH'] = os.pathsep.join(front + [env.get('PATH', '')])
    return env


# ---------------------------------------------------------------- downloading and unpacking

def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as handle:
        for block in iter(lambda: handle.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def _is_remote(location):
    return re.match(r'^https?://', str(location)) is not None


def asset_location(base, name):
    base = str(base)
    if base.startswith('file://'):
        base = base[len('file://'):]
    return base.rstrip('/') + '/' + name if _is_remote(base) else str(Path(base) / name)


def fetch(base, name, destination, *, expected_sha256=None, expected_size=None, quiet=False):
    """Copy or download `name` from the mirror to `destination`, verifying it."""
    destination = Path(destination)
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.is_file() and expected_sha256 and sha256_file(destination) == expected_sha256:
        return destination
    source = asset_location(base, name)
    partial = destination.with_name(destination.name + '.part')
    if _is_remote(source):
        curl = shutil.which('curl')
        if curl is None:
            raise SetupError('curl is required to download from the mirror (it ships with macOS and '
                             'most Linux systems); install curl and re-run')
        command = [curl, '-fL', '--retry', '3', '--retry-delay', '2', '-C', '-', '-o', str(partial)]
        command += ['-sS'] if quiet or not sys.stderr.isatty() else ['--progress-bar']
        result = subprocess.run(command + [source])
        if result.returncode != 0:
            partial.unlink(missing_ok=True)
            raise SetupError(f'could not download {source} (curl exit {result.returncode}). If the mirror '
                             f'Release has not been published yet, see docs/mirror.md')
    else:
        if not Path(source).is_file():
            raise SetupError(f'{name} is not in the mirror directory {base}')
        shutil.copyfile(source, partial)
    if expected_size is not None and partial.stat().st_size != expected_size:
        got = partial.stat().st_size
        partial.unlink()
        raise SetupError(f'{name}: downloaded {got} bytes, expected {expected_size}; delete the cache and retry')
    if expected_sha256:
        got = sha256_file(partial)
        if got != expected_sha256:
            partial.unlink()
            raise SetupError(f'{name}: sha256 {got} does not match the pinned {expected_sha256}. '
                             f'Refusing to install it.')
    partial.replace(destination)
    return destination


def _safe_member(name):
    path = PurePosixPath(name)
    return bool(name) and not path.is_absolute() and '..' not in path.parts and '\\' not in name


def extract_zip(archive_path, destination):
    """Unzip preserving the executable bits and symlinks that `zipfile.extractall` drops."""
    unzip = shutil.which('unzip')
    if unzip:
        result = subprocess.run([unzip, '-q', '-o', str(archive_path), '-d', str(destination)],
                                capture_output=True, text=True)
        if result.returncode in (0, 1):      # 1 = warnings only
            return
    with zipfile.ZipFile(archive_path) as archive:
        for info in archive.infolist():
            if not _safe_member(info.filename):
                raise SetupError(f'unsafe path in archive: {info.filename}')
            target = Path(destination) / info.filename
            mode = info.external_attr >> 16
            if info.is_dir():
                target.mkdir(parents=True, exist_ok=True)
            elif stat.S_ISLNK(mode):
                target.parent.mkdir(parents=True, exist_ok=True)
                target.unlink(missing_ok=True)
                os.symlink(archive.read(info).decode(), target)
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                with archive.open(info) as source, open(target, 'wb') as out:
                    shutil.copyfileobj(source, out)
                if mode & 0o777:
                    target.chmod(mode & 0o777)


def extract_tar(archive_path, destination):
    destination = Path(destination).resolve()
    with tarfile.open(archive_path) as archive:
        for member in archive.getmembers():
            if not _safe_member(member.name):
                raise SetupError(f'unsafe path in archive: {member.name}')
            if member.issym() or member.islnk():
                link = (destination / member.name).parent / member.linkname
                if not str(link.resolve()).startswith(str(destination)):
                    raise SetupError(f'archive link escapes the target: {member.name} -> {member.linkname}')
        try:
            archive.extractall(destination, filter='data')
        except TypeError:       # Python < 3.10.12 / 3.11.4: no extraction filters
            archive.extractall(destination)


def unpack(archive_path, destination):
    if str(archive_path).endswith('.zip'):
        extract_zip(archive_path, destination)
    else:
        extract_tar(archive_path, destination)


def install_directory(staging_root, source, target):
    """Move `source` into place atomically, keeping the old copy until the swap succeeded."""
    target = Path(target)
    target.parent.mkdir(parents=True, exist_ok=True)
    old = None
    if target.exists() or target.is_symlink():
        old = target.with_name('.' + target.name + '.replaced')
        shutil.rmtree(old, ignore_errors=True)
        target.rename(old)
    try:
        shutil.move(str(source), str(target))
    except Exception:
        if old is not None:
            old.rename(target)
        raise
    if old is not None:
        shutil.rmtree(old, ignore_errors=True)


def _single_child(directory):
    children = [p for p in Path(directory).iterdir() if p.name != '__MACOSX']
    if len(children) != 1 or not children[0].is_dir():
        raise SetupError(f'unexpected archive layout under {directory}: {[p.name for p in children]}')
    return children[0]


# ---------------------------------------------------------------- the plan

class Step:
    def __init__(self, name, label, size, run, detail=''):
        self.name, self.label, self.size, self.run, self.detail = name, label, size, run, detail


def _asset(pins, component, platform_key):
    return pins['components'][component]['assets'][platform_key]


def manifest_for(pins, base, layout, *, allow_unpinned, pinned_hash=None):
    """The mirror manifest, verified against its pinned hash (derived assets rely on it)."""
    name = pins['mirror']['manifest']
    wanted = pinned_hash or pins['mirror'].get('manifest_sha256')
    if not wanted and _is_remote(asset_location(base, name)) and not allow_unpinned:
        # Decided before any network traffic: there is nothing to check a download against.
        raise SetupError('the mirror manifest is not pinned yet (toolchains.json mirror.manifest_sha256 is '
                         'null), so derived assets cannot be verified. The maintainer must pin it after '
                         'publishing the mirror (docs/mirror.md), or pass --allow-unpinned-manifest.')
    path = fetch(base, name, layout.cache / name, quiet=True)
    got = sha256_file(path)
    if wanted and got != wanted:
        path.unlink(missing_ok=True)
        raise SetupError(f'{name} hashes to {got}, but toolchains.json pins {wanted}. Refusing to continue.')
    return json.loads(path.read_text())['assets']


def build_plan(env, *, only=None, with_machine=False, base=None, allow_unpinned=False, keep=False, force=False,
               manifest_sha256=None):
    from autoform import cli
    pins = load_pins(env)
    key = detect_platform()
    layout = Layout(env)
    base = base or env.get('AUTOFORM_MIRROR') or pins['mirror']['base_url']
    tool_env = tool_environment(env)
    report = cli.doctor_report(tool_env)
    tools = report['tools']
    steps = []

    def wanted(name):
        return only is None or name in only

    def staged(callback):
        def run():
            layout.cache.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(prefix='.stage-', dir=layout.cache) as tmp:
                callback(Path(tmp))
        return run

    def download(component, tmp):
        asset = _asset(pins, component, key)
        archive = fetch(base, asset['mirror_name'], layout.cache / asset['mirror_name'],
                        expected_sha256=asset['sha256'], expected_size=asset['size'])
        unpack(archive, tmp)
        if not keep:
            archive.unlink(missing_ok=True)

    # JDK: only when no usable JVM exists. Homebrew/apt/system JDKs are used as they are.
    java_home, major = find_java(layout, tool_env)
    if wanted('jdk') and (java_home is None or (force and only)):
        asset = _asset(pins, 'jdk', key)

        def install_jdk(tmp):
            download('jdk', tmp)
            install_directory(tmp, _single_child(tmp), layout.jdk)
        steps.append(Step('jdk', f"Java {pins['components']['jdk']['version']} (Temurin, for Joern)",
                          asset['size'], staged(install_jdk), f'-> {layout.jdk}'))

    # Joern
    joern = tools.get('joern', {})
    if wanted('joern') and (joern.get('status') != 'ok' or (force and only)):
        asset = _asset(pins, 'joern', key)

        def install_joern(tmp):
            download('joern', tmp)
            install_directory(tmp, tmp / 'joern-cli', layout.joern_home / 'joern-cli')
        steps.append(Step('joern', f"Joern {pins['components']['joern']['version']}", asset['size'],
                          staged(install_joern), f'-> {layout.joern_home}/joern-cli'))

    # Lean: elan plus the pinned toolchain, registered offline
    lean_ok = all(tools.get(n, {}).get('status') == 'ok' for n in ('lake', 'lean', 'leanchecker'))
    if wanted('lean') and (not lean_ok or (force and only)):
        lean = pins['components']['lean']
        elan_asset, lean_asset = _asset(pins, 'elan', key), _asset(pins, 'lean', key)

        def install_lean(tmp):
            toolchain_dir = layout.elan_home / 'toolchains' / ELAN_TOOLCHAIN_DIR.sub(
                lambda m: '--' if m.group() == '/' else '---', lean['toolchain'])
            if not (layout.elan_home / 'bin' / 'elan').is_file():
                elan_tmp = tmp / 'elan'
                elan_tmp.mkdir()
                download('elan', elan_tmp)
                init = next(elan_tmp.rglob('elan-init'))
                init.chmod(0o755)
                result = subprocess.run([str(init), '-y', '--default-toolchain', 'none', '--no-modify-path'],
                                        env={**tool_env, 'ELAN_HOME': str(layout.elan_home)},
                                        capture_output=True, text=True)
                if result.returncode != 0:
                    raise SetupError('elan-init failed:\n' + (result.stderr or result.stdout)[-800:])
            lean_tmp = tmp / 'lean'
            lean_tmp.mkdir()
            download('lean', lean_tmp)
            install_directory(lean_tmp, _single_child(lean_tmp), toolchain_dir)
            # A default toolchain makes `lean --version` work from any directory (doctor needs
            # that); the toolchain is already on disk, so this does not touch the network.
            result = subprocess.run([str(layout.elan_home / 'bin' / 'elan'), 'default', lean['toolchain']],
                                    env={**tool_env, 'ELAN_HOME': str(layout.elan_home)},
                                    capture_output=True, text=True)
            if result.returncode != 0:
                raise SetupError('elan could not register the installed toolchain:\n'
                                 + (result.stderr or result.stdout)[-800:])
        steps.append(Step('lean', f"Lean {lean['version']} (elan + toolchain)",
                          elan_asset['size'] + lean_asset['size'], staged(install_lean),
                          f'-> {layout.elan_home}'))

    # Lean package sources, so the first build needs no network at all
    packages = pins['components']['lake-packages']
    package_dir = layout.lake_packages(packages['fingerprint'])
    if wanted('lake-packages') and (not _packages_ready(package_dir, packages) or (force and only)):
        def install_packages(tmp):
            manifest = manifest_for(pins, base, layout, allow_unpinned=allow_unpinned, pinned_hash=manifest_sha256)
            name = packages['asset']['mirror_name']
            entry = manifest.get(name)
            if entry is None:
                raise SetupError(f'{name} is not listed in the mirror manifest')
            archive = fetch(base, name, layout.cache / name, expected_sha256=entry['sha256'],
                            expected_size=entry['size'])
            unpack(archive, tmp)
            if not keep:
                archive.unlink(missing_ok=True)
            for package in packages['packages']:
                _verify_package(tmp / package['name'], package)
            package_dir.parent.mkdir(parents=True, exist_ok=True)
            staging = package_dir.with_name('.' + package_dir.name + '.new')
            shutil.rmtree(staging, ignore_errors=True)
            staging.mkdir()
            for package in packages['packages']:
                shutil.move(str(tmp / package['name']), str(staging / package['name']))
            install_directory(staging.parent, staging, package_dir)
        steps.append(Step('lake-packages', f"Lean package sources ({len(packages['packages'])} repositories)",
                          0, staged(install_packages), f'-> {package_dir}'))

    # macOS: Joern's launcher scripts call greadlink (GNU coreutils)
    if wanted('shims') and key.startswith('macos') and (not has_greadlink(tool_env, layout) or (force and only)):
        def install_shim(_tmp):
            layout.bin.mkdir(parents=True, exist_ok=True)
            shim = layout.bin / 'greadlink'
            shim.write_text('#!/bin/sh\n# Provided by `autoform setup`: macOS readlink supports -f since 12.3.\n'
                            'exec readlink "$@"\n')
            shim.chmod(0o755)
        steps.append(Step('shims', 'greadlink shim (Joern launcher on macOS)', 0, staged(install_shim),
                          f'-> {layout.bin}/greadlink'))

    if with_machine and wanted('machine'):
        def install_machine(tmp):
            manifest = manifest_for(pins, base, layout, allow_unpinned=allow_unpinned, pinned_hash=manifest_sha256)
            name = pins['components']['wheelhouse']['assets'][key]['mirror_name']
            entry = manifest.get(name)
            if entry is None:
                raise SetupError(f'{name} is not listed in the mirror manifest')
            archive = fetch(base, name, layout.cache / name, expected_sha256=entry['sha256'],
                            expected_size=entry['size'])
            unpack(archive, tmp)
            result = subprocess.run([sys.executable, '-m', 'pip', 'install', '--no-index', '--find-links',
                                     str(tmp / 'wheelhouse'), *pins['components']['wheelhouse']['machine']])
            if result.returncode != 0:
                raise SetupError('installing the machine-code wheels failed')
        steps.append(Step('machine', 'machine-code frontend wheels (pypcode, pyelftools, ...)', 0,
                          staged(install_machine), '-> the current Python environment'))
    return steps, report


def _verify_package(directory, package):
    head = subprocess.run(['git', '-C', str(directory), 'rev-parse', 'HEAD'], capture_output=True, text=True)
    if head.returncode != 0 or head.stdout.strip() != package['rev']:
        raise SetupError(f"{package['name']}: checkout is at {head.stdout.strip() or 'unknown'}, "
                         f"pinned {package['rev']}")
    dirty = subprocess.run(['git', '-C', str(directory), 'status', '--porcelain'], capture_output=True, text=True)
    if dirty.stdout.strip():
        raise SetupError(f"{package['name']}: working tree differs from the pinned revision")


def _packages_ready(directory, packages):
    return all((directory / p['name'] / '.git').exists() for p in packages['packages'])


def seed_workspace(workspace, env=None):
    """Copy the mirrored Lean package sources into a workspace's .lake/packages.

    Without this the first `lake build` clones five repositories from other GitHub
    accounts. A package already present is left alone (it may carry build output).
    Returns the names seeded.
    """
    env = os.environ if env is None else env
    try:
        pins = load_pins(env)
    except (SetupError, ValueError, OSError):
        return []
    packages = pins['components']['lake-packages']
    source = Layout(env).lake_packages(packages['fingerprint'])
    if not _packages_ready(source, packages):
        return []
    # A workspace built against different pins must not receive these sources.
    manifest_path = Path(workspace) / 'lake-manifest.json'
    if manifest_path.is_file():
        wanted = {p['name']: p['rev'] for p in json.loads(manifest_path.read_text()).get('packages', [])}
        if wanted != {p['name']: p['rev'] for p in packages['packages']}:
            return []
    seeded = []
    destination = Path(workspace) / '.lake' / 'packages'
    destination.mkdir(parents=True, exist_ok=True)
    for package in packages['packages']:
        target = destination / package['name']
        if target.exists():
            continue
        shutil.copytree(source / package['name'], target, symlinks=True)
        seeded.append(package['name'])
    return seeded


# ---------------------------------------------------------------- the command

def _human(size):
    return f'{size / 1e9:.1f} GB' if size >= 1e9 else f'{size / 1e6:.0f} MB' if size >= 1e6 else 'small'


def run_setup(env, *, yes=False, dry_run=False, mirror=None, only=None, with_machine=False,
              allow_unpinned=False, keep=False, force=False, manifest_sha256=None, stream=None):
    out = stream or sys.stdout
    try:
        steps, report = build_plan(env, only=only, with_machine=with_machine, base=mirror,
                                   allow_unpinned=allow_unpinned, keep=keep, force=force,
                                   manifest_sha256=manifest_sha256)
    except SetupError as exc:
        print(f'autoform setup: {exc}', file=sys.stderr)
        return 2
    layout = Layout(env)
    pins = load_pins(env)
    base = mirror or env.get('AUTOFORM_MIRROR') or pins['mirror']['base_url']
    if not steps:
        print('autoform setup: nothing to install; every required tool is present and pinned.', file=out)
        return 0
    total = sum(step.size for step in steps)
    print(f'autoform setup will install {len(steps)} item(s) from {base}', file=out)
    for step in steps:
        size = f'  {_human(step.size):>7}' if step.size else '         '
        print(f'  - {step.label}{size}  {step.detail}', file=out)
    if total:
        print(f'  total download about {_human(total)}; nothing needs sudo; '
              f'your shell profile is not modified.', file=out)
    if dry_run:
        return 0
    if not yes:
        if not sys.stdin.isatty():
            print('autoform setup: not a terminal; re-run with --yes to proceed.', file=sys.stderr)
            return 2
        if input('Proceed? [y/N] ').strip().lower() not in ('y', 'yes'):
            print('autoform setup: cancelled.', file=out)
            return 2
    for index, step in enumerate(steps, 1):
        print(f'[{index}/{len(steps)}] {step.label} ...', file=out, flush=True)
        try:
            step.run()
        except SetupError as exc:
            print(f'autoform setup: {step.name} failed: {exc}', file=sys.stderr)
            return 1
        except (OSError, subprocess.SubprocessError) as exc:
            print(f'autoform setup: {step.name} failed: {exc}', file=sys.stderr)
            return 1
    from autoform import cli
    final = cli.doctor_report(tool_environment(env))
    if final['problems']:
        print('\nautoform setup: finished, but `autoform doctor` still reports:', file=sys.stderr)
        for line in final['problems']:
            print('  - ' + line, file=sys.stderr)
        return 1
    print('\nautoform setup: done. Try: autoform doctor', file=out)
    return 0
