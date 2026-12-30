#!/usr/bin/env python3
"""Maintainer tool for the toolchain mirror (docs/mirror.md).

Autoform's installer downloads every external toolchain from ONE place: the GitHub
Release named in `toolchains.json` ("mirror"). End users never contact the upstream
publishers. This script is how that Release gets its contents:

    mirror_toolchains.py pin     refresh `toolchains.json` from the upstream releases
    mirror_toolchains.py build   download upstream assets, verify them against the pins,
                                 and lay out the mirror directory
    mirror_toolchains.py bootstrap  render install.sh with this mirror's checksums embedded
    mirror_toolchains.py verify  re-check a mirror directory against the pins
    mirror_toolchains.py upload  publish a mirror directory with `gh` (explicit, never implicit)

Upstream bytes are mirrored UNMODIFIED. Each pinned `sha256` is the upstream publisher's
own digest, recorded at pin time and re-checked here before anything is uploaded, so a
substituted file cannot enter the mirror unnoticed and cannot pass the installer's check.
Derived assets (the Lean package snapshot, the wheelhouse) are covered by
`mirror-manifest.json`, whose own hash is pinned in `toolchains.json` once published.

Standard library only; downloads use `curl` (it honours the system certificate store,
which python.org builds of Python on macOS do not).
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PIN_FILE = ROOT / 'toolchains.json'
DEFAULT_REPOSITORY = 'Ishan-K-S/autoform'

# Platform key -> the spelling each upstream publisher uses.
PLATFORMS = {
    'macos-arm64': dict(lean='darwin_aarch64', elan='aarch64-apple-darwin', jdk='aarch64_mac',
                        python='aarch64-apple-darwin'),
    'macos-x86_64': dict(lean='darwin', elan='x86_64-apple-darwin', jdk='x64_mac',
                         python='x86_64-apple-darwin'),
    'linux-x86_64': dict(lean='linux', elan='x86_64-unknown-linux-gnu', jdk='x64_linux',
                         python='x86_64-unknown-linux-gnu'),
    'linux-arm64': dict(lean='linux_aarch64', elan='aarch64-unknown-linux-gnu', jdk='aarch64_linux',
                        python='aarch64-unknown-linux-gnu'),
}
# `pip download` platform tags per target, so any runner can build every wheelhouse.
PIP_PLATFORMS = {
    'macos-arm64': ['macosx_14_0_arm64', 'macosx_13_0_arm64', 'macosx_12_0_arm64',
                    'macosx_11_0_arm64', 'macosx_10_9_universal2'],
    'macos-x86_64': ['macosx_14_0_x86_64', 'macosx_13_0_x86_64', 'macosx_12_0_x86_64',
                     'macosx_11_0_x86_64', 'macosx_10_13_x86_64', 'macosx_10_9_x86_64',
                     'macosx_10_9_universal2'],
    'linux-x86_64': ['manylinux_2_28_x86_64', 'manylinux_2_17_x86_64', 'manylinux2014_x86_64'],
    'linux-arm64': ['manylinux_2_28_aarch64', 'manylinux_2_17_aarch64', 'manylinux2014_aarch64'],
}
PYTHON_MINOR = '3.12'
MACHINE_PINS = ['pypcode==3.3.3', 'pyelftools==0.33', 'macholib==1.16.4', 'pefile==2024.8.26']
BASE_REQUIREMENTS = ['hypothesis>=6,<7']


def fail(message):
    print(f'mirror_toolchains: {message}', file=sys.stderr)
    raise SystemExit(2)


def curl(url, *, output=None, headers=()):
    command = ['curl', '-fsSL', '--retry', '3', '--retry-delay', '2']
    for header in headers:
        command += ['-H', header]
    if output is not None:
        command += ['-C', '-', '-o', str(output)]
    result = subprocess.run(command + [url], capture_output=output is None)
    if result.returncode != 0:
        fail(f'download failed ({result.returncode}): {url}')
    return None if output is not None else result.stdout


def api(path):
    headers = ['Accept: application/vnd.github+json', 'User-Agent: autoform-mirror']
    token = os.environ.get('GITHUB_TOKEN')
    if token:
        headers.append(f'Authorization: Bearer {token}')
    return json.loads(curl('https://api.github.com/repos/' + path, headers=headers))


def sha256_of(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as handle:
        for block in iter(lambda: handle.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def read_pin_file():
    return json.loads(PIN_FILE.read_text()) if PIN_FILE.is_file() else {}


# --------------------------------------------------------------------------- pin

def _asset(release, name):
    for asset in release['assets']:
        if asset['name'] == name:
            digest = asset.get('digest') or ''
            if not digest.startswith('sha256:'):
                fail(f'{name} has no sha256 digest in the release metadata; cannot pin it')
            return dict(upstream_url=asset['browser_download_url'], size=asset['size'],
                        sha256=digest.split(':', 1)[1])
    fail(f'release {release.get("tag_name")} has no asset {name}')


def command_pin(args):
    joern_version = (ROOT / 'joern-version').read_text().strip()
    lean_toolchain = (ROOT / 'lean-toolchain').read_text().strip()
    lean_version = lean_toolchain.split(':v')[-1]
    previous = read_pin_file()
    pins = dict(schema_version=1,
                mirror=previous.get('mirror') or dict(
                    repository=DEFAULT_REPOSITORY, tag='toolchains-1', manifest='mirror-manifest.json',
                    manifest_sha256=None),
                platforms=sorted(PLATFORMS), components={})
    mirror_base = f'https://github.com/{pins["mirror"]["repository"]}/releases/download/{pins["mirror"]["tag"]}'
    pins['mirror']['base_url'] = mirror_base
    components = pins['components']

    joern = api(f'joernio/joern/releases/tags/v{joern_version}')
    components['joern'] = dict(version=joern_version, license='Apache-2.0', source='github.com/joernio/joern',
                               assets={p: dict(mirror_name=f'joern-{joern_version}-{p}.zip',
                                               **_asset(joern, f'joern-cli-{p}.zip')) for p in PLATFORMS})
    lean = api(f'leanprover/lean4/releases/tags/v{lean_version}')
    components['lean'] = dict(version=lean_version, toolchain=lean_toolchain, license='Apache-2.0',
                              source='github.com/leanprover/lean4',
                              assets={p: dict(mirror_name=f'lean-{lean_version}-{p}.zip',
                                              **_asset(lean, f'lean-{lean_version}-{PLATFORMS[p]["lean"]}.zip'))
                                      for p in PLATFORMS})
    elan = api('leanprover/elan/releases/latest')
    components['elan'] = dict(version=elan['tag_name'].lstrip('v'), license='Apache-2.0 OR MIT',
                              source='github.com/leanprover/elan',
                              assets={p: dict(mirror_name=f'elan-{elan["tag_name"].lstrip("v")}-{p}.tar.gz',
                                              **_asset(elan, f'elan-{PLATFORMS[p]["elan"]}.tar.gz'))
                                      for p in PLATFORMS})
    jdk = api('adoptium/temurin21-binaries/releases/latest')
    jdk_version = jdk['tag_name'].removeprefix('jdk-')
    jdk_file = jdk_version.replace('+', '_')
    components['jdk'] = dict(version=jdk_version, license='GPL-2.0 WITH Classpath-exception-2.0',
                             source='github.com/adoptium/temurin21-binaries',
                             assets={p: dict(mirror_name=f'jdk-{jdk_file}-{p}.tar.gz',
                                             **_asset(jdk, f'OpenJDK21U-jdk_{PLATFORMS[p]["jdk"]}_hotspot_{jdk_file}.tar.gz'))
                                     for p in PLATFORMS})
    pbs = api('astral-sh/python-build-standalone/releases/latest')
    pattern = re.compile(rf'^cpython-({re.escape(PYTHON_MINOR)}\.\d+)\+\d+-(.+)-install_only\.tar\.gz$')
    found = {}
    for asset in pbs['assets']:
        match = pattern.match(asset['name'])
        if match:
            found[match.group(2)] = (match.group(1), asset['name'])
    python_assets, python_version = {}, None
    for p in PLATFORMS:
        triple = PLATFORMS[p]['python']
        if triple not in found:
            fail(f'python-build-standalone {pbs["tag_name"]} has no {PYTHON_MINOR} build for {triple}')
        python_version, name = found[triple]
        python_assets[p] = dict(mirror_name=f'python-{python_version}-{p}.tar.gz', **_asset(pbs, name))
    components['python'] = dict(version=python_version, license='PSF-2.0', source='github.com/astral-sh/python-build-standalone',
                                assets=python_assets)
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    fingerprint = hashlib.sha256('\n'.join(f'{p["name"]} {p["rev"]}' for p in manifest['packages']).encode()).hexdigest()[:12]
    components['lake-packages'] = dict(
        license='see each package', source='lake-manifest.json (pinned revisions)',
        fingerprint=fingerprint,
        packages=[dict(name=p['name'], url=p['url'], rev=p['rev']) for p in manifest['packages']],
        asset=dict(mirror_name=f'lake-packages-{fingerprint}.tar.gz'))
    components['wheelhouse'] = dict(
        license='see each wheel', source='PyPI, pinned in pyproject.toml',
        python=PYTHON_MINOR, requirements=BASE_REQUIREMENTS, machine=MACHINE_PINS,
        assets={p: dict(mirror_name=f'wheelhouse-{p}.tar.gz') for p in PLATFORMS})
    PIN_FILE.write_text(json.dumps(pins, indent=2, sort_keys=False) + '\n')
    print(f'wrote {PIN_FILE}')
    for name, comp in components.items():
        print(f'  {name:14s} {comp.get("version", comp.get("fingerprint", ""))}')


# --------------------------------------------------------------------------- build

def _selected(pins, args):
    platforms = args.platform or pins['platforms']
    for p in platforms:
        if p not in pins['platforms']:
            fail(f'unknown platform {p}; choose from {", ".join(pins["platforms"])}')
    only = set(args.only.split(',')) if args.only else None
    return platforms, only


def _fetch_verified(asset, out):
    target = out / asset['mirror_name']
    if target.is_file() and target.stat().st_size == asset['size'] and sha256_of(target) == asset['sha256']:
        print(f'  have  {asset["mirror_name"]}')
        return
    print(f'  fetch {asset["mirror_name"]} ({asset["size"] / 1e6:.0f} MB)')
    partial = target.with_name(target.name + '.part')
    curl(asset['upstream_url'], output=partial)
    got = sha256_of(partial)
    if got != asset['sha256']:
        partial.unlink()
        fail(f'{asset["mirror_name"]}: upstream bytes hash to {got}, pinned {asset["sha256"]}; refusing to mirror')
    partial.rename(target)


def _build_lake_packages(comp, out):
    target = out / comp['asset']['mirror_name']
    if target.is_file():
        print(f'  have  {target.name}')
        return
    print(f'  build {target.name}')
    with tempfile.TemporaryDirectory() as tmp:
        for package in comp['packages']:
            directory = Path(tmp) / package['name']
            directory.mkdir()
            git = lambda *a: subprocess.run(['git', '-C', str(directory), *a], check=True,
                                            capture_output=True, text=True)
            git('init', '-q')
            git('remote', 'add', 'origin', package['url'])
            git('fetch', '-q', '--depth', '1', 'origin', package['rev'])
            git('checkout', '-q', '--detach', 'FETCH_HEAD')
            head = git('rev-parse', 'HEAD').stdout.strip()
            if head != package['rev']:
                fail(f'{package["name"]}: fetched {head}, expected {package["rev"]}')
        with tarfile.open(target, 'w:gz') as archive:
            for package in comp['packages']:
                archive.add(Path(tmp) / package['name'], arcname=package['name'])


def _build_wheelhouse(comp, platform, out):
    target = out / comp['assets'][platform]['mirror_name']
    if target.is_file():
        print(f'  have  {target.name}')
        return
    print(f'  build {target.name}')
    with tempfile.TemporaryDirectory() as tmp:
        wheels = Path(tmp) / 'wheelhouse'
        wheels.mkdir()
        command = [sys.executable, '-m', 'pip', 'download', '--quiet', '--only-binary=:all:',
                   '--python-version', comp['python'], '--implementation', 'cp',
                   '--abi', 'cp' + comp['python'].replace('.', ''), '--dest', str(wheels)]
        for tag in PIP_PLATFORMS[platform]:
            command += ['--platform', tag]
        command += comp['requirements'] + comp['machine']
        subprocess.run(command, check=True)
        with tarfile.open(target, 'w:gz') as archive:
            archive.add(wheels, arcname='wheelhouse')


def _build_wheel(out):
    """autoform's own wheel, built from the CURRENT tree (a stale wheel would carry stale pins)."""
    print('  build autoform wheel')
    ignore = shutil.ignore_patterns('.git', '.lake', 'artifacts', 'workspace', '.venv', '__pycache__', 'build',
                                    'dist', '*.egg-info', 'ast-*.json', 'ledger-*.json', 'evidence-*.json',
                                    'core-oracle-*.json', 'mutation-*.json', 'sacm-*.json', '.pytest_cache',
                                    '.hypothesis')
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'src'
        shutil.copytree(ROOT, source, ignore=ignore, symlinks=True)
        subprocess.run([sys.executable, '-m', 'pip', 'wheel', '--no-deps', '--quiet', '-w',
                        str(Path(tmp) / 'w'), str(source)], check=True)
        wheel = next((Path(tmp) / 'w').glob('autoform_lean-*.whl'))
        for stale in out.glob('autoform_lean-*.whl'):
            stale.unlink()
        shutil.copy2(wheel, out / wheel.name)


def command_build(args):
    pins = read_pin_file()
    if not pins:
        fail('toolchains.json is missing; run `pin` first')
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    platforms, only = _selected(pins, args)
    for name, comp in pins['components'].items():
        if only and name not in only:
            continue
        print(f'[{name}]')
        if name == 'lake-packages':
            _build_lake_packages(comp, out)
        elif name == 'wheelhouse':
            for p in platforms:
                _build_wheelhouse(comp, p, out)
        else:
            for p in platforms:
                _fetch_verified(comp['assets'][p], out)
    if not only or 'wheel' in only:
        print('[wheel]')
        _build_wheel(out)
    write_manifest(out, pins)


def write_manifest(out, pins):
    assets = {}
    for path in sorted(out.iterdir()):
        if path.is_file() and not path.name.endswith('.part') and path.name != pins['mirror']['manifest']:
            assets[path.name] = dict(size=path.stat().st_size, sha256=sha256_of(path))
    manifest = out / pins['mirror']['manifest']
    manifest.write_text(json.dumps(dict(schema_version=1, assets=assets), indent=2) + '\n')
    print(f'wrote {manifest}  sha256={sha256_of(manifest)}')
    print('Pin that hash as mirror.manifest_sha256 in toolchains.json once the Release is published.')


# --------------------------------------------------------------------------- verify / upload

def command_bootstrap(args):
    """Render install.sh with the checksums of THIS mirror directory embedded."""
    pins = read_pin_file()
    out = Path(args.dir)
    manifest = json.loads((out / pins['mirror']['manifest']).read_text())['assets']
    wheels = sorted(name for name in manifest if re.match(r'autoform_lean-.*-py3-none-any\.whl$', name))
    if len(wheels) != 1:
        fail(f'expected exactly one autoform wheel in {out}, found {wheels}; run `build` first')
    cases = []
    for platform in pins['platforms']:
        python = pins['components']['python']['assets'][platform]
        house = pins['components']['wheelhouse']['assets'][platform]['mirror_name']
        if house not in manifest or python['mirror_name'] not in manifest:
            continue          # a partial mirror (e.g. one platform, for testing) simply omits the others
        cases.append(f"  {platform})\n    PY_NAME='{python['mirror_name']}'; PY_SHA='{python['sha256']}'\n"
                     f"    WHEELHOUSE_NAME='{house}'; WHEELHOUSE_SHA='{manifest[house]['sha256']}' ;;")
    if not cases:
        fail('no platform in this mirror has both Python and a wheelhouse')
    template = (ROOT / 'scripts' / 'install.sh.in').read_text()
    text = (template.replace('@@PLATFORM_CASES@@', '\n'.join(cases))
            .replace('@@WHEEL_NAME@@', wheels[0]).replace('@@WHEEL_SHA@@', manifest[wheels[0]]['sha256'])
            .replace('@@MANIFEST_SHA@@', sha256_of(out / pins['mirror']['manifest']))
            .replace('@@REPOSITORY@@', pins['mirror']['repository'])
            .replace('@@MIRROR_BASE@@', pins['mirror']['base_url']))
    target = Path(args.output) if args.output else ROOT / 'install.sh'
    target.write_text(text)
    target.chmod(0o755)
    print(f'wrote {target} ({len(cases)} platform(s), wheel {wheels[0]})')


def command_verify(args):
    pins = read_pin_file()
    out = Path(args.dir)
    manifest_path = out / pins['mirror']['manifest']
    if not manifest_path.is_file():
        fail(f'{manifest_path} is missing')
    manifest = json.loads(manifest_path.read_text())['assets']
    problems = 0
    wanted = pins['mirror'].get('manifest_sha256')
    if wanted and sha256_of(manifest_path) != wanted:
        print('MANIFEST hash differs from the pin'); problems += 1
    for name, entry in manifest.items():
        path = out / name
        if not path.is_file() or sha256_of(path) != entry['sha256']:
            print(f'BAD {name}'); problems += 1
    for comp_name, comp in pins['components'].items():
        for p, asset in comp.get('assets', {}).items():
            if 'sha256' in asset and manifest.get(asset['mirror_name'], {}).get('sha256') != asset['sha256']:
                if (out / asset['mirror_name']).exists() or not args.platform or p in args.platform:
                    if (out / asset['mirror_name']).exists():
                        print(f'PIN MISMATCH {asset["mirror_name"]}'); problems += 1
    print('mirror verified' if not problems else f'{problems} problem(s)')
    return 1 if problems else 0


def command_upload(args):
    pins = read_pin_file()
    repository, tag = pins['mirror']['repository'], pins['mirror']['tag']
    files = sorted(str(p) for p in Path(args.dir).iterdir() if p.is_file() and not p.name.endswith('.part'))
    print(f'About to publish {len(files)} files to https://github.com/{repository}/releases/tag/{tag}')
    if not args.yes:
        fail('re-run with --yes to publish')
    exists = subprocess.run(['gh', 'release', 'view', tag, '--repo', repository],
                            capture_output=True).returncode == 0
    if not exists:
        subprocess.run(['gh', 'release', 'create', tag, '--repo', repository,
                        '--title', f'Toolchain mirror {tag}',
                        '--notes', 'Unmodified upstream toolchains pinned in toolchains.json. See docs/mirror.md.'],
                       check=True)
    subprocess.run(['gh', 'release', 'upload', tag, '--repo', repository, '--clobber', *files], check=True)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    sub.add_parser('pin', help='refresh toolchains.json from the upstream releases')
    build = sub.add_parser('build', help='download, verify and lay out the mirror directory')
    build.add_argument('--out', required=True)
    build.add_argument('--platform', action='append', help='limit to a platform (repeatable)')
    build.add_argument('--only', help='comma-separated components (joern,lean,elan,jdk,python,lake-packages,wheelhouse)')
    boot = sub.add_parser('bootstrap', help='render install.sh with the checksums of a mirror directory')
    boot.add_argument('--dir', required=True)
    boot.add_argument('--output', help='default: ./install.sh in the repository root')
    verify = sub.add_parser('verify', help='check a mirror directory against the pins')
    verify.add_argument('--dir', required=True)
    verify.add_argument('--platform', action='append')
    upload = sub.add_parser('upload', help='publish a mirror directory as a GitHub Release (uses gh)')
    upload.add_argument('--dir', required=True)
    upload.add_argument('--yes', action='store_true', help='actually publish')
    args = parser.parse_args(argv)
    return {'pin': command_pin, 'build': command_build, 'bootstrap': command_bootstrap,
            'verify': command_verify, 'upload': command_upload}[args.command](args) or 0


if __name__ == '__main__':
    sys.exit(main())
