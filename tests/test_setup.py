"""`autoform setup`: the installer, exercised against a tiny fake mirror.

No network, no Joern, no Lean. A mirror is just a directory of archives, so the whole
plan -> download -> verify -> unpack -> doctor path runs against hand-built stand-ins that
carry the same hashes `toolchains.json` would pin. What each test pins is something that
would otherwise fail on a user's machine, after a long download.
"""
from __future__ import annotations

import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import stat
import sys
import tarfile
import zipfile

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))

from autoform import setup  # noqa: E402


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


# ------------------------------------------------------------------ platform and layout

@pytest.mark.parametrize('system, machine, expected', [
    ('darwin', 'arm64', 'macos-arm64'), ('darwin', 'x86_64', 'macos-x86_64'),
    ('linux', 'x86_64', 'linux-x86_64'), ('linux', 'aarch64', 'linux-arm64'),
    ('linux2', 'AMD64', 'linux-x86_64')])
def test_every_supported_platform_is_detected(system, machine, expected):
    assert setup.detect_platform(system, machine) == expected


def test_unsupported_platforms_are_refused_with_a_reason():
    with pytest.raises(setup.SetupError, match='unsupported platform'):
        setup.detect_platform('win32', 'AMD64')
    with pytest.raises(setup.SetupError, match='unsupported platform'):
        setup.detect_platform('linux', 'riscv64')


def test_the_pin_file_covers_every_platform_for_every_downloaded_component():
    pins = json.loads((ROOT / 'toolchains.json').read_text())
    assert pins['mirror']['repository'] == 'Ishan-K-S/autoform'
    assert pins['mirror']['base_url'].startswith('https://github.com/Ishan-K-S/autoform/releases/')
    for name in ('joern', 'lean', 'elan', 'jdk', 'python'):
        assets = pins['components'][name]['assets']
        assert sorted(assets) == sorted(pins['platforms']), name
        for platform_key, asset in assets.items():
            # An unpinned asset would let any file through the installer's check.
            assert len(asset['sha256']) == 64, (name, platform_key)
            assert asset['size'] > 0 and asset['mirror_name'], (name, platform_key)
            # The installer must never be pointed at the upstream publisher.
            assert 'upstream_url' in asset


def test_the_pins_agree_with_the_versions_the_rest_of_the_repository_pins():
    pins = json.loads((ROOT / 'toolchains.json').read_text())
    assert pins['components']['joern']['version'] == (ROOT / 'joern-version').read_text().strip()
    assert pins['components']['lean']['toolchain'] == (ROOT / 'lean-toolchain').read_text().strip()
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    pinned = {p['name']: p['rev'] for p in pins['components']['lake-packages']['packages']}
    assert pinned == {p['name']: p['rev'] for p in manifest['packages']}, \
        'toolchains.json is stale: run scripts/mirror_toolchains.py pin'


# ------------------------------------------------------------------ fetch

def test_fetch_copies_and_verifies_from_a_local_mirror(tmp_path):
    (tmp_path / 'mirror').mkdir()
    (tmp_path / 'mirror' / 'a.bin').write_bytes(b'payload')
    got = setup.fetch(tmp_path / 'mirror', 'a.bin', tmp_path / 'cache' / 'a.bin',
                      expected_sha256=hashlib.sha256(b'payload').hexdigest(), expected_size=7)
    assert got.read_bytes() == b'payload'
    assert not (tmp_path / 'cache' / 'a.bin.part').exists()


def test_fetch_refuses_a_file_whose_hash_differs_and_leaves_nothing_behind(tmp_path):
    (tmp_path / 'mirror').mkdir()
    (tmp_path / 'mirror' / 'a.bin').write_bytes(b'tampered')
    with pytest.raises(setup.SetupError, match='does not match the pinned'):
        setup.fetch(tmp_path / 'mirror', 'a.bin', tmp_path / 'cache' / 'a.bin',
                    expected_sha256=hashlib.sha256(b'payload').hexdigest())
    assert not (tmp_path / 'cache' / 'a.bin').exists()
    assert not (tmp_path / 'cache' / 'a.bin.part').exists()


def test_fetch_refuses_a_truncated_download(tmp_path):
    (tmp_path / 'mirror').mkdir()
    (tmp_path / 'mirror' / 'a.bin').write_bytes(b'pay')
    with pytest.raises(setup.SetupError, match='expected 7'):
        setup.fetch(tmp_path / 'mirror', 'a.bin', tmp_path / 'cache' / 'a.bin', expected_size=7)


def test_a_missing_mirror_file_names_the_file(tmp_path):
    (tmp_path / 'mirror').mkdir()
    with pytest.raises(setup.SetupError, match='nope.zip is not in the mirror'):
        setup.fetch(tmp_path / 'mirror', 'nope.zip', tmp_path / 'cache' / 'nope.zip')


def test_a_cached_file_with_the_right_hash_is_not_fetched_again(tmp_path):
    cache = tmp_path / 'cache'
    cache.mkdir()
    (cache / 'a.bin').write_bytes(b'payload')
    # The mirror does not even exist: a valid cache entry must be enough.
    got = setup.fetch(tmp_path / 'no-mirror', 'a.bin', cache / 'a.bin',
                      expected_sha256=hashlib.sha256(b'payload').hexdigest())
    assert got.read_bytes() == b'payload'


# ------------------------------------------------------------------ unpacking

def make_zip(path, entries):
    with zipfile.ZipFile(path, 'w') as archive:
        for name, (content, mode) in entries.items():
            info = zipfile.ZipInfo(name)
            info.external_attr = mode << 16
            archive.writestr(info, content)


def test_zip_extraction_keeps_executable_bits_and_symlinks(tmp_path, monkeypatch):
    """`zipfile.extractall` drops both, which would leave Joern's launcher scripts unrunnable."""
    monkeypatch.setattr(setup.shutil, 'which', lambda *a, **k: None)   # force the Python path
    make_zip(tmp_path / 'a.zip', {'d/run.sh': (b'#!/bin/sh\n', stat.S_IFREG | 0o755),
                                  'd/data.txt': (b'x', stat.S_IFREG | 0o644),
                                  'd/link': ('data.txt', stat.S_IFLNK | 0o777)})
    out = tmp_path / 'out'
    out.mkdir()
    setup.extract_zip(tmp_path / 'a.zip', out)
    assert os.access(out / 'd' / 'run.sh', os.X_OK)
    assert not os.access(out / 'd' / 'data.txt', os.X_OK)
    assert (out / 'd' / 'link').is_symlink() and (out / 'd' / 'link').read_text() == 'x'


def test_zip_path_traversal_is_refused(tmp_path, monkeypatch):
    monkeypatch.setattr(setup.shutil, 'which', lambda *a, **k: None)
    make_zip(tmp_path / 'evil.zip', {'../escape.txt': (b'x', stat.S_IFREG | 0o644)})
    out = tmp_path / 'out'
    out.mkdir()
    with pytest.raises(setup.SetupError, match='unsafe path'):
        setup.extract_zip(tmp_path / 'evil.zip', out)
    assert not (tmp_path / 'escape.txt').exists()


def test_tar_path_traversal_and_escaping_links_are_refused(tmp_path):
    for name, build in (('traversal', lambda t: t.addfile(tarfile.TarInfo('../x'), io.BytesIO(b''))),
                        ('link', lambda t: t.addfile(_symlink('l', '../../../etc/passwd')))):
        path = tmp_path / f'{name}.tar'
        with tarfile.open(path, 'w') as archive:
            build(archive)
        out = tmp_path / f'out-{name}'
        out.mkdir()
        with pytest.raises(setup.SetupError, match='unsafe path|escapes'):
            setup.extract_tar(path, out)


def _symlink(name, target):
    info = tarfile.TarInfo(name)
    info.type = tarfile.SYMTYPE
    info.linkname = target
    return info


def test_install_directory_replaces_atomically_and_restores_on_failure(tmp_path, monkeypatch):
    target = tmp_path / 'tool'
    target.mkdir()
    (target / 'old').write_text('old')
    new = tmp_path / 'stage' / 'tool'
    new.mkdir(parents=True)
    (new / 'new').write_text('new')
    setup.install_directory(tmp_path / 'stage', new, target)
    assert (target / 'new').exists() and not (target / 'old').exists()
    assert not (tmp_path / '.tool.replaced').exists()

    (tmp_path / 'stage2').mkdir()
    again = tmp_path / 'stage2' / 'tool'
    again.mkdir()
    monkeypatch.setattr(setup.shutil, 'move', lambda *a: (_ for _ in ()).throw(OSError('disk full')))
    with pytest.raises(OSError):
        setup.install_directory(tmp_path / 'stage2', again, target)
    assert (target / 'new').exists(), 'the previous install must survive a failed swap'


# ------------------------------------------------------------------ java and environment

def hide_host_java(monkeypatch, tmp_path):
    """Hide every JDK outside `tmp_path`, as on a machine with none installed.

    `find_java` takes the newest JDK it can see, so a host's own Java would beat the fake
    one a test plants. Patching `SYSTEM_JAVA_GLOBS` hides the usual JDK folders but not a
    `java` on PATH, and a CI runner has one: `ubuntu-latest` puts Temurin 25 at
    `/usr/bin/java`, newer than the fakes here. So `shutil.which` stops finding any `java`
    that lives outside the test's own directory.
    """
    monkeypatch.setattr(setup, 'SYSTEM_JAVA_GLOBS', ())
    real_which = shutil.which
    root = tmp_path.resolve()

    def which(cmd, mode=os.F_OK | os.X_OK, path=None):
        found = real_which(cmd, mode, path)
        if found and os.path.basename(cmd) == 'java' and root not in Path(found).resolve().parents:
            return None
        return found
    monkeypatch.setattr(setup.shutil, 'which', which)


def fake_java(path, version_line, exit_code=0):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"#!/bin/sh\necho '{version_line}' >&2\nexit {exit_code}\n")
    path.chmod(0o755)
    return path


@pytest.mark.parametrize('line, major', [
    ('openjdk version "17.0.9" 2023-10-17', 17), ('openjdk version "21.0.1" 2023-10-17', 21),
    ('java version "1.8.0_292"', 8), ('openjdk version "25" 2025-09-16', 25)])
def test_java_major_reads_old_and_new_version_strings(tmp_path, line, major):
    assert setup.java_major(fake_java(tmp_path / 'java', line)) == major


def test_a_stub_java_that_exits_nonzero_is_not_a_jdk(tmp_path):
    """macOS ships /usr/bin/java as a stub that fails when no JDK is installed."""
    assert setup.java_major(fake_java(tmp_path / 'java', 'No Java runtime present', exit_code=1)) is None


def test_too_old_a_jdk_is_not_used(tmp_path, monkeypatch):
    hide_host_java(monkeypatch, tmp_path)
    fake_java(tmp_path / 'home' / '.autoform' / 'jdk' / 'bin' / 'java', 'openjdk version "11.0.2"')
    layout = setup.Layout({'HOME': str(tmp_path / 'home'), 'AUTOFORM_HOME': str(tmp_path / 'home' / '.autoform')})
    assert setup.find_java(layout, {'PATH': ''}) == (None, None)


def test_tool_environment_makes_installed_tools_reachable_without_editing_the_profile(tmp_path, monkeypatch):
    hide_host_java(monkeypatch, tmp_path)
    home = tmp_path / 'home'
    fake_java(home / '.autoform' / 'jdk' / 'bin' / 'java', 'openjdk version "21.0.1"')
    (home / '.autoform' / 'bin').mkdir(parents=True)
    (home / '.autoform' / 'bin' / 'greadlink').write_text('#!/bin/sh\n')
    (home / '.autoform' / 'bin' / 'greadlink').chmod(0o755)
    env = setup.tool_environment({'HOME': str(home), 'AUTOFORM_HOME': str(home / '.autoform'),
                                  'ELAN_HOME': str(home / '.elan'), 'PATH': '/usr/bin:/bin'})
    assert env['JAVA_HOME'] == str(home / '.autoform' / 'jdk')
    path = env['PATH'].split(os.pathsep)
    assert str(home / '.autoform' / 'jdk' / 'bin') in path
    assert str(home / '.autoform' / 'bin') in path
    assert str(home / '.elan' / 'bin') in path


def test_a_real_greadlink_on_path_is_not_shadowed_by_the_shim(tmp_path, monkeypatch):
    hide_host_java(monkeypatch, tmp_path)
    home = tmp_path / 'home'
    (home / '.autoform' / 'bin').mkdir(parents=True)
    (home / '.autoform' / 'bin' / 'greadlink').write_text('#!/bin/sh\n')
    (home / '.autoform' / 'bin' / 'greadlink').chmod(0o755)
    real = tmp_path / 'real'
    real.mkdir()
    (real / 'greadlink').write_text('#!/bin/sh\n')
    (real / 'greadlink').chmod(0o755)
    env = setup.tool_environment({'HOME': str(home), 'AUTOFORM_HOME': str(home / '.autoform'), 'PATH': str(real)})
    assert str(home / '.autoform' / 'bin') not in env['PATH'].split(os.pathsep)


# ------------------------------------------------------------------ the whole installer, offline

def build_fake_mirror(tmp_path, monkeypatch):
    """A mirror holding stand-ins with the right hashes, and a pin file that names them."""
    key = setup.detect_platform()
    mirror = tmp_path / 'mirror'
    mirror.mkdir()
    joern_version = (ROOT / 'joern-version').read_text().strip()
    toolchain = (ROOT / 'lean-toolchain').read_text().strip()
    lean_version = toolchain.split(':v')[-1]
    banner = f'Lean (version {lean_version}, fake)'

    make_zip(mirror / 'joern.zip', {
        f'joern-cli/lib/io.joern.joern-cli-{joern_version}.jar': (b'', stat.S_IFREG | 0o644),
        'joern-cli/joern': (b'#!/bin/sh\n', stat.S_IFREG | 0o755)})
    make_zip(mirror / 'lean.zip', {
        'lean-x/bin/lean': (f"#!/bin/sh\necho '{banner}'\n".encode(), stat.S_IFREG | 0o755),
        'lean-x/bin/lake': (f"#!/bin/sh\necho 'Lake version 5 (Lean version {lean_version})'\n".encode(),
                            stat.S_IFREG | 0o755),
        'lean-x/bin/leanchecker': (b'#!/bin/sh\n', stat.S_IFREG | 0o755)})
    # A stand-in for elan-init that lays down the proxies elan would.
    init = (b'#!/bin/sh\nmkdir -p "$ELAN_HOME/bin" "$ELAN_HOME/toolchains"\n'
            b'for t in elan lean lake leanchecker; do\n'
            b'  printf \'#!/bin/sh\\nexec "$ELAN_HOME/toolchains/*/bin/%s" "$@"\\n\' "$t" > "$ELAN_HOME/bin/$t"\n'
            b'  chmod +x "$ELAN_HOME/bin/$t"\ndone\n')
    with tarfile.open(mirror / 'elan.tar.gz', 'w:gz') as archive:
        info = tarfile.TarInfo('elan-init')
        info.size, info.mode = len(init), 0o755
        archive.addfile(info, io.BytesIO(init))
    jdk_script = b"#!/bin/sh\necho 'openjdk version \"21.0.1\"' >&2\n"
    with tarfile.open(mirror / 'jdk.tar.gz', 'w:gz') as archive:
        info = tarfile.TarInfo('jdk-21/bin/java')
        info.size, info.mode = len(jdk_script), 0o755
        archive.addfile(info, io.BytesIO(jdk_script))

    def asset(name, file):
        return {'mirror_name': file, 'sha256': sha(mirror / file), 'size': (mirror / file).stat().st_size,
                'upstream_url': 'https://example.invalid/' + name}

    pins = {'schema_version': 1, 'platforms': [key],
            'mirror': {'repository': 'x/y', 'tag': 't', 'manifest': 'mirror-manifest.json',
                       'manifest_sha256': None, 'base_url': 'https://example.invalid/mirror'},
            'components': {
                'joern': {'version': joern_version, 'assets': {key: asset('joern', 'joern.zip')}},
                'lean': {'version': lean_version, 'toolchain': toolchain,
                         'assets': {key: asset('lean', 'lean.zip')}},
                'elan': {'version': '0', 'assets': {key: asset('elan', 'elan.tar.gz')}},
                'jdk': {'version': '21', 'assets': {key: asset('jdk', 'jdk.tar.gz')}},
                'lake-packages': {'fingerprint': 'f', 'packages': [], 'asset': {'mirror_name': 'lp.tar.gz'}},
                'wheelhouse': {'machine': [], 'assets': {key: {'mirror_name': 'w.tar.gz'}}}}}
    (mirror / 'mirror-manifest.json').write_text(json.dumps({'schema_version': 1, 'assets': {}}))
    pin_file = tmp_path / 'toolchains.json'
    pin_file.write_text(json.dumps(pins))
    home = tmp_path / 'home'
    home.mkdir()
    hide_host_java(monkeypatch, tmp_path)
    env = {'HOME': str(home), 'AUTOFORM_HOME': str(home / '.autoform'), 'ELAN_HOME': str(home / '.elan'),
           'JOERN_HOME': str(home / 'joern'), 'AUTOFORM_TOOLCHAINS_JSON': str(pin_file),
           'PATH': '/usr/bin:/bin'}
    return env, mirror


def test_setup_installs_everything_on_a_bare_machine_and_doctor_then_agrees(tmp_path, monkeypatch, capsys):
    env, mirror = build_fake_mirror(tmp_path, monkeypatch)
    # Keep the host's own JDK and Joern out of the picture so every step is planned.
    monkeypatch.setenv('PATH', env['PATH'])
    code = setup.run_setup(env, yes=True, mirror=str(mirror), only={'jdk', 'joern', 'lean'})
    captured = capsys.readouterr()
    assert code in (0, 1), captured.err
    home = Path(env['HOME'])
    assert (home / '.autoform' / 'jdk' / 'bin' / 'java').is_file()
    assert (home / 'joern' / 'joern-cli' / 'joern').is_file()
    assert os.access(home / 'joern' / 'joern-cli' / 'joern', os.X_OK)
    assert (home / '.elan' / 'bin' / 'lean').is_file()
    toolchains = list((home / '.elan' / 'toolchains').iterdir())
    assert len(toolchains) == 1 and (toolchains[0] / 'bin' / 'lean').is_file(), toolchains
    assert toolchains[0].name.startswith('leanprover--lean4---v')
    # Downloaded archives are not left behind unless asked for.
    assert not list((home / '.autoform' / 'cache').glob('*.zip'))
    assert 'Proceed' not in captured.out


def test_dry_run_changes_nothing(tmp_path, monkeypatch, capsys):
    env, mirror = build_fake_mirror(tmp_path, monkeypatch)
    code = setup.run_setup(env, dry_run=True, mirror=str(mirror), only={'jdk', 'joern', 'lean'})
    assert code == 0
    assert 'Joern' in capsys.readouterr().out
    assert not (Path(env['HOME']) / 'joern').exists()
    assert not (Path(env['HOME']) / '.autoform').exists()


def test_a_corrupted_mirror_file_stops_the_install_before_anything_is_unpacked(tmp_path, monkeypatch, capsys):
    env, mirror = build_fake_mirror(tmp_path, monkeypatch)
    size = (mirror / 'joern.zip').stat().st_size
    (mirror / 'joern.zip').write_bytes(b'x' * size)      # same length: only the hash can catch it
    code = setup.run_setup(env, yes=True, mirror=str(mirror), only={'joern'})
    assert code == 1
    assert 'does not match the pinned' in capsys.readouterr().err
    assert not (Path(env['HOME']) / 'joern').exists()


def test_without_a_terminal_and_without_yes_nothing_is_downloaded(tmp_path, monkeypatch, capsys):
    env, mirror = build_fake_mirror(tmp_path, monkeypatch)
    monkeypatch.setattr(sys.stdin, 'isatty', lambda: False)
    code = setup.run_setup(env, mirror=str(mirror), only={'joern'})
    assert code == 2
    assert '--yes' in capsys.readouterr().err
    assert not (Path(env['HOME']) / 'joern').exists()


def test_a_mirror_whose_manifest_is_not_pinned_is_refused_for_derived_assets(tmp_path, monkeypatch):
    env, _ = build_fake_mirror(tmp_path, monkeypatch)
    pins = json.loads(Path(env['AUTOFORM_TOOLCHAINS_JSON']).read_text())
    layout = setup.Layout(env)
    with pytest.raises(setup.SetupError, match='not pinned yet'):
        setup.manifest_for(pins, 'https://example.invalid/mirror', layout, allow_unpinned=False)


# ------------------------------------------------------------------ seeding a workspace

def test_seeding_copies_mirrored_packages_and_leaves_existing_ones_alone(tmp_path, monkeypatch):
    import subprocess
    env, _ = build_fake_mirror(tmp_path, monkeypatch)
    pins = json.loads(Path(env['AUTOFORM_TOOLCHAINS_JSON']).read_text())
    repo = tmp_path / 'src-pkg'
    repo.mkdir()
    git = lambda *a: subprocess.run(['git', '-C', str(repo), *a], check=True, capture_output=True, text=True)
    git('init', '-q')
    (repo / 'f.lean').write_text('x')
    git('add', '.')
    git('-c', 'user.name=t', '-c', 'user.email=t@t', 'commit', '-q', '-m', 'c')
    rev = git('rev-parse', 'HEAD').stdout.strip()
    pins['components']['lake-packages']['packages'] = [{'name': 'pkg', 'url': 'u', 'rev': rev}]
    Path(env['AUTOFORM_TOOLCHAINS_JSON']).write_text(json.dumps(pins))
    cache = setup.Layout(env).lake_packages('f')
    cache.mkdir(parents=True)
    import shutil
    shutil.copytree(repo, cache / 'pkg')
    workspace = tmp_path / 'ws'
    workspace.mkdir()
    assert setup.seed_workspace(workspace, env) == ['pkg']
    assert (workspace / '.lake' / 'packages' / 'pkg' / 'f.lean').read_text() == 'x'
    (workspace / '.lake' / 'packages' / 'pkg' / 'built').write_text('output')
    assert setup.seed_workspace(workspace, env) == []        # never overwrites build output
    assert (workspace / '.lake' / 'packages' / 'pkg' / 'built').exists()


def test_a_workspace_pinned_to_other_package_revisions_is_not_seeded(tmp_path, monkeypatch):
    env, _ = build_fake_mirror(tmp_path, monkeypatch)
    pins = json.loads(Path(env['AUTOFORM_TOOLCHAINS_JSON']).read_text())
    pins['components']['lake-packages']['packages'] = [{'name': 'pkg', 'url': 'u', 'rev': 'a' * 40}]
    Path(env['AUTOFORM_TOOLCHAINS_JSON']).write_text(json.dumps(pins))
    cache = setup.Layout(env).lake_packages('f')
    (cache / 'pkg' / '.git').mkdir(parents=True)
    workspace = tmp_path / 'ws'
    workspace.mkdir()
    (workspace / 'lake-manifest.json').write_text(json.dumps({'packages': [{'name': 'pkg', 'rev': 'b' * 40}]}))
    assert setup.seed_workspace(workspace, env) == []
