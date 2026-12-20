"""Installed entry points for the existing Joern and p-code pipelines."""

from __future__ import annotations

import argparse
import fcntl
import hashlib
from importlib import resources
import io
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
import zipfile

from . import __version__
from .repository import is_git_url, resolve_source


# Functions per rendered part. Lean's resident memory grows ~300x with the generated
# module (docs/scale.md section 4); parts this size stay near 1-2 GB each and build in
# parallel. A model at or under this size renders as the single module it always was.
SHARD_FUNCTIONS = 1000


def runtime_payload():
    resource = resources.files("autoform").joinpath("runtime.zip")
    if resource.is_file():
        return resource.read_bytes()
    # Editable installs retain the same resource selection as wheel builds.
    root = Path(__file__).resolve().parents[2]
    if not (root / "build_support.py").is_file():
        raise ValueError("package is missing runtime.zip; reinstall autoform-lean")
    import importlib.util

    spec = importlib.util.spec_from_file_location(
        "autoform_build_support", root / "build_support.py"
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_DEFLATED) as archive:
        for name, content in sorted(module.runtime_files(root).items()):
            archive.writestr(name, content)
    return buffer.getvalue()


def _open_workspace_lock(path):
    # A user-supplied workspace must not make lock acquisition follow links or
    # block indefinitely while opening a FIFO. The stable inode is kept on disk.
    descriptor = os.open(
        path, os.O_CREAT | os.O_APPEND | os.O_WRONLY | os.O_NOFOLLOW | os.O_NONBLOCK, 0o600
    )
    try:
        if not stat.S_ISREG(os.fstat(descriptor).st_mode):
            raise ValueError(f"workspace lock is not a regular file: {path}")
        return os.fdopen(descriptor, "a")
    except BaseException:
        os.close(descriptor)
        raise


def prepare_workspace(destination):
    """Initialize atomically, and refuse changes to existing proof inputs."""
    destination = Path(destination).resolve()
    with zipfile.ZipFile(io.BytesIO(runtime_payload())) as archive:
        entries = {}
        for info in archive.infolist():
            name = info.filename
            path = PurePosixPath(name)
            if (
                not name
                or path.is_absolute()
                or ".." in path.parts
                or path.as_posix() != name
                or "\\" in name
                or info.is_dir()
                or stat.S_IFMT(info.external_attr >> 16) not in (0, stat.S_IFREG)
                or name == ".autoform-package.json"
                or name in entries
            ):
                raise ValueError(f"invalid package resource: {name}")
            entries[name] = archive.read(info)
    if not entries:
        raise ValueError("package runtime archive is empty; reinstall autoform-lean")
    for name in entries:
        if any(parent.as_posix() in entries for parent in PurePosixPath(name).parents):
            raise ValueError(f"invalid package resource: conflicting parent of {name}")
    manifest = {name: hashlib.sha256(content).hexdigest() for name, content in entries.items()}

    def regular_resource(name):
        # Matching current bytes is insufficient if a packaged input points
        # outside the workspace or aliases another file via a symbolic link.
        path = destination
        try:
            for part in PurePosixPath(name).parts:
                path /= part
                if path.is_symlink():
                    return False
            return stat.S_ISREG(path.lstat().st_mode)
        except OSError:
            return False

    destination.parent.mkdir(parents=True, exist_ok=True)
    # Keep a stable lock inode outside the directory being installed. Removing a
    # lock file after unlock would allow racing callers to lock different inodes.
    lock_path = destination.with_name("." + destination.name + ".autoform-init.lock")
    with _open_workspace_lock(lock_path) as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise ValueError("workspace initialization is already in progress") from exc
        marker = destination / ".autoform-package.json"
        if marker.exists() or marker.is_symlink():
            if not regular_resource(marker.name):
                raise ValueError(f"workspace manifest is not a regular file: {marker}")
            previous = json.loads(marker.read_text())
            if not isinstance(previous, dict) or previous.get("files") != manifest:
                raise ValueError(
                    f"{destination} uses a different package; choose a new --workspace"
                )
            for name, digest in manifest.items():
                path = destination / name
                if (
                    not regular_resource(name)
                    or hashlib.sha256(path.read_bytes()).hexdigest() != digest
                ):
                    raise ValueError(
                        f"workspace resource changed: {path}; choose a new --workspace"
                    )
            return destination
        if destination.exists() and (not destination.is_dir() or any(destination.iterdir())):
            raise ValueError(f"workspace is not empty: {destination}; choose a new --workspace")
        # A failed extraction leaves the destination absent (or still empty), so
        # retrying does not require deleting a half-written proof project.
        with tempfile.TemporaryDirectory(prefix=".autoform-init-", dir=destination.parent) as tmp:
            staging = Path(tmp)
            for name, content in entries.items():
                path = staging / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(content)
                if path.suffix == ".sh":
                    path.chmod(0o755)
            (staging / "Autoform/Generated").mkdir(parents=True, exist_ok=True)
            (staging / "Autoform/SpecsGen").mkdir(parents=True, exist_ok=True)
            (staging / ".autoform-package.json").write_text(
                json.dumps(dict(version=__version__, files=manifest), indent=2) + "\n"
            )
            os.replace(staging, destination)
    return destination


def _oracle_arguments(command):
    """The Python oracle's interpreter and pytest options (`source`, `assure`, `pr`)."""
    command.add_argument(
        "--python",
        help="interpreter the Python oracle runs the project's tests and functions "
        "under: one with the project's dependencies installed (default: "
        "$AUTOFORM_ORACLE_PYTHON, else autoform's own); recorded in "
        "conformance.json. `pr` alone also auto-detects the analysed "
        "repository's lone .venv/bin/python or venv/bin/python at its root "
        "when the change touches an analysed Python file, and records "
        "`auto: .venv`/`auto: venv` in pr.json",
    )
    command.add_argument(
        "--pytest-addopts",
        choices=("project", "ignore"),
        help="'ignore' runs the project's tests without its pytest addopts "
        "(-o addopts=), e.g. when they need a plugin the interpreter lacks; "
        "recorded in the measurement basis (default: 'project')",
    )


def environment():
    """The environment every child process runs in.

    `tool_environment` makes the tools `autoform setup` installed (and ones commonly
    installed by hand, such as Homebrew's keg-only openjdk) reachable without the user
    editing PATH or exporting JAVA_HOME. ~/.elan/bin is still always first.
    """
    from .setup import tool_environment

    env = tool_environment(dict(os.environ))
    env["AUTOFORM_PYTHON"] = sys.executable
    return env


def _run_command(command, *, env, cleanup_timeout=10, timeout=None):
    """Keep the caller's run lock until cancellation cleanup has finished."""
    process, cancellation, deadline, forwarded = None, None, None, False

    def forward():
        nonlocal forwarded
        if process is not None and cancellation is not None and not forwarded:
            forwarded = True
            try:
                os.killpg(process.pid, cancellation)
            except (ProcessLookupError, PermissionError):
                pass

    def cancel(signum, _frame):
        nonlocal cancellation, deadline
        # Repeated interrupts must not abort the child's restoration halfway through.
        if cancellation is None:
            cancellation, deadline = signum, time.monotonic() + cleanup_timeout
            forward()

    previous = {signum: signal.signal(signum, cancel) for signum in (signal.SIGINT, signal.SIGTERM)}
    # `autoform.sh` has no deadline of its own on joern-parse, the Joern script or
    # `lake build`, so without this an arbitrary large repository can hang the run
    # indefinitely with no way to bound it. Expiry takes the same path as a Ctrl-C.
    limit = None if timeout is None else time.monotonic() + timeout
    try:
        process = subprocess.Popen(command, env=env, start_new_session=True)
        forward()  # Cancellation may have arrived while starting the child.
        while True:
            try:
                code = process.wait(timeout=0.1)
                return 128 + cancellation if cancellation is not None else code
            except subprocess.TimeoutExpired:
                if limit is not None and cancellation is None and time.monotonic() >= limit:
                    print(
                        f"autoform: run exceeded --timeout of {timeout:g}s; stopping",
                        file=sys.stderr,
                    )
                    cancel(signal.SIGTERM, None)
                if deadline is not None and time.monotonic() >= deadline:
                    return 128 + cancellation  # The finally block enforces the bound.
    finally:
        try:
            if process is not None:
                # Also release descendants that outlive their parent in this group.
                # Detached sessions are outside this cleanup boundary.
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass
                process.wait()
        finally:
            for signum, handler in previous.items():
                signal.signal(signum, handler)


def _min_java():
    from .setup import MIN_JAVA

    return MIN_JAVA


_JOERN_JAR = re.compile(r"^io\.joern\.joern-cli-(.+)\.jar$")
# Required to get from a checkout/URL to a kernel-checked result. Everything else is
# needed only for a particular source language or for the machine-code frontend.
_REQUIRED = ("python", "git", "lake", "lean", "leanchecker", "joern", "jvm")

# Which source languages an OPTIONAL runtime gates. A missing entry here is a
# warning, never an error: translation and the kernel proofs still run, and only the
# differential oracle for these languages is unavailable -- which the report says by
# name, because "optional" on its own tells a first-time user nothing.
_DISABLES = {
    "java": ("Java", "Kotlin"),
    "javac": ("Java", "Kotlin"),
    "go": ("Go",),
    "node": ("JavaScript", "TypeScript"),
    "cc": ("C",),
    "clang": ("C++", "assembling .s inputs for the machine frontend"),
    "kotlinc": ("Kotlin — Joern bundles a Kotlin compiler, so this is only for the native oracle",),
    "ld.lld": ("autoform regress --machine",),
    "pypcode": ("the machine-code frontend",),
    "pyelftools": ("the machine-code frontend",),
    "macholib": ("the machine-code frontend",),
    "pefile": ("the machine-code frontend",),
    "cargo": ("Rust",),
    "rust-toolchain": ("Rust",),
    "charon": ("Rust",),
    "aeneas": ("Rust",),
    "aeneas-lean-project": ("Rust",),
    "sandbox": (
        "every differential oracle and test runner that executes the code under test "
        "(AUTOFORM_SANDBOX=off runs it unconfined, recorded in every artifact)",
    ),
}


def _os_flavor():
    if sys.platform == "darwin":
        return "macos"
    if sys.platform.startswith("linux"):
        return "linux"
    return "other"


# Minimal RHEL-family and Alpine CI hosts are where a first run most often fails, and an
# `apt-get` line is no help there. The Linux family comes from os-release(5): ID first,
# then ID_LIKE, so derivatives (Rocky, Alma, CentOS Stream, Ubuntu, ...) resolve to
# their parent without being listed one by one.
_FAMILY_IDS = {
    "rhel": ("rhel", "fedora", "centos"),
    "debian": ("debian", "ubuntu"),
    "alpine": ("alpine",),
}
# Package names that differ from the tool's own name, for the families not served by the
# apt lines in install_hint (Debian keeps those); bubblewrap is the same everywhere.
_PACKAGES = {
    "java": {"rhel": "java-21-openjdk-devel", "alpine": "openjdk21-jdk"},
    "go": {"rhel": "golang"},
    "cc": {"rhel": "gcc gcc-c++ make", "alpine": "build-base"},
    "bwrap": {"debian": "bubblewrap", "rhel": "bubblewrap", "alpine": "bubblewrap"},
}


def os_release(path="/etc/os-release"):
    """`id`, `id_like`, `version_id`, `pretty_name` from os-release(5); {} if unreadable."""
    try:
        text = Path(path).read_text(errors="replace")
    except OSError:
        return {}
    fields = {}
    for line in text.splitlines():
        key, sep, value = line.partition("=")
        if sep and key.strip() in ("ID", "ID_LIKE", "VERSION_ID", "PRETTY_NAME"):
            fields[key.strip().lower()] = value.strip().strip("\"'")
    return fields


def distro_family(release):
    """'rhel', 'debian', 'alpine', or None when os-release names none of them."""
    for ident in [release.get("id", "")] + release.get("id_like", "").split():
        for family, ids in _FAMILY_IDS.items():
            if ident.lower() in ids:
                return family
    return None


def package_manager(family, release=None):
    """The install command prefix for a Linux family (yum before RHEL 8, which has no dnf)."""
    if family == "rhel":
        major = (release or {}).get("version_id", "").split(".")[0]
        old = (release or {}).get("id") in ("rhel", "centos") and major.isdigit() and int(major) < 8
        return "sudo yum install -y" if old else "sudo dnf install -y"
    return {"debian": "sudo apt-get install -y", "alpine": "sudo apk add"}.get(family)


def linux_install(package, release=None):
    """`<manager> <package name on this family>`, or None when the family is unknown."""
    release = os_release() if release is None else release
    family = distro_family(release)
    manager = package_manager(family, release)
    if manager is None:
        return None
    return manager + " " + _PACKAGES.get(package, {}).get(family, package)


def install_hint(name, lean_toolchain=None, joern_pin=None):
    """One actionable line for a missing tool on this OS. Points at docs for the rest."""
    flavor = _os_flavor()
    mac, linux = flavor == "macos", flavor == "linux"
    if name == "sandbox":
        return sandbox_hint()
    if (
        linux
        and name in ("git", "java", "javac", "go", "node", "cc", "clang", "ld.lld")
        and distro_family(os_release()) in ("rhel", "alpine")
    ):
        # dnf/yum/apk and that family's package name; Debian-family and unknown hosts keep
        # the apt lines below.
        return linux_install({"javac": "java", "node": "nodejs", "ld.lld": "lld"}.get(name, name))
    setup = "autoform setup   # installs it from the pinned mirror: no sudo, no PATH edits"
    jdk = (
        "brew install --cask temurin@21"
        if mac
        else "sudo apt-get install -y temurin-21-jdk  (or openjdk-21-jdk)"
        if linux
        else "install a JDK 21"
    )
    hints = {
        "git": "brew install git"
        if mac
        else "sudo apt-get install -y git"
        if linux
        else "install git from https://git-scm.com",
        "lake": setup,
        "lean": setup,
        "joern": setup,
        "leanchecker": setup + "   (leanchecker ships with the toolchain)",
        "jvm": setup + f"   # or install any JDK {_min_java()}+ yourself: {jdk}",
        "greadlink": setup + "   # or: brew install coreutils",
        "java": jdk,
        "javac": jdk,
        "go": "brew install go"
        if mac
        else "sudo apt-get install -y golang-go"
        if linux
        else "install Go from https://go.dev/dl",
        "node": "brew install node@22"
        if mac
        else "sudo apt-get install -y nodejs"
        if linux
        else "install Node 22 from https://nodejs.org",
        "cc": "xcode-select --install"
        if mac
        else "sudo apt-get install -y build-essential"
        if linux
        else "install a C compiler",
        "clang": "xcode-select --install"
        if mac
        else "sudo apt-get install -y clang"
        if linux
        else "install clang",
        "kotlinc": "brew install kotlin"
        if mac
        else "sdk install kotlin  (SDKMAN) or your distribution package"
        if linux
        else "install kotlinc",
        "ld.lld": "brew install lld"
        if mac
        else "sudo apt-get install -y lld"
        if linux
        else "install LLVM lld",
        "python": "install Python 3.10 or newer and reinstall autoform-lean into it",
    }
    if name in ("pypcode", "pyelftools", "macholib", "pefile"):
        return "python -m pip install 'autoform-lean[machine]'"
    if name in _RUST_TOOLS:
        return rust_install_hint(name)
    return hints.get(name, "see docs/install.md")


_RUST_TOOLS = ("cargo", "rust-toolchain", "charon", "aeneas", "aeneas-lean-project")


def rust_pins():
    try:
        return json.loads(packaged_pin("rust-pins.json") or "{}")
    except ValueError:
        return {}


def rust_install_hint(name):
    pins = rust_pins()
    release = pins.get("aeneas_release", "<pinned release in rust-pins.json>")
    toolchain = pins.get("rust_toolchain", "<pinned toolchain in rust-pins.json>")
    machine = os.uname().machine if hasattr(os, "uname") else ""
    arch = "aarch64" if machine in ("arm64", "aarch64") else "x86_64"
    asset = f"aeneas-{'macos' if sys.platform == 'darwin' else 'linux'}-{arch}.tar.gz"
    aeneas = (
        f"mkdir -p ~/.aeneas && curl -sSfL https://github.com/AeneasVerif/aeneas/releases/download/"
        f"{release}/{asset} | tar xz -C ~/.aeneas && export AENEAS_HOME=~/.aeneas   "
        f"# sha256 in rust-pins.json; ships charon too (docs/rust.md)"
    )
    return {
        "cargo": "curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal",
        "rust-toolchain": f"rustup toolchain install {toolchain} --profile minimal -c rustc-dev -c llvm-tools -c rust-src",
        "charon": aeneas,
        "aeneas": aeneas,
        "aeneas-lean-project": 'bash scripts/rust_setup.sh "$AENEAS_HOME" ~/.cache/autoform/aeneas-lean '
        "&& export AUTOFORM_RUST_LEAN_PROJECT=~/.cache/autoform/aeneas-lean",
    }[name]


def rust_tool(name, env):
    home = env.get("AENEAS_HOME")
    if home and os.access(os.path.join(home, name), os.X_OK):
        return os.path.join(home, name)
    return shutil.which(name, path=env["PATH"])


def rust_report(env, record):
    """The Rust path's optional runtime: cargo, the pinned nightly, Charon and Aeneas (one
    pinned release ships both), and the scratch Lake project holding Aeneas' Lean library."""
    pins = rust_pins()
    cargo = shutil.which("cargo", path=env["PATH"])
    record("cargo", cargo, note=None if cargo else "only needed for Rust crates")
    toolchain = pins.get("rust_toolchain")
    found = None
    if cargo and toolchain:
        # A rustc/cargo not managed by rustup (Homebrew, a distro) ignores or rejects
        # `+toolchain`, so both must resolve it and a nightly pin must report a nightly.
        banner = tool_version(["rustc", "+" + toolchain, "-V"], env)
        cargo_banner = tool_version(["cargo", "+" + toolchain, "-V"], env)
        found = (
            toolchain
            if (
                banner
                and banner.startswith("rustc ")
                and cargo_banner
                and cargo_banner.startswith("cargo ")
                and ("nightly" in banner or not toolchain.startswith("nightly"))
            )
            else None
        )
    record(
        "rust-toolchain",
        toolchain if found else None,
        found=found,
        expected=toolchain,
        note=None if found else f"rustc {toolchain} with rustc-dev (what Charon is built against)",
    )
    charon = rust_tool("charon", env)
    banner = tool_version([charon, "version"], env) if charon else None
    want = pins.get("charon_version")
    got = banner.split()[0] if banner else None
    record(
        "charon",
        charon,
        found=got,
        expected=want,
        note=None if charon else "set AENEAS_HOME to the unpacked pinned Aeneas release",
    )
    aeneas = rust_tool("aeneas", env)
    banner = tool_version([aeneas, "-version"], env) if aeneas else None
    want = pins.get("aeneas_version")
    got = banner.split()[-1] if banner else None
    record(
        "aeneas",
        aeneas,
        found=got,
        expected=want,
        note=None if aeneas else "set AENEAS_HOME to the unpacked pinned Aeneas release",
    )
    lp = env.get("AUTOFORM_RUST_LEAN_PROJECT")
    built = bool(lp) and (Path(lp) / ".lake" / "build" / "lib" / "lean" / "Aeneas").is_dir()
    lean_tc = None
    if built:
        try:
            lean_tc = (Path(lp) / "lean-toolchain").read_text().strip()
        except OSError:
            lean_tc = None
    record(
        "aeneas-lean-project",
        lp if built else None,
        found=lean_tc if built else None,
        expected=pins.get("lean_toolchain") if built else None,
        note=None
        if built
        else (
            "AUTOFORM_RUST_LEAN_PROJECT is not set"
            if not lp
            else f"{lp} has no built Aeneas library"
        ),
    )


def packaged_pin(name):
    """Read a pinned-version file (`lean-toolchain`, `joern-version`) from the package."""
    try:
        with zipfile.ZipFile(io.BytesIO(runtime_payload())) as archive:
            return archive.read(name).decode("utf-8", "replace").strip()
    except (KeyError, ValueError, OSError, zipfile.BadZipFile):
        return None


def version_banner():
    """`autoform <version>` plus the two external pins every result depends on.

    A bug report that says "autoform 0.1.0" alone is not reproducible: the neutral AST
    is a function of the Joern build and every proof of the Lean toolchain, so both
    pins belong beside the package version wherever it is printed.
    """
    lean = packaged_pin("lean-toolchain") or "lean-toolchain unavailable"
    joern = packaged_pin("joern-version") or "joern-version unavailable"
    return f"autoform {__version__} (lean-toolchain {lean}, joern {joern})"


class _VersionAction(argparse.Action):
    def __init__(self, option_strings, dest, **kwargs):
        super().__init__(option_strings, dest, nargs=0, **kwargs)

    def __call__(self, parser, namespace, values, option_string=None):
        print(version_banner())
        parser.exit(0)


def tool_version(command, env):
    """First line of `<tool> --version`, or None if it cannot be run."""
    try:
        result = subprocess.run(command, capture_output=True, text=True, timeout=60, env=env)
    except (OSError, subprocess.SubprocessError):
        return None
    output = (result.stdout or "") + (result.stderr or "")
    lines = [line for line in output.splitlines() if line.strip()]
    return lines[0].strip() if lines else None


def joern_report(env):
    """Locate Joern and read its version from its jar names, as provenance.py does."""
    home = Path(env.get("JOERN_HOME", str(Path.home() / "joern")))
    lib = home / "joern-cli" / "lib"
    if not lib.is_dir() and (home / "lib").is_dir():
        lib, home = home / "lib", home.parent
    launcher = lib.parent / "joern"
    if not lib.is_dir():
        return None, None, f"no Joern at {lib} (set JOERN_HOME; default ~/joern)"
    try:
        names = os.listdir(lib)
    except OSError as exc:
        return None, None, f"cannot read {lib}: {exc}"
    found = sorted({m.group(1) for m in (_JOERN_JAR.match(n) for n in names) if m})
    path = str(launcher) if launcher.is_file() else str(lib.parent)
    if not found:
        return path, None, f"{lib} has no io.joern.joern-cli-<version>.jar; incomplete distribution"
    if len(found) > 1:
        # Never guess: which jar wins is unpredictable, and the AST is a function of it.
        return (
            path,
            None,
            f"{lib} contains several joern-cli versions ({', '.join(found)}); remove the stale one",
        )
    # The macOS launchers resolve their own path with `greadlink` (GNU coreutils). Without
    # it every `joern-parse` exits 1 before the JVM starts, yet the jar check above passes.
    try:
        script = (lib.parent / "joern-parse").read_text(errors="replace")
    except OSError:
        script = ""
    if "greadlink" in script and not shutil.which("greadlink", path=env.get("PATH")):
        return (
            path,
            None,
            (
                "Joern's launchers call greadlink, which is not on PATH; "
                "install GNU coreutils (brew install coreutils)"
            ),
        )
    return path, found[0], None


# The sysctls that decide whether an unprivileged process may create a user namespace,
# which is what `bwrap` (setuid-less) and `unshare -r` both need. Absent files mean the
# kernel does not have the knob, not that it is off; they are reported as None.
_USERNS_SYSCTLS = {
    "max_user_namespaces": "user/max_user_namespaces",  # 0 on RHEL/CentOS 7
    "unprivileged_userns_clone": "kernel/unprivileged_userns_clone",  # Debian-patched kernels
    "apparmor_restrict_unprivileged_userns": "kernel/apparmor_restrict_unprivileged_userns",  # Ubuntu 24.04
}


def user_namespaces(proc_sys="/proc/sys"):
    """The integer value of each user-namespace sysctl, None where the kernel lacks it."""
    values = {}
    for key, rel in _USERNS_SYSCTLS.items():
        try:
            values[key] = int(Path(proc_sys, rel).read_text().strip())
        except (OSError, ValueError):
            values[key] = None
    return values


def sandbox_hint(release=None, userns=None, bwrap=None):
    """The exact commands that give this host a sandbox for the code under test."""
    if _os_flavor() == "macos":
        return "/usr/bin/sandbox-exec ships with macOS; it is missing or refused to run"
    if _os_flavor() != "linux":
        return "no sandbox mechanism is known for " + sys.platform + "; see docs/running.md §4"
    release = os_release() if release is None else release
    userns = user_namespaces() if userns is None else userns
    bwrap = shutil.which("bwrap") if bwrap is None else bwrap
    steps = []
    if not bwrap:
        steps.append(linux_install("bwrap", release) or "sudo apt-get install -y bubblewrap")
    if userns.get("max_user_namespaces") == 0:
        steps.append("sudo sysctl -w user.max_user_namespaces=15000")
    if userns.get("unprivileged_userns_clone") == 0:
        steps.append("sudo sysctl -w kernel.unprivileged_userns_clone=1")
    if userns.get("apparmor_restrict_unprivileged_userns") == 1:
        steps.append("sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0")
    if not steps:
        steps.append(
            "bwrap is installed and user namespaces look enabled, yet it does not run: "
            "inside a container this needs the runtime to allow user namespaces "
            "(for example a seccomp profile permitting unshare)"
        )
    return (
        "; ".join(steps) + "   # persist sysctls in /etc/sysctl.d/; or AUTOFORM_SANDBOX=off, "
        "recorded in every artifact (docs/running.md §4)"
    )


def _sandbox_layer():
    """`scripts/sandbox.py` from the packaged runtime: the very detection a run uses."""
    import types

    source = packaged_pin("scripts/sandbox.py")
    if not source:
        return None
    module = types.ModuleType("_autoform_doctor_sandbox")
    exec(compile(source, "scripts/sandbox.py", "exec"), module.__dict__)
    return module


_PROXY_VARS = (
    "HTTPS_PROXY",
    "https_proxy",
    "HTTP_PROXY",
    "http_proxy",
    "ALL_PROXY",
    "all_proxy",
    "NO_PROXY",
    "no_proxy",
)


def host_report(env, record):
    """Distribution family, sandbox and user namespaces, proxies: what decides whether a
    minimal Linux CI host can run the pipeline, beyond the tools on PATH.

    The sandbox is recorded as an optional tool: without one every differential oracle
    refuses to launch the code under test, but translation and kernel proofs still run.
    """
    release = os_release() if _os_flavor() == "linux" else {}
    family = "macos" if _os_flavor() == "macos" else distro_family(release)
    userns = user_namespaces() if _os_flavor() == "linux" else {}
    try:
        layer = _sandbox_layer()
        sandbox = layer.report(env) if layer else None
    except ValueError as exc:  # an unrecognised AUTOFORM_SANDBOX value
        sandbox = dict(mechanism="none", enforced=False, reason=str(exc))
    if sandbox is None:
        record("sandbox", None, note="scripts/sandbox.py is not in the package runtime")
    elif sandbox.get("enforced") or sandbox.get("mechanism") == "off":
        note = sandbox.get("reason") if sandbox.get("mechanism") == "off" else None
        record("sandbox", sandbox["mechanism"], found=sandbox["mechanism"], note=note)
    else:
        record("sandbox", None, note=sandbox.get("reason"))
    # Credentials in a proxy URL are not the doctor's to print.
    proxies = {
        name: re.sub(r"//[^/@]*@", "//***@", env[name]) for name in _PROXY_VARS if env.get(name)
    }
    distro = {key: release.get(key) for key in ("id", "id_like", "version_id", "pretty_name")}
    return dict(
        os=_os_flavor(),
        distro=dict(distro, family=family),
        package_manager=package_manager(family, release) if family != "macos" else "brew install",
        user_namespaces=userns,
        bwrap=shutil.which("bwrap", path=env["PATH"]),
        sandbox=sandbox,
        proxy=proxies,
    )


_HEAP = re.compile(r"^([1-9][0-9]*)([kKmMgGtT]?)$")


def memory_report(env):
    """Host RAM against the heap Joern's JVM will get, with a hint when it is short.

    Joern sets no -Xmx of its own, so the JVM takes a quarter of physical memory.
    docs/scale.md records Joern at about 5 GB parsing a 165k-line package, which that
    default does not cover on a 16 GB host. Advisory only: it never changes the exit code.
    """
    try:
        total = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    except (AttributeError, ValueError, OSError):
        total = None
    setting = env.get("AUTOFORM_JOERN_XMX") or None
    report = dict(host_memory_bytes=total, joern_xmx=setting, hint=None)
    if setting is not None:
        match = _HEAP.match(setting)
        if not match:
            report["hint"] = f"AUTOFORM_JOERN_XMX={setting!r} is not a JVM heap size such as 8g"
            return report
        heap = int(match.group(1)) * 1024 ** " kmgt".index((match.group(2) or " ").lower())
        if total and heap > total:
            report["hint"] = (
                f"AUTOFORM_JOERN_XMX={setting} exceeds host memory "
                f"({total / 2**30:.1f} GiB); the JVM may be killed instead of failing cleanly"
            )
    elif total:
        default = total / 4 / 2**30
        report["hint"] = f"Joern heap: JVM default, {default:.1f} GiB (a quarter of RAM)"
        if default < 6:
            report["hint"] += (
                f"; likely short for a repository over ~100k lines: set "
                f"AUTOFORM_JOERN_XMX={max(1, total // 2 // 2**30)}g "
                '(docs/scale.md, "Operating limits")'
            )
    return report


def doctor_report(env):
    """Everything `doctor` knows, as data. Printing and the exit code are separate.

    This used to print a name->path map and `return 0` unconditionally, so a machine
    with no Lean and no Joern passed its own health check. Every version this needs is
    already pinned in the repository (`lean-toolchain`, `joern-version`, the
    `[machine]` extras in pyproject), and the pins are load-bearing: the neutral AST is
    a function of the Joern build, so a silently different frontend changes artifacts
    for reasons unrelated to the source being analyzed.
    """
    toolchain = packaged_pin("lean-toolchain")
    joern_pin = packaged_pin("joern-version")
    lean_pin = toolchain.split(":v")[-1] if toolchain and ":v" in toolchain else None
    tools, problems, warnings = {}, [], []

    required_names = set(_REQUIRED) | ({"greadlink"} if sys.platform == "darwin" else set())

    def record(name, path, found=None, expected=None, note=None, status=None):
        required = name in required_names
        if status is None:
            if path is None:
                status = "missing"
            elif expected is not None and found is not None:
                status = "ok" if found == expected else "version-mismatch"
            elif found is None and expected is not None:
                status = "unknown-version"
            else:
                status = "ok"
        entry = dict(path=path, required=required, status=status)
        if found is not None:
            entry["found_version"] = found
        if expected is not None:
            entry["expected_version"] = expected
        if note:
            entry["note"] = note
        if status != "ok":
            entry["hint"] = install_hint(name, toolchain, joern_pin)
            if not required:
                entry["disables"] = list(_DISABLES.get(name, ()))
            (problems if required else warnings).append(
                f"{name}: {status}" + (f" ({note})" if note else "")
            )
        tools[name] = entry
        return status

    version = ".".join(str(part) for part in sys.version_info[:3])
    if sys.version_info >= (3, 10):
        record("python", sys.executable, found=version)
    else:
        record(
            "python",
            sys.executable,
            found=version,
            expected="3.10+",
            note="autoform requires Python 3.10+",
            status="version-mismatch",
        )

    for name in ("git", "lake", "lean", "leanchecker"):
        path = shutil.which(name, path=env["PATH"])
        found = expected = None
        if path is not None and name in ("lean", "lake"):
            banner = tool_version([path, "--version"], env)
            # `lean` prints "Lean (version 4.30.0-rc1, ...)" and `lake` prints
            # "Lake version 5.0.0-src+... (Lean version 4.30.0-rc1)". Accept both.
            match = re.search(r"Lean (?:\(version |version )([^,)]+)", banner or "")
            found, expected = (match.group(1) if match else None), lean_pin
        record(
            name,
            path,
            found=found,
            expected=expected,
            note=None if path else f"{name} is not on PATH",
        )

    path, found, note = joern_report(env)
    record("joern", path, found=found, expected=joern_pin, note=note)

    # Joern is a JVM program and its launcher scripts call greadlink on macOS: both are
    # prerequisites of `joern-parse` that the version check on the jar files cannot see.
    from . import setup as _setup

    java_home, java_version = _setup.find_java(_setup.Layout(env), env)
    record(
        "jvm",
        str(java_home / "bin" / "java") if java_home else None,
        found=str(java_version) if java_version else None,
        note=None if java_home else f"no JDK {_setup.MIN_JAVA}+ found (Joern needs one)",
    )
    if sys.platform == "darwin":
        gl = shutil.which("greadlink", path=env["PATH"])
        record("greadlink", gl, note=None if gl else "Joern's launcher scripts call greadlink on macOS")

    # Optional: needed only to run the differential oracle for a given language.
    for name in ("java", "javac", "go", "node", "cc", "clang", "kotlinc"):
        found = shutil.which(name, path=env["PATH"])
        record(name, found, note=None if found else "only needed for that source language")
    # Optional: `regress --machine` links each commit's objects with LLVM's ELF linker.
    lld = shutil.which("ld.lld", path=env["PATH"]) or next(
        (
            p
            for p in ("/opt/homebrew/bin/ld.lld", "/usr/local/opt/lld/bin/ld.lld")
            if Path(p).is_file()
        ),
        None,
    )
    record("ld.lld", lld, note=None if lld else "only needed for autoform regress --machine")

    # Optional: the Rust path (docs/rust.md), pinned in rust-pins.json.
    rust_report(env, record)

    # Optional: confinement for the code under test, and the host facts behind it.
    host = host_report(env, record)

    # Optional: the machine-code frontend, pinned in pyproject's [machine] extra.
    for dist, pin in (
        ("pypcode", "3.3.3"),
        ("pyelftools", "0.33"),
        ("macholib", "1.16.4"),
        ("pefile", "2024.8.26"),
    ):
        try:
            from importlib import metadata

            installed = metadata.version(dist)
        except Exception:
            installed = None
        record(
            dist,
            sys.executable if installed else None,
            found=installed,
            expected=pin,
            note=None if installed else "install with: pip install 'autoform-lean[machine]'",
        )

    policy = llm_policy_report(env, warnings)
    return dict(
        schema_version=1,
        autoform=__version__,
        platform=sys.platform,
        required=sorted(required_names),
        pins=dict(
            lean_toolchain=toolchain,
            joern=joern_pin,
            rust={k: v for k, v in rust_pins().items() if k not in ("comment", "assets")},
        ),
        host=host,
        tools=tools,
        llm_policy=policy,
        problems=problems,
        warnings=warnings,
        memory=memory_report(env),
    )


def llm_policy_report(env, warnings):
    """The model-egress policy (AUTOFORM_LLM_ALLOWED_BACKENDS, autoform.nl.llm). A backend the
    policy refuses disables the model stages only, so it is a warning, not a problem."""
    from .nl.llm import policy_report

    policy = policy_report(env)
    if policy.get("error"):
        warnings.append("llm policy: " + policy["error"])
    elif not policy["backend_allowed"]:
        warnings.append(
            f"llm policy: AUTOFORM_CLAUDE_AUTH={policy['backend']} is not in "
            f"{policy['env']}; the model stages will refuse to run"
        )
    elif not policy["cli_allowed"]:
        warnings.append(
            f"llm policy: the claude CLI agents would use {policy['cli_backend']}, which "
            f"{policy['env']} does not allow; the prove and refine agents will refuse to run"
        )
    return policy


def _print_host(host):
    distro = host["distro"]
    name = distro.get("pretty_name") or distro.get("id") or host["os"]
    print(
        f"  host: {name}  family={distro.get('family') or 'unknown'}  "
        f"installs with: {host.get('package_manager') or '?'}"
    )
    if host["user_namespaces"]:
        print(
            "  user namespaces: "
            + "  ".join(
                f"{key}={'absent' if value is None else value}"
                for key, value in host["user_namespaces"].items()
            )
        )
    if host["proxy"]:
        print("  proxy: " + "  ".join(f"{key}={value}" for key, value in host["proxy"].items()))


def doctor(env, strict=False, as_json=False):
    """Report tool availability AND version agreement, and fail when it matters.

    Exit 0: every required tool is present and matches its pin. Exit 1: a required
    tool is missing or mismatched -- or, with --strict, an optional one is. Exit 2 is
    returned by the caller when the check itself could not run (unreadable package).
    A missing OPTIONAL runtime is a warning: it disables one language's differential
    oracle, which the report names, and nothing else.
    """
    report = doctor_report(env)
    problems, warnings = report["problems"], report["warnings"]
    code = 1 if problems or (strict and warnings) else 0
    report["exit_code"] = code
    if as_json:
        print(json.dumps(report, indent=2))
    else:
        tools = report["tools"]
        required_ok = sum(1 for t in tools.values() if t["required"] and t["status"] == "ok")
        print(
            f"autoform doctor: {required_ok}/{len(report['required'])} required ok, "
            f"{len(problems)} problem(s), {len(warnings)} optional warning(s)  "
            f"[{report['platform']}, autoform {__version__}]"
        )
        pins = report["pins"]
        print(
            f"  pins: lean-toolchain={pins['lean_toolchain'] or '?'}  joern={pins['joern'] or '?'}"
        )
        _print_host(report["host"])
        policy = report["llm_policy"]
        allowed = (
            "any (unset)" if policy["allowed"] is None else (",".join(policy["allowed"]) or "none")
        )
        print(
            f"  llm egress: backend={policy['backend']}  claude-cli={policy['cli_backend'] or '?'}  "
            f"allowed={allowed}  cache={policy['cache']}"
            + ("" if policy["backend_allowed"] and policy["cli_allowed"] else "  REFUSED")
        )
        for name, entry in tools.items():
            status = entry["status"]
            if status == "ok":
                mark = "ok      "
            elif status == "version-mismatch":
                mark = "MISMATCH" if entry["required"] else "mismatch"
            elif status == "unknown-version":
                mark = "UNKNOWN " if entry["required"] else "unknown "
            else:
                mark = "MISSING " if entry["required"] else "missing "
            detail = entry.get("found_version") or entry.get("path") or ""
            expected = entry.get("expected_version")
            if expected and entry.get("found_version") != expected:
                detail += f"  (pin {expected})"
            print(f"  {mark} {name:<19s} {detail}")
            if status != "ok":
                kind = "required" if entry["required"] else "optional"
                extra = kind
                if entry.get("disables"):
                    extra += "; disables: " + "; ".join(entry["disables"])
                print(f"             {extra}")
                if entry.get("note"):
                    print(f"             {entry['note']}")
                print(f"             install: {entry['hint']}")
        if report["memory"]["hint"]:
            print(f"  memory   {report['memory']['hint']}")
        print(
            "  exit codes: 0 all required present and pinned; 1 a required tool is missing or "
            "mismatched (with --strict, also an optional one); 2 the check itself could not run."
        )
    if problems:
        print(
            "\nautoform doctor: " + str(len(problems)) + " required check(s) failed:",
            file=sys.stderr,
        )
        for line in problems:
            print("  - " + line, file=sys.stderr)
    elif warnings and strict:
        print(
            "\nautoform doctor: " + str(len(warnings)) + " optional check(s) failed (--strict):",
            file=sys.stderr,
        )
        for line in warnings:
            print("  - " + line, file=sys.stderr)
    return code


def is_cargo_library(source):
    """A Cargo package (not a bare workspace root) with a library target."""
    manifest = Path(source) / "Cargo.toml"
    try:
        text = manifest.read_text(errors="replace")
    except OSError:
        return False
    if not re.search(r"^\s*\[package\]", text, re.M):
        return False
    return (Path(source) / "src" / "lib.rs").is_file() or bool(
        re.search(r"^\s*\[lib\]", text, re.M)
    )


def discard_checkout(repository, keep=False):
    """Delete a clone this run created, unless the caller asked to keep it.

    Every Git-URL run used to `mkdtemp` a fresh full checkout under
    `<workspace>/sources/` and nothing ever removed it, so re-running against the
    same URL accumulated a complete copy of the repository each time. Only clones
    *this* process made are removed: a local source directory was never ours to
    delete, and `kind` distinguishes the two. The evidence stays reproducible
    because `repository.json` records the exact commit, which identifies the tree
    far better than a temporary path does.
    """
    if keep or not isinstance(repository, dict) or repository.get("kind") != "git":
        return
    checkout = repository.get("checkout")
    if not checkout:
        return
    # `checkout` is `<workspace>/sources/<Module>-XXXXXXXX/checkout`; the mkdtemp
    # directory is its parent and is what needs to go.
    shutil.rmtree(Path(checkout).parent, ignore_errors=True)


def _discard_previous_report(report, module):
    for name in (
        "run.json",
        "summary.md",
        "guarantee.json",
        "guarantee.md",
        "pipeline.json",
        "conformance.json",
        "specs.json",
        "audit.json",
        "core-oracle.json",
        "mutation.json",
        "ledger.json",
        "frontend.json",
        "context.json",
        "native-build.json",
        "formalization-graph.json",
        "assurance.md",
        f"ast-{module}.json",
        f"ledger-{module}.json",
        "properties.json",
        "security-claims.json",
        "security-mutation.json",
        "security-audit.json",
        "security.json",
        "security.md",
        "inventory.json",
        "inventory-after.json",
        "source-coverage.json",
        "selection.json",
        "repository-summary.json",
        "repository.json",
        "checkout.log",
        f"sacm-{module}.json",
        f"contracts-{module}.json",
    ):
        (report / name).unlink(missing_ok=True)


def _regress(args, workspace, report, env):
    """Run `autoform.sh` at two commits of one repository and compare the proofs.

    Each run writes the ordinary report under `artifacts/pipeline/<Module>/`; it is
    copied to `artifacts/regression/<Module>/{base,head}/` before the next run
    overwrites it, and `scripts/regression.py compare` diffs the two copies. The
    comparison is by recorded facts (holes, theorems, runtime cases), never by
    source text, so the same module name is used for both commits on purpose:
    theorem identifiers are per function and must line up across the runs.
    """
    source = args.source
    lang = getattr(args, "lang", "joern")
    if not is_git_url(source):
        local = Path(source)
        if local.is_dir() and (local / ".git").exists():
            if (
                lang == "auto"
                and not args.machine
                and _cargo_library_at(local, args.base, args.subdir)
            ):
                lang = "rust"
            source = local.resolve().as_uri()
        else:
            raise ValueError(
                "regress compares two commits, so the source must be a Git URL "
                "or a local checkout with a .git directory"
            )
    out = workspace / "artifacts/regression" / args.module
    out.mkdir(parents=True, exist_ok=True)
    if args.machine:
        return _regress_machine(args, workspace, source, out, env)
    if lang == "rust":
        return _regress_rust(args, workspace, source, out, env)
    runs = {}
    for label, ref in (("base", args.base), ("head", args.head)):
        _discard_previous_report(report, args.module)
        print(f"==> {label}: {ref or 'HEAD'}", flush=True)
        repository = None
        try:
            checkout, repository = resolve_source(
                source, workspace, args.module, ref=ref, subdir=args.subdir
            )
            code = _run_command(
                ["bash", str(workspace / "autoform.sh"), str(checkout), args.module],
                env=env,
                timeout=args.timeout,
            )
        finally:
            discard_checkout(repository, keep=args.keep_checkout)
        copy = out / label
        shutil.rmtree(copy, ignore_errors=True)
        shutil.copytree(report, copy, ignore=shutil.ignore_patterns(".run.lock"))
        runs[label] = dict(ref=ref, commit=(repository or {}).get("commit"), exit_code=code)
        if code >= 128:
            return code  # interrupted or timed out: nothing to compare yet
    (out / "runs.json").write_text(json.dumps(runs, indent=2) + "\n")
    result = subprocess.run(
        [
            sys.executable,
            str(workspace / "scripts/regression.py"),
            "compare",
            str(out / "base"),
            str(out / "head"),
            "--module",
            args.module,
            "--out",
            str(out / "regression.json"),
            "--markdown",
            str(out / "regression.md"),
        ],
        env=env,
    )
    if result.returncode == 2:
        # A run that never reached translation leaves nothing to compare; say which.
        for label in ("base", "head"):
            if runs[label]["exit_code"] != 0:
                print(
                    f"autoform: the {label} run ({runs[label]['ref'] or 'HEAD'}) exited "
                    f"{runs[label]['exit_code']}; see {out / label / 'pipeline.json'}",
                    file=sys.stderr,
                )
        return 1
    print(f"regression report: {out / 'regression.md'}")
    return result.returncode


def _pr(args, workspace, env):
    """Per-function evidence for the functions a change touched (`scripts/pr_mode.py`).

    The repository must be a Git checkout: pr mode diffs `--base` against `--head` (the
    working tree by default) to find the changed functions, then runs the chain on
    those functions only. A Git URL is cloned at `--head` first; the script fetches the
    base commit when the clone does not hold it.
    """
    source, repository = args.source, None
    out = workspace / "artifacts/pr" / args.module
    try:
        if is_git_url(source):
            source, repository = resolve_source(source, workspace, args.module, ref=args.head)
            # `resolve_source` returns the analysed directory (`--subdir` applied); the
            # script wants the checkout and applies the subdirectory itself.
            source = repository.get("checkout") or source
        elif not (Path(source) / ".git").exists():
            raise ValueError(
                "pr mode compares two commits, so the source must be a Git URL "
                "or a local checkout with a .git directory"
            )
        command = [
            sys.executable,
            str(workspace / "scripts/pr_mode.py"),
            str(source),
            "--base",
            args.base,
            "--module",
            args.module,
            "--out",
            str(out),
            "--mutants",
            str(args.mutants),
            "--stage-timeout",
            str(args.stage_timeout),
        ]
        # `--cases` only when given: pr_mode.py's own default reads $AUTOFORM_CASES (else 5),
        # and always passing the flag made that documented fallback dead for `autoform pr`.
        for flag in ("cases", "behaviour_cases"):
            if getattr(args, flag, None) is not None:
                command += ["--" + flag.replace("_", "-"), str(getattr(args, flag))]
        if not getattr(args, "behaviour", True):
            command.append("--no-behaviour")
        for condition in getattr(args, "fail_on", None) or ():
            command += ["--fail-on", condition]
        for flag in ("head", "subdir"):
            if getattr(args, flag):
                command += ["--" + flag, getattr(args, flag)]
        for flag in ("ast", "tests", "sarif", "markdown"):
            if getattr(args, flag):
                command += ["--" + flag, str(Path(getattr(args, flag)).resolve())]
        return _run_command(command, env=env, timeout=args.timeout)
    finally:
        discard_checkout(repository, keep=args.keep_checkout)


def _cargo_library_at(repo, ref, subdir=None):
    """`is_cargo_library` for the tree of commit `ref` in a local checkout, read with git."""
    prefix = (subdir.strip("/") + "/") if subdir and subdir.strip("/") not in ("", ".") else ""
    try:
        shown = subprocess.run(
            ["git", "-C", str(repo), "show", f"{ref}:{prefix}Cargo.toml"],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if shown.returncode or not re.search(r"^\s*\[package\]", shown.stdout, re.M):
            return False
        lib = subprocess.run(
            ["git", "-C", str(repo), "cat-file", "-e", f"{ref}:{prefix}src/lib.rs"],
            capture_output=True,
            timeout=60,
        )
    except (OSError, subprocess.SubprocessError):
        return False
    return lib.returncode == 0 or bool(re.search(r"^\s*\[lib\]", shown.stdout, re.M))


def _regress_rust(args, workspace, source, out, env):
    """Check out both commits of a Cargo library crate and let `scripts/rust_regress.py`
    replay the base revision's Rust-oracle inputs at base (twice: the control) and at head."""
    trees, records = {}, {}
    try:
        for label, ref in (("base", args.base), ("head", args.head)):
            print(f"==> {label}: {ref or 'HEAD'}", flush=True)
            tree, record = resolve_source(
                source, workspace, args.module, ref=ref, subdir=args.subdir
            )
            trees[label], records[label] = tree, record
        command = [
            sys.executable,
            str(workspace / "scripts/rust_regress.py"),
            "--base",
            str(trees["base"]),
            "--head",
            str(trees["head"]),
            "--out",
            str(out / "rust"),
            "--module",
            args.module,
            "--base-label",
            records["base"].get("commit") or str(args.base),
            "--head-label",
            records["head"].get("commit") or str(args.head or "HEAD"),
        ]
        lean_project = getattr(args, "rust_lean_project", None) or env.get(
            "AUTOFORM_RUST_LEAN_PROJECT"
        )
        if lean_project:
            command += ["--lean-project", str(Path(lean_project).expanduser().resolve())]
        code = _run_command(command, env=env, timeout=args.timeout)
        (out / "runs.json").write_text(
            json.dumps(
                {
                    label: dict(ref=getattr(args, label), commit=records[label].get("commit"))
                    for label in records
                },
                indent=2,
            )
            + "\n"
        )
        if code in (0, 1):
            print(f"regression report: {out / 'rust' / 'rust-regression.md'}")
        return code
    finally:
        for record in records.values():
            discard_checkout(record, keep=args.keep_checkout)


def _regress_machine(args, workspace, source, out, env):
    """Check out both commits, then let `scripts/machine_regress.py` compare them."""
    trees, records = {}, {}
    try:
        for label, ref in (("base", args.base), ("head", args.head)):
            print(f"==> {label}: {ref or 'HEAD'}", flush=True)
            tree, record = resolve_source(
                source, workspace, args.module, ref=ref, subdir=args.subdir
            )
            trees[label], records[label] = tree, record
        command = [
            sys.executable,
            str(workspace / "scripts/machine_regress.py"),
            str(trees["base"]),
            str(trees["head"]),
            "--target",
            args.target,
            "--out",
            str(out / "machine"),
            "--base-label",
            records["base"].get("commit") or str(args.base),
            "--head-label",
            records["head"].get("commit") or str(args.head or "HEAD"),
        ]
        command += [arg for name in args.files for arg in ("--file", name)]
        command += [arg for name in args.functions for arg in ("--function", name)]
        code = _run_command(command, env=env, timeout=args.timeout)
        (out / "runs.json").write_text(
            json.dumps(
                {
                    label: dict(ref=getattr(args, label), commit=records[label].get("commit"))
                    for label in records
                },
                indent=2,
            )
            + "\n"
        )
        if code in (0, 1):
            print(f"regression report: {out / 'machine' / 'regression.md'}")
        return code
    finally:
        for record in records.values():
            discard_checkout(record, keep=args.keep_checkout)


def build_parser():
    """The `autoform` argument parser, built without parsing anything.

    `main` builds and runs it; tests build it to check what a flag forwards
    (`tests/test_cli_pr_flags.py`) without a workspace, Joern or Lean.
    """
    parser = argparse.ArgumentParser(
        description="Formalize source or machine code and check it with Lean.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=(
            "A Git URL alone runs the full workflow: "
            "autoform https://host/owner/repo.git [Module] [--ref REF] [--subdir PATH]\n"
            "Two commits of one repository are compared by what can be proven about each: "
            "autoform regress <repo> [Module] --base REF [--head REF]\n"
            "The functions a change touched get a per-function evidence level, as SARIF and Markdown: "
            "autoform pr <repo> --base REF [--head REF] --sarif out.sarif --markdown out.md\n\n"
            "exit codes (docs/running.md §7):\n"
            "  0      completed; for `assure`, every required check passed; for `regress`,\n"
            "         nothing that held at --base is lost at --head; for `pr`, no function refuted\n"
            "  1      a stage failed, `assure` finished with unresolved verification gaps,\n"
            "         `regress` found a regression or a proven behavior change, or `pr` refuted a function\n"
            "  2      invocation, setup or orchestration failure: bad module name, missing\n"
            "         Joern, busy workspace, unreadable package, or a refused dirty tree\n"
            "  128+N  interrupted by signal N; `--timeout` expiry is 143 (SIGTERM)\n"
            "Start with `autoform doctor`: it names every missing prerequisite and how to install it."
        ),
    )
    parser.add_argument(
        "--version",
        action=_VersionAction,
        help="print the package version with the pinned Lean and Joern versions",
    )
    parser.add_argument(
        "--workspace",
        type=Path,
        default=Path(".autoform-work"),
        help="writable Lean project and evidence directory (default: .autoform-work)",
    )
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("init", help="extract the bundled Lean project and tools")
    installer = sub.add_parser(
        "setup", help="install the missing external tools from the pinned mirror (no sudo, no PATH edits)"
    )
    installer.add_argument("--yes", "-y", action="store_true", help="do not ask before downloading")
    installer.add_argument("--dry-run", action="store_true", help="show what would be installed and stop")
    installer.add_argument("--only", help="comma-separated subset: jdk, joern, lean, lake-packages, shims, machine")
    installer.add_argument(
        "--machine",
        action="store_true",
        help="also install the [machine] extra (pypcode, pyelftools, ...) from the mirrored wheelhouse",
    )
    installer.add_argument(
        "--mirror",
        metavar="URL_OR_DIR",
        help="mirror base URL or a local directory (default: the Release named in toolchains.json; env AUTOFORM_MIRROR)",
    )
    installer.add_argument(
        "--allow-unpinned-manifest",
        action="store_true",
        help="trust a mirror manifest whose hash is not yet pinned in toolchains.json",
    )
    installer.add_argument(
        "--manifest-sha256", metavar="HEX", help="SHA-256 of the mirror manifest (install.sh passes the value it embeds)"
    )
    installer.add_argument(
        "--force", action="store_true", help="with --only: reinstall those components even if present (repair)"
    )
    installer.add_argument(
        "--keep-downloads", action="store_true", help="keep the downloaded archives under ~/.autoform/cache"
    )
    sub.add_parser("demo", help="run the bundled C example end to end: a quick first check after installing")
    health = sub.add_parser(
        "doctor", help="check external tools and their versions against this package's pins"
    )
    health.add_argument(
        "--strict",
        action="store_true",
        help="also fail when an optional tool or [machine] extra is unavailable",
    )
    health.add_argument(
        "--json",
        action="store_true",
        help="machine-readable report on stdout (schema_version 1) instead of the summary",
    )
    for name in ("source", "assure"):
        command = sub.add_parser(
            name,
            help="translate and prove native observations"
            if name == "source"
            else "run the full assurance pipeline",
        )
        command.add_argument("source", help="source directory or Git URL")
        command.add_argument("module", nargs="?", default="Translated")
        command.add_argument("--ref", help="Git branch, tag or commit to check out")
        command.add_argument("--subdir", help="directory inside the source checkout to analyze")
        command.add_argument(
            "--keep-checkout",
            action="store_true",
            help="keep the cloned source tree under <workspace>/sources "
            "after the run instead of deleting it",
        )
        command.add_argument(
            "--lang",
            choices=("auto", "rust", "joern"),
            default="auto",
            help="source language route: `rust` runs the Charon+Aeneas path "
            "(docs/rust.md), `joern` the Joern pipeline; `auto` (default) "
            "takes the Rust path for a Cargo package with a library target",
        )
        command.add_argument(
            "--rust-lean-project",
            type=Path,
            help="scratch Lake project with Aeneas' Lean library built "
            "(default: $AUTOFORM_RUST_LEAN_PROJECT; scripts/rust_setup.sh makes one)",
        )
        command.add_argument(
            "--shard-functions",
            type=int,
            default=SHARD_FUNCTIONS,
            help="render the model in parts of at most N functions that "
            "Lean elaborates in parallel, bounding each process's "
            f"memory (default: {SHARD_FUNCTIONS}; 0 = one module)",
        )
        command.add_argument(
            "--timeout",
            type=float,
            help="overall wall-clock limit in seconds for the whole run "
            "(default: no limit); on expiry the run record names the "
            "stage it stopped in and the exit status is 143",
        )
        _oracle_arguments(command)
        command.add_argument(
            "--max-file-bytes",
            type=int,
            help="skip supported source files larger than N bytes, recording "
            "each as an exclusion (default: $AUTOFORM_MAX_FILE_BYTES or "
            "16 MiB; 0 = no cap)",
        )
        if name == "assure":
            command.add_argument(
                "--stage-timeout",
                type=float,
                default=7200,
                help="maximum seconds for each assurance stage (default: 7200)",
            )
            command.add_argument(
                "--properties",
                type=Path,
                help="independent Lean security properties (default: autoform.properties.json in selected source directory)",
            )
    regress = sub.add_parser(
        "regress",
        help="run the pipeline at two commits and report what could be proven "
        "at --base but not at --head",
    )
    regress.add_argument("source", help="Git URL, or a local checkout with a .git directory")
    regress.add_argument("module", nargs="?", default="Translated")
    regress.add_argument("--base", required=True, help="the earlier branch, tag or commit")
    regress.add_argument(
        "--head", help="the later branch, tag or commit (default: the repository's HEAD)"
    )
    regress.add_argument(
        "--subdir", help="directory inside the checkout to analyze at both commits"
    )
    regress.add_argument(
        "--timeout",
        type=float,
        help="wall-clock limit in seconds for EACH of the two pipeline runs",
    )
    regress.add_argument(
        "--shard-functions",
        type=int,
        default=SHARD_FUNCTIONS,
        help=f"functions per rendered part (default: {SHARD_FUNCTIONS}; 0 = one module)",
    )
    regress.add_argument(
        "--keep-checkout",
        action="store_true",
        help="keep both cloned trees under <workspace>/sources after the run",
    )
    regress.add_argument(
        "--machine",
        action="store_true",
        help="compare compiled machine code instead of running the source pipeline: "
        "search for inputs where the two commits' functions return different "
        "values and kernel-check each on the SLEIGH-lifted code",
    )
    regress.add_argument(
        "--files",
        nargs="+",
        default=[],
        help="with --machine: source files (relative to --subdir) compiled at both commits",
    )
    regress.add_argument(
        "--functions",
        nargs="+",
        default=[],
        help="with --machine: functions to compare (default: those whose code changed)",
    )
    regress.add_argument(
        "--target",
        choices=("aarch64", "x86_64", "i386"),
        default="aarch64",
        help="with --machine: the Linux target to compile for (default: aarch64)",
    )
    regress.add_argument(
        "--lang",
        choices=("auto", "rust", "joern"),
        default="auto",
        help="`rust` replays the base revision's Rust-oracle inputs at base, again at "
        "base (control) and at head, judged against the base Aeneas model "
        "(docs/rust.md); `auto` (default) does so when --base of a local checkout "
        "is a Cargo library crate; `joern` the source pipeline",
    )
    regress.add_argument(
        "--rust-lean-project",
        type=Path,
        help="with the Rust leg: scratch Lake project with Aeneas' Lean library built "
        "(default: $AUTOFORM_RUST_LEAN_PROJECT)",
    )
    pr = sub.add_parser(
        "pr",
        help="evidence level of every function changed since --base (hole / "
        "translated / oracle-agreed / proved / refuted), as SARIF and Markdown",
    )
    pr.add_argument("source", help="Git URL, or a local checkout with a .git directory")
    pr.add_argument(
        "module",
        nargs="?",
        default="PullRequest",
        help="Lean module the changed functions are rendered under (default: PullRequest)",
    )
    pr.add_argument("--base", required=True, help="the commit the change is measured against")
    pr.add_argument(
        "--head", help="the changed commit (default: the working tree, untracked files included)"
    )
    pr.add_argument("--subdir", help="directory inside the checkout to analyze")
    pr.add_argument(
        "--ast",
        type=Path,
        help="a neutral AST the exporter produced for the head tree, used instead of "
        "running Joern (recorded in the report as supplied)",
    )
    pr.add_argument(
        "--tests", type=Path, help="a test suite outside the source tree for the oracle"
    )
    _oracle_arguments(pr)
    pr.add_argument(
        "--cases",
        type=int,
        help="random oracle cases per function (default: $AUTOFORM_CASES, else 5; "
        "scripts/pr_mode.py reads the variable when the flag is absent)",
    )
    pr.add_argument(
        "--behaviour-cases",
        type=int,
        help="oracle cases per function for the cross-revision behaviour comparison (default: 100)",
    )
    pr.add_argument(
        "--mutants",
        type=int,
        default=0,
        help="mutants for the mutation gate over the proved theorems (default: 0 = skip)",
    )
    pr.add_argument(
        "--no-behaviour",
        dest="behaviour",
        action="store_false",
        help="skip the cross-revision behaviour comparison (base model vs head runtime)",
    )
    pr.add_argument(
        "--fail-on",
        action="append",
        default=[],
        choices=("behaviour-changed", "no-evidence"),
        help="behaviour-changed: also exit 1 when a changed function's behaviour changed (default: "
        "only a refutation fails). Either value exits 3 (inconclusive) when no changed "
        "non-test function was behaviour-compared; no-evidence applies only that rule",
    )
    pr.add_argument(
        "--sarif", type=Path, help="write SARIF 2.1.0 here, one result per changed function"
    )
    pr.add_argument("--markdown", type=Path, help="write the review comment here")
    pr.add_argument(
        "--stage-timeout",
        type=float,
        default=1800,
        help="maximum seconds for each stage (default: 1800)",
    )
    pr.add_argument("--timeout", type=float, help="wall-clock limit in seconds for the whole run")
    pr.add_argument(
        "--keep-checkout",
        action="store_true",
        help="keep a cloned tree under <workspace>/sources after the run",
    )
    sub.add_parser(
        "autoformalize",
        add_help=False,
        help="code -> validated Lean model -> English -> Lean statements -> checks -> kernel proofs "
        "[--deep | --deep-too] (autoformalize --help)",
    )
    sub.add_parser(
        "formalize",
        add_help=False,
        help="infer candidate claims, rank them with a SemIf judge, verify in Lean (formalize --help)",
    )
    machine = sub.add_parser(
        "machine", add_help=False, help="binary/assembly frontend (machine --help for options)"
    )
    machine.add_argument("args", nargs=argparse.REMAINDER)
    return parser


def main(argv=None):
    parser = build_parser()
    # Let the machine frontend own its flags, including --help and --list-languages.
    values = list(sys.argv[1:] if argv is None else argv)
    if values[:1] == ["formalize"]:
        # The claim/judge/verify harness owns its own flags (autoform/harness/cli.py).
        from .harness.cli import main as formalize

        return formalize(values[1:])
    if values[:1] == ["autoformalize"]:
        # The natural-language autoformalizer owns its own flags (autoform/nl/pipeline.py).
        from .nl.pipeline import main as autoformalize

        return autoformalize(values[1:])
    # A URL alone is the full assurance workflow; explicit subcommands still work.
    index = 0
    while index < len(values):
        if values[index] == "--workspace":
            index += 2
        elif values[index].startswith("--workspace="):
            index += 1
        else:
            if is_git_url(values[index]):
                values.insert(index, "assure")
            break
    args, unknown = parser.parse_known_args(values)
    if args.command == "demo":
        # The same pipeline as `source`, on the example that ships in every install. The
        # example is extracted into the workspace by prepare_workspace before it is read.
        at = values.index("demo")
        values[at : at + 1] = ["source", str(args.workspace / "examples" / "source" / "c"), "Demo"]
        print(
            "autoform demo: translating the bundled C example and checking it with Lean "
            "(the first run also builds the Lean library, which takes a while)",
            file=sys.stderr,
        )
        args, unknown = parser.parse_known_args(values)
    if args.command == "machine":
        args.args = unknown + args.args
    elif unknown:
        parser.error("unrecognized arguments: " + " ".join(unknown))
    if args.command == "regress" and args.machine and not args.files:
        parser.error("--machine needs --files: the source files to compile at both commits")
    if args.command == "regress" and not args.machine and (args.files or args.functions):
        parser.error("--files and --functions apply only with --machine")
    if args.command in ("assure", "pr") and (
        not math.isfinite(args.stage_timeout) or args.stage_timeout <= 0
    ):
        parser.error("--stage-timeout must be a finite positive number")
    if args.command == "pr" and ((args.cases is not None and args.cases < 1) or args.mutants < 0):
        parser.error("--cases must be >= 1 and --mutants >= 0")
    if args.command == "pr" and args.behaviour_cases is not None and args.behaviour_cases < 1:
        parser.error("--behaviour-cases must be >= 1")
    if (
        args.command in ("source", "assure", "regress", "pr")
        and args.timeout is not None
        and (not math.isfinite(args.timeout) or args.timeout <= 0)
    ):
        parser.error("--timeout must be a finite positive number")
    if getattr(args, "shard_functions", 0) < 0:
        parser.error("--shard-functions must be >= 0")
    if (getattr(args, "max_file_bytes", None) or 0) < 0:
        parser.error("--max-file-bytes must be >= 0")
    env = environment()
    if getattr(args, "max_file_bytes", None) is not None:
        # Read by scripts/repository_inventory.py and scripts/source_context.py.
        env["AUTOFORM_MAX_FILE_BYTES"] = str(args.max_file_bytes)
    if hasattr(args, "shard_functions"):
        # Read by cartographer/render_lean.py in every pipeline that renders a model.
        env["AUTOFORM_SHARD_FUNCTIONS"] = str(args.shard_functions)
    if getattr(args, "python", None):
        # Read by scripts/differential.py (it re-executes itself under this interpreter
        # and records it) and validated by scripts/pr_mode.py. Not resolved through
        # symlinks: a virtualenv's bin/python is a link to an interpreter without its packages.
        env["AUTOFORM_ORACLE_PYTHON"] = os.path.abspath(os.path.expanduser(args.python))
    if getattr(args, "pytest_addopts", None):
        env["AUTOFORM_ORACLE_PYTEST_ADDOPTS"] = args.pytest_addopts
    if args.command == "doctor":
        try:
            return doctor(env, strict=args.strict, as_json=args.json)
        except (ValueError, OSError, RuntimeError, zipfile.BadZipFile) as exc:
            print(f"autoform: {exc}", file=sys.stderr)
            return 2
    if args.command == "setup":
        from .setup import run_setup

        return run_setup(
            env,
            yes=args.yes,
            dry_run=args.dry_run,
            mirror=args.mirror,
            only=set(args.only.split(",")) if args.only else None,
            with_machine=args.machine,
            allow_unpinned=args.allow_unpinned_manifest,
            keep=args.keep_downloads,
            force=args.force,
            manifest_sha256=args.manifest_sha256,
        )
    run_lock = workspace_lock = repository = None
    try:
        workspace = prepare_workspace(args.workspace)
        # First build needs no network: the mirrored Lean package sources are copied in.
        try:
            from .setup import seed_workspace

            seed_workspace(workspace, env)
        except Exception as exc:  # an optimization; the build can still fetch them itself
            print(f"autoform: could not seed Lean packages ({exc}); lake will fetch them", file=sys.stderr)
        if args.command == "init":
            print(workspace)
            return 0
        workspace_lock = _open_workspace_lock(workspace / ".autoform-run.lock")
        try:
            fcntl.flock(workspace_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError(
                "a run in this workspace is already in progress; use a separate --workspace"
            ) from None
        if args.command == "machine":
            # Preserve the caller's cwd so relative input and --out paths keep their meaning.
            command = [sys.executable, str(workspace / "scripts/formalize_machine.py"), *args.args]
        else:
            if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", args.module):
                raise ValueError(
                    "module must be a Lean identifier beginning with an uppercase letter"
                )
            manifest = json.loads((workspace / ".autoform-package.json").read_text())
            target = f"Autoform/Generated/{args.module}.lean"
            if target in manifest["files"]:
                raise ValueError(
                    f"module {args.module} is bundled with the library; choose another module name"
                )
            report = workspace / "artifacts/pipeline" / args.module
            report.mkdir(parents=True, exist_ok=True)
            run_lock = _open_workspace_lock(report / ".run.lock")
            try:
                fcntl.flock(run_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError as exc:
                raise ValueError(
                    "a run for this workspace and module is already in progress"
                ) from exc
            if args.command == "regress":
                return _regress(args, workspace, report, env)
            if args.command == "pr":
                return _pr(args, workspace, env)
            property_input, property_error, property_path = None, None, None
            if args.command == "assure" and args.properties is not None:
                try:
                    if not args.properties.is_file():
                        raise ValueError("security property input must be a readable regular file")
                    property_input = args.properties.read_bytes()
                except (OSError, RuntimeError, ValueError) as exc:
                    property_error = str(exc)
            # Acquisition can fail before the pipeline starts. Never leave a prior
            # proof verdict at the output path for this new invocation.
            _discard_previous_report(report, args.module)
            if property_error:
                (report / "run.json").write_text(
                    json.dumps(
                        dict(
                            module=args.module,
                            execution_status="property_input_failed",
                            verification_complete=False,
                            security_requested=True,
                            error=property_error,
                        ),
                        indent=2,
                    )
                    + "\n"
                )
                (report / "guarantee.json").write_text(
                    json.dumps(
                        dict(
                            status="unverified",
                            whole_program_correctness=False,
                            claims=[],
                            reason="Security property input unavailable.",
                        ),
                        indent=2,
                    )
                    + "\n"
                )
                raise ValueError("security property input: " + property_error)
            if property_input is not None:
                property_path = workspace / ".autoform-inputs" / (args.module + ".properties.json")
                property_path.parent.mkdir(parents=True, exist_ok=True)
                property_path.write_bytes(property_input)
            try:
                source, repository = resolve_source(
                    args.source, workspace, args.module, ref=args.ref, subdir=args.subdir
                )
            except ValueError as exc:
                failure = dict(
                    module=args.module,
                    execution_status="acquisition_failed",
                    verification_complete=False,
                    error=str(exc),
                    stages={"checkout": {"status": "failed", "reason": str(exc)}},
                )
                (report / "run.json").write_text(json.dumps(failure, indent=2) + "\n")
                (report / "guarantee.json").write_text(
                    json.dumps(
                        dict(
                            status="unverified",
                            whole_program_correctness=False,
                            claims=[],
                            reason="Source acquisition failed.",
                        ),
                        indent=2,
                    )
                    + "\n"
                )
                (report / "summary.md").write_text(
                    "# Source acquisition failed\n\n"
                    + str(exc)
                    + "\n\nNo proof or guarantee was produced for this invocation.\n"
                )
                raise
            env["AUTOFORM_REPOSITORY_REPORT"] = str(report / "repository.json")
            if args.lang == "rust" or (args.lang == "auto" and is_cargo_library(source)):
                if args.command == "assure" and args.properties is not None:
                    raise ValueError(
                        "--properties is not supported on the Rust path (docs/rust.md)"
                    )
                print(
                    f"autoform: {source} is a Cargo library crate; taking the Rust path "
                    f"(Charon + Aeneas, docs/rust.md). Pass --lang joern to override.",
                    file=sys.stderr,
                )
                command = [
                    sys.executable,
                    str(workspace / "scripts" / "rust_aeneas.py"),
                    "--crate",
                    str(source),
                    "--module",
                    args.module,
                    "--out",
                    str(report),
                ]
                lean_project = args.rust_lean_project or env.get("AUTOFORM_RUST_LEAN_PROJECT")
                if lean_project:
                    command += ["--lean-project", str(Path(lean_project).expanduser().resolve())]
                if args.command == "assure":
                    command.append("--assure")
                timeout = args.stage_timeout if args.command == "assure" else args.timeout
                try:
                    return _run_command(command, env=env, timeout=timeout)
                finally:
                    discard_checkout(repository, keep=getattr(args, "keep_checkout", False))
            script = "assure.sh" if args.command == "assure" else "autoform.sh"
            command = ["bash", str(workspace / script), str(source), args.module]
            if args.command == "assure" and args.properties is not None:
                command += ["--properties", str(property_path)]
            if args.command == "assure":
                command += ["--stage-timeout", str(args.stage_timeout)]
        try:
            return _run_command(command, env=env, timeout=getattr(args, "timeout", None))
        finally:
            discard_checkout(repository, keep=getattr(args, "keep_checkout", False))
    except (ValueError, OSError, RuntimeError, zipfile.BadZipFile) as exc:
        print(f"autoform: {exc}", file=sys.stderr)
        return 2
    finally:
        if run_lock:
            run_lock.close()
        if workspace_lock:
            workspace_lock.close()
