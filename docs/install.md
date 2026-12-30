# Install

Two commands, then a check:

```sh
curl -fsSL https://raw.githubusercontent.com/Ishan-K-S/autoform/main/install.sh | sh
autoform doctor     # every required tool present and matching its pin
autoform demo       # translate and check the bundled C example end to end
```

That is the whole install. It needs only `curl`, `tar` and a SHA-256 tool, which every
macOS and mainstream Linux system has. It does not need a particular Python, a JDK, Lean,
Joern, `sudo`, Homebrew, or `apt`, and it does not edit your shell profile.

**Supported:** macOS (12.3 or later) and Linux, on x86_64 or arm64. About 4 GB of disk
(Joern alone is 1.8 GB) and, for large repositories, 16 GB of RAM.
Windows is not supported; use WSL2.

## What the installer does

| Step | What lands where |
|---|---|
| 1. A standalone Python | `~/.autoform/python` |
| 2. autoform and its Python dependencies, installed with `pip --no-index` from the mirrored wheelhouse | `~/.autoform/venv` |
| 3. `autoform setup`: Lean (via elan, pinned toolchain), Joern (pinned release), a JDK **only if you have none**, the Lean package sources, and on macOS a `greadlink` shim | `~/.elan`, `~/joern`, `~/.autoform/jdk`, `~/.autoform/lake-packages`, `~/.autoform/bin` |
| 4. The `autoform` command | a link in `~/.local/bin` |

If `~/.local/bin` is not on your PATH, the installer prints the one line to add. Nothing else
needs to be on PATH: autoform finds the tools it installed (and Homebrew's keg-only
`openjdk`) by itself.

Read the script before running it if you prefer:

```sh
curl -fsSLO https://raw.githubusercontent.com/Ishan-K-S/autoform/main/install.sh
less install.sh && sh install.sh
```

## Where everything is downloaded from

**One place: the `toolchains-*` Release of `github.com/Ishan-K-S/autoform`.** The installer
never contacts PyPI, Homebrew, apt, or the upstream publishers of Joern, Lean, elan, the JDK
or Python. Those files are copied into the Release unmodified by a maintainer workflow
([mirror.md](mirror.md)), which first checks each one against the publisher's own SHA-256.
The installer checks every download again against the hash pinned in `toolchains.json` and
refuses a file that differs. Component versions, upstream sources and licenses are listed in
[toolchains.json](../toolchains.json) and [THIRD_PARTY.md](../THIRD_PARTY.md).

| Component | Pinned in | Used for |
|---|---|---|
| Joern | `joern-version` | the code-property-graph frontend; the neutral AST is a function of its build |
| Lean + elan | `lean-toolchain` | the proof checker, including `leanchecker` |
| Temurin JDK 21 | `toolchains.json` | running Joern (any JDK 17+ you already have is used instead) |
| CPython 3.12 (standalone) | `toolchains.json` | running autoform on systems whose Python is too old |
| Lean packages (Aesop, Batteries, Plausible, ProofWidgets, Specimen) | `lake-manifest.json` | the first Lean build, with no network |

Both pins that decide your results, Lean and Joern, are load-bearing. Two machines running
different Joern builds produce different ASTs from identical source, which is why `doctor`
checks the versions and not just that the tools exist.

## Other ways to install

**From a downloaded wheel** (you already have Python 3.10 or newer):

```sh
python -m pip install autoform_lean-<version>-py3-none-any.whl     # from the Release
autoform setup           # installs the toolchains; shows the plan and asks once
```

**From a checkout** (development):

```sh
git clone https://github.com/Ishan-K-S/autoform.git && cd autoform
python -m pip install -e .
autoform setup
```

**Air-gapped or behind a firewall.** The mirror is just a directory of files. Copy the
Release assets to the machine and point the installer at the directory:

```sh
AUTOFORM_MIRROR=/path/to/mirror sh install.sh
autoform setup --mirror /path/to/mirror --yes
```

**Machine-code frontend** (binaries and assembly): add `AUTOFORM_MACHINE=1` to the installer
or run `autoform setup --machine`. It installs pypcode, pyelftools, macholib and pefile from
the mirrored wheelhouse. Assembling `.s` files also needs `clang`.

**Your own tools.** `autoform setup` installs only what `doctor` reports missing. A JDK
17 or newer that you have (Homebrew, apt, SDKMAN, a system JDK) is used as is. If Lean or
Joern are already installed at the pinned versions, they are used and nothing is
downloaded for them.

## `autoform setup`

```sh
autoform setup --dry-run     # show the plan and stop
autoform setup               # show the plan and ask once
autoform setup --yes         # no prompt
autoform setup --only joern --force     # reinstall one component (repair)
autoform setup --keep-downloads         # keep the archives in ~/.autoform/cache
```

It returns 0 when everything required is present and pinned, 1 when an install step
failed, and 2 for an unusable invocation (unsupported platform, no terminal and no `--yes`).
Downloads resume with `curl -C -` and are cached, so re-running after an interruption
continues rather than restarting.

Environment variables: `AUTOFORM_HOME` (default `~/.autoform`), `JOERN_HOME` (default
`~/joern`), `ELAN_HOME` (default `~/.elan`), `AUTOFORM_MIRROR`.

## The first run is slower

`autoform demo` and the first `autoform source ...` in a new workspace build the Lean
library once. The Lean package sources come from the mirror, so this needs no network, but
compiling them takes minutes (measured: `autoform demo` took about 3 minutes on an Apple-silicon Mac,
from an empty home directory with the network blocked). Later runs in the same workspace are incremental. Each
workspace keeps its own build cache, so reuse a workspace (`--workspace`) across runs on
the same machine.

## Uninstall

Everything lives under your home directory and nothing outside it was touched:

```sh
rm -rf ~/.autoform ~/.local/bin/autoform
rm -rf ~/joern ~/.elan        # only if autoform installed them; skip if you use them elsewhere
```

## Troubleshooting

Run `autoform doctor` first. It names each missing prerequisite and the command that fixes it.

**`doctor` says `joern`, `lake`, `lean` or `greadlink` is missing.** Run `autoform setup`.
On macOS, Joern's launcher scripts call `greadlink` (GNU coreutils), which a stock Mac does
not have. `setup` installs a one-line shim; `brew install coreutils` also works.

**`no JDK 17+ found`.** `autoform setup` installs a Temurin JDK into `~/.autoform/jdk`. A
Homebrew `openjdk` is keg-only and not on PATH; autoform finds it anyway.

**`setup` fails with `could not download ...`.** The mirror Release is not reachable. Check
the network, or a proxy (`curl` honors `https_proxy`). If you maintain the project and have not
published the mirror yet, see [mirror.md](mirror.md); until then, install with
`--mirror <directory>` built by `scripts/mirror_toolchains.py build`.

**`sha256 ... does not match the pinned ...`.** The file is corrupt or was changed. It was
not installed. Delete `~/.autoform/cache` and retry; if it persists, the mirror is wrong, so
report it.

**`certificate verify failed` from a Python tool on macOS.** Python from python.org ships
without the system certificates until you run its `Install Certificates.command`. autoform's
installer downloads with `curl`, which uses the system keychain, so it is not affected.

**Joern or Lean runs out of memory.** Give the JVM more: `JAVA_OPTS=-Xmx8g autoform ...`.
Large corpora need 16 GB. See [scale.md](scale.md).

**Joern prints garbled text or scripts fail to compile on non-ASCII source.** Use a UTF-8
locale: `export LANG=en_US.UTF-8` (macOS) or `C.UTF-8` (Linux).

**Apple Silicon.** Native arm64 builds of every component are used; Rosetta is not needed.

More detail on running and reading results is in [running.md](running.md) and
[usage.md](usage.md).
