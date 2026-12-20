# The toolchain mirror (for maintainers)

Autoform's installer downloads every external toolchain from **one place**: a GitHub Release of
this repository, named by `mirror` in [`toolchains.json`](../toolchains.json). This page explains
why, how that Release is built and published, and how to change a pinned version.

## Why a mirror

- **One origin.** Users and CI trust and allow-list a single GitHub account instead of Joern's,
  Lean's, elan's, Adoptium's, python-build-standalone's, PyPI's and each Lean package's hosts.
- **Reproducibility.** An upstream that renames or deletes an asset (this has happened: Joern's
  release for the pinned version publishes no generic `joern-cli.zip`) cannot break installs.
- **Integrity.** Every file is checked against a SHA-256 pinned in the repository before it is
  used, so a changed or corrupted file is refused rather than run.

## What is mirrored

| Component | Files | Verified by |
|---|---|---|
| Joern | one zip per platform (about 1.8 GB each) | the publisher's SHA-256, pinned in `toolchains.json` |
| Lean toolchain | one zip per platform (about 0.8 GB each) | the publisher's SHA-256, pinned |
| elan | one tarball per platform | the publisher's SHA-256, pinned |
| Temurin JDK 21 | one tarball per platform | the publisher's SHA-256, pinned |
| CPython 3.12 (python-build-standalone) | one tarball per platform | the publisher's SHA-256, pinned |
| Lean package sources | one tarball: Aesop, Batteries, Plausible, ProofWidgets, Specimen as git checkouts | each checkout's `HEAD` equals the revision in `lake-manifest.json` |
| Wheelhouse | one tarball per platform: Hypothesis and its dependencies, plus the `[machine]` wheels | `mirror-manifest.json` |
| autoform wheel | `autoform_lean-<version>-py3-none-any.whl` | `mirror-manifest.json` |
| `install.sh` | the bootstrap script, with the hashes above embedded | it is the trust root users run |

Platforms: `macos-arm64`, `macos-x86_64`, `linux-x86_64`, `linux-arm64`. Upstream files are
copied **unmodified**. Only the derived assets (package sources, wheelhouses, the wheel) are built
here, and `mirror-manifest.json` records their hashes.

GitHub allows 2 GiB per release asset. The largest file (Joern for Linux x86_64) is 1.82 GB. If a
future Joern release exceeds 2 GiB it must be split before upload.

## Publishing the mirror (one time per `mirror.tag`)

1. Check `toolchains.json` is current: `python scripts/mirror_toolchains.py pin` and review the diff.
   `mirror.tag` (default `toolchains-1`) names the Release; a Release is immutable by convention, so
   a new pin set gets a new tag.
2. Run the **Mirror toolchains** workflow (Actions tab, *Run workflow*) with `publish` off first.
   It downloads every upstream file, refuses any whose hash differs from the pin, builds the derived
   assets, and verifies the lot. Its summary prints the manifest hash.
3. Run it again with `publish` on. It creates the Release and uploads everything, including
   `install.sh`.
4. Pin the hash and commit the script:
   - set `mirror.manifest_sha256` in `toolchains.json` to the printed value;
   - commit the generated `install.sh` to `main` (the README installs from
     `https://raw.githubusercontent.com/Ishan-K-S/autoform/main/install.sh`).
5. Check it as a stranger would: on a clean machine, `curl -fsSL .../install.sh | sh`, then
   `autoform doctor` and `autoform demo`.

Before step 3, confirm you are comfortable redistributing the listed third-party files
(see [THIRD_PARTY.md](../THIRD_PARTY.md)): they are unmodified and carry their own license files.

To build and use a mirror locally without publishing (for testing, or for an offline site):

```sh
python scripts/mirror_toolchains.py build --out ./mirror --platform macos-arm64   # one platform
python scripts/mirror_toolchains.py bootstrap --dir ./mirror --output ./install.sh
AUTOFORM_MIRROR=$PWD/mirror sh ./install.sh
```

## Changing a pinned version

1. Edit `joern-version`, `lean-toolchain` and/or `lake-manifest.json` (the existing process; see
   [running.md](running.md) for what a Joern or Lean bump invalidates).
2. `python scripts/mirror_toolchains.py pin` rewrites `toolchains.json` from the upstream releases,
   including each publisher's own SHA-256. Review the diff: every hash should have changed only if
   its version did.
3. Bump `mirror.tag` (for example `toolchains-2`), then publish as above.

## Trust model

- `install.sh` is fetched over TLS from this repository. It embeds the hash of every file it
  downloads and the hash of the mirror manifest, and refuses a mismatch.
- `autoform setup` verifies each upstream-identical file against the hash pinned in
  `toolchains.json` (shipped inside the wheel) and each derived file against the manifest.
- A compromised upstream publisher cannot change what users install after pin time: the pinned
  hash would no longer match. A compromised repository account could; protect it accordingly.
- The installer never contacts the upstream publishers. Only `scripts/mirror_toolchains.py` does,
  and only when a maintainer runs it.

## Commands

```sh
python scripts/mirror_toolchains.py pin                                  # refresh pins from upstream
python scripts/mirror_toolchains.py build --out DIR [--platform P] [--only COMPONENTS]
python scripts/mirror_toolchains.py verify --dir DIR
python scripts/mirror_toolchains.py bootstrap --dir DIR [--output FILE]
python scripts/mirror_toolchains.py upload --dir DIR --yes               # needs gh
```
