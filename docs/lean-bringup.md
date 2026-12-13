# Lean toolchain bring-up (isolated)

Measured 2026-12-13 on macOS arm64 (Darwin 25.2.0). Nothing was written outside
`/private/tmp/claude-501`, except the worktree's gitignored `.lake/` (`.gitignore:1`).
No shell profile was modified. Outcome: elan 4.5.0 plus Lean 4.30.0-rc1 installed in an
isolated scratch directory; both spec modules build.

```mermaid
flowchart LR
  E["elan-init (elan 4.5.0)"] --> T["first lean call reads<br/>lean-toolchain: 7m41s fetch"]
  T --> B1["Syntax: 1m13s"]
  B1 --> B2["CharLiteralSpec: 37.7s"]
  B2 --> B3["VariadicSpec: 1.7s"]
```

Timings are from the Builds table below.

Pins: `lean-toolchain:1` = `leanprover/lean4:v4.30.0-rc1`; `lakefile.toml` requires
`specimen` (rev `main`) and `aesop` (rev `v4.30.0-rc1`); `lake-manifest.json` pins
aesop `f74c7555`, specimen `c991edb5`, plus inherited batteries, proofwidgets, plausible.

## Install (elan 4.5.0)

```sh
S=/private/tmp/claude-501/s/429288688136/scratchpad
mkdir -p $S/elan-dl/x $S/home && cd $S/elan-dl
curl -sL -o elan.tar.gz https://github.com/leanprover/elan/releases/latest/download/elan-aarch64-apple-darwin.tar.gz
tar xzf elan.tar.gz -C x      # contains only elan-init; `file` says Mach-O 64-bit arm64
export ELAN_HOME=$S/elan RUSTUP_HOME=$S/rustup CARGO_HOME=$S/cargo HOME=$S/home
x/elan-init -y --no-modify-path --default-toolchain none
export PATH=$S/elan/bin:$PATH
```

- `releases/latest` redirected to tag v4.5.0; archive sha256
  `168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6`. No separate
  checksum was compared, so this is a hash of what was fetched, not a verification
  against a published value. `elan --version` -> `elan 4.5.0 (36ddaff58 2026-11-30)`.
- Toolchain fetch happens on first `lean` call in the repo (reads `lean-toolchain`):
  `lean --version` downloaded `lean-4.30.0-rc1-darwin_aarch64.tar.zst` from
  releases.lean-lang.org, 7m41s wall (network-bound). Result: Lean 4.30.0-rc1
  (commit 714601ba, Release), Lake 5.0.0-src+714601b.
- Installed path (left in place): `/private/tmp/claude-501/s/429288688136/scratchpad/elan`
  (2.5 GB, all of it the toolchain at `elan/toolchains/leanprover--lean4---v4.30.0-rc1`).
  To reuse: set `ELAN_HOME` and `PATH` as above. `HOME` pointed at `$S/home` to keep elan
  from touching the real home.

## Builds (run from the worktree root)

| Command | Result | Wall | Peak RSS |
|---|---|---|---|
| `lake build Autoform.Lang.Core.Syntax` | OK, 53 jobs (fetched specimen, aesop, batteries, proofwidgets, plausible; built Specimen) | 1m13s | not measured |
| `lake build Autoform.Specs.CharLiteralSpec` | OK, 58 jobs | 37.7s | 2.3 GB |
| `lake build Autoform.Specs.VariadicSpec` | OK, 58 jobs (closure already built) | 1.7s | 1.3 GB |

`.lake/` afterwards: 183 MB. `git status` clean (lake did not alter the manifest).
Warnings only (deprecated `String.mk`/`String.trim`, unused simp args, e.g.
`Autoform/Lang/Core/Stdlib.lean:281`, `Semantics.lean:317`); no errors, and neither spec
file contains `sorry`.

## Spec modules

Both specs have a single import, `Autoform.Lang.Core.Semantics`
(`Autoform/Specs/CharLiteralSpec.lean:1`, `VariadicSpec.lean:1`). Its closure (Syntax,
Numeric, TypedNumeric, Stdlib, Iteration, ExternalMethods, Float, ClassHierarchy,
ExternalBases; `Semantics.lean:1-6`) is entirely tracked in `Autoform/Lang/Core/`; no
generated/untracked module is needed.

- Autoform.Specs.CharLiteralSpec: builds.
- Autoform.Specs.VariadicSpec: builds.

Not attempted (per instructions): `Autoform.SpecsGen.V8Base`, the whole project.
Timings are cold-cache for the first build only; VariadicSpec's time reflects the shared
closure already being built. Memory is peak RSS from `/usr/bin/time -l` of the `lake`
process tree's reported maximum, so it may understate child processes.
