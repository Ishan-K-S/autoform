# autoform

**Point it at a codebase, get Lean.** Every function is either translated into an executable
Lean 4 model or recorded as an explicit, counted hole. Nothing is silently dropped, and the
Lean kernel, not the tool, decides what is proved.

```sh
curl -fsSL https://raw.githubusercontent.com/Ishan-K-S/autoform/main/install.sh | sh
autoform doctor          # every required tool present and matching its pin
autoform demo            # translate and check the bundled C example end to end
autoform https://github.com/OWNER/REPOSITORY.git
```

The installer needs only `curl` and `tar`. It sets up its own Python, Lean, Joern and (if you
have none) a JDK under your home directory, with no `sudo` and no edits to your shell profile.
Everything it downloads comes from this repository's Releases and is checked against a pinned
SHA-256. See [docs/install.md](docs/install.md) for other ways to install, offline installs,
and troubleshooting.

Open-source CLI with paid engineering support. Original Autoform code uses
[Apache-2.0](LICENSE); bundled third-party material retains its
[own notices](THIRD_PARTY.md). The current package is an alpha. See
[support scope](SUPPORT.md) and [release acceptance](docs/releasing.md).

## What it does

**Approach:** formalize the *language* rather than the program. The program becomes data,
and every property is a theorem about `eval` applied to it.

```
source ──Joern──▶ CPG ──▶ neutral JSON AST ──▶ Lean Core program ──▶ trust ledger
                   │                                   │
                   └─▶ formalization graph             └─▶ differential vs real runtime
```

A Git URL (or a local directory) is inventoried, translated by the Joern frontends into a shared
Lean Core interpreter, compared against the real language runtime, and checked by the Lean
kernel. Mixed-language repositories get a result per language. Binaries and assembly take a
separate machine-code path built on SLEIGH p-code. C also has a second, independent IR
(clang → WebAssembly → Lean) that cross-checks the Core path and flags silent wrong answers;
see [the Wasm IR](docs/wasm-ir.md). Neither path formalizes every language or
instruction set faithfully; unsupported behavior is recorded, never guessed.
See [language coverage](docs/languages.md) and [machine-code support](docs/machine-code.md).

```sh
autoform https://github.com/OWNER/REPOSITORY.git                       # full workflow on a repository
autoform --workspace ./proofs source /path/to/source MyProject          # translate and prove observations
autoform --workspace ./proofs machine /path/to/executable MyBinary      # binaries and assembly
autoform --workspace ./proofs regress /path/to/checkout MyProject --base v1.2.0 --head main
```

`regress` reports what could be proven at `--base` but not at `--head`. The commands, the
workspace, security properties and the formalization harness are in
[docs/usage.md](docs/usage.md).

## What it claims, and what it does not

The result is a **trust ledger**, reported as three separate numbers because one would mislead:

- **hole-free**: no static holes (an upper bound),
- **call-closed**: additionally, every callee resolves inside the program (the *verifiable core*),
- **dynamic-hole risk**: constructs that can still hole on some input.

It does **not** prove an arbitrary program correct or bug-free. A certificate covers the
properties it names, under the assumptions it lists; failed or unsupported checks leave open
obligations and a gap report. See [what is established and what is not](docs/trust-model.md)
and [measured status](docs/status.md).

## Design commitments

- **Nothing is silently dropped.** Untranslated constructs become holes tagged with the
  CPG node label that produced them, and the ledger counts them by cause.
- **Ignorance ≠ behaviour.** `outOfFuel` (didn't run long enough), `hole` (didn't
  translate), and a real value are three distinct outcomes.
- **The gate never manufactures its own evidence.** It uses `Testable.check`, never the
  `plausible` tactic, which closes goals with `sorry` — the thing the audit exists to
  catch.
- **Total semantics.** Structurally recursive on fuel; no `partial`, no `sorry`.

## Learn more

| | |
|---|---|
| [Install](docs/install.md) | one-line install, offline, uninstall, troubleshooting |
| [Using autoform](docs/usage.md) | commands, workspaces, security properties, `formalize`, `autoformalize` |
| [Architecture](docs/architecture.md) | how the pieces fit; [file layout](docs/layout.md) |
| [Trust model](docs/trust-model.md) | what each check establishes, and what it does not |
| [Status](docs/status.md) | measured results, the trust chain, what is not built yet |
| [Findings](docs/findings.md) | bugs the tooling found in itself |
| [All documentation](docs/README.md) | the full index |
| [Design record](STRATEGY.md) | the reasoning behind everything |
| [Contributing](CONTRIBUTING.md) | the project's working rules |

Built on Lean 4, [Specimen](https://github.com/strata-org/specimen),
[Plausible](https://github.com/leanprover-community/plausible) and
[Joern](https://github.com/joernio/joern). `autoform --version` prints the exact pinned versions.
