# Release cut: preparation and dry run

Status: PREPARED, NOT APPLIED. Nothing here was applied to the real tree, tagged, pushed,
released or uploaded. The dry run was done in a scratch clone
(`/private/tmp/claude-501/t14scratch`), made from worktree `task/T14` at `ad6e4a4`.

## 1. Finding: v0.0.1 already exists

The task premise "cut v0.0.1" cannot be carried out. Verified on 2026-12-13:

- `git tag -n1` lists `v0.0.0` and `v0.0.1` (annotated, message `autoform 0.0.1`);
  `v0.0.1` peels to `fde1166` ("release: version 0.0.1", 2026-10-11).
- `git ls-remote --tags origin` shows `refs/tags/v0.0.1` (and `v0.0.0`) on
  `https://github.com/mbhatt1/autoform`.
- `gh release list --repo mbhatt1/autoform` shows `autoform 0.0.1  Latest  v0.0.1  2026-10-11`
  and `autoform 0.0.0  v0.0.0`.
- `https://pypi.org/pypi/autoform-lean/0.0.1/json` returns HTTP 404, as does `0.0.2`. So
  0.0.1 is tagged and has a GitHub release but is NOT on PyPI. Why the publish did not
  happen is not verifiable from here (the `package.yml` run for the release was not
  inspected). `docs/adoption.md:134,217` say the same is "not verified from this checkout".
- `pyproject.toml:7`, `src/autoform/__init__.py:3`, `lakefile.toml:3` all already say
  `0.0.1`; `CHANGELOG.md:79` already has a `## [0.0.1] - 2026-10-11` section, and the
  `## [Unreleased]` section (line 15) holds the work since `v0.0.1` (`fde1166`).
- `git log --oneline v0.0.1..HEAD` lists 5 commits (excluding this doc commit; includes merges of PRs #5 and #15) and
  `git diff v0.0.1 HEAD --stat` is 454 files changed, so the tree is far past the tag.

`docs/releasing.md` section 5 step 4 and `scripts/release_check.sh` (tag check, lines
"tag $tag already exists locally/on origin") refuse a version whose tag exists. Re-tagging
v0.0.1 would mean moving a published tag, which the doc does not describe; do not.

Next correct version under the doc's rules: any version not yet tagged and not on PyPI.
The doc prescribes no numbering scheme beyond that (no semver rule found in
`docs/releasing.md` or `docs/packaging.md`), so the smallest increment, `0.0.2`, is
proposed. That is a suggestion, not a rule from the repo.

## 2. Exact steps (section 5), for version 0.0.2

1. Set `0.0.2` in `pyproject.toml` (`version`), `src/autoform/__init__.py`
   (`__version__`), `lakefile.toml` (`version`).
2. In `CHANGELOG.md` rename `## [Unreleased]` to `## [0.0.2] - <date>` (the existing
   headings carry a date; `release_check.sh` reads `^## \[([^]]*)\]` so the suffix is
   fine). Open a new `## [Unreleased]` only after the tag exists. The section's first
   paragraph says "Changes since `v0.0.1`"; optionally add "Tagged `v0.0.2` at `<sha>`"
   afterwards like the 0.0.1 section (`CHANGELOG.md:81`) -- the sha does not exist before
   the commit.
3. Commit, push, wait for `ci.yml`, `package.yml`, `source.yml`, `machine.yml` on that
   exact commit.
4. `scripts/release_check.sh --repo mbhatt1/autoform`, then by hand (printed by the
   script, not run by it):

```sh
git tag -a v0.0.2 -m "autoform 0.0.2" <HEAD sha>
git push origin v0.0.2
gh release create v0.0.2 --verify-tag --title "autoform 0.0.2" \
    --notes "See the [0.0.2] section of CHANGELOG.md."
```

The last command is irreversible (PyPI versions cannot be replaced; `docs/releasing.md`
section 5 closing paragraph).

Commands to prepare the commit (run in the real tree only after the owner decides):

```sh
sed -i '' 's/^version = "0.0.1"/version = "0.0.2"/' pyproject.toml lakefile.toml
sed -i '' 's/^__version__ = "0.0.1"/__version__ = "0.0.2"/' src/autoform/__init__.py
sed -i '' 's/^## \[Unreleased\]$/## [0.0.2] - YYYY-MM-DD/' CHANGELOG.md
git commit -am "release: version 0.0.2"
```

(`sed -i ''` is the macOS form; on GNU sed use `sed -i`.)

## 3. The exact diff (as produced in the scratch clone, date 2026-12-13)

```diff
diff --git a/CHANGELOG.md b/CHANGELOG.md
index 6e169eb..0b07219 100644
--- a/CHANGELOG.md
+++ b/CHANGELOG.md
@@ -12,7 +12,7 @@ the section heading of the release being cut, and the release tag is `v<version>
 `## [Unreleased]`; cutting a release renames that heading to the version, which is what
 `scripts/release_check.sh` requires of the first heading.
 
-## [Unreleased]
+## [0.0.2] - 2026-12-13
 
 Changes since `v0.0.1` (`fde1166`), summarised coarsely; `git log v0.0.1..HEAD` is the
 record. Figures (agreement counts, hole counts, mutation scores) live in the bound docs
diff --git a/lakefile.toml b/lakefile.toml
index 091848c..49d0418 100644
--- a/lakefile.toml
+++ b/lakefile.toml
@@ -1,6 +1,6 @@
 name = "autoform"
 # Kept equal to the package version in pyproject.toml (scripts/release_check.sh checks).
-version = "0.0.1"
+version = "0.0.2"
 defaultTargets = ["Autoform"]
 
 [leanOptions]
diff --git a/pyproject.toml b/pyproject.toml
index da3dfc7..84d529d 100644
--- a/pyproject.toml
+++ b/pyproject.toml
@@ -4,7 +4,7 @@ build-backend = "setuptools.build_meta"
 
 [project]
 name = "autoform-lean"
-version = "0.0.1"
+version = "0.0.2"
 description = "Joern and machine-code formalization with Lean runtime conformance proofs"
 readme = "README.md"
 requires-python = ">=3.10"
diff --git a/src/autoform/__init__.py b/src/autoform/__init__.py
index 2f7d6cf..7ecc04d 100644
--- a/src/autoform/__init__.py
+++ b/src/autoform/__init__.py
@@ -1,3 +1,3 @@
 """Autoform command-line package. Heavy toolchains run in a separate workspace."""
 
-__version__ = "0.0.1"
+__version__ = "0.0.2"
```

Other places mentioning `0.0.1` that `release_check.sh` does not check, and which
`fde1166` had updated by hand: `docs/library.md:133`, `docs/adoption.md:9`,
`docs/packaging.md:257` (wheel filename). Update them if you want the docs to match; not
done in the dry run. `scripts/check_docs.py` in the scratch clone reported 2 stale
figures about missing `ledger-*.json` files, unrelated to the version (and unchanged by it).

## 4. Gate results (`scripts/release_check.sh --repo mbhatt1/autoform`, scratch clone)

Run A, keep 0.0.1 and only rename the heading (the literal task): exit 1.

```
ok:   working tree clean
ok:   pyproject.toml == src/autoform/__init__.py (0.0.1)
ok:   pyproject.toml == lakefile.toml (0.0.1)
ok:   top CHANGELOG.md section is [0.0.1]
FAIL: tag v0.0.1 already exists locally
FAIL: tag v0.0.1 already exists on origin
FAIL: ci.yml / package.yml / source.yml / machine.yml: no completed run on HEAD c9d799fa07
ok:   autoform-lean 0.0.1 is not on PyPI
release_check: NOT READY
```

Run B, 0.0.2, edits uncommitted: exit 1. Version checks ok; dirty tree fail; `ci.yml` and
`source.yml` had no completed run on `ad6e4a4` (the clone's HEAD), `package.yml` and
`machine.yml` had a successful one; `0.0.2` not on PyPI.

Run B, 0.0.2, committed as `88bb9ce` (local only): exit 1.

```
ok:   working tree clean
ok:   pyproject.toml == src/autoform/__init__.py (0.0.2)
ok:   pyproject.toml == lakefile.toml (0.0.2)
ok:   top CHANGELOG.md section is [0.0.2]
(no tag v0.0.2 locally or on origin: no FAIL for it)
FAIL: ci.yml, package.yml, source.yml, machine.yml: no completed run on HEAD 88bb9cec70
ok:   autoform-lean 0.0.2 is not on PyPI
release_check: NOT READY
```

Reading: the file-consistency, tag-free and PyPI-free checks pass for 0.0.2. The only
remaining failure is CI, which cannot pass until the cut commit is pushed and the four
workflows finish on it. That step was not done (no push allowed here), so the READY path
and its printed commands were not observed. Also unverified: that CI passes on the cut
commit; that `ci.yml` and `source.yml` are green at all (they had no completed run on
`ad6e4a4`).

## 5. Decisions the owner must make

1. Version: `0.0.2` (proposed) or another unused version. `0.0.1` is not available.
2. Tag: `v<version>`, annotated, on the pushed and CI-green commit.
3. Whether to first find out why `0.0.1` (tagged, released on GitHub) never reached PyPI
   (404): if the publish job failed, fix it before spending a new version on it.
4. Whether to update `docs/library.md`, `docs/adoption.md`, `docs/packaging.md` version
   mentions in the same commit, and the CHANGELOG date.
5. Whether CHANGELOG "Unreleased" content is final (it is a coarse summary, `CHANGELOG.md:15-77`).
