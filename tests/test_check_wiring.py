"""check_wiring must fail, with a list, when a module or script is orphaned."""

import subprocess
import sys
from pathlib import Path

from conftest import SCRIPTS, ROOT

SCRIPT = Path(SCRIPTS) / "check_wiring.py"


def write(root, rel, text=""):
    p = Path(root) / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)


def tree(root):
    write(root, "Autoform.lean", "import Autoform.A\n")
    write(root, "Autoform/A.lean", "import Autoform.B\n")
    write(root, "Autoform/B.lean", "")
    write(root, "Autoform/CI.lean", "import Autoform\n")
    write(root, "Autoform/Runtime.lean", "")
    write(root, "scripts/tool.py", "")
    write(root, "scripts/caller.py", "run('tool.py')\n")
    write(root, "tests/test_caller.py", "caller.py\n")
    write(root, "docs/tools.md", "")


def run(root):
    return subprocess.run(
        [sys.executable, str(SCRIPT), "--root", str(root)], capture_output=True, text=True
    )


def test_clean_tree_passes(tmp_path):
    tree(tmp_path)
    r = run(tmp_path)
    assert r.returncode == 0, r.stdout + r.stderr


def test_orphan_lean_module_fails(tmp_path):
    tree(tmp_path)
    write(tmp_path, "Autoform/Specs/Orphan.lean", "")
    r = run(tmp_path)
    assert r.returncode != 0
    assert "Autoform.Specs.Orphan" in r.stdout


def test_import_in_comment_does_not_count(tmp_path):
    tree(tmp_path)
    write(tmp_path, "Autoform/Specs/Orphan.lean", "")
    write(
        tmp_path,
        "Autoform/B.lean",
        "-- import Autoform.Specs.Orphan\n/- import Autoform.Specs.Orphan -/\n",
    )
    r = run(tmp_path)
    assert r.returncode != 0 and "Autoform.Specs.Orphan" in r.stdout


def test_imported_module_passes_and_generated_ignored(tmp_path):
    tree(tmp_path)
    write(tmp_path, "Autoform/Specs/Ok.lean", "")
    write(tmp_path, "Autoform/B.lean", "import Autoform.Specs.Ok\n")
    write(tmp_path, "Autoform/Generated/G.lean", "")
    write(tmp_path, "Autoform/SpecsGen/S.lean", "")
    write(tmp_path, ".lake/packages/x/Autoform/Z.lean", "")
    r = run(tmp_path)
    assert r.returncode == 0, r.stdout


def test_roots_allowed(tmp_path):
    tree(tmp_path)
    r = run(tmp_path)
    assert "Autoform.Runtime" not in r.stdout
    assert r.returncode == 0


def test_orphan_script_fails(tmp_path):
    tree(tmp_path)
    write(tmp_path, "scripts/lonely.py", "")
    r = run(tmp_path)
    assert r.returncode != 0
    assert "scripts/lonely.py" in r.stdout


def test_script_wired_by_each_source(tmp_path):
    tree(tmp_path)
    for i, where in enumerate(
        [
            "src/x.py",
            "cartographer/x.txt",
            "autoform.sh",
            "assure.sh",
            "action.yml",
            ".github/workflows/w.yml",
            "tests/test_x.py",
        ]
    ):
        write(tmp_path, f"scripts/s{i}.py", "")
        write(tmp_path, where, "".join(f"s{j}.py\n" for j in range(7)))
    assert run(tmp_path).returncode == 0


def test_script_wired_by_tools_md_only_when_backticked(tmp_path):
    tree(tmp_path)
    write(tmp_path, "scripts/doc.py", "")
    write(tmp_path, "docs/tools.md", "doc.py is mentioned\n")
    assert run(tmp_path).returncode != 0
    write(tmp_path, "docs/tools.md", "| `doc.py` | manual |\n")
    assert run(tmp_path).returncode == 0


def test_script_mention_in_other_docs_does_not_count(tmp_path):
    tree(tmp_path)
    write(tmp_path, "scripts/lonely.py", "")
    write(tmp_path, "README.md", "lonely.py\n")
    assert run(tmp_path).returncode != 0


def test_self_reference_does_not_count(tmp_path):
    tree(tmp_path)
    write(tmp_path, "scripts/lonely.py", "# lonely.py\n")
    assert run(tmp_path).returncode != 0


def test_python_import_counts(tmp_path):
    tree(tmp_path)
    write(tmp_path, "scripts/lib.py", "")
    write(tmp_path, "scripts/user.py", "import lib\n")
    write(tmp_path, "tests/test_user.py", "user.py\n")
    assert run(tmp_path).returncode == 0


def test_allowlist(tmp_path):
    tree(tmp_path)
    write(tmp_path, "scripts/lonely.py", "")
    write(tmp_path, "Autoform/Specs/Orphan.lean", "")
    write(
        tmp_path,
        "scripts/wiring_allowlist.txt",
        "# comment\nscripts/lonely.py  # intentional\nAutoform.Specs.Orphan # root\n",
    )
    assert run(tmp_path).returncode == 0


def test_stale_allowlist_entry_fails(tmp_path):
    tree(tmp_path)
    write(tmp_path, "scripts/wiring_allowlist.txt", "scripts/nothere.py # gone\n")
    r = run(tmp_path)
    assert r.returncode != 0 and "nothere" in r.stdout


def test_directory_script_wired_via_dir_name(tmp_path):
    tree(tmp_path)
    write(tmp_path, "scripts/pkg/mod.py", "")
    assert run(tmp_path).returncode != 0
    write(tmp_path, "scripts/caller.py", "run('tool.py', 'pkg/mod.py')\n")
    assert run(tmp_path).returncode == 0


def test_missing_autoform_dir_is_error(tmp_path):
    r = run(tmp_path)
    assert r.returncode == 2
