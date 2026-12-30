#!/usr/bin/env python3
"""Run a CI job from `.github/workflows/ci.yml` on this machine, inside the capped sandbox.

    scripts/ci_local.py                     # the `build + trust audit` job, every step
    scripts/ci_local.py --list              # the steps, numbered, and what happens to each
    scripts/ci_local.py --only pytest       # steps whose name matches a regex
    scripts/ci_local.py --from 12           # resume from step 12
    scripts/ci_local.py --job joern-gated   # the other job (see the caveat below)

The steps come from the workflow file itself, so this cannot drift from CI. Each `run:`
step runs in its own `scripts/sandbox.sh` container, with the shell GitHub uses
(`bash -eo pipefail`). The containers share one `/tmp`, the Docker volume
`autoform-ci-local-tmp`, so a file one step leaves in `/tmp` is there for the next, as on a
runner; a run starts it empty, and `--from` keeps it. It is a volume rather than a host
directory because file locks, symlinks and permissions on a macOS directory mounted over
`/tmp` do not behave as on Linux. Every step's output goes to `.ci-local/logs/`, and the
run ends with a table of what passed, failed or was skipped.

What differs from GitHub, on purpose:

* `uses:` steps (checkout, setup-python, caches, artifact upload) are skipped: the
  sandbox image already provides what they install.
* Steps that provision the runner (`sudo`, `apt-get`, elan installation, anything that
  writes `$GITHUB_OUTPUT`/`$GITHUB_PATH`) are skipped for the same reason.
* `lake build` is not run as one command first. Lake runs several Lean jobs at once,
  and several heavy spec modules elaborating together need more memory than a laptop
  sandbox has, so each module `Autoform.lean` imports is built in its own container, one
  at a time, and only then the plain `lake build` CI runs, which by then has only the
  top-level `Autoform` module left to build.
* Between steps it checks `pmset -g therm` and stops at the first thermal or performance
  warning, so a long run cannot overheat the machine. It uses 3 CPUs by default
  (`--cpus`).

The `joern-gated` job also uses Go and Node, which the sandbox image does not have, so
the tests that need them will fail or skip there.

Exit status: 0 when no step failed, 1 when one did, 3 when a thermal warning stopped it.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / '.github' / 'workflows' / 'ci.yml'
OUT = ROOT / '.ci-local'
SANDBOX = ROOT / 'scripts' / 'sandbox.sh'
TMP_VOLUME = 'autoform-ci-local-tmp'
PROVISIONING = re.compile(r'\bsudo\b|\bapt-get\b|elan-init|GITHUB_OUTPUT|GITHUB_PATH|GITHUB_ENV')
LAKE_BUILD = re.compile(r'^\s*(taskset\s+-c\s+\S+\s+)?lake build\s*$')


def load_job(name):
    try:
        import yaml
    except ImportError:
        sys.exit('ci_local: needs PyYAML on the host (python3 -m pip install pyyaml)')
    jobs = yaml.safe_load(WORKFLOW.read_text())['jobs']
    if name not in jobs:
        sys.exit(f'ci_local: no job {name!r} in {WORKFLOW.name}; jobs: {", ".join(jobs)}')
    return jobs[name]


def plan(step):
    """('run', script) or ('lake', None) or ('skip', reason)."""
    if 'uses' in step:
        action = step['uses'].split('@')[0]
        why = ('the sandbox mounts this working tree' if action.endswith('/checkout') else
               'the .lake volume persists between runs' if action.endswith('/cache') else
               'files stay in the working tree' if action.endswith('-artifact') else
               'the sandbox image provides it')
        return 'skip', f'GitHub action {action}: {why}'
    script = step.get('run', '')
    if LAKE_BUILD.match(script.strip()):
        return 'lake', None
    if PROVISIONING.search(script):
        return 'skip', 'provisions the runner: the sandbox image provides it'
    return 'run', script


def lake_targets():
    """Every module `Autoform.lean` imports, then the default target itself."""
    return re.findall(r'^import (\S+)', (ROOT / 'Autoform.lean').read_text(), re.M) + ['']


def thermal_warning():
    """The thermal/performance state if macOS reports a warning, else None."""
    try:
        out = subprocess.run(['pmset', '-g', 'therm'], capture_output=True, text=True).stdout
    except FileNotFoundError:
        return None                     # not macOS: nothing to read
    warned = [l for l in out.splitlines() if l.strip() and not l.startswith('Note: No ')]
    return '\n'.join(warned) or None


def sandbox(cmd, log, env, timeout):
    """Run `cmd` (a bash script) in the sandbox, appending its output to `log`."""
    with open(log, 'a') as fh:
        fh.write(f'$ {cmd}\n')
        fh.flush()
        try:
            proc = subprocess.run([str(SANDBOX), 'bash', '--noprofile', '--norc', '-eo', 'pipefail', '-c', cmd],
                                  cwd=ROOT, env=env, stdout=fh, stderr=subprocess.STDOUT, timeout=timeout)
            return proc.returncode
        except subprocess.TimeoutExpired:
            fh.write(f'\nci_local: timed out after {timeout}s\n')
            return 124


def slug(text):
    return re.sub(r'[^a-z0-9]+', '-', text.lower()).strip('-')[:50]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--job', default='build-and-audit', help='job id in ci.yml (default build-and-audit)')
    ap.add_argument('--list', action='store_true', help='list the steps and what will happen to each')
    ap.add_argument('--only', help='run only steps whose name matches this regex')
    ap.add_argument('--from', dest='start', type=int, default=1, help='first step number to run')
    ap.add_argument('--cpus', type=int, default=3, help='CPUs for the sandbox (default 3)')
    ap.add_argument('--fail-fast', action='store_true', help='stop at the first failing step, as CI does')
    ap.add_argument('--no-heat-check', action='store_true', help='do not stop on a thermal warning')
    args = ap.parse_args()

    job = load_job(args.job)
    steps = job['steps']
    targets = lake_targets()
    only = re.compile(args.only, re.I) if args.only else None

    if args.list:
        for i, step in enumerate(steps, 1):
            kind, detail = plan(step)
            name = step.get('name') or step.get('uses', '?')
            what = {'run': 'run', 'lake': f'lake build, {len(targets) - 1} modules one at a time, then the default target',
                    'skip': f'skip ({detail})'}[kind]
            print(f'{i:3}  {name}\n       {what}')
        return 0

    logs = OUT / 'logs'
    logs.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, AUTOFORM_SANDBOX_CPUS=str(args.cpus), AUTOFORM_SANDBOX_TMP=TMP_VOLUME)
    if args.start == 1 and not args.only:    # a fresh run starts from an empty /tmp, as a runner does
        subprocess.run(['docker', 'volume', 'rm', '-f', TMP_VOLUME], capture_output=True)
    timeout = int(job.get('timeout-minutes', 360)) * 60
    results = []
    print(f'ci_local: job {args.job}, {len(steps)} steps, {args.cpus} CPUs, logs in {logs.relative_to(ROOT)}/')

    for i, step in enumerate(steps, 1):
        name = step.get('name') or step.get('uses', '?')
        if i < args.start or (only and not only.search(name)):
            continue
        kind, detail = plan(step)
        if kind == 'skip':
            results.append((i, name, 'SKIP', detail))
            continue
        if not args.no_heat_check:
            warm = thermal_warning()
            if warm:
                print(f'ci_local: stopping before step {i}: macOS reports\n{warm}', file=sys.stderr)
                results.append((i, name, 'STOP', 'thermal warning'))
                summarize(results)
                return 3
        log = logs / f'{i:02d}-{slug(name)}.log'
        log.write_text('')
        print(f'[{i:2}] {name} ...', end='', flush=True)
        started = time.time()
        if kind == 'lake':
            failed = []
            for target in targets:
                if not args.no_heat_check and thermal_warning():
                    failed.append(f'{target} (not built: thermal warning)')
                    break
                if sandbox(f'lake build {target}'.strip(), log, env, timeout) != 0:
                    failed.append(target or 'the default target')
            status = 'FAIL' if failed else 'PASS'
            detail = ('failed: ' + ', '.join(failed)) if failed else f'{len(targets) - 1} modules and the default target built'
        else:
            code = sandbox(detail, log, env, timeout)
            status = 'PASS' if code == 0 else 'FAIL'
            detail = '' if code == 0 else f'exit {code}'
        took = time.time() - started
        print(f' {status} ({took:.0f}s){"  " + detail if detail else ""}')
        results.append((i, name, status, f'{detail}  [{log.relative_to(ROOT)}]'.strip()))
        if status == 'FAIL' and args.fail_fast:
            break

    summarize(results)
    return 1 if any(r[2] == 'FAIL' for r in results) else 0


def summarize(results):
    lines = ['', f'{"step":>4}  {"result":6}  name']
    for i, name, status, detail in results:
        lines.append(f'{i:4}  {status:6}  {name}')
        if detail and status != 'PASS':
            lines.append(f'{"":14}{detail}')
    counts = {s: sum(1 for r in results if r[2] == s) for s in ('PASS', 'FAIL', 'SKIP', 'STOP')}
    lines.append('')
    lines.append(', '.join(f'{n} {s.lower()}' for s, n in counts.items() if n))
    text = '\n'.join(lines)
    print(text)
    OUT.mkdir(exist_ok=True)
    (OUT / 'summary.txt').write_text(text + '\n')


if __name__ == '__main__':
    sys.exit(main())
