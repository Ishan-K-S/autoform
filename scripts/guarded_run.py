#!/usr/bin/env python3
"""Run a command in the capped sandbox while a watchdog guards the host (macOS).

    scripts/guarded_run.py [--root DIR] [--minutes N] -- CMD ...

Every few seconds it reads thermal pressure, battery temperature and charge, free memory,
free disk and a fixed CPU micro-benchmark (how slow the Mac feels). Then it acts:

    SLOW   cut the container to 1 CPU
    PAUSE  freeze the container; resume after 60 calm seconds
    KILL   remove the container

A sensor that cannot be read counts as PAUSE. Stop by hand with either of:
    touch /tmp/autoform-guard.stop
    docker kill autoform-guarded
--fake FILE overrides readings from a JSON file, to rehearse the actions.
"""
import argparse, json, os, re, shutil, signal, subprocess, sys, time

NAME = 'autoform-guarded'
STOP = '/tmp/autoform-guard.stop'
OK, SLOW, PAUSE, KILL = range(4)
LABEL = ('ok', 'SLOW', 'PAUSE', 'KILL')
# reading: (slow, pause, kill); True = higher is worse
LIMITS = {
    'thermal':   ((1, 2, 3), True),       # macOS thermal pressure level
    'batt_c':    ((37, 40, 43), True),
    'mem_free':  ((20, 12, 7), False),    # percent
    'disk_gb':   ((6, 4, 3), False),
    'battery':   ((40, 30, 20), False),   # percent, only when unplugged
    'lag':       ((2.0, 3.5, 6.0), True), # benchmark time / idle time
}
CPUS_FULL, CPUS_SLOW = '3', '1'
# --careful: act earlier, for long runs.
CAREFUL = {
    'batt_c':   ((36, 39, 42), True),
    'mem_free': ((25, 15, 9), False),
    'battery':  ((50, 40, 30), False),
    'lag':      ((1.8, 3.0, 5.0), True),
}


def sh(*cmd):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=20).stdout


def bench():
    best = 1e9
    for _ in range(3):
        start = time.perf_counter()
        sum(i * i for i in range(200_000))
        best = min(best, time.perf_counter() - start)
    return best


def readings(baseline, fake):
    out = {}
    def put(key, read):
        try:
            out[key] = read()
        except Exception:
            out[key] = None
    batt = ''
    try:
        batt = sh('ioreg', '-rn', 'AppleSmartBattery')
    except Exception:
        pass
    field = lambda k: re.search(rf'"{k}" = (\w+)', batt).group(1)
    put('thermal', lambda: int(sh('notifyutil', '-g', 'com.apple.system.thermalpressurelevel').split()[-1]))
    put('batt_c', lambda: int(field('Temperature')) / 100)
    put('mem_free', lambda: int(re.search(r'free percentage: (\d+)', sh('memory_pressure', '-Q')).group(1)))
    put('disk_gb', lambda: round(shutil.disk_usage('/System/Volumes/Data').free / 1e9, 1))
    put('battery', lambda: 100 if field('ExternalConnected') == 'Yes' else int(field('CurrentCapacity')))
    put('lag', lambda: round(bench() / baseline, 2))
    out['load'] = round(os.getloadavg()[0], 1)
    if fake and os.path.exists(fake):
        try:
            out.update(json.load(open(fake)))
        except ValueError:
            pass
    return out


def judge(r):
    level, why = OK, []
    for key, (marks, higher) in LIMITS.items():
        value = r.get(key)
        if value is None:
            mine = PAUSE
        else:
            mine = sum((value >= m) if higher else (value <= m) for m in marks)
        if mine:
            why.append(f'{key}={value}')
        level = max(level, mine)
    if os.path.exists(STOP):
        level, why = KILL, ['stop file']
    return level, why


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--minutes', type=float, default=30)
    ap.add_argument('--memory', default='5g')
    ap.add_argument('--fake')
    ap.add_argument('--careful', action='store_true', help='tighter limits and 2 CPUs')
    ap.add_argument('cmd', nargs=argparse.REMAINDER)
    args = ap.parse_args()
    cmd = args.cmd[1:] if args.cmd[:1] == ['--'] else args.cmd
    if not cmd:
        ap.error('nothing to run')
    global CPUS_FULL
    if args.careful:
        LIMITS.update(CAREFUL)
        CPUS_FULL = '2'
    if os.path.exists(STOP):
        os.remove(STOP)

    baseline = min(bench() for _ in range(5))
    first = readings(baseline, args.fake)
    level, why = judge(first)
    print(f'guard: start {first}', flush=True)
    if level >= PAUSE:
        print(f'guard: refusing to start: {why}', flush=True)
        return 3

    env = dict(os.environ, AUTOFORM_SANDBOX_NAME=NAME, AUTOFORM_SANDBOX_MEM=args.memory,
               AUTOFORM_SANDBOX_CPUS=CPUS_FULL)
    subprocess.run(['docker', 'rm', '-f', NAME], capture_output=True)
    proc = subprocess.Popen([os.path.join(args.root, 'scripts/sandbox.sh'), *cmd], env=env,
                            stdin=subprocess.DEVNULL)

    def kill(reason):
        print(f'guard: KILL ({reason})', flush=True)
        subprocess.run(['docker', 'rm', '-f', NAME], capture_output=True)
        proc.terminate()
        proc.wait(timeout=30)

    def interrupted(*_):
        kill('interrupted')
        sys.exit(130)
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, interrupted)

    state, calm_since, paused_since, beat, peak = OK, None, None, 0.0, {}
    start = time.time()
    try:
        while proc.poll() is None:
            r = readings(baseline, args.fake)
            level, why = judge(r)
            now = time.time()
            for key in ('thermal', 'batt_c', 'load', 'lag'):
                if r.get(key) is not None:
                    peak[key] = max(peak.get(key, 0), r[key])
            if now - start > args.minutes * 60:
                level, why = KILL, ['time limit']
            if paused_since and now - paused_since > 600:
                level, why = KILL, ['paused for 10 minutes']
            if level == KILL:
                kill(', '.join(why))
                return 4
            if level > state:
                if level == SLOW:
                    subprocess.run(['docker', 'update', '--cpus', CPUS_SLOW, NAME], capture_output=True)
                if level == PAUSE:
                    subprocess.run(['docker', 'pause', NAME], capture_output=True)
                    paused_since = now
                print(f'guard: {LABEL[level]} ({", ".join(why)})', flush=True)
                state, calm_since = level, None
            elif level < state:
                calm_since = calm_since or now
                if now - calm_since >= 60:
                    if state == PAUSE:
                        subprocess.run(['docker', 'unpause', NAME], capture_output=True)
                        paused_since = None
                    subprocess.run(['docker', 'update', '--cpus', CPUS_FULL if level == OK else CPUS_SLOW, NAME],
                                   capture_output=True)
                    print(f'guard: recovered to {LABEL[level]}', flush=True)
                    state, calm_since = level, None
            else:
                calm_since = None
            if now - beat >= 30:
                beat = now
                stats = sh('docker', 'stats', '--no-stream', '--format', '{{.CPUPerc}} {{.MemUsage}}', NAME).strip()
                print(f'guard: t={int(now - start)}s {LABEL[state]} {r} container[{stats}]', flush=True)
            time.sleep(3)
    finally:
        if proc.poll() is None:
            kill('watchdog exiting')
    print(f'guard: finished exit={proc.returncode} seconds={int(time.time() - start)} peak={peak}', flush=True)
    return proc.returncode


if __name__ == '__main__':
    sys.exit(main())
