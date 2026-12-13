#!/usr/bin/env python3
"""Run a low-priority, resource-monitored Lake build on Linux."""

import argparse
import fcntl
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time

from prepare import ROOT, dependencies, linked_checkout

GIB = 1 << 30
BUILD = ROOT / ".lake" / "build"


def available():
    with open("/proc/meminfo") as info:
        free = next(row for row in info if row.startswith("MemAvailable:"))
    return int(free.split()[1]) * 1024, shutil.disk_usage(ROOT).free


def footprint(group):
    """Approximate private memory, counting swap but excluding file-backed imports."""
    total = 0
    for pid in Path("/proc").iterdir():
        if not pid.name.isdigit():
            continue
        try:
            stat = (pid / "stat").read_text().rsplit(")", 1)[1].split()
            if int(stat[2]) != group:
                continue
            for row in (pid / "status").read_text().splitlines():
                if row.startswith(("RssAnon:", "VmSwap:")):
                    total += int(row.split()[1]) * 1024
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    return total


def trim_setup():
    """Drop transient compiler invocation data only after the matching trace exists."""
    ir = BUILD / "ir" / "OAI"
    out = BUILD / "lib" / "lean" / "OAI"
    for path in ir.rglob("*.setup.json"):
        stem = str(path.relative_to(ir)).removesuffix(".setup.json")
        trace = out / (stem + ".trace")
        try:
            if trace.stat().st_mtime_ns >= path.stat().st_mtime_ns:
                path.unlink()
        except FileNotFoundError:
            continue


def check_limits(args, used):
    mem, disk = available()
    if (mem < args.reserve_memory * GIB or disk < args.reserve_disk * GIB
            or used > args.memory * GIB):
        raise SystemExit(f"Resource limit reached. Build uses {used/GIB:.2f} GiB. "
                         f"Available memory {mem/GIB:.2f} GiB, disk {disk/GIB:.2f} GiB.")


def stop_build(proc):
    """Stop the whole build, including workers that outlive Lake."""
    try:
        os.killpg(proc.pid, signal.SIGTERM)
        deadline = time.monotonic() + 6
        while time.monotonic() < deadline:
            proc.poll()  # reap the leader even if there are surviving workers
            os.killpg(proc.pid, 0)
            time.sleep(0.1)
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    finally:
        proc.wait()


def run(args):
    repo = linked_checkout()
    os.nice(10)
    cpus = sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0, set(cpus[:args.jobs]))
    os.environ["LEAN_NUM_THREADS"] = str(min(len(cpus), args.jobs))
    os.environ.setdefault("MIMALLOC_ALLOW_THP", "0")
    os.environ.setdefault("MIMALLOC_EAGER_COMMIT", "0")
    dependencies(repo, args.modules)
    if args.trim_setup:
        trim_setup()
    check_limits(args, 0)
    cmd = ["lake", "build", *[f"+{m}:olean" for m in args.modules]]
    proc = subprocess.Popen(cmd, cwd=ROOT, start_new_session=True)
    try:
        next_report = 0
        while proc.poll() is None:
            used = footprint(proc.pid)
            check_limits(args, used)
            if time.monotonic() >= next_report:
                mem, disk = available()
                print(f"Build {used/GIB:.2f} GiB, available {mem/GIB:.2f} GiB, "
                      f"disk {disk/GIB:.2f} GiB", file=sys.stderr, flush=True)
                if args.trim_setup:
                    trim_setup()
                next_report = time.monotonic() + 30
            time.sleep(1)
    finally:
        if proc.poll() != 0:
            stop_build(proc)
        if args.trim_setup:
            trim_setup()
    return proc.returncode


def interrupted(_signum, _frame):
    raise KeyboardInterrupt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", default=["Tate"])
    parser.add_argument("--jobs", type=int, default=1, help="CPU and thread limit")
    parser.add_argument("--memory", type=int, default=8, help="private memory budget in GiB")
    parser.add_argument("--reserve-memory", type=int, default=4, help="free memory floor in GiB")
    parser.add_argument("--reserve-disk", type=int, default=4, help="free disk floor in GiB")
    parser.add_argument("--trim-setup", action="store_true",
                        help="remove completed OAI compiler setup JSON from the build cache")
    args = parser.parse_args()
    if min(args.jobs, args.memory, args.reserve_disk, args.reserve_memory) < 1:
        parser.error("all limits must be positive")
    signal.signal(signal.SIGTERM, interrupted)
    (ROOT / ".lake").mkdir(exist_ok=True)
    with (ROOT / ".lake" / "tate-build.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("Another build is using this cache")
        return run(args)


if __name__ == "__main__":
    sys.exit(main())
