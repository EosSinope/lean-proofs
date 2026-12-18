"""Cross-check a compiled contact counter against the exact transfer method.
Use --repeat to reproduce all records in measurements.csv."""

import argparse
import csv
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from ctypes import CDLL, POINTER, c_int, c_longlong, c_ubyte, c_ulonglong
from math import sqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from transfer import transfer

HERE = Path(__file__).resolve().parent


def build(folder):
    library = Path(folder) / "sampler.so"
    subprocess.run(
        [
            os.environ.get("CC", "cc"),
            "-nostdlib",
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fPIC",
            "-shared",
            str(HERE / "sample.c"),
            "-o",
            str(library),
        ],
        check=True,
    )
    run = CDLL(str(library)).sample
    run.restype = None
    run.argtypes = [
        c_int,
        c_int,
        c_ulonglong,
        c_int,
        c_int,
        POINTER(c_int),
        POINTER(c_ubyte),
        POINTER(c_ubyte),
        POINTER(c_longlong),
    ]
    return run


def sample(run, w, h, n, j, ex=False):
    if not (1 <= w <= 1024 and 0 <= h <= 512 and 1 <= n <= 1000000 and 0 <= j < 32):
        raise ValueError("outside supported sample range")
    size = (w + 1) * (h + 1)
    out = (c_longlong * 6)()
    seed = 0x70D4E239115F9AE5 ^ ((w << 40) + (h << 20) + j) * 0x472962DAD8E3CC6B
    run(
        w,
        h,
        seed,
        n,
        int(ex),
        (c_int * size)(),
        (c_ubyte * size)(),
        (c_ubyte * size)(),
        out,
    )
    return list(out)


def check(run, repeat):
    for w, h in [(1, 0), (1, 1), (3, 2), (2, 3), (3, 3), (4, 2)]:
        c, p, q = sample(run, w, h, 1 << (w * (h + 1) + (w - 1) * h), 0, True)[:3]
        if (w, c, p, q) != list(transfer(h, w))[-1]:
            raise AssertionError((w, h))
    print("All six exhaustive contact checks passed.")
    with (HERE / "measurements.csv").open() as f, ThreadPoolExecutor(4) as pool:
        for record in csv.DictReader(f):
            w, h, n, a, p, q, ss, tt, bad = map(int, record.values())
            if repeat:
                if n % 32:
                    raise ValueError("incomplete batch")
                batches = pool.map(
                    lambda j, w=w, h=h, n=n: sample(run, w, h, n // 32, j), range(32)
                )
                if list(map(sum, zip(*batches))) != [a, p, q, ss, tt, bad]:
                    raise AssertionError(f"mismatch at {w} x {h}")
            ratio = (p - q) / a
            # Delta method. A crossing and a nonzero contact score cannot coexist.
            se = sqrt(ss + ratio**2 * a) / a
            print(
                f"{w:4d} x {h:3d}   {ratio:.5f}   SE {se:.5f}   scaled {ratio / h ** (9 / 16):.5f}",
                flush=True,
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repeat", action="store_true", help="Repeat all 32 batches per rectangle."
    )
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        check(build(work), args.repeat)
