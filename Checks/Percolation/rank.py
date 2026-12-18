"""Paired uniform-rank orientation experiment. Run in Checks/Percolation."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from ctypes import CDLL, POINTER, c_int, c_ubyte, c_ulonglong
from fractions import Fraction
from functools import partial
from math import comb, sqrt
from pathlib import Path

from pins import series
from transfer import transfer


def exact_counts(lib):
    for w, h in [(1, 1), (3, 1), (2, 2), (3, 2), (2, 3), (4, 2)]:
        m = w * (h + 1)
        n = m + (w - 1) * h
        q = (c_int * m)()
        a = (c_ubyte * m)()
        by_rank = [0] * (m + 1)
        for mask in range(1 << n):
            for i in range(m):
                a[i] = (mask >> i) & 1
            for i in range((w - 1) * h):
                a[(i // h + 1) * (h + 1) + i % h] |= ((mask >> (m + i)) & 1) << 1
            r = (mask & ((1 << m) - 1)).bit_count()
            by_rank[r] += lib.reach(w, h, a, q, (c_ubyte * m)(), 1)
        assert by_rank == list(series(w, h))[-1]
    print(
        "C crossings match the transfer at every rank on six small grids.", flush=True
    )


def transform_checks(full):
    num = 0
    for h in range(1, 8 if full else 6):
        end = 4 * h + 3 if h <= 5 else 2 * h
        reference = list(transfer(h, 2 * h + 1)) if h <= 5 else []
        for w, row in enumerate(series(end, h), 1):
            m = w * (h + 1)
            den = sum(row)
            weights = [comb(m, r) for r in range(m + 1)]
            for r in range(m):
                assert row[r] * weights[r + 1] <= row[r + 1] * weights[r]
            for r in range(1, m):
                assert row[r] ** 2 * r * (m - r) >= row[r - 1] * row[r + 1] * (
                    r + 1
                ) * (m - r + 1)
            if w == h + 1:
                assert all(
                    row[r] + row[m - r] == weights[r] << ((w - 1) * h)
                    for r in range(m + 1)
                )
            if w <= len(reference):
                _, c, u, v = reference[w - 1]
                assert (
                    den == c
                    and sum((2 * r - m) * x for r, x in enumerate(row)) == u - v
                )
            # The score is a conditional ratio, relative to fair crossing.
            pairs = []
            for i in range(m + 1):
                z = 2 * i - m
                score = Fraction(
                    z * (row[i] - row[m - i]) * (1 << m), 2 * weights[i] * den
                )
                assert score >= 0
                if z and w >= h:
                    assert score > 0
                pairs.append(score)
            mean = sum(s * c for s, c in zip(pairs, weights)) / (1 << m)
            assert mean == Fraction(
                sum((2 * i - m) * a for i, a in enumerate(row)), den
            )
            band = [
                pairs[i] for i in range(m + 1) if m <= 4 * (2 * i - m) ** 2 <= 36 * m
            ]
            assert min(band) / 5 <= mean
            if w in [h, 2 * h]:
                print(
                    "band minimum, mean",
                    w,
                    h,
                    round(float(min(band)), 6),
                    round(float(mean), 6),
                    flush=True,
                )
            if w in [h, h + 1, 2 * h]:
                r = next(
                    (
                        r
                        for r, z in enumerate(row)
                        if 5 * (z << m) >= 6 * weights[r] * den
                    ),
                    None,
                )
                print("first 20% gain", w, h, r, m, flush=True)
            num += 1
    print("Exact rank checks passed on", num, "rectangles.", flush=True)


def simulate(lib, w, h, gap, count, j):
    m = w * (h + 1)
    hist = (c_int * 16)()
    seed = 0xE2B9D2C51A07F413 ^ (((w << 40) + (h << 20) + j) * 0x60F4F30C9ACA3837)
    rc = lib.measure(
        w, h, gap, count, seed, (c_int * m)(), (c_ubyte * m)(), (c_ubyte * m)(), hist
    )
    if rc != 0:
        raise ValueError("invalid trial size")
    return list(hist)


def describe(w, h, gap, total, hist):
    assert len(hist) == 16 and sum(hist) == total
    m = w * (h + 1)
    assert gap == round(sqrt(m) / 2)
    p = [sum(hist[x] for x in range(16) if x & (1 << i)) / total for i in range(4)]
    score = gap * (p[3] - p[1]) / p[0]
    se = (
        sqrt(
            sum(
                z
                * (
                    gap * (int(bool(x & 8)) - int(bool(x & 2)))
                    - score * int(bool(x & 1))
                )
                ** 2
                for x, z in enumerate(hist)
            )
        )
        / total
        / p[0]
    )
    losses = sum(hist[x] for x in range(16) if x & 4 and not x & 8) / total
    print(
        f"{w} {h} {total} {m // 2 + gap} {gap / m:.6f}",
        *(f"{v:.6f}" for v in [*p, score, se, losses]),
        flush=True,
    )


def run(lib):
    with ThreadPoolExecutor(4) as pool, open("rank_repeat.txt", "w") as out:
        for h in (8, 16, 32, 64, 128, 256, 512):
            for a in (1, 2):
                w = a * h
                m = w * (h + 1)
                gap = round(sqrt(m) / 2)
                count = max(320, min(6250, int(370000000 / (32 * m))))
                batches = pool.map(partial(simulate, lib, w, h, gap, count), range(32))
                hist = list(map(sum, zip(*batches)))
                total = 32 * count
                print(w, h, gap, total, *hist, file=out, flush=True)
                describe(w, h, gap, total, hist)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--simulate", action="store_true")
    parser.add_argument("--exact", action="store_true")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    if args.exact or args.full:
        transform_checks(args.full)
    elif args.simulate:
        lib = CDLL("./rank.so")
        I = POINTER(c_int)
        B = POINTER(c_ubyte)
        lib.reach.argtypes = [c_int, c_int, B, I, B, c_ubyte]
        lib.measure.argtypes = [c_int] * 4 + [c_ulonglong, I, B, B, I]
        exact_counts(lib)
        run(lib)
    else:
        for line in Path("rank_samples.txt").read_text().splitlines():
            w, h, gap, n, *counts = map(int, line.split())
            describe(w, h, gap, n, counts)
