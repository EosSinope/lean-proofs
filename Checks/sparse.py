"""Exhaustive integer checks for sparse bases, with no bound on exponent gaps."""
import argparse
import sys
from concurrent.futures import ProcessPoolExecutor

EXPECTED = {
    "positive": (9, 378, 25_560, 2_044_818, 165_374_532),
    "signed": (9, 756, 102_564, 16_168_932),
}


def enumerate_unit(task):
    mode, unit = task
    signed = mode == "signed"
    depth = len(EXPECTED[mode])
    counts = [0] * depth
    digits = tuple(range(1, 10)) + (tuple(range(-9, 0)) if signed else ())
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(100_000)

    def visit(x, width, level):
        counts[level] += 1
        final = level == depth - 1
        z = -1
        if abs(x) >= 100:
            # At least 81 digits. Every one of these 80 digits is significant.
            suffix = str(pow(x, 40, 10**80)).zfill(80)
            if final and "0" in suffix:
                return
            z = suffix[::-1].find("0")
        if z < 0:
            power = str(x**40)
            z = (power[::-1] + "0").index("0")
            if z == len(power) and abs(x) != 1:
                raise ArithmeticError(f"Zero-free power at {x}")
        if not final:
            # Every completion at a higher position preserves digit z. In the
            # signed case one extra position allows for cancellation across it.
            end = max(width, z) if signed else z
            for j in range(width, end + 1):
                scale = 10**j
                for d in digits:
                    visit(x + d * scale, j + 1, level + 1)

    visit(unit, 1, 0)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--mode", choices=["signed", "positive", "both"], default="both")
    args = parser.parse_args()
    modes = ["signed", "positive"] if args.mode == "both" else [args.mode]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for mode in modes:
            rows = pool.map(enumerate_unit, [(mode, u) for u in range(1, 10)])
            totals = tuple(map(sum, zip(*rows)))
            if totals != EXPECTED[mode]:
                raise ArithmeticError(f"Traversal mismatch for {mode}: {totals}")
            print(mode, totals, "passed", flush=True)


if __name__ == "__main__":
    main()
