"""Recalculate the table from the paired histograms, without a compiler."""

from math import sqrt
from pathlib import Path


def summary():
    lines = [
        "| Grid | Trials | East pins | Density | Ordinary | Pinned | Ratio ± SE | Doubling gap ± SE |",
        "|:----|----:|----:|----:|----:|----:|----:|----:|",
    ]
    for row in Path(__file__).with_name("pin_stats.txt").read_text().splitlines():
        w, h, m, k, total, *hist = map(int, row.split())
        assert len(hist) == 8 and sum(hist) == total and m == w * (h + 1)
        assert k == round(0.35 * m * h ** (-9 / 16)) and 2 * k <= m
        p, b, c = [
            sum(hist[x] for x in range(8) if x & (1 << j)) / total for j in range(3)
        ]
        ratio, twice = b / p, c / p

        def se(gradient, hist=hist, total=total):
            return (
                sqrt(
                    sum(
                        z * sum(g for i, g in enumerate(gradient) if x & (1 << i)) ** 2
                        for x, z in enumerate(hist)
                    )
                )
                / total
            )

        er = se([-ratio / p, 1 / p, 0])
        eg = se([(-2 * ratio * ratio + twice) / p, 2 * ratio / p, -1 / p])
        lines.append(
            f"| {w} × {h} | {total:,} | {k:,} | {k / m:.2%} | {p:.2%} | {b:.2%} | {ratio:.3f} ± {er:.3f} | {ratio**2 - twice:.3f} ± {eg:.3f} |"
        )
    assert len(lines) == 16
    return "\n".join(lines)


if __name__ == "__main__":
    print(summary())
