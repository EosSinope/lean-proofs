"""Plot the two 8-by-8 examples, coloring the horizontal pivotals."""

from pathlib import Path

from extrema import score, witness


def figure():
    parts = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 820 440" width="820" height="440" role="img">',
        "<title>Horizontal scores on two 8 by 8 crossings</title>",
        "<desc>The left grid has twelve indispensable edges directed left. The right grid has twenty directed right. Gray segments are other open bonds.</desc>",
        '<rect width="820" height="440" fill="#ffffff"/>',
        '<g font-family="Helvetica,Arial,sans-serif" stroke-linecap="round" stroke-linejoin="round">',
    ]
    for pos in [False, True]:
        x0 = 64 + 408 * pos
        e = witness(8, 8, pos)
        val = score(8, 8, e)
        hue = "#b43616" if val < 0 else "#0356b6"
        label = "Minimum   −12" if val == -12 else "Maximum   +20"
        parts.append(
            f'<text x="{x0}" y="42" font-size="24" fill="{hue}" font-weight="600">{label}</text>'
        )

        def point(pair, x0=x0):
            return x0 + 36 * pair[0], 374 - 36 * pair[1]

        for x in [x0, x0 + 288]:
            parts.append(
                f'<rect x="{x - 9}" y="76" width="18" height="308" rx="8" fill="#edf1f6"/>'
            )
        for a, b in sorted(e):
            x, y = point(a)
            u, v = point(b)
            active = a[1] == b[1] and a[1] % 3 == (0 if pos else 2)
            color = hue if active else "#8795a7"
            stroke = 4 if active else 2.4
            parts.append(
                f'<path d="M{x} {y}L{u} {v}" stroke="{color}" stroke-width="{stroke}"/>'
            )
            if active:
                d = 1 if pos else -1
                parts.append(
                    f'<path d="M{x + 18 - 5 * d} {y - 5}l{7 * d} 5 {-7 * d} 5" fill="none" stroke="{hue}" stroke-width="3"/>'
                )
        for i in range(9):
            for j in range(9):
                x, y = point((i, j))
                on = any((i, j) in edge for edge in e)
                c = "#293849" if on else "#cad3dd"
                parts.append(
                    f'<circle cx="{x}" cy="{y}" r="{3.4 if on else 2}" fill="{c}"/>'
                )
        for x, txt in [(x0, "Left"), (x0 + 288, "Right")]:
            parts.append(
                f'<text x="{x}" y="414" text-anchor="middle" fill="#526274" font-size="16">{txt}</text>'
            )
    return "\n".join(parts + ["</g>", "</svg>", ""])


if __name__ == "__main__":
    path = Path(__file__).resolve().parents[2] / "Proofs/Percolation/extrema.svg"
    path.write_text(figure(), encoding="utf-8")
