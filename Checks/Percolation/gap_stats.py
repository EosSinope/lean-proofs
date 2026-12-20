"""Sample the signed deficit from doubling. Compile gap.c to gap.so first."""

import ctypes as c
from math import sqrt
from pathlib import Path

gap = c.CDLL(str(Path(__file__).with_name("gap.so").resolve())).gap
gap.restype = None


def measure(w, h):
    n = (w + 1) * (h + 1)
    count = 60000000 // n
    out = (c.c_longlong * (4 * (w + 1)))()
    gap(
        w,
        h,
        c.c_ulonglong(1749283 + 31 * w + 291 * h),
        count,
        (c.c_int * n)(),
        (c.c_ubyte * n)(),
        (c.c_ubyte * n)(),
        (c.c_int * (w + 1))(),
        out,
    )
    assert out[1] == 0
    r = 1
    while 2 * r <= w:
        g, b, d, q = out[4 * r : 4 * r + 4]
        assert d == 2 * g - b
        se = sqrt((q * count - d * d) / (count - 1)) / count
        print(
            w,
            h,
            count,
            out[0],
            r,
            g,
            b,
            d,
            q,
            round(d / (2 * r * count), 5),
            round(se / (2 * r), 5),
            sep=",",
            flush=True,
        )
        r *= 2


if __name__ == "__main__":
    print("w,h,trials,wins,r,G_r,G_2r,sum_d,sum_d_squared,mean_D,se_D")
    for h in (16, 32, 64, 128, 256):
        for a in (1, 2, 4):
            measure(h * a, h)
