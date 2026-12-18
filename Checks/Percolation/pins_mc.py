from concurrent.futures import ThreadPoolExecutor
from ctypes import CDLL, POINTER, c_int, c_ubyte, c_ulonglong
from itertools import product
from math import sqrt

from pins import check_pins_directly

lib = CDLL("./pins_mc.so")
I = POINTER(c_int)
B = POINTER(c_ubyte)
lib.simulate.argtypes = [c_int] * 4 + [c_ulonglong, I, B, B, I]
lib.hit.argtypes = [c_int, c_int, B, I, B, c_ubyte]
for w, h in [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2)]:
    n = (w + 1) * (h + 1)
    m = w * (h + 1)
    totals = [0] * (m + 1)
    a = (c_ubyte * n)()
    q = (c_int * n)()
    for pins in product((0, 1, 4), repeat=m):
        a[:m] = pins
        k = pins.count(4)
        for mask in range(1 << ((w - 1) * h)):
            for x in range(1, w):
                for y in range(h):
                    u = x * (h + 1) + y
                    a[u] = (a[u] & 5) | (((mask >> ((x - 1) * h + y)) & 1) << 1)
            totals[k] += lib.hit(w, h, a, q, (c_ubyte * n)(), 1) << k
    assert totals == check_pins_directly(w, h)
print("All pin counts matched by the C search on five grids.", flush=True)


def run(w, h, k, count, j):
    n = (w + 1) * (h + 1)
    hist = (c_int * 8)()
    seed = 0x5CA7A9AC24B10700 ^ (((w << 40) + (h << 20) + j) * 0x5402674AD933E717)
    assert (
        lib.simulate(
            w, h, k, count, seed, (c_int * n)(), (c_ubyte * n)(), (c_ubyte * n)(), hist
        )
        == 0
    )
    return list(hist)


with ThreadPoolExecutor(4) as pool, open("reproduced.txt", "w") as out:
    for h in (8, 16, 32, 64, 128, 256, 512):
        for a in (1, 2):
            w = a * h
            m = w * (h + 1)
            k = round(0.35 * m * h ** (-9 / 16))
            count = max(320, min(12500, int(610000000 / (32 * m))))
            batches = pool.map(
                lambda j, w=w, h=h, k=k, count=count: run(w, h, k, count, j), range(32)
            )
            hist = list(map(sum, zip(*batches)))
            total = count * 32
            assert total == sum(hist)
            print(w, h, m, k, total, *hist, file=out, flush=True)
            probs = [
                sum(hist[x] for x in range(8) if x & (1 << i)) / total for i in range(3)
            ]
            p, b, c = probs
            u, v = b / p, c / p

            def err(grad, hist=hist, total=total):
                return (
                    sqrt(
                        sum(
                            z * sum(g for i, g in enumerate(grad) if x & (1 << i)) ** 2
                            for x, z in enumerate(hist)
                        )
                    )
                    / total
                )

            eu = err([-u / p, 1 / p, 0])
            es = err([(-2 * u * u + v) / p, 2 * u / p, -1 / p])
            print(
                w,
                h,
                k,
                total,
                *(round(t, 5) for t in (k / m, p, u, eu, v, u * u - v, es)),
                flush=True,
            )
