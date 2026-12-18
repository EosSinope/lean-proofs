"""Extremal witnesses for the signed horizontal pivotal count.
Verify the endpoints by explicit edge deletion, independently of the flow proof.
"""


def witness(w, h, maximum):
    if w < 2 or h < 1:
        raise ValueError("use width at least two and positive height")
    edges = set()

    def across(y, left, right):
        for x in range(left, right):
            edges.add(((x, y), (x + 1, y)))

    def rise(x, y):
        edges.add(((x, y), (x, y + 1)))

    if w == 2:
        across(0, 0, w)
        if not maximum:
            across(1, 0, w)
        return edges

    if maximum:
        # Single runs heading right, paired runs heading left.
        k = h // 3
        for i in range(k + 1):
            t = 3 * i
            across(t, 0 if i == 0 else 1, w if i == k else w - 1)
            if i < k:
                rise(w - 1, t)
                across(t + 1, 1, w - 1)
                across(t + 2, 1, w - 1)
                rise(w - 1, t + 1)
                rise(1, t + 1)
                rise(1, t + 2)
    else:
        # Paired runs heading right, single runs heading left.
        k = (h - 1) // 3
        for i in range(k + 1):
            t = 3 * i
            left = 0 if i == 0 else 1
            right = w if i == k else w - 1
            across(t, left, right)
            across(t + 1, left, right)
            if i > 0:
                rise(1, t)
            if i < k:
                rise(w - 1, t)
                rise(w - 1, t + 1)
                across(t + 2, 1, w - 1)
                rise(1, t + 2)
    return edges


def score(w, h, edges):
    adj = {(x, y): set() for x in range(w + 1) for y in range(h + 1)}
    for a, b in edges:
        if sum(abs(i - j) for i, j in zip(a, b)) != 1:
            raise ValueError("invalid edge")
        adj[a].add(b)
        adj[b].add(a)

    def visit():
        todo = [(0, j) for j in range(h + 1)]
        seen = set(todo)
        while todo:
            u = todo.pop()
            if u[0] == w:
                return None
            for v in adj[u]:
                if v not in seen:
                    todo.append(v)
                    seen.add(v)
        return seen

    if visit() is not None:
        raise AssertionError("no crossing")
    total = 0
    for a, b in edges:
        if a[0] == b[0]:
            continue
        adj[a].remove(b)
        adj[b].remove(a)
        reachable = visit()
        adj[a].add(b)
        adj[b].add(a)
        if reachable is not None:
            if (a in reachable) == (b in reachable):
                raise AssertionError("wrong endpoint count")
            total += (b[0] - a[0]) if a in reachable else (a[0] - b[0])
    return total


if __name__ == "__main__":
    count = 0
    for w in range(2, 19):
        for h in range(1, 19):
            low = -(w - 2) * ((h - 1) // 3)
            high = w + (w - 2) * (h // 3)
            for maximum, target in [(False, low), (True, high)]:
                got = score(w, h, witness(w, h, maximum))
                if got != target:
                    raise AssertionError((w, h, maximum, target, got))
                count += 1
    print(f"Checked {count} extremal configurations by edge deletion.")
