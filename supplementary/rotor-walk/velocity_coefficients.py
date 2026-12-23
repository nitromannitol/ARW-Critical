"""Finite calculation for the high-dimensional rotor velocity.

Run with Python 3.10 or later. Uses only the standard library and integers.
Labels i and -i denote opposite directions on abstract axis i.
An arrow (i,j) says that the cyclic successor of i is j.
"""
from collections import Counter
from functools import lru_cache
from itertools import chain

G = 5
LIMIT = G * (G + 1)


def sign(i):
    return 1 if i > 0 else -1


def span(h, t):
    # Cut numbers h+1 through t are stored at bit positions h through t-1.
    return (1 << t) - (1 << h)


def weight(free, required):
    # Inclusion-exclusion over intervals missed by the cuts.
    if not required:
        return int(not free)
    j = required[-1]
    return weight(free, required[:-1]) - weight(free & ~j, required[:-1])


def enumerate_terms():
    """Produce the signed connected words with at least one forced step."""
    # Positions are encoded in base 100. No coordinate difference can
    # reach 100 during the search, so equality is exact.
    position = [0]
    steps = []
    successor = {}

    def search(b, groups, counts, positive, required):
        # groups[i-1] labels the component of axis i.
        # counts[u] counts its base steps. Keys are current component labels.
        t = len(steps)
        a = len(groups)
        g = b - len(counts)
        single = sum(v == 1 for v in counts.values())
        if g + single > G or b > 2*G - 1:
            return
        h = next((j for j in range(t - 2, -1, -2)
                  if position[j] == position[t]), None)
        if h is not None and t > b and single == 0:
            covered = positive | span(h, t)
            w = weight(span(0, t) & ~covered, required)
            if w:
                yield g, t, w, b, a, steps[h], tuple(successor.items())
        if t == LIMIT:
            return

        def extend(v, base, gp, ct, pos, req):
            steps.append(v)
            position.append(position[-1] + sign(v)*100**(abs(v)-1))
            yield from search(base, gp, ct, pos, req)
            position.pop()
            steps.pop()

        # First occurrence on an axis fixes its orientation.
        choices = list(chain(range(-a, 0), range(1, a+2)))
        if b < 2*G - 1:
            req = required if h is None else required + (span(h, t),)
            if not req or req[-1] & ~positive:
                for v in choices:
                    gp, ct = groups, counts.copy()
                    if v == a+1:
                        gp = groups + (a+1,)
                        ct[a+1] = 0
                    ct[gp[abs(v)-1]] += 1
                    yield from extend(v, b+1, gp, ct, positive, req)

        if h is None:
            return
        pos = positive | span(h, t)
        if any(not (j & ~pos) for j in required):
            return
        u = steps[h]
        r = groups[abs(u)-1]
        assert counts[r] >= 2
        if u in successor:
            yield from extend(successor[u], b, groups, counts, pos, required)
            return
        for v in choices:
            if v in successor.values():
                continue
            z = v
            while z in successor:
                z = successor[z]
            if z == u:  # a short directed cycle
                continue
            gp, ct = groups, counts.copy()
            if v == a+1:
                gp = groups + (r,)
            else:
                s = groups[abs(v)-1]
                if s != r:
                    gp = tuple(r if i == s else i for i in groups)
                    ct[r] += ct.pop(s)
            successor[u] = v
            yield from extend(v, b, gp, ct, pos, required)
            del successor[u]

    yield from search(0, (), {}, 0, ())


@lru_cache(None)
def partitions(a):
    """Signed partitions and their Moebius coefficients."""
    if a == 1:
        return [((1,), 1)]
    result = []
    for labels, w in partitions(a-1):
        m = max(map(abs, labels))
        result.append((labels + (m+1,), w))
        for i in range(1, m+1):
            size = sum(abs(v) == i for v in labels)
            for u in (i, -i):
                result.append((labels + (u,), -size*w))
    return result


def rename(root, edges):
    """Canonical ordering for a connected component with a chosen root."""
    forward = dict(edges)
    backward = {j: i for i, j in edges}
    order = [root]
    labels = {root: 1, -root: -1}
    output = []
    for u in order:
        for x in (u, -u):
            for mapping in (forward, backward):
                if x in mapping:
                    y = mapping[x]
                    if y not in labels:
                        order.append(y)
                        labels[y], labels[-y] = len(order), -len(order)
                    if mapping is forward:
                        output.append((labels[x], labels[y]))
    return tuple(output), set(labels)


def quotient(n, root, edges):
    """Allow arbitrary coincidences. Return the root graph and other graphs."""
    nodes = set(range(1, n+1))
    while True:
        # Identify images of equal inputs, and inputs of equal images.
        clash = next(((j, k) for links in (edges, [(v, u) for u, v in edges])
                      for i, j in links for l, k in links if l == i and j != k),
                     None)
        if clash is None:
            break
        j, k = clash
        if j == -k:
            return None

        def replace(x):
            return j if x == k else -j if x == -k else x

        nodes.remove(abs(k))
        root = replace(root)
        edges = {(replace(i), replace(l)) for i, l in edges}

    forward = dict(edges)
    for i in forward:
        v = i
        for _ in range(len(forward)):
            v = forward.get(v)
        if v in forward:
            return None

    # A non-root vertex of degree one is uniquely determined.
    while True:
        degrees = Counter(abs(v) for edge in edges for v in edge)
        leaf = next((v for v in nodes if v != abs(root) and degrees[v] == 1),
                    None)
        if leaf is None:
            break
        nodes.remove(leaf)
        edges = {(i, j) for i, j in edges if leaf not in (abs(i), abs(j))}

    graph, used = rename(root, edges)
    if not graph:
        return None  # the root is free, so its successor sums to zero
    remaining = (nodes | {-i for i in nodes}) - used
    other = []
    while remaining:
        _, used = rename(next(iter(remaining)), edges)
        other.append(min(rename(r, edges)[0] for r in used))
        remaining -= used
    return graph, tuple(sorted(other))


def coefficients():
    terms = Counter()
    lengths = Counter()
    for g, t, w, b, a, root, edges in enumerate_terms():
        lengths[g, t+1] += 1
        terms[b, a, root, tuple(sorted(edges))] += w
    answer = Counter()
    for (b, a, root, edges), w in terms.items():
        if w == 0:
            continue
        for labels, mobius in partitions(a):
            def label(x):
                return sign(x)*labels[abs(x)-1]
            graph = quotient(max(map(abs, labels)), label(root),
                             {(label(i), label(j)) for i, j in edges})
            if graph is None:
                continue
            r, other = graph
            g = b - 1 - len(other)
            if g <= G:
                answer[g, r, tuple(e for e in other if e)] += mobius*w
    answer = Counter({key: v for key, v in answer.items() if v})
    assert all(not extra for g, r, extra in answer)
    return lengths, {(g, r): w for (g, r, extra), w in answer.items()}


def satisfies(root, edges, forward, backward):
    labels = {1: root, -1: -root}
    for i, j in edges:
        if i in labels:
            y = forward[labels[i]]
            if j in labels and y != labels[j]:
                return False
            labels[j], labels[-j] = y, -y
        else:
            assert j in labels
            x = backward[labels[j]]
            labels[i], labels[-i] = x, -x
    return True


def evaluate(table, cycle):
    """Return each velocity coefficient indexed by (g, positive axis)."""
    forward = dict(zip(cycle, cycle[1:] + cycle[:1]))
    backward = {j: i for i, j in forward.items()}
    result = Counter()
    for (g, graph), w in table.items():
        for x, y in forward.items():
            if satisfies(x, graph, forward, backward):
                result[g, abs(y)] += sign(y)*w
    return result


if __name__ == "__main__":
    lengths, table = coefficients()
    for g in range(1, G+1):
        print("g", g, "words by length", sorted((m, n)
              for (h, m), n in lengths.items() if g == h))
    for (g, graph), w in sorted(table.items()):
        print(g, w, " ".join(f"{i}>{j}" for i, j in graph))
    for width in (1, 2, 3):
        cycle = []
        for l in range(1, 25, width):
            block = list(range(l, l+width))
            cycle.extend(block + [-v for v in block])
        ans = evaluate(table, cycle)
        print("block width", width, "coefficients by axis for g=3,4,5",
              [tuple(ans[g, i] for g in (3, 4, 5))
               for i in range(1, width+1)])

