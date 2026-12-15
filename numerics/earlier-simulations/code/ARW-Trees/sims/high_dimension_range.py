"""Expected range of the one-seed avalanche on Z^n at high dimension.

Model convention: this script is NOT the tree model of CLAUDE.md.  It runs
the same one-seed activated random walk on the lattice Z^n, for comparison
with T_d at d = 2n:
  - Sleep rate lam > 0, s = lam/(1+lam).  Each instruction is sleep with
    probability s, otherwise a jump to a uniformly random neighbour among the
    2n.  A sleep instruction is ineffective when two or more particles occupy
    the site.
  - Initial condition: i.i.d. Bernoulli(zeta) sleepers, one external active
    particle at the origin.  Only zeta < s is used.  The mass balance in the
    proof of Theorem 2.2 of main.tex does not use the tree, so
    E|R| <= 1/(s - zeta) on Z^n as well and every run terminates; a cap on
    consumed instructions is enforced and reported (expected count: zero).

Purpose: falsification test of the HEURISTIC statement that the first-order
expansion found on T_d holds on Z^n with d = 2n,

    1 / E|R|  =  (s - zeta) + s (1-s) (1 + zeta - s) / (2n) + O(n^-2) .

Usage:  python3 sims/high_dimension_range.py [runs_per_config] [processes]
Python 3.7 compatible.  Standard library only.
"""

import math
import random
import sys
from multiprocessing import Pool

CAP = 10 ** 7


def one_range(n, s, zeta, rnd):
    origin = (0,) * n
    cnt = {origin: 1 + (1 if rnd() < zeta else 0)}
    asleep = set()
    active = [origin]
    used = 0
    two_n = 2 * n
    while active:
        v = active[-1]
        if cnt[v] == 0 or v in asleep:
            active.pop()
            continue
        used += 1
        if used > CAP:
            return len(cnt), True
        if rnd() < s:
            if cnt[v] == 1:
                asleep.add(v)
                active.pop()
            continue
        k = int(rnd() * two_n)
        i = k >> 1
        step = 1 if (k & 1) else -1
        w = v[:i] + (v[i] + step,) + v[i + 1:]
        c = cnt.get(w)
        if c is None:
            cnt[w] = 1 + (1 if rnd() < zeta else 0)
        else:
            cnt[w] = c + 1
            asleep.discard(w)
        cnt[v] -= 1
        if cnt[v] == 0:
            active.pop()
        active.append(w)
    return len(cnt), False


def run_config(args):
    lam, zeta, n, runs, seed = args
    rng = random.Random(seed)
    rnd = rng.random
    s = lam / (1.0 + lam)
    tot = 0.0
    tot2 = 0.0
    capped = 0
    for _ in range(runs):
        r, hit = one_range(n, s, zeta, rnd)
        if hit:
            capped += 1
            continue
        tot += r
        tot2 += r * r
    m = runs - capped
    mean = tot / m
    var = tot2 / m - mean * mean
    return lam, zeta, n, m, capped, mean, math.sqrt(var / m)


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 4000000
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    params = [(1.0, 0.3), (1.0, 0.1), (3.0, 0.5), (1.0 / 3.0, 0.1)]
    dims = [2, 4, 8, 16, 32, 64]
    configs = []
    seed = 20261113
    for lam, zeta in params:
        for n in dims:
            seed += 1
            configs.append((lam, zeta, n, runs, seed))
    pool = Pool(procs)
    results = pool.map(run_config, configs, 1)
    pool.close()
    print("runs per config: %d" % runs)
    print("%7s %5s %4s %4s %9s %8s %9s %8s %9s %9s %6s" % (
        "lam", "zeta", "n", "2n", "mean|R|", "se", "c_hat", "se",
        "predicted", "s(1-s)", "capped"))
    for lam, zeta, n, m, capped, mean, se in results:
        s = lam / (1.0 + lam)
        c_hat = 2 * n * (1.0 / mean - (s - zeta))
        c_se = 2 * n * se / (mean * mean)
        print("%7.4f %5.2f %4d %4d %9.4f %8.4f %9.4f %8.4f %9.4f %9.4f %6d" % (
            lam, zeta, n, 2 * n, mean, se, c_hat, c_se,
            s * (1 - s) * (1 + zeta - s), s * (1 - s), capped))


if __name__ == "__main__":
    main()
