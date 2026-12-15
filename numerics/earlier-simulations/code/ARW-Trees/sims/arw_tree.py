"""One-seed activated random walk on regular trees, Diaconis-Fulton stacks.

Model convention (binding, see CLAUDE.md):
  - d-regular tree T_d (every vertex has d neighbors), or rooted half-tree H_d
    (every vertex has b = d-1 children, jumps from the root toward the missing
    parent are killed).
  - Sleep rate lam > 0, sleep probability s = lam/(1+lam).  Each stack
    instruction is sleep with probability s, otherwise a uniformly random
    neighbor among the d directions (on the half-tree, direction 0 at the root
    is the killed parent edge).
  - Initial condition: i.i.d. Bernoulli(zeta) sleepers, one external active
    particle at the root.  A sleep instruction is ineffective when two or more
    active particles occupy the site.

Vertices of the half-tree are tuples of child indices, root = ().  The full
tree T_d is the root with d half-tree copies H_d hanging off it: a vertex is
(branch, child, child, ...), root = ().

The simulation is exact (site-wise representation, abelian) up to a cap on
the number of instructions consumed; runs hitting the cap are reported
separately, never silently merged.

Python 3.7 compatible.  No dependencies beyond the standard library.
"""

import random
from collections import deque


SLEEPING = "sleeping"  # marker for a lone sleeping particle at a site


class Halted(Exception):
    """Raised when the instruction cap is hit (possible survival)."""


class ArwTree(object):
    """One-seed ARW on H_d (half_tree=True) or T_d (half_tree=False)."""

    def __init__(self, d, lam, zeta, half_tree=True, rng=None):
        assert d >= 3
        self.d = d
        self.b = d - 1
        self.lam = lam
        self.s = lam / (1.0 + lam)
        self.zeta = zeta
        self.half_tree = half_tree
        self.rng = rng or random.Random()
        # site state: number of active particles (int) or SLEEPING
        self.active = {}       # vertex -> count of active particles
        self.sleeping = set()  # vertices holding one sleeping particle
        self.visited = set()   # vertices whose occupation has been revealed
        self.odometer = {}     # vertex -> instructions consumed there
        self.instructions = 0

    def neighbor(self, v, direction):
        """Direction in range(d).  Direction 0 is the parent (killed at the
        root of H_d, nonexistent at the root of T_d where all d directions
        are children)."""
        if len(v) == 0:
            if self.half_tree:
                return None if direction == 0 else v + (direction - 1,)
            return v + (direction,)
        if direction == 0:
            return v[:-1]
        return v + (direction - 1,)

    def reveal(self, v):
        if v not in self.visited:
            self.visited.add(v)
            if self.rng.random() < self.zeta:
                self.sleeping.add(v)

    def add_active(self, v):
        self.reveal(v)
        if v in self.sleeping:
            self.sleeping.discard(v)
            self.active[v] = self.active.get(v, 0) + 2
        else:
            self.active[v] = self.active.get(v, 0) + 1

    def stabilize(self, max_instructions=10 ** 7):
        """Topple until no active particles remain.  Raises Halted at the
        instruction cap."""
        unstable = deque(v for v, k in self.active.items() if k > 0)
        in_queue = set(unstable)
        while unstable:
            v = unstable.popleft()
            in_queue.discard(v)
            while self.active.get(v, 0) > 0:
                self.instructions += 1
                if self.instructions > max_instructions:
                    raise Halted()
                self.odometer[v] = self.odometer.get(v, 0) + 1
                if self.rng.random() < self.s:
                    if self.active[v] == 1:
                        # lone particle falls asleep; site becomes stable
                        del self.active[v]
                        self.sleeping.add(v)
                    # sleep ineffective with >= 2 active: consume and continue
                else:
                    direction = self.rng.randrange(self.d)
                    w = self.neighbor(v, direction)
                    self.active[v] -= 1
                    if self.active[v] == 0:
                        del self.active[v]
                    if w is not None:
                        self.add_active(w)
                        if self.active.get(w, 0) > 0 and w not in in_queue:
                            unstable.append(w)
                            in_queue.add(w)
            # v now stable (empty or one sleeper)


def one_run(d, lam, zeta, half_tree=True, max_instructions=10 ** 7, rng=None):
    """Run one seeded avalanche.  Returns (range_size, root_odometer, halted)."""
    sim = ArwTree(d, lam, zeta, half_tree=half_tree, rng=rng)
    sim.add_active(())
    halted = False
    try:
        sim.stabilize(max_instructions=max_instructions)
    except Halted:
        halted = True
    return len(sim.visited), sim.odometer.get((), 0), halted


def estimate_mean_range(d, lam, zeta, runs, half_tree=True,
                        max_instructions=10 ** 6, seed=0):
    """Monte Carlo estimate of E|R| with halted runs counted separately."""
    rng = random.Random(seed)
    total, halted_count, ranges = 0, 0, []
    for _ in range(runs):
        r, _, halted = one_run(d, lam, zeta, half_tree=half_tree,
                               max_instructions=max_instructions, rng=rng)
        if halted:
            halted_count += 1
        else:
            total += r
            ranges.append(r)
    n = runs - halted_count
    mean = total / float(n) if n else float("inf")
    return {"mean_range": mean, "completed": n, "halted": halted_count,
            "max_range": max(ranges) if ranges else None}


if __name__ == "__main__":
    import sys
    d = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    lam = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0
    zeta = float(sys.argv[3]) if len(sys.argv) > 3 else 0.2
    runs = int(sys.argv[4]) if len(sys.argv) > 4 else 2000
    out = estimate_mean_range(d, lam, zeta, runs, half_tree=False)
    s = lam / (1.0 + lam)
    bound = 1.0 / (s - zeta) if zeta < s else float("inf")
    print("T_%d lam=%g zeta=%g runs=%d" % (d, lam, zeta, runs))
    print("  E|R| ~ %.3f  (claimed bound 1/(s-zeta) = %.3f)"
          % (out["mean_range"], bound))
    print("  completed=%d halted=%d max_range=%s"
          % (out["completed"], out["halted"], out["max_range"]))
