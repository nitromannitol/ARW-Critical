"""Numerical audit of the radial-certificate local-fixation claim.

Claim under test: on T_d with 2*sqrt((d-1)(1+zeta)) < d (holds for d = 7,
zeta = 1), the ROOT ODOMETER of one-seed ARW is a.s. finite even though
global activity survives (at zeta = 1 stabilization is impossible by
particle counting).  Prediction: across runs, the root odometer stabilizes
early and stays far below the instruction cap while the range keeps
growing.  Contrast: d = 3, where no contraction is claimed.

Python 3.7, stdlib only.  Uses the audit copy of the simulator.
"""

import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from arw_tree_audit import ArwTree, Halted


def traj_run(d, lam, zeta, cap, checkpoints, seed):
    sim = ArwTree(d, lam, zeta, half_tree=False, rng=random.Random(seed))
    sim.add_active(())
    halted = False
    try:
        sim.stabilize(max_instructions=cap, checkpoints=checkpoints)
    except Halted:
        halted = True
    return {
        "traj": sim.trajectory,
        "final_odo": sim.odometer.get((), 0),
        "range": len(sim.visited),
        "instr": sim.instructions,
        "halted": halted,
    }


def summarize(vals):
    v = sorted(vals)
    n = len(v)
    mean = sum(v) / float(n)
    def q(p):
        return v[min(n - 1, int(p * n))]
    return "n=%d mean=%.2f med=%d q90=%d q99=%d max=%d" % (
        n, mean, q(0.5), q(0.9), q(0.99), v[-1])


def experiment(name, d, lam, zeta, runs, cap, checkpoints, seed0):
    print("=== %s : T_%d lam=%g zeta=%g runs=%d cap=%.0e ===" %
          (name, d, lam, zeta, runs, cap))
    t0 = time.time()
    finals, ranges, halted_ct = [], [], 0
    # odometer value at each checkpoint, across runs
    at_cp = dict((c, []) for c in checkpoints)
    grew_late = 0   # runs whose root odometer grew after first checkpoint
    for i in range(runs):
        out = traj_run(d, lam, zeta, cap, checkpoints, seed0 + i)
        finals.append(out["final_odo"])
        ranges.append(out["range"])
        if out["halted"]:
            halted_ct += 1
        for (c, odo, rng_) in out["traj"]:
            at_cp[c].append(odo)
        if out["traj"] and out["final_odo"] > out["traj"][0][1]:
            grew_late += 1
    print("  halted at cap: %d/%d   wallclock %.1fs" %
          (halted_ct, runs, time.time() - t0))
    print("  final root odometer: %s" % summarize(finals))
    print("  final range:         %s" % summarize(ranges))
    for c in checkpoints:
        if at_cp[c]:
            print("  root odo at %8.0e instr: %s" % (c, summarize(at_cp[c])))
    print("  runs where root odo grew after %.0e instr: %d/%d" %
          (checkpoints[0], grew_late, runs))
    print("")
    return finals, ranges


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"

    if which in ("all", "main"):
        # Main test: T_7, lambda=1, zeta=1.  gamma = 4*sqrt(3)/7 ~ 0.99.
        experiment("T7-main", d=7, lam=1.0, zeta=1.0, runs=300, cap=10 ** 6,
                   checkpoints=[10 ** 4, 10 ** 5, 3 * 10 ** 5, 10 ** 6],
                   seed0=1000)

    if which in ("all", "deep"):
        # Deeper cap, fewer runs: does the odometer move between 1e6, 1e7?
        experiment("T7-deep", d=7, lam=1.0, zeta=1.0, runs=30, cap=10 ** 7,
                   checkpoints=[10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7],
                   seed0=5000)

    if which in ("all", "contrast"):
        # Contrast: T_3 (gamma = 4/3 > 1, no claim; frog model recurrent).
        experiment("T3-contrast", d=3, lam=1.0, zeta=1.0, runs=100,
                   cap=10 ** 6,
                   checkpoints=[10 ** 4, 10 ** 5, 3 * 10 ** 5, 10 ** 6],
                   seed0=9000)
        experiment("T3-deep", d=3, lam=1.0, zeta=1.0, runs=10, cap=10 ** 7,
                   checkpoints=[10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7],
                   seed0=9500)

    if which in ("all", "lambda"):
        # Uniformity in lambda: small lambda, bound should still hold.
        experiment("T7-smalllam", d=7, lam=0.2, zeta=1.0, runs=100,
                   cap=10 ** 6,
                   checkpoints=[10 ** 4, 10 ** 5, 3 * 10 ** 5, 10 ** 6],
                   seed0=13000)
