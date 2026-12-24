/-
Facts on the stabilization of a finite set which are used in several places:
the chosen list `stabList`, the state `final`, and the run in which some sites are toppled only with
two particles. This file has the statements; the proofs are in the files `WeakRunBase`,
`WeakRunMeas`, `WeakRunOuts` and `WeakRunProof`.

A hypothesis is written on the conjunct which needs it. A conjunct without one needs nothing
beyond `RunFactsPiece`.
-/
import Threshold.Pieces

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

/-- The deterministic facts. -/
def WeakRunPiece : Prop :=
  -- 1. Every threshold of `thr` is at least one, as `LeastActionPiece` asks.
  -- Used wherever conjunct 3 or `LeastActionPiece` is applied.
  (∀ (d : ℕ) (K H : Finset (Site d)) (x : Site d), 1 ≤ thr K H x) ∧
  -- 2. In a good environment the chosen list is legal and stabilizes. Needs `BoxStablePiece`.
  -- Used by Hold, Conservation, Disable, NearVisit, Release and RetentionStep.
  (BoxStablePiece →
    ∀ (d : ℕ), 1 ≤ d → ∀ (K H : Finset (Site d)) (ω : Env d), Good ω →
      LegalFor (thr K H) ω (stabList (thr K H) ω) ∧
        StableFor (thr K H) ω (stabList (thr K H) ω)) ∧
  -- 3. Any legal stabilizing list gives the state `final` and the counts of the chosen list.
  -- Needs `LeastActionPiece`. Used by Disable, NearVisit and Release.
  (LeastActionPiece →
    ∀ (d : ℕ) (th : Site d → ℕ∞) (ω : Env d), (∀ x, 1 ≤ th x) →
      ∀ l : List (Site d), LegalFor th ω l → StableFor th ω l →
        final th ω = (runList ω l).1 ∧ ∀ x, (stabList th ω).count x = l.count x) ∧
  -- 4. A site which is toppled only with two particles keeps an active particle once it has one.
  -- Used by Hold, Disable and Release.
  (∀ (d : ℕ) (th : Site d → ℕ∞) (ω : Env d) (l m : List (Site d)) (w : Site d),
    2 ≤ th w → LegalFor th ω (l ++ m) → 0 < actives ((runList ω l).1 w) →
      0 < actives ((runList ω (l ++ m)).1 w)) ∧
  -- 5. Such a site, if it has no active particle at the end, was never toppled and received
  -- nothing. A site with threshold `⊤` is included. Used by Disable and NearVisit.
  (∀ (d : ℕ) (th : Site d → ℕ∞) (ω : Env d) (l : List (Site d)) (w : Site d),
    2 ≤ th w → LegalFor th ω l → actives ((runList ω l).1 w) = 0 →
      l.count w = 0 ∧ (runList ω l).1 w = initState ω.1 w) ∧
  -- 6. A site of `K` is visited exactly if it holds one active particle after the run which
  -- topples it only with two. Needs `LeastActionPiece` and `BoxStablePiece`.
  -- Used by Hold, Disable, Release and RetentionStep.
  (LeastActionPiece → BoxStablePiece →
    ∀ (d : ℕ), 1 ≤ d → ∀ (K : Finset (Site d)) (ω : Env d) (v : Site d), Good ω → v ∈ K →
      (v ∈ visK K ω ↔ final (thr K {v}) ω v = some 1)) ∧
  -- 7. A legal list of `K` can be continued until it is stable for larger thresholds, by
  -- topplings which are legal for these. Needs `LeastActionPiece` and `BoxStablePiece`.
  -- Used by Release (the second weak run).
  (LeastActionPiece → BoxStablePiece →
    ∀ (d : ℕ), 1 ≤ d → ∀ (K : Finset (Site d)) (th : Site d → ℕ∞) (ω : Env d), Good ω →
      (∀ x, thr K ∅ x ≤ th x) → ∀ l : List (Site d), LegalFor (thr K ∅) ω l →
        ∃ m : List (Site d), LegalFor (thr K ∅) ω (l ++ m) ∧
          (∀ (k : ℕ) (h : k < m.length),
            th m[k] ≤ (actives ((runList ω (l ++ m.take k)).1 m[k]) : ℕ∞)) ∧
          StableFor th ω (l ++ m)) ∧
  -- 8. A run reads only the initial bits and the instructions below its counts.
  -- Used by Hold, NearVisit and Release, for the hypothesis of `FreshPiece`.
  (∀ (d : ℕ) (ω ω' : Env d) (l : List (Site d)), ω.1 = ω'.1 →
    (∀ x j, j < l.count x → ω.2 x j = ω'.2 x j) →
      runList ω' l = runList ω l ∧
        ∀ th : Site d → ℕ∞, LegalFor th ω l → LegalFor th ω' l) ∧
  -- 9. The number of jumps out of `K` from one site is at most the size of `K`, so `outK` is
  -- integrable. Used by Release and RetentionStep.
  ∀ (d : ℕ) (K : Finset (Site d)) (ω : Env d) (v : Site d), outK K ω v ≤ K.card

/-- Measurability. Nothing is said of `stabList` itself, which is a choice; its state and its
counts do not depend on the choice. -/
def WeakMeasurablePiece : Prop :=
  -- 1. The state after stabilization. Needs `MeasurePiece` and `LeastActionPiece`.
  -- Used by Disable, EmptyMean, Release and RetentionStep.
  (MeasurePiece → LeastActionPiece →
    ∀ (d : ℕ), 1 ≤ d → ∀ (th : Site d → ℕ∞), (∀ x, 1 ≤ th x) → ∀ (x : Site d) (o : Option ℕ),
      MeasurableSet {ω : Env d | final th ω x = o}) ∧
  -- 2. The counts of the chosen list. Needs `MeasurePiece` and `LeastActionPiece`.
  -- Used by Disable (the number of jumps at `w`) and Release.
  (MeasurePiece → LeastActionPiece →
    ∀ (d : ℕ), 1 ≤ d → ∀ (th : Site d → ℕ∞), (∀ x, 1 ≤ th x) → ∀ x : Site d,
      Measurable fun ω : Env d => (stabList th ω).count x) ∧
  -- 3. The visited sites. Needs `MeasurePiece`.
  -- Used by SleeperMean, Disable, NearVisit, EmptyMean, Release and RetentionStep.
  (MeasurePiece →
    ∀ (d : ℕ), 1 ≤ d → ∀ (K : Finset (Site d)) (x : Site d),
      MeasurableSet {ω : Env d | x ∈ visK K ω}) ∧
  -- 4. The jumps out of `K`. Needs `MeasurePiece` and `LeastActionPiece`.
  -- Used by Release and RetentionStep.
  (MeasurePiece → LeastActionPiece →
    ∀ (d : ℕ), 1 ≤ d → ∀ (K : Finset (Site d)) (v : Site d),
      Measurable fun ω : Env d => outK K ω v)

end ArwThreshold
