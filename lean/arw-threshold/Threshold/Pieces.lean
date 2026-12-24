/-
The intermediate statements of the proof. A statement of the form `A → B → C` is the step which
proves `C` from the earlier statements `A` and `B`. The proofs are in the other files.
-/
import Threshold.Statements

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal Nat

namespace ArwThreshold

variable {d : ℕ}

/-! ## Common notions -/

/-- The probability of an event at density `ρ`. -/
noncomputable def Pr (d : ℕ) (lam ρ : ℝ) (E : Set (Env d)) : ℝ := (law d lam ρ).real E

/-- The law of the instructions at all sites. -/
noncomputable def stacksLaw (d : ℕ) (lam : ℝ) : Measure (Site d → ℕ → Instr d) :=
  Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam

/-- Every site of `l` has at least `th` active particles when its turn comes. -/
def LegalFor (th : Site d → ℕ∞) (ω : Env d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), th l[k] ≤ (actives ((runList ω (l.take k)).1 l[k]) : ℕ∞)

/-- After `l`, no site may be toppled. -/
def StableFor (th : Site d → ℕ∞) (ω : Env d) (l : List (Site d)) : Prop :=
  ∀ x, (actives ((runList ω l).1 x) : ℕ∞) < th x

/-- Topple in the finite set `K` only, and a site of `H` only with two active particles. -/
def thr (K H : Finset (Site d)) : Site d → ℕ∞ :=
  fun x => if x ∈ K then (if x ∈ H then 2 else 1) else ⊤

/-- Every direction occurs infinitely often in every stack. -/
def Good (ω : Env d) : Prop := ∀ x p, {j : ℕ | ω.2 x j = some p}.Infinite

/-- A chosen legal list which stabilizes, if there is one. -/
noncomputable def stabList (th : Site d → ℕ∞) (ω : Env d) : List (Site d) :=
  open Classical in
  if h : ∃ l, LegalFor th ω l ∧ StableFor th ω l then h.choose else []

/-- The state after stabilization. -/
noncomputable def final (th : Site d → ℕ∞) (ω : Env d) : Site d → Option ℕ :=
  (runList ω (stabList th ω)).1

/-- The sites of `K` which hold an active particle at some time, toppling in `K` only. -/
noncomputable def visK (K : Finset (Site d)) (ω : Env d) : Finset (Site d) :=
  open Classical in
  K.filter fun x => ∃ l, LegalFor (thr K ∅) ω l ∧ 0 < actives ((runList ω l).1 x)

/-- The number of jumps from `v` out of `K` in the stabilization of `K`. -/
noncomputable def outK (K : Finset (Site d)) (ω : Env d) (v : Site d) : ℕ :=
  open Classical in
  ((Finset.range ((stabList (thr K ∅) ω).count v)).filter
    fun j => ∃ p, ω.2 v j = some p ∧ nbr v p ∉ K).card

/-- The neighbours of `v` in `K` other than the origin. -/
noncomputable def nbrsK (K : Finset (Site d)) (v : Site d) : Finset (Site d) :=
  open Classical in K.filter fun w => w ≠ 0 ∧ ∃ p, w = nbr v p

/-- The neighbours of `v` in `K`. -/
noncomputable def allNbrsK (K : Finset (Site d)) (v : Site d) : Finset (Site d) :=
  open Classical in K.filter fun w => ∃ p, w = nbr v p

/-- The `j`-th jump instruction at `x`, counting from `0`. -/
noncomputable def nthJump (ω : Env d) (x : Site d) (j : ℕ) : Instr d :=
  open Classical in ω.2 x (Nat.nth (fun i => ω.2 x i ≠ none) j)

/-- The instruction which follows the first `c` jumps at `x`. -/
noncomputable def afterJump (ω : Env d) (x : Site d) (c : ℕ) : Instr d :=
  open Classical in
  if c = 0 then ω.2 x 0 else ω.2 x (Nat.nth (fun i => ω.2 x i ≠ none) (c - 1) + 1)

/-- Delete the sleep instructions at the sites of `W`. -/
noncomputable def noSleep (W : Finset (Site d)) (ω : Env d) : Env d :=
  (ω.1, fun x j => if x ∈ W then nthJump ω x j else ω.2 x j)

/-! ## Tools -/

/-- The law is a probability, and the two observables and the runs are measurable. -/
def MeasurePiece : Prop :=
  ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
    IsProbabilityMeasure (law d lam ρ) ∧ Measurable (R : Env d → ℕ∞) ∧
      Measurable (J : Env d → ℕ∞) ∧
      (∀ (l : List (Site d)) (x : Site d) (o : Option ℕ),
        MeasurableSet {ω : Env d | (runList ω l).1 x = o}) ∧
      ∀ (l : List (Site d)) (x : Site d), Measurable fun ω : Env d => (runList ω l).2 x

/-- A stabilizing legal list uses every site at least as often as any legal list, and any two
stabilizing legal lists end in the same state. -/
def LeastActionPiece : Prop :=
  ∀ (d : ℕ) (th : Site d → ℕ∞) (ω : Env d), (∀ x, 1 ≤ th x) →
    ∀ l m : List (Site d), LegalFor th ω l → LegalFor th ω m → StableFor th ω m →
      (∀ x, l.count x ≤ m.count x) ∧
        (StableFor th ω l → runList ω l = runList ω m)

/-- A finite set is stabilized when every direction occurs infinitely often. -/
def BoxStablePiece : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (K H : Finset (Site d)) (ω : Env d), Good ω →
    ∃ l, LegalFor (thr K H) ω l ∧ StableFor (thr K H) ω l

/-- Almost every environment is good. -/
def GoodPiece : Prop :=
  ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 → ∀ᵐ ω ∂law d lam ρ, Good ω

/-- The instruction after a given number of jumps at `w` is independent of the environment with
the sleeps at `w` deleted, also when the number depends on that environment. -/
def GapPiece : Prop :=
  ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (W : Finset (Site d)) (w : Site d), w ∈ W → ∀ (A : Set (Env d)) (c : Env d → ℕ),
      MeasurableSet A → Measurable c →
      Pr d lam ρ {ω | noSleep W ω ∈ A ∧ afterJump ω w (c (noSleep W ω)) ≠ none}
        = uOf lam * Pr d lam ρ {ω | noSleep W ω ∈ A}

/-- The instructions above fixed heights are fresh. -/
def FreshPiece : Prop :=
  ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (h : Site d → ℕ) (B : Set (Env d)) (A : Set (Site d → ℕ → Instr d)),
      MeasurableSet B → MeasurableSet A →
      (∀ ω ω' : Env d, ω.1 = ω'.1 → (∀ x j, j < h x → ω.2 x j = ω'.2 x j) → (ω ∈ B ↔ ω' ∈ B)) →
      Pr d lam ρ (B ∩ {ω | (fun x j => ω.2 x (h x + j)) ∈ A})
        = Pr d lam ρ B * (stacksLaw d lam).real A

/-- More sleepers, or deleted sleeps, give more activity. -/
def TransferPiece : Prop :=
  ∀ (d : ℕ) (ω : Env d), Good ω →
    (∀ a : Site d → Bool, (∀ x, ω.1 x = true → a x = true) →
      ∀ (th : Site d → ℕ∞), (∀ x, 1 ≤ th x) → ∀ l, LegalFor th ω l →
        LegalFor th (a, ω.2) l ∧
          ∀ x, actives ((runList ω l).1 x) ≤ actives ((runList (a, ω.2) l).1 x)) ∧
    (∀ (W : Finset (Site d)) (th : Site d → ℕ∞), (∀ x, 1 ≤ th x) → ∀ l, LegalFor th ω l →
      ∃ m, LegalFor th (noSleep W ω) m ∧
        (∀ x, actives ((runList ω l).1 x) ≤ actives ((runList (noSleep W ω) m).1 x)) ∧
        ((∀ w ∈ W, (runList ω l).1 w ≠ none) → (runList (noSleep W ω) m).1 = (runList ω l).1))

/-- Lists of topplings: the counters, one more toppling, and the number of particles at a site.
It is used inside several proofs. -/
def RunFactsPiece : Prop :=
  ∀ (d : ℕ) (ω : Env d),
    (∀ (l : List (Site d)) (z : Site d), (runList ω l).2 z = l.count z) ∧
    (∀ (th : Site d → ℕ∞) (l : List (Site d)) (a : Site d),
      LegalFor th ω (l ++ [a]) ↔
        LegalFor th ω l ∧ th a ≤ (actives ((runList ω l).1 a) : ℕ∞)) ∧
    (∀ (th th' : Site d → ℕ∞) (l : List (Site d)), (∀ x, th' x ≤ th x) → LegalFor th ω l →
      LegalFor th' ω l) ∧
    ∀ (th : Site d → ℕ∞) (l : List (Site d)), (∀ x, 1 ≤ th x) → LegalFor th ω l → ∀ x,
      ArwMonotonicity.count ((runList ω l).1 x) + jumpsOut d (stk ω) x (l.count x)
        = ArwMonotonicity.count (initState ω.1 x)
          + ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x (l.count y)

/-! ## The bound `ρ < s` -/

/-- The range is the limit of the ranges of the boxes. -/
def BridgePiece : Prop :=
  ∀ (d : ℕ) (ω : Env d),
    Monotone (fun n => visK (box d n) ω) ∧ R ω = ⨆ n : ℕ, ((visK (box d n) ω).card : ℕ∞)

/-- Particles are conserved. -/
def ConservationPiece : Prop :=
  LeastActionPiece → BoxStablePiece →
    ∀ (d : ℕ), 1 ≤ d → ∀ (K : Finset (Site d)) (ω : Env d), Good ω → (0 : Site d) ∈ K →
      open Classical in
      ((visK K ω).filter fun x => final (thr K ∅) ω x = none).card + ∑ v ∈ K, outK K ω v
        = 1 + ((visK K ω).filter fun x => x ≠ 0 ∧ ω.1 x = true).card

/-- A first visit does not read the initial bit. -/
def SleeperMeanPiece : Prop :=
  MeasurePiece →
    ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ K : Finset (Site d), (0 : Site d) ∈ K →
        open Classical in
        ∫ ω, (((visK K ω).filter fun x => x ≠ 0 ∧ ω.1 x = true).card : ℝ) ∂law d lam ρ
          = ρ * (∫ ω, ((visK K ω).card : ℝ) ∂law d lam ρ - 1)

/-- A visited site ends with a sleeper with probability at least `s`. -/
def HoldPiece : Prop :=
  MeasurePiece → LeastActionPiece → BoxStablePiece → GoodPiece → FreshPiece →
    ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (K : Finset (Site d)) (v : Site d), v ∈ K →
        sOf lam * Pr d lam ρ {ω | v ∈ visK K ω}
          ≤ Pr d lam ρ {ω | v ∈ visK K ω ∧ final (thr K ∅) ω v = none}

/-- The mean range is finite below `s`. -/
def FirstBoundPiece : Prop :=
  ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → 0 ≤ ρ → ρ < sOf lam →
    ∫⁻ ω, (R ω : ℝ≥0∞) ∂law d lam ρ ≤ ENNReal.ofReal ((1 - ρ) / (sOf lam - ρ))

def FirstBoundStep : Prop :=
  MeasurePiece → LeastActionPiece → BoxStablePiece → GoodPiece → BridgePiece →
    ConservationPiece → SleeperMeanPiece → HoldPiece → FreshPiece → FirstBoundPiece

/-! ## Retention in a neighbourhood: the lower bound on the threshold -/

/-- Empty neighbours cost a factor `u` each. -/
def DisablePiece : Prop :=
  MeasurePiece → LeastActionPiece → BoxStablePiece → GoodPiece → GapPiece → TransferPiece →
    ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (sOf lam) 1 →
      ∀ (K : Finset (Site d)) (v : Site d), v ∈ K → ∀ W ⊆ nbrsK K v,
        Pr d lam ρ {ω | v ∈ visK K ω ∧ ∀ w ∈ W, final (thr K {v}) ω w = some 0}
          ≤ uOf lam ^ W.card * Pr d lam ρ {ω | v ∈ visK K (noSleep W ω)}

/-- Deleting sleeps next to `v` costs at most `2 d / u`. -/
def NearVisitPiece : Prop :=
  MeasurePiece → LeastActionPiece → BoxStablePiece → GoodPiece → FreshPiece → TransferPiece →
    ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (K : Finset (Site d)) (v : Site d), v ∈ K → ∀ W ⊆ nbrsK K v,
        uOf lam * Pr d lam ρ {ω | v ∈ visK K (noSleep W ω)}
          ≤ 2 * d * Pr d lam ρ {ω | v ∈ visK K ω}

/-- The mean number of empty neighbours of a visited site. -/
def EmptyMeanPiece : Prop :=
  MeasurePiece → DisablePiece → NearVisitPiece → LeastActionPiece → BoxStablePiece →
    GoodPiece → GapPiece → FreshPiece → TransferPiece →
    ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (sOf lam) 1 →
      ∀ (K : Finset (Site d)) (v : Site d), v ∈ K →
        open Classical in
        ∫ ω in {ω | v ∈ visK K ω},
            (((nbrsK K v).filter fun w => final (thr K {v}) ω w = some 0).card : ℝ) ∂law d lam ρ
          ≤ (uOf lam * (nbrsK K v).card + 2 * Real.sqrt (2 * d * Real.log (2 * d / uOf lam)))
              * Pr d lam ρ {ω | v ∈ visK K ω}

/-- Release the particle held at `v`. -/
def ReleasePiece : Prop :=
  MeasurePiece → LeastActionPiece → BoxStablePiece → GoodPiece → FreshPiece →
    ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (K : Finset (Site d)) (v : Site d), v ∈ K →
        open Classical in
        ∫ ω in {ω | v ∈ visK K ω},
            (sOf lam + uOf lam * (2 * d - (allNbrsK K v).card) / (2 * d)
              + sOf lam * uOf lam / (2 * d) ^ 2 * (uOf lam * (allNbrsK K v).card
                + (1 - uOf lam / (2 * d)) *
                  (((allNbrsK K v).filter fun w => final (thr K {v}) ω w = none).card : ℝ)))
          ∂law d lam ρ
          ≤ Pr d lam ρ {ω | v ∈ visK K ω ∧ final (thr K ∅) ω v = none}
            + ∫ ω, (outK K ω v : ℝ) ∂law d lam ρ

/-- No survival below `s + s u / 2 d` minus the error. -/
def RetentionPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ρ : ℝ, sOf lam ≤ ρ →
    ρ < sOf lam + sOf lam * uOf lam / (2 * d)
          - C * Real.sqrt (Real.log d) / (d : ℝ) ^ (3 / 2 : ℝ) →
      theta d lam ρ = 0

def RetentionStep : Prop :=
  MeasurePiece → LeastActionPiece → BoxStablePiece → GoodPiece → BridgePiece →
    ConservationPiece → SleeperMeanPiece → EmptyMeanPiece → ReleasePiece → DisablePiece → NearVisitPiece →
    GapPiece → FreshPiece → TransferPiece → RetentionPiece

/-! ## The retained graph -/

/-- The number of jumps which the first arrival at `x` forces. -/
noncomputable def firstK (ω : Env d) (x : Site d) : ℕ :=
  if x = 0 then (if ω.2 x 0 = none then 0 else 1)
  else 1 + (if ω.1 x then 1 else 0) - (if afterJump ω x (if ω.1 x then 1 else 0) = none then 1 else 0)

/-- The law of `firstK` at one site. -/
noncomputable def kLaw (lam ρ : ℝ) (atOrigin : Bool) : ℕ → ℝ :=
  fun k => if atOrigin then (if k = 0 then sOf lam else if k = 1 then uOf lam else 0)
    else if k = 0 then (1 - ρ) * sOf lam
    else if k = 1 then (1 - ρ) * uOf lam + ρ * sOf lam
    else if k = 2 then ρ * uOf lam else 0

/-- Retained edges lead to visited sites. -/
def RetainedVisitedPiece : Prop :=
  ∀ (d : ℕ) (ω : Env d), Good ω → ∀ x ∈ Visited ω, ∀ (p : Fin d × Bool),
    (∃ j < firstK ω x, nthJump ω x j = some p) → nbr x p ∈ Visited ω

/-- The retained edges at distinct sites are independent. -/
def EdgeLawPiece : Prop :=
  GapPiece → GoodPiece → FreshPiece →
    ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (T : Finset (Site d)) (k : Site d → ℕ) (p q : Site d → Fin d × Bool),
        Pr d lam ρ {ω | ∀ x ∈ T, firstK ω x = k x ∧ nthJump ω x 0 = some (p x) ∧
            nthJump ω x 1 = some (q x)}
          = ∏ x ∈ T, kLaw lam ρ (decide (x = 0)) (k x) / (2 * d) ^ 2

/-- The first two jumps at distinct sites are uniform and independent, also of the sleepers. -/
def EdgeJumpsPiece : Prop :=
  ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
    (∀ (x : Site d) (j : ℕ), Measurable fun ω : Env d => nthJump ω x j) ∧
    (∀ (x : Site d) (c : ℕ), Measurable fun ω : Env d => afterJump ω x c) ∧
    (∀ x : Site d, Measurable fun ω : Env d => firstK ω x) ∧
    (∀ W : Finset (Site d), Measurable (noSleep W : Env d → Env d)) ∧
    (∀ (W : Finset (Site d)) (ω : Env d), Good ω → ∀ x j,
      nthJump (noSleep W ω) x j = nthJump ω x j) ∧
    ∀ (T : Finset (Site d)) (bit : Site d → Bool) (p q : Site d → Fin d × Bool),
      Pr d lam ρ {ω | ∀ x ∈ T, ω.1 x = bit x ∧ nthJump ω x 0 = some (p x) ∧
          nthJump ω x 1 = some (q x)}
        = ∏ x ∈ T, (if bit x then ρ else 1 - ρ) / (2 * d) ^ 2

def EdgeLawStep : Prop := EdgeJumpsPiece → EdgeLawPiece

/-! ### Paths -/

/-- The site reached from the origin by the steps `l`. -/
def endOf (l : List (Fin d × Bool)) : Site d := l.foldl nbr 0

/-- The directed edges of the path: the pairs (site, direction). -/
def edgesOf (l : List (Fin d × Bool)) : List (Site d × (Fin d × Bool)) :=
  (List.range l.length).filterMap fun i => (l[i]?).map fun p => (endOf (l.take i), p)

/-- The path does not visit a site twice. -/
def SelfAvoiding (l : List (Fin d × Bool)) : Prop :=
  ((List.range (l.length + 1)).map fun i => endOf (l.take i)).Nodup

/-- The multiplicity of the retained edge, over its mean. -/
noncomputable def edgeWeight (lam ρ : ℝ) (ω : Env d) (e : Site d × (Fin d × Bool)) : ℝ :=
  open Classical in
  (((Finset.range (firstK ω e.1)).filter fun j => nthJump ω e.1 j = some e.2).card : ℝ) /
    ((if e.1 = 0 then uOf lam else 1 + ρ - sOf lam) / (2 * d))

/-- The weight of a path. -/
noncomputable def pathWeight (lam ρ : ℝ) (ω : Env d) (l : List (Fin d × Bool)) : ℝ :=
  ((edgesOf l).map (edgeWeight lam ρ ω)).prod

/-- The bound for the product of the weights of `X` and `Y`, without the factor `m / u`. -/
noncomputable def overlap (lam ρ : ℝ) (X Y : List (Fin d × Bool)) : ℝ :=
  open Classical in
  ((edgesOf Y).map fun e =>
    if e ∈ edgesOf X then 1 + 2 * d / (1 + ρ - sOf lam) else 1).prod

/-- Mean one and the second moment of the weights. -/
def WeightPiece : Prop :=
  EdgeLawPiece → GapPiece → GoodPiece → FreshPiece → MeasurePiece →
    ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (sOf lam) 1 →
      ∀ X Y : List (Fin d × Bool), SelfAvoiding X → SelfAvoiding Y →
        Integrable (fun ω => pathWeight lam ρ ω X * pathWeight lam ρ ω Y) (law d lam ρ) ∧
        ∫ ω, pathWeight lam ρ ω X ∂law d lam ρ = 1 ∧
        ∫ ω, pathWeight lam ρ ω X * pathWeight lam ρ ω Y ∂law d lam ρ
          ≤ (1 + ρ - sOf lam) / uOf lam * overlap lam ρ X Y

/-- The weight of the edge in direction `r` at a site with `k` forced jumps, the first two of them
in the directions `p` and `q`. -/
noncomputable def siteWeight (lam ρ : ℝ) (atOrigin : Bool) (k : ℕ) (p q r : Fin d × Bool) : ℝ :=
  ((if 1 ≤ k ∧ p = r then 1 else 0) + (if 2 ≤ k ∧ q = r then 1 else 0)) /
    ((if atOrigin then uOf lam else 1 + ρ - sOf lam) / (2 * d))

/-- The mean over `k`, `p` and `q` at one site. -/
noncomputable def siteMean (lam ρ : ℝ) (atOrigin : Bool)
    (f : ℕ → Fin d × Bool → Fin d × Bool → ℝ) : ℝ :=
  ∑ k ∈ Finset.range 3, ∑ p, ∑ q, kLaw lam ρ atOrigin k / (2 * d) ^ 2 * f k p q

/-- Mean and second moments of the edge weights at one site. -/
def WeightSitePiece : Prop :=
  ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 → ∀ o : Bool,
    siteMean (d := d) lam ρ o (fun _ _ _ => 1) = 1 ∧
    (∀ r : Fin d × Bool, siteMean lam ρ o (fun k p q => siteWeight lam ρ o k p q r) = 1) ∧
    (∀ r : Fin d × Bool, siteMean lam ρ o (fun k p q => siteWeight lam ρ o k p q r ^ 2)
      ≤ if o then 2 * d / uOf lam else 1 + 2 * d / (1 + ρ - sOf lam)) ∧
    ∀ r r' : Fin d × Bool, r ≠ r' →
      siteMean lam ρ o (fun k p q => siteWeight lam ρ o k p q r * siteWeight lam ρ o k p q r')
        ≤ if o then 0 else 1

def WeightStep : Prop := WeightSitePiece → EdgeJumpsPiece → WeightPiece

/-! ## Random walk in `ℤ^b` -/

/-- The position after `i` of the `n` steps `w`. -/
def pos {b n : ℕ} (w : Fin n → Fin b × Bool) (i : ℕ) : Site b :=
  ((List.ofFn w).take i).foldl nbr 0

/-- Return counts and hence all transition probabilities are small. -/
def HeatPiece : Prop :=
  ∀ (b : ℕ), 1 ≤ b → ∀ (r j : ℕ) (x : Site b), 2 * r ≤ j →
    open Classical in
    (Finset.univ.filter fun w : Fin j → Fin b × Bool => pos w j = x).card * (2 * b) ^ r
      ≤ (2 * r - 1)‼ * (2 * b) ^ j

/-- The probability that the walk from `x` is in `S` after `j` steps. -/
noncomputable def hit {b : ℕ} (x : Site b) (S : Finset (Site b)) (j : ℕ) : ℝ :=
  open Classical in
  ((Finset.univ.filter fun w : Fin j → Fin b × Bool => x + pos w j ∈ S).card : ℝ) / (2 * b) ^ j

/-- The vertices are distinct and far apart when their indices are. -/
def GoodSeg {b n : ℕ} (w : Fin n → Fin b × Bool) : Prop :=
  (∀ i j : ℕ, i < j → j ≤ n → pos w i ≠ pos w j) ∧
    ∀ i j : ℕ, i + 3 ≤ j → j ≤ n → 2 < ∑ k, (pos w i k - pos w j k).natAbs

/-- The vertex set of a walk. -/
def vset {b n : ℕ} (w : Fin n → Fin b × Bool) : Finset (Site b) :=
  (Finset.range (n + 1)).image (pos w)

/-- The mean over a length in `{ℓ, …, 2 ℓ - 1}` and then over the walks of that length. -/
noncomputable def meanSeg (b ℓ : ℕ) (f : (n : ℕ) → (Fin n → Fin b × Bool) → ℝ) : ℝ :=
  (∑ n ∈ Finset.Ico ℓ (2 * ℓ), (∑ w : Fin n → Fin b × Bool, f n w) / (2 * b) ^ n) / ℓ

/-- The bounds of Lemma "short" for a set `S`. -/
def ShortBounds {b : ℕ} (C0 : ℝ) (ℓ : ℕ) (S : Finset (Site b)) : Prop :=
  (∀ x, ∑ j ∈ Finset.Icc 1 (2 * ℓ), hit x S j ≤ C0 / b) ∧
    ∀ x j, ℓ ≤ j → hit x S j ≤ C0 / b ^ 4

/-- Most walks of length of order `b` are good, and good ones are rarely hit. -/
def ShortPiece : Prop :=
  HeatPiece → ∃ ε C0 : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 < C0 ∧ ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
    ∀ ℓ : ℕ, 1 ≤ ℓ → ε * b / 2 ≤ ℓ → (ℓ : ℝ) ≤ ε * b →
      (open Classical in 1 / 2 ≤ meanSeg b ℓ fun _ w => if GoodSeg w then 1 else 0) ∧
      ∀ n ∈ Finset.Ico ℓ (2 * ℓ), ∀ w : Fin n → Fin b × Bool, GoodSeg w → ShortBounds C0 ℓ (vset w)

/-- Most walks of length of order `b` are good. -/
def ShortGoodPiece : Prop :=
  HeatPiece → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
    ∀ ℓ : ℕ, 1 ≤ ℓ → ε * b / 2 ≤ ℓ → (ℓ : ℝ) ≤ ε * b →
      (open Classical in 1 / 2 ≤ meanSeg b ℓ fun _ w => if GoodSeg w then 1 else 0)

/-- Good walks are rarely hit. The constant does not depend on `ε`. -/
def ShortHitPiece : Prop :=
  HeatPiece → ∃ C0 : ℝ, 0 < C0 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
    ∀ ℓ : ℕ, 1 ≤ ℓ → ε * b / 2 ≤ ℓ → (ℓ : ℝ) ≤ ε * b →
      ∀ n ∈ Finset.Ico ℓ (2 * ℓ), ∀ w : Fin n → Fin b × Bool, GoodSeg w → ShortBounds C0 ℓ (vset w)

/-- One step of the walk, plus weight `a` for following the path `w`. -/
noncomputable def segOp {b q : ℕ} (a : ℝ) (w : Fin q → Fin b × Bool) (g : Site b → ℝ) :
    Site b → ℝ :=
  fun y => (∑ p : Fin b × Bool, g (nbr y p)) / (2 * b)
    + a * open Classical in ∑ i ∈ Finset.range q, if y = pos w i then g (pos w (i + 1)) else 0

/-- `1 + h 1_S`. -/
noncomputable def vS {b : ℕ} (h : ℝ) (S : Finset (Site b)) : Site b → ℝ :=
  fun y => open Classical in 1 + h * (if y ∈ S then 1 else 0)

/-- Two paths in one segment. -/
def SegmentPiece : Prop :=
  ∀ ε C0 : ℝ, 0 < ε → ε ≤ 1 / 4 → 0 < C0 → ∃ C1 : ℝ, 0 < C1 ∧
    ∀ (b ℓ q : ℕ) (w : Fin q → Fin b × Bool) (S' : Finset (Site b)) (a c h : ℝ),
      1 ≤ b → 1 ≤ ℓ → ε * b / 2 ≤ ℓ → (ℓ : ℝ) ≤ ε * b → ℓ ≤ q → q < 2 * ℓ → GoodSeg w →
      ShortBounds C0 ℓ (vset w) → (S' = ∅ ∨ ShortBounds C0 ℓ S') → S'.card ≤ 2 * ℓ →
      1 ≤ h → h ≤ b → 8 * h * C0 ≤ b → 0 ≤ a → a ≤ 1 - 1 / (4 * h) → 0 ≤ c → c ≤ 4 * b →
      ∀ y : Site b,
        (∑ n ∈ Finset.Ico ℓ (2 * ℓ),
            (segOp a w)^[n]
              (fun z => (open Classical in 1 + c * (if z = pos w q then 1 else 0)) * vS h S' z) y)
          / ℓ ≤ C1 * vS h (vset w) y

/-- One step of the walk. -/
noncomputable def Pop {b : ℕ} (g : Site b → ℝ) : Site b → ℝ :=
  fun y => (∑ p : Fin b × Bool, g (nbr y p)) / (2 * b)

/-- One followed step of the path `w`. -/
noncomputable def Fop {b q : ℕ} (w : Fin q → Fin b × Bool) (g : Site b → ℝ) : Site b → ℝ :=
  fun y => open Classical in ∑ i ∈ Finset.range q, if y = pos w i then g (pos w (i + 1)) else 0

/-- The sum of the first `2 ℓ + 1` powers of `segOp`. -/
noncomputable def segSum {b q : ℕ} (a : ℝ) (w : Fin q → Fin b × Bool) (ℓ : ℕ) (g : Site b → ℝ) :
    Site b → ℝ :=
  fun y => ∑ n ∈ Finset.range (2 * ℓ + 1), (segOp a w)^[n] g y

/-- The operators of one segment. -/
def SegmentOpsPiece : Prop :=
  ∀ (b q : ℕ) (w : Fin q → Fin b × Bool),
    (∀ (S : Finset (Site b)) (r : ℕ) (y : Site b),
      (open Classical in Pop^[r] (fun z => if z ∈ S then (1 : ℝ) else 0) y) = hit y S r) ∧
    (∀ a : ℝ, 0 ≤ a → ∀ f g : Site b → ℝ, (∀ y, f y ≤ g y) → ∀ y,
      segOp a w f y ≤ segOp a w g y) ∧
    (∀ (a c : ℝ) (f g : Site b → ℝ),
      segOp a w (f + c • g) = segOp a w f + c • segOp a w g) ∧
    (∀ (a : ℝ) (g : Site b → ℝ) (n : ℕ) (y : Site b), (segOp a w)^[n] g y
      = Pop^[n] g y
        + ∑ m ∈ Finset.range n, Pop^[m] (fun z => a * Fop w ((segOp a w)^[n - 1 - m] g) z) y) ∧
    (∀ (a : ℝ) (g : Site b → ℝ) (n : ℕ) (y : Site b), (segOp a w)^[n] g y
      = Pop^[n] g y
        + ∑ m ∈ Finset.range n, (segOp a w)^[m] (fun z => a * Fop w (Pop^[n - 1 - m] g) z) y) ∧
    (GoodSeg w → ∀ g : Site b → ℝ, (∀ i < q, Fop w g (pos w i) = g (pos w (i + 1))) ∧
      ∀ y, (∀ i < q, y ≠ pos w i) → Fop w g y = 0) ∧
    (∀ a : ℝ, 0 ≤ a → ∀ g : Site b → ℝ, (∀ y, 0 ≤ g y) → ∀ (ℓ : ℕ) (y : Site b),
      segSum a w ℓ g y ≤ (∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] g y)
        + ∑ m ∈ Finset.range (2 * ℓ), Pop^[m] (fun z => a * Fop w (segSum a w ℓ g) z) y) ∧
    ∀ (ℓ : ℕ) (C0 h a : ℝ) (g : Site b → ℝ), GoodSeg w → ShortBounds C0 ℓ (vset w) → q < 2 * ℓ →
      1 ≤ h → 8 * h * C0 ≤ b → 0 ≤ a → a ≤ 1 - 1 / (4 * h) → (∀ y, 0 ≤ g y) → ∀ B : ℝ,
      (∀ i ≤ q, ∑ j ∈ Finset.Icc i q,
          a ^ (j - i) * ∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] g (pos w j) ≤ B) →
      ∀ i ≤ q, segSum a w ℓ g (pos w i) ≤ 2 * B

def SegmentStep : Prop := SegmentOpsPiece → SegmentPiece

/-- Two oriented walks in `ℤ^k` meet rarely when `k` is large. -/
def OrientedPiece : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ k : ℕ, 1 ≤ k ∧ ∃ B : ℝ, ∀ M : ℕ,
    open Classical in
    (∑ σ : Fin M → Fin k, ∑ τ : Fin M → Fin k,
        C ^ ((Finset.range M).filter fun n => ∀ i : Fin k,
          (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ σ j = i).card
            = (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ τ j = i).card).card)
      / (k : ℝ) ^ (2 * M) ≤ B

/-- The squared modulus of the mean of the `e^{i t_j}`. -/
noncomputable def torusQ (k : ℕ) (t : Fin k → ℝ) : ℝ :=
  ((∑ j, Real.cos (t j)) ^ 2 + (∑ j, Real.sin (t j)) ^ 2) / (k : ℝ) ^ 2

/-- The six-angle integral is finite. -/
def OrientedSixPiece : Prop :=
  IntegrableOn (fun t : Fin 6 → ℝ => ((1 - torusQ 6 t) ^ 2)⁻¹)
    (Set.univ.pi fun _ : Fin 6 => Set.Ioc (0 : ℝ) (2 * Real.pi))

/-- The probability that two walks in `ℤ^k` are at the same point after `n` steps. -/
noncomputable def meetP (k n : ℕ) : ℝ :=
  open Classical in
  ((Finset.univ.filter fun z : (Fin n → Fin k) × (Fin n → Fin k) => ∀ i : Fin k,
      (Finset.univ.filter fun j => z.1 j = i).card
        = (Finset.univ.filter fun j => z.2 j = i).card).card : ℝ) / (k : ℝ) ^ (2 * n)

/-- The expected number of meetings is small when `k` is large. -/
def OrientedReturnPiece : Prop :=
  ∀ η : ℝ, 0 < η → ∃ k : ℕ, 1 ≤ k ∧ ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, meetP k n ≤ η

def OrientedReturnStep : Prop := OrientedSixPiece → OrientedReturnPiece

def OrientedStep : Prop := OrientedReturnPiece → OrientedPiece

/-! ## Segments of paths -/

/-- One segment: a length in `{ℓ, …, 2 ℓ - 1}`, a walk of that length in the first `b`
coordinates, and the axis among the last `k` of the step which ends the segment. -/
abbrev Seg (b k ℓ : ℕ) :=
  (Σ n : (Finset.Ico ℓ (2 * ℓ) : Finset ℕ), (Fin n.1 → Fin b × Bool)) × Fin k

/-- The probability that a walk of random length is good. -/
noncomputable def goodMass (b ℓ : ℕ) : ℝ :=
  open Classical in meanSeg b ℓ fun _ w => if GoodSeg w then 1 else 0

/-- The probability of a segment. -/
noncomputable def segWeight (b k ℓ : ℕ) (s : Seg b k ℓ) : ℝ :=
  open Classical in
  (if GoodSeg s.1.2 then 1 else 0) / (2 * b) ^ (s.1.1.1) / (ℓ * goodMass b ℓ) / k

/-- The steps of a segment. -/
def segLetters {b k ℓ : ℕ} (s : Seg b k ℓ) : List (Fin (b + k) × Bool) :=
  ((List.ofFn s.1.2).map fun p => (Fin.castAdd k p.1, p.2)) ++ [(Fin.natAdd b s.2, true)]

/-- The steps of the path with the segments `x`. -/
def pathLetters {b k ℓ M : ℕ} (x : Fin M → Seg b k ℓ) : List (Fin (b + k) × Bool) :=
  (List.ofFn x).flatMap segLetters

/-- The probability of the path with the segments `x`. -/
noncomputable def pathProb {b k ℓ M : ℕ} (x : Fin M → Seg b k ℓ) : ℝ := ∏ i, segWeight b k ℓ (x i)

/-- A bound for the mean overlap of a second path with a fixed one. The list holds for each
remaining segment the segment of the first path and the axis of the second; `e` is the difference
of the counts of the axes so far and `r` the difference of the positions in the first `b`
coordinates. The factor of a followed edge is `1 + c`, and `Z` is the probability of a good walk. -/
noncomputable def overlapValue {b k ℓ : ℕ} (c Z : ℝ) :
    List (Seg b k ℓ × Fin k) → (Fin k → ℤ) → Site b → ℝ
  | [], _, _ => 1
  | (s, t) :: rest, e, r =>
    open Classical in
    if e = 0 then
      (∑ n ∈ Finset.Ico ℓ (2 * ℓ), (segOp (c / (2 * b)) s.1.2)^[n]
        (fun z => (1 + c * (if z = pos s.1.2 s.1.1.1 then 1 else 0)) *
          overlapValue c Z rest (e + Pi.single t 1 - Pi.single s.2 1) (z - pos s.1.2 s.1.1.1)) r)
        / (ℓ * Z)
    else
      (∑ n ∈ Finset.Ico ℓ (2 * ℓ), (∑ w : Fin n → Fin b × Bool,
          if GoodSeg w then
            overlapValue c Z rest (e + Pi.single t 1 - Pi.single s.2 1)
              (r + pos w n - pos s.1.2 s.1.1.1)
          else 0) / (2 * b) ^ n) / (ℓ * Z)

/-- The number of segments at which the axes so far agree. -/
def agreeCount {b k ℓ : ℕ} : List (Seg b k ℓ × Fin k) → (Fin k → ℤ) → ℕ
  | [], _ => 0
  | (s, t) :: rest, e =>
    (if e = 0 then 1 else 0) + agreeCount rest (e + Pi.single t 1 - Pi.single s.2 1)

/-- The segments give self-avoiding paths which go far. -/
def PathBuildPiece : Prop :=
  ∀ (b k ℓ M : ℕ), 1 ≤ b → 1 ≤ k → 1 ≤ ℓ → 0 < goodMass b ℓ →
    (∀ s : Seg b k ℓ, 0 ≤ segWeight b k ℓ s) ∧
    ∑ s : Seg b k ℓ, segWeight b k ℓ s = 1 ∧
    (∀ s : Seg b k ℓ, segWeight b k ℓ s ≠ 0 → GoodSeg s.1.2) ∧
    ∀ x : Fin M → Seg b k ℓ, (∀ i, GoodSeg (x i).1.2) →
      SelfAvoiding (pathLetters x) ∧ M ≤ (pathLetters x).length ∧
        M ≤ ∑ j, (endOf (pathLetters x) j).natAbs

/-- The mean overlap of a second path with a fixed one. -/
def PathOverlapPiece : Prop :=
  ∀ (lam ρ : ℝ) (b k ℓ M : ℕ), 0 < lam → sOf lam ≤ ρ → 1 ≤ b → 1 ≤ k → 1 ≤ ℓ →
    0 < goodMass b ℓ → ∀ x : Fin M → Seg b k ℓ, (∀ i, GoodSeg (x i).1.2) →
      ∑ y : Fin M → Seg b k ℓ, pathProb y * overlap lam ρ (pathLetters x) (pathLetters y)
        ≤ (∑ τ : Fin M → Fin k,
            overlapValue (2 * (b + k : ℕ) / (1 + ρ - sOf lam)) (goodMass b ℓ)
              (List.ofFn fun i => (x i, τ i)) 0 0) / (k : ℝ) ^ M

/-- The induction backwards over the segments. -/
def PathValuePiece : Prop :=
  ∀ (b k ℓ : ℕ) (c h C0 C1 : ℝ), 1 ≤ b → 1 ≤ k → 1 ≤ ℓ → 1 / 2 ≤ goodMass b ℓ → 0 ≤ c →
    1 ≤ h → 0 < C0 → 0 < C1 → 2 * h * C0 ≤ (b : ℝ) ^ 4 →
    (∀ n ∈ Finset.Ico ℓ (2 * ℓ), ∀ w : Fin n → Fin b × Bool, GoodSeg w →
      ShortBounds C0 ℓ (vset w)) →
    (∀ (q : ℕ) (w : Fin q → Fin b × Bool) (S' : Finset (Site b)), ℓ ≤ q → q < 2 * ℓ → GoodSeg w →
      (S' = ∅ ∨ ShortBounds C0 ℓ S') → S'.card ≤ 2 * ℓ → ∀ y : Site b,
      (∑ n ∈ Finset.Ico ℓ (2 * ℓ),
          (segOp (c / (2 * b)) w)^[n]
            (fun z => (open Classical in 1 + c * (if z = pos w q then 1 else 0)) * vS h S' z) y)
        / ℓ ≤ C1 * vS h (vset w) y) →
    ∀ l : List (Seg b k ℓ × Fin k), (∀ z ∈ l, GoodSeg z.1.1.2) →
      overlapValue c (goodMass b ℓ) l 0 0 ≤ (1 + h) * max 1 (4 * C1) ^ agreeCount l 0

/-! ## Survival above `s` -/

/-- There are random self-avoiding paths of every length whose overlap has mean at most `C / δ`. -/
def PathsPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ δ : ℝ, K / d ≤ δ → δ ≤ uOf lam → ∀ M : ℕ,
      ∃ (S : Finset (List (Fin d × Bool))) (wt : List (Fin d × Bool) → ℝ),
        (∀ X ∈ S, 0 ≤ wt X ∧ SelfAvoiding X ∧ M ≤ X.length ∧
          M ≤ ∑ i, (endOf X i).natAbs) ∧
        ∑ X ∈ S, wt X = 1 ∧
        ∑ X ∈ S, ∑ Y ∈ S, wt X * wt Y * overlap lam (sOf lam + δ) X Y ≤ C / δ

def PathsStep : Prop :=
  PathBuildPiece → PathOverlapPiece → PathValuePiece → HeatPiece → ShortPiece → SegmentPiece →
    OrientedPiece → PathsPiece

/-- Survival with probability of order `δ`. -/
def SuperPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ δ : ℝ, K / d ≤ δ → δ ≤ uOf lam → c * δ ≤ theta d lam (sOf lam + δ)

def SuperStep : Prop :=
  MeasurePiece → GoodPiece → RetainedVisitedPiece → EdgeLawPiece → WeightPiece → PathsPiece →
    GapPiece → FreshPiece → SuperPiece

/-! ## Changing the density -/

/-- The relative entropy of two coins. -/
noncomputable def klBern (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- The first `k` answers when the bits `a` are asked in the order `next`. -/
def answers {ι : Type} (next : List Bool → Option ι) (a : ι → Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => match next (answers next a k) with
    | none => answers next a k
    | some i => answers next a k ++ [a i]

/-- Bits asked one at a time, each at most once: the entropy of an event is at most the entropy of
one bit times the mean number of questions. -/
def AdaptivePiece : Prop :=
  ∀ (ι Ξ : Type) [Countable ι] [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (next : Ξ → List Bool → Option ι) (N : ℕ) (A : Set (Ξ × List Bool)),
    (∀ l, Measurable fun ξ => (next ξ l).isSome) →
    (∀ (l : List Bool) (i : ι), MeasurableSet {ξ | next ξ l = some i}) →
    (∀ l, MeasurableSet {ξ | (ξ, l) ∈ A}) →
    (∀ ξ l, (next ξ l).isSome → l.length < N) →
    (∀ ξ (l : List Bool) (j k : ℕ), j < k → k ≤ l.length → (next ξ (l.take k)).isSome →
      next ξ (l.take j) ≠ next ξ (l.take k)) →
    ∀ r t : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
      let P := fun ρ : ℝ => (Measure.infinitePi fun _ : ι => coin ρ).prod μ
      let E := {z : (ι → Bool) × Ξ | (z.2, answers (next z.2) z.1 N) ∈ A}
      klBern ((P r).real E) ((P t).real E)
        ≤ klBern r t * ∫ z, ((answers (next z.2) z.1 N).length : ℝ) ∂P r

/-- The exploration of the range up to `n` sites is such a sequence of questions. -/
def ExplorationPiece : Prop :=
  LeastActionPiece → BoxStablePiece → ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
    ∃ (next : (Site d → ℕ → Instr d) → List Bool → Option (Site d))
      (A : Set ((Site d → ℕ → Instr d) × List Bool)),
      (∀ l, Measurable fun ξ => (next ξ l).isSome) ∧
      (∀ l i, MeasurableSet {ξ | next ξ l = some i}) ∧
      (∀ l, MeasurableSet {ξ | (ξ, l) ∈ A}) ∧
      (∀ ξ l, (next ξ l).isSome → l.length < n) ∧
      (∀ ξ (l : List Bool) (j k : ℕ), j < k → k ≤ l.length → (next ξ (l.take k)).isSome →
        next ξ (l.take j) ≠ next ξ (l.take k)) ∧
      ∀ ω : Env d, Good ω →
        ((n : ℕ∞) ≤ R ω ↔ (ω.2, answers (next ω.2) ω.1 n) ∈ A) ∧
        ((answers (next ω.2) ω.1 n).length : ℕ∞) + 1 ≤ min (R ω) n

/-- The entropy bound for the range. -/
def ExplorePiece : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ n : ℕ, 1 ≤ n →
    ∀ r t : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
      klBern (Pr d lam r {ω | (n : ℕ∞) ≤ R ω}) (Pr d lam t {ω | (n : ℕ∞) ≤ R ω})
        ≤ klBern r t * ∫ ω, (((min (R ω) n).toNat : ℝ) - 1) ∂law d lam r

def ExploreStep : Prop :=
  AdaptivePiece → ExplorationPiece → MeasurePiece → LeastActionPiece → BoxStablePiece →
    GoodPiece → ExplorePiece

/-- The upper bound for the range. -/
def RangeUpperPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ t ∈ Set.Icc (sOf lam) 1,
    ∀ n : ℕ, 1 ≤ n →
      Pr d lam t {ω | (n : ℕ∞) ≤ R ω} ≤ C * (t - sOf lam + (n : ℝ) ^ (-(1 / 2) : ℝ))

def RangeUpperStep : Prop :=
  MeasurePiece → FirstBoundPiece → ExplorePiece → TransferPiece → GoodPiece → RangeUpperPiece

/-- The range is monotone in the density. -/
def RangeMonoPiece : Prop :=
  MeasurePiece → GoodPiece → TransferPiece →
    ∀ (d : ℕ) (lam ρ ρ' : ℝ), 1 ≤ d → 0 < lam → 0 ≤ ρ → ρ ≤ ρ' → ρ' ≤ 1 → ∀ n : ℕ,
      Pr d lam ρ {ω | (n : ℕ∞) ≤ R ω} ≤ Pr d lam ρ' {ω | (n : ℕ∞) ≤ R ω}

/-- The lower bound for the range at density `s`. -/
def RangeLowerPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ A * (d : ℝ) ^ 2 →
      c * (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ Pr d lam (sOf lam) {ω | (n : ℕ∞) ≤ R ω}

def RangeLowerStep : Prop :=
  MeasurePiece → GoodPiece → FreshPiece → SuperPiece → RangeUpperPiece → ExplorePiece →
    TransferPiece → RangeLowerPiece

/-! ## The number of jumps -/

/-- Every visited site but the origin was entered by a jump. -/
def RangeJumpsPiece : Prop :=
  LeastActionPiece → GoodPiece → MeasurePiece →
    ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ᵐ ω ∂law d lam ρ, R ω ≤ J ω + 1

/-- Adjacency in `ℤ^d`, inside `S`. -/
def Joined (S : Finset (Site d)) (x y : Site d) : Prop :=
  x ∈ S ∧ y ∈ S ∧ ∃ p, y = nbr x p

/-- There are at most `(2 d)^(2 (r - 1))` connected sets of `r` sites containing the origin. -/
def CountPiece : Prop :=
  ∀ (d r : ℕ), 1 ≤ d → 1 ≤ r → ∃ T : Finset (Finset (Site d)), T.card ≤ (2 * d) ^ (2 * (r - 1)) ∧
    ∀ S : Finset (Site d), (0 : Site d) ∈ S → S.card = r →
      (∀ x ∈ S, Relation.ReflTransGen (Joined S) 0 x) → S ∈ T

/-- A function on a small set which the killed walk shrinks. -/
def ShrinkPiece : Prop :=
  HeatPiece → ∀ A : ℝ, 0 < A → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ S : Finset (Site d),
    (S.card : ℝ) ≤ A * (d : ℝ) ^ 2 → ∃ f : Site d → ℝ, ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ d ∧
      (open Classical in ∑ p : Fin d × Bool, if nbr x p ∈ S then f (nbr x p) else 0) / (2 * d)
        ≤ (d : ℝ) ^ (-(1 / 8) : ℝ) * f x

/-- The weight along the jumps. -/
def WeightedJumpsPiece : Prop :=
  MeasurePiece → GoodPiece → FreshPiece → LeastActionPiece →
    ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (S : Finset (Site d)) (f : Site d → ℝ) (a F : ℝ), 0 ≤ a → 1 ≤ F →
        (∀ x ∈ S, 1 ≤ f x ∧ f x ≤ F ∧
          (open Classical in ∑ p : Fin d × Bool, if nbr x p ∈ S then f (nbr x p) else 0) / (2 * d)
            ≤ a * f x) →
        ∀ n : ℕ, Pr d lam ρ {ω | (n : ℕ∞) ≤ J ω ∧ Visited ω ⊆ ↑S} ≤ a ^ n * F ^ S.card

/-- Many jumps in a small range are very unlikely. -/
def ConfinedPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ A * (d : ℝ) ^ 2 →
      Pr d lam ρ {ω | (n : ℕ∞) ≤ J ω ∧ 64 * R ω ≤ n} ≤ C * (d : ℝ) ^ (-((n : ℝ) / 16))

def ConfinedStep : Prop :=
  MeasurePiece → GoodPiece → CountPiece → ShrinkPiece → WeightedJumpsPiece → HeatPiece →
    FreshPiece → LeastActionPiece → ConfinedPiece

end ArwThreshold
