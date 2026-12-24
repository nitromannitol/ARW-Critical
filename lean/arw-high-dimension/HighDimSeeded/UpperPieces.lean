/-
The pieces of the upper half of the seeded theorem which the tail laws and the reading of the walk
do not use. Definitions and `def ... : Prop` only; nothing here is proved. A claim is named
`..Goal`; the piece that proves it is named `..Stmt` and takes what it uses as hypotheses. A
`..Stmt` without hypotheses stands alone. The other pieces are in `TailPieces`.

Compiled as the module `HighDimSeeded.UpperPieces`.

Line numbers are those of polynomial.tex (SHA256 c71f7bec56b3).
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

/-! ## Exploration in any order -/

/-- Two directions, the fresh bit and the proposed old bit. -/
abbrev XMark (d : ℕ) := Site d × Site d × Bool × Bool

noncomputable def xLaw (d : ℕ) (lam r : ℝ) : Measure (ℕ → XMark d) :=
  Measure.infinitePi fun _ : ℕ =>
    (stepLaw d).prod ((stepLaw d).prod ((coin01 (sOf lam)).prod (coin01 r)))

/-- The stored bits of the used sites and the pending arrivals. -/
structure XState (d : ℕ) where
  bits : Site d → Option Bool
  pending : List (Site d)

/-- One arrival at the origin, which has no sleeper. -/
def xinit (d : ℕ) : XState d := ⟨Function.update (fun _ => none) 0 (some false), [0]⟩

/-- Process the pending arrival number `i`: it emits `1 + a - b` jumps. -/
def xstep {d : ℕ} (s : XState d) (i : Option ℕ) (m : XMark d) : XState d :=
  match i with
  | none => s
  | some i =>
    if h : i < s.pending.length then
      let y := s.pending[i]
      let a := (s.bits y).getD m.2.2.2
      let b := m.2.2.1
      ⟨Function.update s.bits y (some b),
        s.pending.eraseIdx i ++ (if b && !a then [] else [y + m.1]) ++
          (if a && !b then [y + m.2.1] else [])⟩
    else s

/-- A strategy chooses, from the marks read so far, the arrival to process next. -/
abbrev Strategy (d : ℕ) := List (XMark d) → Option ℕ

def xrun {d : ℕ} (s₀ : XState d) (σ : Strategy d) (ω : ℕ → XMark d) : ℕ → XState d
  | 0 => s₀
  | k + 1 => xstep (xrun s₀ σ ω k) (σ ((List.range k).map ω)) (ω k)

def xvisited {d : ℕ} (s : XState d) : Set (Site d) := {x | s.bits x ≠ none ∨ x ∈ s.pending}

/-- The number of visited sites is unbounded. -/
def XSurvives {d : ℕ} (s₀ : XState d) (σ : Strategy d) (ω : ℕ → XMark d) : Prop :=
  ∀ n : ℕ, ∃ k, (n : ℕ∞) ≤ (xvisited (xrun s₀ σ ω k)).encard

/-- Lemma `sb:lem:abelian` (ii) in the form used: an exploration in any order, which may leave
arrivals pending for ever, visits no more than the walk. -/
def AnyOrderStmt : Prop :=
  ∀ (d : ℕ) (lam r : ℝ) (σ : Strategy d), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    (∀ n : ℕ, (xLaw d lam r).real {ω | ∃ k, (n : ℕ∞) ≤ (xvisited (xrun (xinit d) σ ω k)).encard}
        ≤ (law d lam r).real {ω | (n : ℕ∞) ≤ R ω}) ∧
    (xLaw d lam r).real {ω | XSurvives (xinit d) σ ω} ≤ theta d lam r

/-- From a state of a given kind survival has probability at least `1 - η`; then `1 - η` times
the probability of reaching such a state is at most `θ`. -/
def ConcatGoal : Prop :=
  ∀ (d : ℕ) (lam r : ℝ) (σ : Strategy d) (N : ℕ) (η : ℝ) (A : XState d → Prop),
    0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → η ≤ 1 →
    (∀ s, A s → ∃ σ' : Strategy d, 1 - η ≤ (xLaw d lam r).real {ω | XSurvives s σ' ω}) →
      (1 - η) * (xLaw d lam r).real {ω | A (xrun (xinit d) σ ω N)} ≤ theta d lam r

def ConcatStmt : Prop :=
  AnyOrderStmt → ConcatGoal

/-! ## The constants (l.140-145, l.190) -/

def a₀ (k : ℕ) : ℕ := 3 * k + 3
def m₀ (k : ℕ) : ℕ := 10 * (k + 3)
def Hh (h : ℕ) : ℕ := 100 * h
def Sh (h : ℕ) : ℕ := 10 * Hh h
def Qh (h : ℕ) : ℕ := 2 * ∑ j ∈ Finset.range (8 * Sh h + 1), 3 ^ j + 1

/-- The projection on the first two coordinates. -/
def proj2 {d : ℕ} (x : Site d) : ℝ × ℝ :=
  if h : 2 ≤ d then ((x ⟨0, by omega⟩ : ℝ), (x ⟨1, by omega⟩ : ℝ)) else 0

/-- The sup norm in the plane. -/
def nrm (v : ℝ × ℝ) : ℝ := max |v.1| |v.2|

def dist1 {d : ℕ} (x y : Site d) : ℕ := ∑ i, (x i - y i).natAbs

/-- `E` is a set of admissible pending starts of the state `s`: unused sites, pairwise farther
than `S` apart and from the reserved set `U`, each with at most `Q` used sites within `H`. -/
def Starts {d : ℕ} (h : ℕ) (s : XState d) (U : Set (Site d)) (E : Finset (Site d)) : Prop :=
  (∀ x ∈ E, x ∈ s.pending ∧ s.bits x = none) ∧
  (∀ x ∈ E, ∀ y ∈ E, x ≠ y → Sh h < dist1 x y) ∧
  (∀ x ∈ E, ∀ y ∈ U, Sh h < dist1 x y) ∧
  (∀ x ∈ E, {y | s.bits y ≠ none ∧ dist1 x y ≤ Hh h}.encard ≤ (Qh h : ℕ∞))

/-- The state after the stopping of Lemma `pol:lem:stop` (ii). -/
def Admissible (d k h : ℕ) (c : ℝ) (s : XState d) : Prop :=
  ∃ (E : Finset (Site d)) (w : ℝ × ℝ), Starts h s ∅ E ∧ (∀ x ∈ E, proj2 x = w) ∧
    c * (2 * d : ℝ) ^ (m₀ k - 2 * a₀ k) ≤ E.card ∧
    {x | s.bits x ≠ none}.Finite ∧ {x | s.bits x ≠ none}.ncard < (2 * d) ^ Bk k

/-- One trial (l.222-236). With `n = ⌊K/e⌋`, `e = min ε (1/D)`, `L = √(n/d)`, `b = ⌈R₀ n⌉`: from
`b` admissible starts in the square of side `L` at `w`, some strategy run for finitely many steps
reaches, with probability at least `1 - η`, `b` admissible starts in the squares at the four
neighbouring centres, while it uses at most `D^B` further sites, all within `28 L` of `w`. -/
def TrialGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → (∀ᶠ d in atTop, tauOf d ^ k ≤ ε d) →
    ∀ η : ℝ, 0 < η → ∃ K R₀ : ℝ, 0 < K ∧ 0 < R₀ ∧ ∀ᶠ d in atTop,
      let n : ℕ := ⌊K / min (ε d) (tauOf d)⌋₊
      let L : ℝ := Real.sqrt (n / d)
      let b : ℕ := ⌈R₀ * n⌉₊
      ∀ (w : ℝ × ℝ) (s : XState d) (U : Set (Site d)) (E : Finset (Site d)),
        Starts h s U E → b ≤ E.card → (∀ x ∈ E, nrm (proj2 x - w) ≤ L) →
        {y | (s.bits y ≠ none ∨ y ∈ U) ∧ nrm (proj2 y - w) ≤ 28 * L + 2 * Sh h}.Finite →
        {y | (s.bits y ≠ none ∨ y ∈ U) ∧ nrm (proj2 y - w) ≤ 28 * L + 2 * Sh h}.ncard
            ≤ (2 * d) ^ (Bk k + 2) →
        ∃ (σ : Strategy d) (N : ℕ),
          (∀ ω, ∃ V : Finset (Site d), V.card ≤ (2 * d) ^ Bk k ∧
            (∀ y ∈ V, nrm (proj2 y - w) ≤ 28 * L) ∧
            (∀ y ∈ V, ∀ u ∈ U, Hh h < dist1 y u) ∧
            ∀ y, (xrun s σ ω N).bits y ≠ none → s.bits y ≠ none ∨ y ∈ V) ∧
          1 - η ≤ (xLaw d lam (rh d lam h + min (ε d) (tauOf d))).real {ω |
            ∀ w' ∈ ({w + (10 * L, 0), w - (10 * L, 0), w + (0, 10 * L), w - (0, 10 * L)} :
                Set (ℝ × ℝ)),
              ∃ E' : Finset (Site d), Starts h (xrun s σ ω N) U E' ∧ b ≤ E'.card ∧
                ∀ x ∈ E', nrm (proj2 x - w') ≤ L}

/-! ## Percolation over adaptive trials (l.236-246) -/

/-- The four neighbours in the plane lattice. -/
def nbr2 (z : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(z.1 + 1, z.2), (z.1 - 1, z.2), (z.1, z.2 + 1), (z.1, z.2 - 1)]

/-- The sites seen and the queue of sites not yet examined. -/
structure Cl where
  seen : List (ℤ × ℤ)
  queue : List (ℤ × ℤ)
  openCount : ℕ

/-- Examine the next site of the queue; `true` means it is open. -/
def clStep (c : Cl) (o : Bool) : Cl :=
  match c.queue with
  | [] => c
  | z :: q =>
    if o then
      let new := (nbr2 z).filter fun y => y ∉ c.seen
      ⟨c.seen ++ new, q ++ new, c.openCount + 1⟩
    else ⟨c.seen, q, c.openCount⟩

/-- The cluster of the origin after `n` examinations. -/
def clRun (b : ℕ → Bool) (n : ℕ) : Cl :=
  ((List.range n).map b).foldl clStep ⟨[0], [0], 0⟩

/-- If every examination succeeds with probability at least `1 - η` whatever happened before,
then the cluster is infinite with probability close to `1`. -/
def PercStmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ →
    (∀ (n : ℕ) (past : Fin n → Bool),
      (1 - η) * μ.real {b | ∀ i : Fin n, b i = past i}
        ≤ μ.real {b | (∀ i : Fin n, b i = past i) ∧ b n = true}) →
    1 - ε ≤ μ.real {b | ∀ N : ℕ, ∃ n, N ≤ (clRun b n).openCount}

/-- Thinning (l.222): what some strategy achieves at a density, some strategy achieves at every
larger density. -/
def ThinStmt : Prop :=
  ∀ (d : ℕ) (lam r' r : ℝ) (σ : Strategy d) (s : XState d), 0 < d → 0 < lam →
    0 ≤ r' → r' ≤ r → r ≤ 1 →
    ∃ σ' : Strategy d, (xLaw d lam r').real {ω | XSurvives s σ ω}
      ≤ (xLaw d lam r).real {ω | XSurvives s σ' ω}

/-- From an admissible state some strategy survives with probability close to `1` (l.248). -/
def FromFrontierGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → (∀ᶠ d in atTop, tauOf d ^ k ≤ ε d) →
    ∀ c η : ℝ, 0 < c → 0 < η → ∀ᶠ d in atTop, ∀ s : XState d, Admissible d k h c s →
      ∃ σ : Strategy d, 1 - η ≤ (xLaw d lam (rh d lam h + ε d)).real {ω | XSurvives s σ ω}

def FromFrontierStmt : Prop :=
  ThinStmt → TrialGoal → PercStmt → RhRootGoal → FromFrontierGoal

/-! ## A finite chain which moves in the plane -/

section Chain
variable {S : Type} [Fintype S] [DecidableEq S]

def vdot (θ : ℝ × ℝ) (v : ℤ × ℤ) : ℝ := θ.1 * v.1 + θ.2 * v.2

noncomputable def osc (φ : S → ℝ) : ℝ := (⨆ s, φ s) - ⨅ s, φ s

/-- The corrector `g_θ = Σ T^i f_θ`. -/
noncomputable def corr (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ) (θ : ℝ × ℝ) (s : S) : ℝ :=
  ∑' i : ℕ, (T ^ i).mulVec (fun t => ∑ t', T t t' * vdot θ (ξ t')) s

/-- The conditional variance of one martingale increment. -/
noncomputable def bvar (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ) (θ : ℝ × ℝ) (s : S) : ℝ :=
  ∑ t, T s t * (vdot θ (ξ t) + corr T ξ θ t - corr T ξ θ s) ^ 2

open scoped Classical in
/-- `E[Φ(t_k, x + X_k); all positions up to step k lie in G]` from the state `s`. -/
noncomputable def walkE (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ) (G : ℤ × ℤ → Prop)
    (Φ : S → ℤ × ℤ → ℝ) : ℕ → S → ℤ × ℤ → ℝ
  | 0, s, x => if G x then Φ s x else 0
  | k + 1, s, x => if G x then ∑ t, T s t * walkE T ξ G Φ k t (x + ξ t) else 0

/-- The hypotheses (H1)-(H3) of the chain, with `D = 2d`. -/
def ChainHyp (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ) (ϖ : S → ℝ) (h : ℕ) (C₁ : ℝ) (d : ℕ) : Prop :=
  (∀ s t, 0 ≤ T s t) ∧ (∀ s, ∑ t, T s t = 1) ∧
  (∀ s, (ξ s).1.natAbs + (ξ s).2.natAbs ≤ 1) ∧
  (∀ s, 0 ≤ ϖ s) ∧ (∑ s, ϖ s = 1) ∧ (∀ t, ∑ s, ϖ s * T s t = ϖ t) ∧
  C₁ ≤ d ∧ 1 ≤ d ∧
  (∀ φ : S → ℝ, osc ((T ^ h).mulVec φ) ≤ C₁ / (2 * d) * osc φ) ∧
  (∀ θ : ℝ × ℝ, ∑ s, ϖ s * ∑ t, T s t * vdot θ (ξ t) = 0) ∧
  (∀ θ : ℝ × ℝ, θ.1 ^ 2 + θ.2 ^ 2 = 1 →
    1 / (2 * d) ≤ ∑ s, ϖ s * bvar T ξ θ s ∧ ∑ s, ϖ s * bvar T ξ θ s ≤ 3 / (2 * d))

end Chain

/-- Steps 1-3: second and fourth moments of the martingale. -/
def MomentStmt : Prop :=
  ∀ (h : ℕ) (C₁ : ℝ), 1 ≤ h → 0 < C₁ → ∃ A₂ A₄ : ℝ, 0 < A₂ ∧ 0 < A₄ ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ)
      (ϖ : S → ℝ) (d : ℕ), ChainHyp T ξ ϖ h C₁ d → ∀ q : ℕ, 4 * A₂ ≤ (q : ℝ) / d →
      ∀ θ : ℝ × ℝ, θ.1 ^ 2 + θ.2 ^ 2 = 1 → ∀ s : S,
        let M : S → ℤ × ℤ → ℝ := fun t x => vdot θ x + corr T ξ θ t - corr T ξ θ s
        walkE T ξ (fun _ => True) M q s 0 = 0 ∧
        (q : ℝ) / d / 4 ≤ walkE T ξ (fun _ => True) (fun t x => M t x ^ 2) q s 0 ∧
        walkE T ξ (fun _ => True) (fun t x => M t x ^ 2) q s 0 ≤ 3 * ((q : ℝ) / d) ∧
        walkE T ξ (fun _ => True) (fun t x => M t x ^ 4) q s 0 ≤ A₄ * ((q : ℝ) / d) ^ 2

/-- Step 4: one block. -/
def BlockGoal : Prop :=
  ∀ (h : ℕ) (C₁ : ℝ), 1 ≤ h → 0 < C₁ → ∃ α p₁ A ρ₀ : ℝ, 0 < α ∧ 0 < p₁ ∧ 0 < A ∧ 0 < ρ₀ ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ)
      (ϖ : S → ℝ) (d : ℕ), ChainHyp T ξ ϖ h C₁ d → ∀ q : ℕ, ρ₀ ≤ Real.sqrt (q / d) →
      ∀ θ : ℝ × ℝ, θ.1 ^ 2 + θ.2 ^ 2 = 1 → ∀ s : S,
        p₁ ≤ walkE T ξ (fun x => nrm (x.1, x.2) ≤ A * Real.sqrt (q / d))
          (fun _ x => if α * Real.sqrt (q / d) ≤ vdot θ x then 1 else 0) q s 0

def BlockStmt : Prop :=
  MomentStmt → BlockGoal

/-- Step 5, Lemma A: steering by blocks. -/
def SteerGoal : Prop :=
  ∀ (h : ℕ) (C₁ : ℝ), 1 ≤ h → 0 < C₁ → ∃ p L₁ : ℝ, 0 < p ∧ 0 < L₁ ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ)
      (ϖ : S → ℝ) (d : ℕ), ChainHyp T ξ ϖ h C₁ d → ∀ n : ℕ, L₁ ≤ Real.sqrt (n / d) →
      ∀ y : ℝ × ℝ, nrm y ≤ 11 * Real.sqrt (n / d) → ∀ s : S,
        p ≤ walkE T ξ (fun x => nrm (((x.1 : ℝ), (x.2 : ℝ)) - y) ≤ 17 * Real.sqrt (n / d))
          (fun _ x => if nrm (((x.1 : ℝ), (x.2 : ℝ)) - y) ≤ Real.sqrt (n / d) / 2 - h then 1 else 0)
          (n - h) s 0

def SteerStmt : Prop :=
  BlockGoal → SteerGoal

/-! ## The tilted chain on states which keep their directions -/

/-- `(step, old, fresh, first, child 0, child 1)` with the true step. -/
abbrev ONode (d : ℕ) := (Fin d × Bool) × Bool × Bool × Bool × Bool × Bool
abbrev OState (d h : ℕ) := Fin (2 ^ h - 1) → Option (ONode d)
abbrev OForest (d : ℕ) := ℕ → Option (ONode d)

def opos {d : ℕ} (F : OForest d) : ℕ → Site d
  | 0 => 0
  | k + 1 => opos F (parent (k + 1)) + (F (k + 1)).elim 0 (fun n => nbr (0 : Site d) n.1)
  termination_by k => k
  decreasing_by unfold parent; omega

/-- Process the vertex `k` with direction, fresh bit and proposed old bit `c`; `p = 1`. -/
def oAdd {d : ℕ} (F : OForest d) (k : ℕ) (c : (Fin d × Bool) × Bool × Bool) : OForest d :=
  let x := opos F (parent k) + nbr (0 : Site d) c.1
  let prior := (Finset.range k).filter fun j => (F j).isSome = true ∧ opos F j = x
  let old : Bool := if hp : prior.Nonempty then (F (prior.max' hp)).elim false (fun n => n.2.2.1)
    else c.2.2
  Function.update F k (some (c.1, old, c.2.1, !decide prior.Nonempty, !(c.2.1 && !old),
    old && !c.2.1))

noncomputable def oExplore {d : ℕ} (lam r : ℝ) (Φ : OForest d → ℝ) : List ℕ → OForest d → ℝ
  | [], F => Φ F
  | k :: ks, F =>
    if (F (parent k)).elim false
        (fun n => if childNo k = 0 then n.2.2.2.2.1 else n.2.2.2.2.2) then
      ∑ c : (Fin d × Bool) × Bool × Bool,
        (1 / (2 * d) : ℝ) * (if c.2.1 then sOf lam else 1 - sOf lam) *
          (if c.2.2 then r else 1 - r) * oExplore lam r Φ ks (oAdd F k c)
    else oExplore lam r Φ ks F

def oForest {d h : ℕ} (t : OState d h) : OForest d := fun k =>
  if hk : k < 2 ^ h - 1 then t ⟨k, hk⟩ else none

open scoped Classical in
/-- Mean offspring of states which keep their directions. -/
noncomputable def oMat (d h : ℕ) (lam r : ℝ) : Matrix (OState d h) (OState d h) ℝ := fun t t' =>
  oExplore lam r (fun F => ∑ w : Fin 2,
      if (F (w.val + 1)).isSome = true ∧ (fun j => F (subIx w.val j.val)) = t' then 1 else 0)
    (List.range' (2 ^ h - 1) (2 ^ h)) (oForest t)

/-- The class of a state: axes renumbered in the order of first appearance. -/
def oCanon {d h : ℕ} (t : OState d h) : RawState h := fun j =>
  (t j).map fun n =>
    if j.val = 0 then ((0, true), n.2)
    else
      let F := oForest t
      let same := (Finset.range (j.val + 1)).filter fun i =>
        i ≠ 0 ∧ (F i).elim false (fun m => decide (m.1.1 = n.1.1)) = true
      let i0 := if hs : same.Nonempty then same.min' hs else j.val
      let used := ((Finset.range i0).filter fun i => i ≠ 0).biUnion fun i =>
        (F i).elim ∅ (fun m => {m.1.1})
      ((Fin.ofNat (2 ^ (h + 1)) used.card,
        decide ((F i0).elim true (fun m => m.1.2) = n.1.2)), n.2)

open scoped Classical in
noncomputable def oV {d h : ℕ} (V : State h → ℝ) (t : OState d h) : ℝ :=
  if hc : IsState (oCanon t) then V ⟨_, hc⟩ else 0

/-- The states of the tilted chain. -/
abbrev TS {d h : ℕ} (V : State h → ℝ) := {t : OState d h // 0 < oV V t}

noncomputable instance {d h : ℕ} (V : State h → ℝ) : Fintype (TS (d := d) V) :=
  Fintype.ofFinite _

noncomputable instance {d h : ℕ} (V : State h → ℝ) : DecidableEq (TS (d := d) V) :=
  Classical.decEq _

/-- The chain goes to a child `t'` with weight `V(t') / (γ V(t))`. -/
noncomputable def tiltMat (d h : ℕ) (lam r γ : ℝ) (V : State h → ℝ) :
    Matrix (TS (d := d) V) (TS (d := d) V) ℝ := fun t t' =>
  oMat d h lam r t.1 t'.1 * oV V t'.1 / (γ * oV V t.1)

/-- The projected step which led to the state. -/
def tiltStep {d h : ℕ} (V : State h → ℝ) (t : TS (d := d) V) : ℤ × ℤ :=
  (oForest t.1 0).elim 0 fun n =>
    (if n.1.1.val = 0 then (if n.1.2 then 1 else -1) else 0,
     if n.1.1.val = 1 then (if n.1.2 then 1 else -1) else 0)

/-- Steps 6-7: the rows sum to `1` and `h` steps forget the start up to `O(1/D)`. -/
def TiltMixGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h → ∃ (C₁ ρ : ℝ) (d₀ : ℕ), 0 < C₁ ∧ 0 < ρ ∧
    ∀ d, d₀ ≤ d → ∀ r, |r - sOf lam| ≤ ρ → ∀ γ V, PerronData lam h d r γ V →
      Nonempty (TS (d := d) V) ∧ (∀ s t, 0 ≤ tiltMat d h lam r γ V s t) ∧
      (∀ s, ∑ t, tiltMat d h lam r γ V s t = 1) ∧
      ∀ φ : TS (d := d) V → ℝ,
        osc ((tiltMat d h lam r γ V ^ h).mulVec φ) ≤ C₁ / (2 * d) * osc φ

def TiltMixStmt : Prop :=
  PerronGoal → StateRankStmt → TiltMixGoal

/-- Step 8: the stationary law, no drift, and the variance. -/
def TiltVarGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h → ∃ (ρ : ℝ) (d₀ : ℕ), 0 < ρ ∧
    ∀ d, d₀ ≤ d → ∀ r, |r - sOf lam| ≤ ρ → ∀ γ V, PerronData lam h d r γ V →
      ∃ ϖ : TS (d := d) V → ℝ,
        (∀ s, 0 ≤ ϖ s) ∧ (∑ s, ϖ s = 1) ∧
        (∀ t, ∑ s, ϖ s * tiltMat d h lam r γ V s t = ϖ t) ∧
        (∀ θ : ℝ × ℝ, ∑ s, ϖ s * ∑ t, tiltMat d h lam r γ V s t * vdot θ (tiltStep V t) = 0) ∧
        ∀ θ : ℝ × ℝ, θ.1 ^ 2 + θ.2 ^ 2 = 1 →
          1 / (2 * d) ≤ ∑ s, ϖ s * bvar (tiltMat d h lam r γ V) (tiltStep V) θ s ∧
          ∑ s, ϖ s * bvar (tiltMat d h lam r γ V) (tiltStep V) θ s ≤ 3 / (2 * d)

def TiltVarStmt : Prop :=
  TiltMixGoal → PerronGoal → TiltVarGoal

open scoped Classical in
/-- Many-to-one and step 9: from the chain to the expected number in the tree. -/
noncomputable def ProjectionGoal (d h n : ℕ) (lam r L : ℝ) (x : Site d) (w w' : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (((genSet n).filter fun k => Alive false h ω k ∧ nrm (proj2 (x + pos ω k) - w') ≤ L ∧
      ∀ i ≤ n, nrm (proj2 (x + pos ω (parent^[i] k)) - w) ≤ 27 * L).card : ℝ≥0∞)
    ∂marksLaw d lam r 1

open scoped Classical in
def ManyToOneGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h →
    ∃ (c ρ L₁ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < ρ ∧ 0 < L₁ ∧
    ∀ d, d₀ ≤ d → ∀ r, |r - sOf lam| ≤ ρ → ∀ γ V, PerronData lam h d r γ V →
      ∀ (n : ℕ) (L q : ℝ), L = Real.sqrt (n / d) → L₁ ≤ L → ∀ (x : Site d) (w w' : ℝ × ℝ),
        nrm (proj2 x - w) ≤ L → nrm (w' - w) ≤ 10 * L →
        (∀ s : TS (d := d) V,
          q ≤ walkE (tiltMat d h lam r γ V) (tiltStep V)
            (fun z => nrm (((z.1 : ℝ), (z.2 : ℝ)) - (w' - proj2 x)) ≤ 17 * L)
            (fun _ z => if nrm (((z.1 : ℝ), (z.2 : ℝ)) - (w' - proj2 x)) ≤ L / 2 - h then 1 else 0)
            (n - h) s 0) →
        ENNReal.ofReal (c * γ ^ n * q) ≤ ProjectionGoal d h n lam r L x w w'

def ManyToOneStmt : Prop :=
  StateTreeStmt → ManyToOneGoal

/-- Lemma P: what l.220 is used for. -/
def LemmaPGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h → ∃ (c₀ L₀ ρ : ℝ) (d₀ : ℕ), 0 < c₀ ∧ 0 < L₀ ∧ 0 < ρ ∧
    ∀ d, d₀ ≤ d → ∀ r, |r - sOf lam| ≤ ρ → ∀ γ V, PerronData lam h d r γ V →
      ∀ (n : ℕ) (L : ℝ), L = Real.sqrt (n / d) → L₀ ≤ L → ∀ (x : Site d) (w w' : ℝ × ℝ),
        nrm (proj2 x - w) ≤ L → nrm (w' - w) ≤ 10 * L →
        ENNReal.ofReal (c₀ * γ ^ n) ≤ ProjectionGoal d h n lam r L x w w'

def LemmaPStmt : Prop :=
  SteerGoal → TiltMixGoal → TiltVarGoal → ManyToOneGoal → PerronGoal → LemmaPGoal

open scoped Classical in
/-- `E[N_n²] ≤ C (n + 1) γ^{2n}` for one tree from an i.i.d. root. -/
def SecondMomentGoal : Prop :=
 ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h → ∃ (C ρ : ℝ) (d₀ : ℕ), 0 < ρ ∧
    ∀ d, d₀ ≤ d → ∀ r, |r - sOf lam| ≤ ρ → ∀ γ V, PerronData lam h d r γ V → 1 ≤ γ →
      ∀ n : ℕ, (∫⁻ ω, (((genSet n).filter fun k => Alive false h ω k).card : ℝ≥0∞) ^ 2
          ∂marksLaw d lam r 1) ≤ ENNReal.ofReal (C * (n + 1) * γ ^ (2 * n))

def SecondMomentStmt : Prop :=
  StateTreeStmt → PerronGoal → VStepStmt → SecondMomentGoal

/-! # Stopping (l.189-205) -/

open scoped Classical in
/-- `N_g` in the tree with full history from the single seed. -/
noncomputable def Ng {d : ℕ} (ω : Marks d) (g : ℕ) : ℕ :=
  ((genSet g).filter fun k => Alive true ⊤ ω k).card

open scoped Classical in
/-- The stopping time `T`. -/
noncomputable def stopT {d : ℕ} (k h : ℕ) (ω : Marks d) : ℕ :=
  Nat.find (p := fun T => Ng ω (T + h) = 0 ∨ (2 * d) ^ m₀ k ≤ Ng ω (T + h) ∨ T = (2 * d) ^ a₀ k)
    ⟨(2 * d) ^ a₀ k, Or.inr (Or.inr rfl)⟩

/-- The upper exit. -/
def Up {d : ℕ} (k h : ℕ) (ω : Marks d) : Prop := (2 * d) ^ m₀ k ≤ Ng ω (stopT k h ω + h)

/-- The exposed frontier has the property of Lemma `pol:lem:stop` (ii). -/
def GoodFrontier {d : ℕ} (k h : ℕ) (c : ℝ) (ω : Marks d) : Prop :=
  let g := stopT k h ω + h
  let used : Set (Site d) := {x | ∃ j < 2 ^ g - 1, Alive true ⊤ ω j ∧ pos ω j = x}
  ∃ (E : Finset ℕ) (w : ℝ × ℝ),
    (∀ j ∈ E, j ∈ genSet g ∧ Alive true ⊤ ω j ∧ pos ω j ∉ used ∧ proj2 (pos ω j) = w) ∧
    (∀ i ∈ E, ∀ j ∈ E, i ≠ j → Sh h < dist1 (pos ω i) (pos ω j)) ∧
    (∀ j ∈ E, {y | y ∈ used ∧ dist1 (pos ω j) y ≤ Hh h}.encard ≤ (Qh h : ℕ∞)) ∧
    c * (2 * d : ℝ) ^ (m₀ k - 2 * a₀ k) ≤ E.card ∧ used.ncard < (2 * d) ^ Bk k

/-- Lemma `pol:lem:stop` (i). -/
def StopExitGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → (∀ᶠ d in atTop, tauOf d ^ k ≤ ε d) →
      Tendsto (fun d => (marksLaw d lam (rh d lam h + ε d) 1).real {ω | Up k h ω} / ε d)
        atTop (𝓝 (1 / sOf lam)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ d in atTop,
        theta d lam (rh d lam h + ε d) ≤ (1 + δ) * ε d / sOf lam

/-- Lemma `pol:lem:stop` (ii). -/
def StopFrontierGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → (∀ᶠ d in atTop, tauOf d ^ k ≤ ε d) →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun d =>
          (marksLaw d lam (rh d lam h + ε d) 1).real {ω | Up k h ω ∧ ¬ GoodFrontier k h c ω} /
          (marksLaw d lam (rh d lam h + ε d) 1).real {ω | Up k h ω}) atTop (𝓝 0)

/-- The breadth-first exploration up to the stopping time is a strategy. -/
def BfsStmt : Prop :=
  ∀ (d : ℕ) (lam r c : ℝ) (k h : ℕ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    ∃ (σ : Strategy d) (N : ℕ),
      (marksLaw d lam r 1).real {ω | Up k h ω ∧ GoodFrontier k h c ω}
        ≤ (xLaw d lam r).real {ω | Admissible d k h c (xrun (xinit d) σ ω N)}

/-- The drift of `log (A + Y)` for a multitype binary tree (l.196-199). The constants depend on
a bound `B` of the numbers of pending jumps (in the model `2 ^ h`). -/
def DriftStmt : Prop :=
  ∀ c₁ c₂ B : ℝ, 0 < c₁ → 0 < c₂ → ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] (off : S → Option S × Option S → ℝ)
      (V W : S → ℝ) (γ ε : ℝ) (M : ℕ) (t₀ : S), IsOff off →
      (∀ t, c₁ * W t ≤ V t ∧ V t ≤ c₂ * W t ∧ W t ≤ B ∧ ∃ m : ℕ, W t = m) →
      (∀ t, ∑ c, off t c * (c.1.elim 0 V + c.2.elim 0 V) = γ * V t) →
      (∀ t c, 0 < off t c → c.1.elim 0 W + c.2.elim 0 W ≤ 2 * W t) →
      0 < ε → ε ≤ ε₀ → 1 + ε / 2 ≤ γ → 2 ≤ M →
      (∑' n : ℕ, (gwLaw off) {ξ | ∀ j ≤ n, 0 < genSum t₀ ξ W j ∧ genSum t₀ ξ W j < M})
        ≤ ENNReal.ofReal (C * Real.log M / ε ^ 2)

/-! # Coupling and tails (l.140-188) -/

/-- Proposition `pol:prop:tails` (i): survival in the truncated tree. -/
def BranchSurvivalGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h →
    ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → (∀ᶠ d in atTop, 0 < ε d) →
      Tendsto (fun d => (marksLaw d lam (rh d lam h + ε d) 1).real
          {ω | jumpTotal true h ω = ⊤} / ε d) atTop (𝓝 (1 / sOf lam)) ∧
      ∀ t : State h, Tendsto (fun d =>
          (gwLaw (offAt lam h (rh d lam h + ε d) 1 (tauOf d))).real
            {ξ | ∀ n, 0 < genSum t ξ (fun _ => 1) n} / ε d)
        atTop (𝓝 (stateWidth t / (sOf lam * uOf lam)))

def BranchSurvivalStmt : Prop :=
  ProjectedGoal → PerronGoal → RhRootGoal → StateTreeStmt → StateRankStmt → BranchSurvivalGoal

/-! ## The two pieces of the stopping lemma -/

def StopExitStmt : Prop :=
  DriftStmt → BranchSurvivalGoal → CoupleGoal → WalkTreeGoal → StateTreeStmt → PerronGoal →
    RhRootGoal → StopExitGoal

def StopFrontierStmt : Prop :=
  PointBoundStmt → CoupleGoal → StopExitGoal → RhRootGoal → StopFrontierGoal

/-! # The expansion of `r_h` (l.135-139, l.251-268) -/

/-- The expansion of `r_4` through `D^{-2}`. -/
def D4ExpansionGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    |rh d lam 4 - (sOf lam + sOf lam * uOf lam * tauOf d
        + sOf lam * uOf lam * (2 + uOf lam - 2 * sOf lam * uOf lam) * tauOf d ^ 2)|
      ≤ C * tauOf d ^ 3

/-- The last display of the proof of `d4:lem:expansion`, at `p < 1/8`. -/
def D4MeansGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ p : ℝ, 0 < p → p < 1 / 8 →
    ∃ (C ρ : ℝ) (d₀ : ℕ), 0 < ρ ∧ ∀ d, d₀ ≤ d → ∀ r, |r - sOf lam| ≤ ρ →
      let T := (newMean d lam 4 r p).toReal
      let J₀ := (jumpMean d lam 4 r p).toReal
      let m := uOf lam + r
      let Cr := r * sOf lam - r * m + r * (sOf lam - r)
      |1 / T - (1 - p) * (J₀ / T) - (sOf lam - r + sOf lam * uOf lam *
          (p ^ 2 * m * tauOf d + (p ^ 3 * (Cr - uOf lam * r) +
            p ^ 4 * ((uOf lam ^ 2 + r) * m + m ^ 3 + uOf lam * m ^ 2)) * tauOf d ^ 2))|
        ≤ C * tauOf d ^ 3

/-- Solving `1/T = 0` (l.267). -/
def D4SolveStmt : Prop :=
  D4MeansGoal → WalkReadingStmt → FullHistoryStatement → ModelRationalStatement → RhRootGoal →
    D4ExpansionGoal

/-- One expansion for every `h ≥ 2q` (`pol:lem:compat`). -/
def CompatStmt : Prop :=
  FullHistoryStatement → ModelRationalStatement → RhRootGoal → D4ExpansionGoal →
    RhExpansionStatement

/-! # The two depths, and the rational form (l.134-139) -/

/-- The vertex `k` is reached by retention bits alone. -/
def Retained {d : ℕ} (ω : Marks d) (k : ℕ) : Prop :=
  ∀ m : ℕ, parent^[m] k ≠ 0 → (ω (parent^[m] k)).2.2.2 = true

open scoped Classical in
/-- With `p < 1/8` the tree of any depth is small. The second bound, for every moment,
is for the tree of retention bits alone, which contains the tree of every depth and does not
depend on the steps (l.147). -/
def SubcritStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ p : ℝ, 0 < p → p < 1 / 8 → ∀ m : ℕ, ∃ C : ℝ, ∀ (d : ℕ) (r : ℝ) (h : ℕ∞),
    0 < d → r ∈ Set.Icc (0 : ℝ) 1 →
      (∀ n : ℕ, (∫⁻ ω, (((genSet n).filter fun k => Alive false h ω k).card : ℝ≥0∞)
          ∂marksLaw d lam r p) ≤ ENNReal.ofReal ((2 * p) ^ n)) ∧
      (∫⁻ ω, (∑' k, if Retained ω k then (1 : ℝ≥0∞) else 0) ^ m ∂marksLaw d lam r p)
        ≤ ENNReal.ofReal C

/-! Full and truncated history (l.139-147), in two pieces. -/

open scoped Classical in
/-- The number of vertices reached by retention bits alone. -/
noncomputable def retN {d : ℕ} (ω : Marks d) : ℝ≥0∞ :=
  ∑' k, if Retained ω k then 1 else 0

/-- Two retained vertices at one position, the earlier one outside the subtree which the later one
consults with lookback depth `h`. -/
def FarHit {d : ℕ} (h : ℕ) (ω : Marks d) (j k : ℕ) : Prop :=
  j < k ∧ Retained ω j ∧ Retained ω k ∧ ¬ Below (top (h : ℕ∞) k) j ∧ pos ω j = pos ω k

open scoped Classical in
/-- The number of such pairs. -/
noncomputable def farN {d : ℕ} (h : ℕ) (ω : Marks d) : ℝ≥0∞ :=
  ∑' z : ℕ × ℕ, if FarHit h ω z.1 z.2 then 1 else 0

/-- Deterministic, and the measurability of the two counts. A vertex which exists is retained; a
vertex emits at most two jumps; without a far pair the sets of earlier visits which the two
explorations consult are the same at every existing vertex. -/
def FullHistoryCoupleStmt : Prop :=
  ∀ (d h : ℕ),
    Measurable (retN : Marks d → ℝ≥0∞) ∧ Measurable (farN h : Marks d → ℝ≥0∞) ∧
    ∀ ω : Marks d,
      (∀ h' : ℕ∞, newCount false h' ω ≤ retN ω ∧ jumpTotal false h' ω ≤ 2 * retN ω) ∧
      (farN h ω = 0 → newCount false ⊤ ω = newCount false (h : ℕ∞) ω ∧
        jumpTotal false ⊤ ω = jumpTotal false (h : ℕ∞) ω)

/-- A far pair is at tree distance at least `h + 1 ≥ 2q + 1`; equal positions need an even
distance, so at least `2q + 2`, and `PointBoundStmt` gives `O(d^{-q-1})`. The steps are
independent of the retention bits, on which `retN` and the two vertices being there depend. -/
def FullHistoryPairStmt : Prop :=
  PointBoundStmt → ∀ q h : ℕ, 2 * q ≤ h → ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (lam r p : ℝ), 0 < d →
    ∫⁻ ω, retN ω * farN h ω ∂marksLaw d lam r p
      ≤ ENNReal.ofReal (C * tauOf d ^ (q + 1)) * ∫⁻ ω, retN ω ^ 3 ∂marksLaw d lam r p

/-! `T_h` and `J_h` are rational (l.134-139), in three pieces. -/

section Rational
open Matrix

def RationalZeroStmt : Prop :=
  StateRankStmt → ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∀ r p z : ℝ,
    (1 - z • matAt lam h r p 0).det = 1 - z * (p * (uOf lam + r)) ∧
    initAt lam h false r p 0 ᵥ* (1 - z • matAt lam h r p 0).adjugate
      = initAt lam h false r p 0 ∧
    initAt lam h false r p 0 ⬝ᵥ stateEmit = uOf lam + r

def RationalNonnegStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∀ d : ℕ, 2 ^ (h + 1) ≤ d →
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1,
      (∀ t t' : State h, 0 ≤ matAt lam h r p (tauOf d) t t') ∧
        ∀ t : State h, 0 ≤ initAt lam h false r p (tauOf d) t

/-- Nonnegative matrices near a family which at `τ = 0` has one eigenvalue `μ x` and otherwise
only `0`: the series `Σ ν A ^ n F` converges exactly when `det (1 - A) > 0`, and then
`Σ A ^ n` is `adj (1 - A) / det (1 - A)`. Uniform over a compact set of parameters. -/
def MatrixSeriesStmt : Prop :=
  ∀ (S X : Type) [Fintype S] [DecidableEq S] [TopologicalSpace X] (K : Set X), IsCompact K →
    ∀ (A : X → ℝ → Matrix S S ℝ) (ν : X → ℝ → S → ℝ) (F : S → ℝ) (μ : X → ℝ),
      (∀ t t', Continuous fun q : X × ℝ => A q.1 q.2 t t') →
      (∀ t, Continuous fun q : X × ℝ => ν q.1 q.2 t) → Continuous μ →
      (∀ x ∈ K, 0 ≤ μ x) →
      (∀ x ∈ K, ∀ z : ℝ, (1 - z • A x 0).det = 1 - z * μ x) →
      (∀ x ∈ K, ∀ z : ℝ, ν x 0 ᵥ* (1 - z • A x 0).adjugate = ν x 0) →
      (∀ x ∈ K, ν x 0 ⬝ᵥ F = 1) → (∀ t, 0 ≤ F t) →
      ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ x ∈ K, (∀ t t', 0 ≤ A x τ t t') → (∀ t, 0 ≤ ν x τ t) →
        (Summable (fun n : ℕ => ν x τ ⬝ᵥ (A x τ ^ n).mulVec F) ↔ 0 < (1 - A x τ).det) ∧
        (0 < (1 - A x τ).det → ∀ G : S → ℝ,
          HasSum (fun n : ℕ => ν x τ ⬝ᵥ (A x τ ^ n).mulVec G)
            (ν x τ ⬝ᵥ (1 - A x τ).adjugate.mulVec G / (1 - A x τ).det))

end Rational

/-! # The walk with retention and weak stabilization (l.253-266) -/

noncomputable def δ₀ (d : ℕ) : Site d →₀ ℕ := Finsupp.single 0 1

open scoped Classical in
/-- Extend the list `q` of ordinary topplings until no site has more than it may keep. -/
noncomputable def relExt {d : ℕ} (H : Set (Site d)) (κ : KEnv d) (q : List (Site d)) :
    List (Site d) :=
  if h : ∃ l : List (Site d),
      (∀ (k : ℕ) (hk : k < l.length),
        keepsW H l[k] < actives ((runListK nbr (δ₀ d) κ (q ++ l.take k)).1 l[k])) ∧
      (∀ x, actives ((runListK nbr (δ₀ d) κ (q ++ l)).1 x) ≤ keepsW H x)
  then q ++ h.choose else q

/-- Weak stabilization with `v` held, then `j` releases of the held particle. -/
noncomputable def relList {d : ℕ} (v : Site d) (κ : KEnv d) : ℕ → List (Site d)
  | 0 => relExt {v} κ []
  | j + 1 =>
    let q := relList v κ j
    if 0 < actives ((runListK nbr (δ₀ d) κ q).1 v) then relExt {v} κ (q ++ [v]) else q

/-- `v` holds a particle after `j` releases. -/
def Held {d : ℕ} (v : Site d) (j : ℕ) (κ : KEnv d) : Prop :=
  0 < actives ((runListK nbr (δ₀ d) κ (relList v κ j)).1 v)

/-- `j = 0`: the probability that `v` is visited; `j ≥ 1`: `p_{v,j}`. -/
noncomputable def pRel (d : ℕ) (lam r p : ℝ) (v : Site d) (j : ℕ) : ℝ :=
  (lawK d lam r p).real {κ | Held v j κ}

/-- `T` and `J₀`. -/
noncomputable def Tm (d : ℕ) (lam r p : ℝ) : ℝ := (newMean d lam ⊤ r p).toReal
noncomputable def Jm (d : ℕ) (lam r p : ℝ) : ℝ := (jumpMean d lam ⊤ r p).toReal

/-- `X = Σ_v (P(v visited and finally occupied) - s P(v visited))`. -/
noncomputable def Xm (d : ℕ) (lam r p : ℝ) : ℝ :=
  ∑' v : Site d,
    ((lawK d lam r p).real {κ | v ∈ VisitedK nbr (δ₀ d) κ ∧
        occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 v = true}
      - sOf lam * (lawK d lam r p).real {κ | v ∈ VisitedK nbr (δ₀ d) κ})

/-- Uniformity over `r` near `s` for large `d`, at a fixed `p < 1/8`. -/
def NearS (P : ℝ → ℝ → ℕ → ℝ → ℝ → Prop) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ p : ℝ, 0 < p → p < 1 / 8 → ∃ (C ρ : ℝ) (d₀ : ℕ), 0 < ρ ∧
    ∀ d, d₀ ≤ d → ∀ r, |r - sOf lam| ≤ ρ → P lam p d r C

/-- Particle conservation: `1/T = s - r + (1 - p) J₀/T + X/T`. -/
def ConservGoal : Prop :=
  NearS fun lam p d r _ => Summable (fun v : Site d => pRel d lam r p v 0) ∧
    Tm d lam r p = ∑' v : Site d, pRel d lam r p v 0 ∧ 1 ≤ Tm d lam r p ∧
    1 = Tm d lam r p * (sOf lam - r) + (1 - p) * Jm d lam r p + Xm d lam r p

def ConservStmt : Prop :=
  WalkReadingStmt → SubcritStmt → LeastWStmt → MeasWStmt → ConservGoal

/-- `X = s Σ_v Σ_{j ≥ 1} p_{v,j}`. -/
def ReleaseGoal : Prop :=
  NearS fun lam p d r _ => Summable (fun z : Site d × ℕ => pRel d lam r p z.1 (z.2 + 1)) ∧
    Xm d lam r p = sOf lam * ∑' z : Site d × ℕ, pRel d lam r p z.1 (z.2 + 1)

/-! `X = s Σ_v Σ_{j ≥ 1} p_{v,j}` (l.253-266), in three pieces. -/

/-- The configuration after the list `q`, from one particle at the origin. -/
noncomputable def relSt {d : ℕ} (κ : KEnv d) (q : List (Site d)) : Site d → Option ℕ :=
  (runListK nbr (δ₀ d) κ q).1

/-- `q` is a weak stabilization with `v` held, followed by `j` releases, each followed by a
stabilization with `v` held. -/
def RelChain {d : ℕ} (v : Site d) (κ : KEnv d) : ℕ → List (Site d) → Prop
  | 0, q => LegalW nbr Set.univ {v} (δ₀ d) κ q ∧ StableW nbr Set.univ {v} (δ₀ d) κ q
  | j + 1, q => ∃ q₀ l : List (Site d), RelChain v κ j q₀ ∧ 0 < actives (relSt κ q₀ v) ∧
      q = q₀ ++ v :: l ∧
      (∀ (k : ℕ) (hk : k < l.length),
        keepsW {v} l[k] < actives (relSt κ (q₀ ++ v :: l.take k) l[k])) ∧
      StableW nbr Set.univ {v} (δ₀ d) κ q

/-- `v` holds a particle after `j` releases, for some choice of the stabilizing lists. -/
def RelHeld {d : ℕ} (v : Site d) (j : ℕ) (κ : KEnv d) : Prop :=
  ∃ q, RelChain v κ j q ∧ 0 < actives (relSt κ q v)

/-- The same, and the instruction used by the next release is a sleep. -/
def RelSleep {d : ℕ} (v : Site d) (j : ℕ) (κ : KEnv d) : Prop :=
  ∃ q, RelChain v κ j q ∧ 0 < actives (relSt κ q v) ∧ κ.1.2 v (q.count v) = none

/-- The legal lists of the ordinary walk from one particle have bounded length. -/
def WalkBounded {d : ℕ} (κ : KEnv d) : Prop :=
  ∃ N : ℕ, ∀ l, LegalK nbr (δ₀ d) κ l → l.length ≤ N

def ReleaseFinGoal : Prop :=
  ∀ (d : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    p ∈ Set.Ioo (0 : ℝ) (1 / 8) → ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ

/-- Almost surely the walk makes boundedly many topplings: the range and the number of jumps have
the law of those of the tree, which is finite; and every stack has infinitely many jumps. -/
def ReleaseFinStmt : Prop :=
  WalkReadingStmt → SubcritStmt → ReleaseFinGoal

/-- The releases, in one environment whose walk is bounded. In order: `Held` does not depend on the
chosen lists; two chains of the same length use the same instructions and end in the same state;
after a release which is a sleep `v` is never held again; `v` is visited iff it is held before any
release; `v` is visited and finally occupied iff some release is a sleep. -/
def ReleaseDetGoal : Prop :=
  ∀ (d : ℕ) (κ : KEnv d), WalkBounded κ → ∀ v : Site d,
    (∀ j, Held v j κ ↔ RelHeld v j κ) ∧
    (∀ j q q', RelChain v κ j q → RelChain v κ j q' →
      (∀ x, q.count x = q'.count x) ∧ relSt κ q = relSt κ q') ∧
    (∀ j i, j < i → RelSleep v j κ → ¬RelHeld v i κ) ∧
    (v ∈ VisitedK nbr (δ₀ d) κ ↔ RelHeld v 0 κ) ∧
    ((v ∈ VisitedK nbr (δ₀ d) κ ∧ occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 v = true) ↔
      ∃ j, RelSleep v j κ)

def ReleaseDetStmt : Prop :=
  LeastWStmt → ReleaseDetGoal

/-- The two events are measurable, and a release is a sleep with probability `s`, independently of
what came before: for a fixed list `q`, whether it is a chain and whether `v` is then held depend
only on instructions of index below the number of its topplings at each site. -/
def ReleaseLawGoal : Prop :=
  ∀ (d : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → ∀ (v : Site d) (j : ℕ),
    MeasurableSet {κ : KEnv d | RelHeld v j κ} ∧ MeasurableSet {κ : KEnv d | RelSleep v j κ} ∧
    ((∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) →
      (lawK d lam r p).real {κ | RelSleep v j κ}
        = sOf lam * (lawK d lam r p).real {κ | RelHeld v j κ})

def ReleaseLawStmt : Prop :=
  ReleaseDetGoal → ReleaseLawGoal

open scoped Classical in
/-- The bits of the neighbours after the weak stabilization at `v` (l.255-257). -/
def NeighbourGoal : Prop :=
  NearS fun lam p d r C =>
    |(∑' v : Site d, ∫ κ, (if v ∈ VisitedK nbr (δ₀ d) κ then
          ∑ e : Fin d × Bool,
            ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ)
        else 0) ∂lawK d lam r p)
      - (r * (2 * d) + p * (r * sOf lam - r * (uOf lam + r) + r * (sOf lam - r)))
          * Tm d lam r p| ≤ C * tauOf d

def NeighbourStmt : Prop :=
  ConservGoal → SubcritStmt → PointBoundStmt → LeastWStmt → MeasWStmt → WalkMarkLawGoal →
    WalkJumpStmt → WalkRangeGoal → NeighbourGoal

/-- Returns after the first release: the two-step and four-step paths (l.258-264). -/
def FirstReturnGoal : Prop :=
  NearS fun lam p d r C =>
    let m := uOf lam + r
    let Cr := r * sOf lam - r * m + r * (sOf lam - r)
    |(∑' v : Site d, pRel d lam r p v 1) / Tm d lam r p
      - (uOf lam * p ^ 2 * m * tauOf d
          + (uOf lam * p ^ 3 * (Cr - uOf lam * r)
              + uOf lam * p ^ 4 * ((uOf lam ^ 2 + r) * m + m ^ 3)) * tauOf d ^ 2)|
      ≤ C * tauOf d ^ 3

def FirstReturnStmt : Prop :=
  NeighbourGoal → ConservGoal → SubcritStmt → PointBoundStmt → LeastWStmt → MeasWStmt →
    WalkMarkLawGoal → WalkJumpStmt → WalkRangeGoal → FirstReturnGoal

/-- Second and later releases (l.266). -/
def LaterReturnGoal : Prop :=
  NearS fun lam p d r C =>
    |(∑' z : Site d × ℕ, pRel d lam r p z.1 (z.2 + 2)) / Tm d lam r p
      - uOf lam ^ 2 * p ^ 4 * (uOf lam + r) ^ 2 * tauOf d ^ 2| ≤ C * tauOf d ^ 3

def LaterReturnStmt : Prop :=
  NeighbourGoal → ConservGoal → SubcritStmt → PointBoundStmt → LeastWStmt → MeasWStmt →
    WalkMarkLawGoal → WalkJumpStmt → WalkRangeGoal → LaterReturnGoal

def D4MeansStmt : Prop :=
  ConservGoal → ReleaseGoal → FirstReturnGoal → LaterReturnGoal → FullHistoryStatement →
    D4MeansGoal

/-! # The trial on independent trees (l.222-236) -/

/-- The position of the vertex `v` of the tree number `i`, rooted at `x i`. -/
def tpos {d b : ℕ} (x : Fin b → Site d) (ω : Fin b → Marks d) (i : Fin b) (v : ℕ) : Site d :=
  x i + pos (ω i) v

def AliveT {d b : ℕ} (h : ℕ) (ω : Fin b → Marks d) (i : Fin b) (v : ℕ) : Prop :=
  Alive false h (ω i) v

/-- The endpoints of generation `n` which count for the target `w'` (`Y`). -/
def Endpoint {d b : ℕ} (h n : ℕ) (L : ℝ) (x : Fin b → Site d) (w w' : ℝ × ℝ)
    (ω : Fin b → Marks d) (z : Fin b × ℕ) : Prop :=
  gen z.2 = n ∧ AliveT h ω z.1 z.2 ∧ nrm (proj2 (tpos x ω z.1 z.2) - w') ≤ L ∧
    ∀ m ≤ n, nrm (proj2 (tpos x ω z.1 (parent^[m] z.2)) - w) ≤ 27 * L

open scoped Classical in
noncomputable def countE {d b : ℕ} (n : ℕ) (P : (Fin b → Marks d) → Fin b × ℕ → Prop)
    (ω : Fin b → Marks d) : ℕ :=
  ((Finset.univ ×ˢ genSet n).filter fun z => P ω z).card

noncomputable def bLaw (d b : ℕ) (lam r : ℝ) : Measure (Fin b → Marks d) :=
  Measure.pi fun _ : Fin b => marksLaw d lam r 1

/-- The visit cap. -/
def CapOK {d b : ℕ} (k h n : ℕ) (ω : Fin b → Marks d) : Prop :=
  (∑ i : Fin b, ∑ j ∈ Finset.range (n + 1), countE (b := 1) j
    (fun ω' z => AliveT h ω' z.1 z.2) (fun _ => ω i)) ≤ (2 * d) ^ Bk k

/-- A placement is forbidden. -/
def Forbid {d : ℕ} (h : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (y : Site d) : Prop :=
  28 * L < nrm (proj2 y - w) ∨ y ∈ F ∨ ∃ u ∈ U, dist1 y u ≤ Hh h

/-- Forbidden, or a collision with an earlier vertex outside the consulted subtree. -/
def BadV {d b : ℕ} (h : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)
    (ω : Fin b → Marks d) (i : Fin b) (v : ℕ) : Prop :=
  Forbid h F U w L (tpos x ω i v) ∨
    ∃ (i' : Fin b) (v' : ℕ), AliveT h ω i' v' ∧ tpos x ω i' v' = tpos x ω i v ∧
      (gen v' < gen v ∨ (gen v' = gen v ∧ (i' < i ∨ (i' = i ∧ v' < v)))) ∧
      ¬ (i' = i ∧ Below (top h v) v')

/-- No group on the way to `v` is discarded. -/
def InteriorOK {d b : ℕ} (h n : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)
    (ω : Fin b → Marks d) (z : Fin b × ℕ) : Prop :=
  ∀ a : ℕ, Below a z.2 → 1 ≤ gen a → gen a < n →
    ∀ a' : ℕ, gen a' = gen a → top h a' = top h a → AliveT h ω z.1 a' →
      ¬ BadV h F U w L x ω z.1 a'

/-- The endpoint is an unused site, with few used sites near it and no other vertex within `S`
except close relatives. -/
def EndOK {d b : ℕ} (h n : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)
    (ω : Fin b → Marks d) (z : Fin b × ℕ) : Prop :=
  ¬ Forbid h F U w L (tpos x ω z.1 z.2) ∧
  (∀ y ∈ F ∪ U, Sh h < dist1 (tpos x ω z.1 z.2) y) ∧
  (∀ (i' : Fin b) (v' : ℕ), gen v' ≤ n → AliveT h ω i' v' → (i', v') ≠ z →
    tpos x ω i' v' ≠ tpos x ω z.1 z.2) ∧
  (∀ (i' : Fin b) (v' : ℕ), gen v' ≤ n → AliveT h ω i' v' →
    dist1 (tpos x ω z.1 z.2) (tpos x ω i' v') ≤ Sh h →
      i' = z.1 ∧ ∃ a, Below a z.2 ∧ Below a v' ∧ (gen z.2 - gen a) + (gen v' - gen a) ≤ 8 * Sh h) ∧
  {y | (y ∈ F ∨ ∃ (i' : Fin b) (v' : ℕ), gen v' < n ∧ AliveT h ω i' v' ∧ tpos x ω i' v' = y) ∧
    dist1 (tpos x ω z.1 z.2) y ≤ Hh h}.encard ≤ (Qh h : ℕ∞)

def Clean {d b : ℕ} (k h n : ℕ) (F U : Set (Site d)) (w w' : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)
    (ω : Fin b → Marks d) (z : Fin b × ℕ) : Prop :=
  Endpoint h n L x w w' ω z ∧ CapOK k h n ω ∧ InteriorOK h n F U w L x ω z ∧
    EndOK h n F U w L x ω z

/-- The four neighbouring centres. -/
def targets (w : ℝ × ℝ) (L : ℝ) : Set (ℝ × ℝ) :=
  {w + (10 * L, 0), w - (10 * L, 0), w + (0, 10 * L), w - (0, 10 * L)}

/-- The pruned trees are a legal exploration: what the trees achieve with clean endpoints, a
strategy achieves from the state `s`. -/
def TrialCoupleStmt : Prop :=
  ∀ (lam : ℝ), 0 < lam → ∀ (k h : ℕ), 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ (d n b : ℕ) (r L : ℝ), 2 ^ (h + 1) ≤ d → r ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ L →
    ∀ (w : ℝ × ℝ) (s : XState d) (U : Set (Site d)) (E : Finset (Site d)),
      Starts h s U E → b ≤ E.card → (∀ x ∈ E, nrm (proj2 x - w) ≤ L) →
      ∃ (x : Fin b → Site d) (σ : Strategy d) (N : ℕ),
        (∀ i, x i ∈ E) ∧ Function.Injective x ∧
        (∀ ω, ∃ V : Finset (Site d), V.card ≤ (2 * d) ^ Bk k ∧
          (∀ y ∈ V, nrm (proj2 y - w) ≤ 28 * L) ∧
          (∀ y ∈ V, ∀ u ∈ U, Hh h < dist1 y u) ∧
          ∀ y, (xrun s σ ω N).bits y ≠ none → s.bits y ≠ none ∨ y ∈ V) ∧
        (bLaw d b lam r).real {ω | ∀ w' ∈ targets w L,
            Qh h * b ≤ countE n (Clean k h n {y | s.bits y ≠ none} U w w' L x) ω}
          ≤ (xLaw d lam r).real {ω | ∀ w' ∈ targets w L,
              ∃ E' : Finset (Site d), Starts h (xrun s σ ω N) U E' ∧ b ≤ E'.card ∧
                ∀ y ∈ E', nrm (proj2 y - w') ≤ L}

/-- The losses of one trial, uniformly in the history: cap, interior, endpoints. -/
def LossSetting (P : (k h d n b : ℕ) → (Set (Site d)) → (Set (Site d)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ →
    (Fin b → Site d) → (Fin b → Marks d) → Fin b × ℕ → Prop) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ K R₀ η : ℝ, 1 ≤ K → 0 < R₀ → 0 < η → ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) →
    (∀ᶠ d in atTop, tauOf d ^ k ≤ e d ∧ e d ≤ tauOf d) → ∀ᶠ d in atTop,
      let n : ℕ := ⌊K / e d⌋₊
      let L : ℝ := Real.sqrt (n / d)
      let b : ℕ := ⌈R₀ * n⌉₊
      let r := rh d lam h + e d
      ∀ (γ : ℝ) (V : State h → ℝ), PerronData lam h d r γ V →
      ∀ (F U : Set (Site d)) (w : ℝ × ℝ) (x : Fin b → Site d),
        (∀ i j, i ≠ j → Sh h < dist1 (x i) (x j)) → (∀ i, x i ∉ F) →
        (∀ i, ∀ y ∈ U, Sh h < dist1 (x i) y) →
        (∀ i, {y | y ∈ F ∧ dist1 (x i) y ≤ Hh h}.encard ≤ (Qh h : ℕ∞)) →
        (∀ i, nrm (proj2 (x i) - w) ≤ L) →
        {y | (y ∈ F ∨ y ∈ U) ∧ nrm (proj2 y - w) ≤ 28 * L + 2 * Sh h}.Finite →
        {y | (y ∈ F ∨ y ∈ U) ∧ nrm (proj2 y - w) ≤ 28 * L + 2 * Sh h}.ncard
            ≤ (2 * d) ^ (Bk k + 2) →
        ∀ w' ∈ targets w L,
          (∫ ω, (countE n (P k h d n b F U w w' L x) ω : ℝ) ∂bLaw d b lam r) ≤ η * b * γ ^ n

def LossCapGoal : Prop :=
  LossSetting fun k h _ n _ _ _ w w' L x ω z => Endpoint h n L x w w' ω z ∧ ¬ CapOK k h n ω

def LossInteriorGoal : Prop :=
  LossSetting fun _ h _ n _ F U w w' L x ω z =>
    Endpoint h n L x w w' ω z ∧ ¬ InteriorOK h n F U w L x ω z

def LossEndGoal : Prop :=
  LossSetting fun _ h _ n _ F U w w' L x ω z =>
    Endpoint h n L x w w' ω z ∧ InteriorOK h n F U w L x ω z ∧ ¬ EndOK h n F U w L x ω z

def LossCapStmt : Prop :=
  SecondMomentGoal → RhRootGoal → PerronGoal → LossCapGoal

def LossInteriorStmt : Prop :=
  PointBoundStmt → StateTreeStmt → RhRootGoal → PerronGoal → SecondMomentGoal → LossInteriorGoal

def LossEndStmt : Prop :=
  PointBoundStmt → StateTreeStmt → SecondMomentGoal → RhRootGoal → PerronGoal → LossEndGoal

def TrialStmt : Prop :=
  LemmaPGoal → SecondMomentGoal → RhRootGoal → PerronGoal → LossCapGoal → LossInteriorGoal →
    LossEndGoal → TrialCoupleStmt → TrialGoal

/-! # Assembly -/

def SurvivalAsmStmt : Prop :=
  ConcatGoal → FromFrontierGoal → BfsStmt → StopExitGoal → StopFrontierGoal → RhRootGoal →
    SurvivalStatement

def UpperBoundAsmStmt : Prop :=
  SurvivalStatement → RhExpansionStatement → UpperBoundStatement

/-! The frontier half of the stopping lemma (l.202-204), in three pieces. -/

section StopFrontier
variable {d : ℕ}

/-- The vertices `u` and `v` are at genealogical distance at most `m`. -/
def Close (m u v : ℕ) : Prop := ∃ a, Below a u ∧ Below a v ∧ (gen u - gen a) + (gen v - gen a) ≤ m

/-- Every generation before the generation `i` has at most `D^{m_0}` vertices. -/
def SmallBefore (k : ℕ) (ω : Marks d) (i : ℕ) : Prop := ∀ j < i, Ng ω j ≤ (2 * d) ^ m₀ k

/-- Some vertex of a generation within the time limit, reached through small generations only,
is within distance `S` of an earlier or contemporary vertex which is not a close relative. -/
def FarMeet (k h : ℕ) (ω : Marks d) : Prop :=
  ∃ i ≤ (2 * d) ^ a₀ k + h, SmallBefore k ω i ∧ ∃ u v : ℕ, gen v = i ∧ gen u ≤ i ∧
    Alive true ⊤ ω u ∧ Alive true ⊤ ω v ∧ ¬ Close (8 * Sh h) u v ∧
    dist1 (pos ω u) (pos ω v) ≤ Sh h

/-- The vertex `v` of the generation `g` sits on a close relative. -/
def NearHit (h g : ℕ) (ω : Marks d) (v : ℕ) : Prop :=
  ∃ u, u ≠ v ∧ gen u ≤ g ∧ Alive true ⊤ ω u ∧ Close (8 * Sh h) u v ∧ pos ω u = pos ω v

open scoped Classical in
/-- The number of vertices of the generation `g` which sit on a close relative. -/
noncomputable def nearCount (h g : ℕ) (ω : Marks d) : ℕ :=
  ((genSet g).filter fun v => Alive true ⊤ ω v ∧ NearHit h g ω v).card

/-- Far relatives do not meet (about 250 lines). For a generation `i > 4S` choose the ancestor
`a` of `v` at the generation `i - 4S` and the vertex `u` (or its ancestor at that generation) by
their ranks among the existing vertices, at most `D^{m_0}` per generation; below them there are at
most `2^{4S+1}` paths. The last `4S` steps of `v` are independent of the choice and of `pos u`, so
`PointBoundStmt` with `j = 2S` applies to each of the at most `C D^S` points within distance `S`.
The bound is uniform in the density. -/
def FarStmt : Prop :=
  PointBoundStmt → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ lam r : ℝ,
      (marksLaw d lam r 1).real {ω | FarMeet k h ω} ≤ C * tauOf d ^ (k + 1)

/-- Close relatives seldom meet (about 150 lines). Condition on the marks of the generations
before `g = T + h`: the existence of the vertices of the generation `g` is then known and their
own steps are independent and uniform, so each meets one of its at most `Q / 2` close relatives
with probability at most `Q / (4 d)`; then Markov. -/
def NearStmt : Prop :=
  ∀ (d : ℕ) (lam r : ℝ) (k h : ℕ), 0 < d →
    (marksLaw d lam r 1).real
        {ω | Up k h ω ∧ Ng ω (stopT k h ω + h) < 2 * nearCount h (stopT k h ω + h) ω}
      ≤ (Qh h : ℝ) / (2 * d) * (marksLaw d lam r 1).real {ω | Up k h ω}

/-- Every step is to a nearest neighbour or nowhere (almost surely so, shown in the assembly). -/
def UnitSteps (ω : Marks d) : Prop := ∀ v, dist1 (ω v).1 0 ≤ 1

/-- The selection, without probability (about 200 lines). The generations before `g = T + h` are
small, so fewer than `D^B` sites are used. Among the at least `D^{m_0} / 2` vertices which sit on
no close relative, each is within `S` of fewer than `Q` others, all close relatives: take a
maximal independent set, then the most frequent projection among the at most
`(2 D^{a_0} + 2 h + 1)^2`. -/
def SelectStmt : Prop :=
  ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d in atTop, ∀ ω : Marks d, UnitSteps ω → Up k h ω →
      ¬ FarMeet k h ω →
      2 * nearCount h (stopT k h ω + h) ω ≤ Ng ω (stopT k h ω + h) → GoodFrontier k h c ω

end StopFrontier

/-! The first half of the stopping lemma (l.189-201), in pieces. -/

open scoped Classical in
/-- The number of vertices of the generation `g` of the tree with lookback depth `h`. -/
noncomputable def Ntr {d : ℕ} (h : ℕ∞) (ω : Marks d) (g : ℕ) : ℕ :=
  ((genSet g).filter fun k => Alive true h ω k).card

/-- No exit up to the time `A`: the counts `N_{j+g}`, `j ≤ A`, stay in `(0, M)`. -/
def NoExit {d : ℕ} (h : ℕ∞) (ω : Marks d) (g M A : ℕ) : Prop :=
  ∀ j ≤ A, 0 < Ntr h ω (j + g) ∧ Ntr h ω (j + g) < M

/-- Upper exit at a time `T ≤ A`. -/
def UpAt {d : ℕ} (h : ℕ∞) (ω : Marks d) (g M A : ℕ) : Prop :=
  ∃ T ≤ A, M ≤ Ntr h ω (T + g) ∧ ∀ j < T, 0 < Ntr h ω (j + g) ∧ Ntr h ω (j + g) < M

/-- The tree has vertices in every generation. -/
def Surv {d : ℕ} (h : ℕ∞) (ω : Marks d) : Prop := ∀ g, 0 < Ntr h ω g

/-! ## The pieces -/

/-- The range and the number of jumps of the walk are measurable. Not new: it is
`ArwThreshold.measurable_R` and `measurable_J` of the library for the survival threshold. -/
def MeasRStmt : Prop :=
  ∀ d : ℕ, Measurable (R : Env d → ℕ∞) ∧ Measurable (J : Env d → ℕ∞)

/-- Infinitely many jumps means an infinite tree, and infinitely many new visits forces one
(about 80 lines, deterministic). -/
def JumpInfStmt : Prop :=
  ∀ (d : ℕ) (h : ℕ∞) (ω : Marks d),
    (jumpTotal true h ω = ⊤ ↔ Surv h ω) ∧ (newCount true h ω = ⊤ → Surv h ω)

/-- The counts of the tree read from the states (about 150 lines, deterministic; a state exists
exactly at an existing vertex by `VStepStmt`, and the width of the state of `v` counts the
descendants of `v` in the generation `gen v + h`). -/
def CountStmt : Prop :=
  ∀ (d h : ℕ) (ω : Marks d), 1 ≤ h → 2 ^ (h + 1) ≤ d →
    (∀ n : ℕ, (Ntr h ω n : ℝ) = ∑ v ∈ genSet n, (vstate true h ω v).elim 0 (fun _ => 1)) ∧
    ∀ j : ℕ, (Ntr h ω (j + h) : ℝ) = ∑ v ∈ genSet j, (vstate true h ω v).elim 0 stateWidth

/-- The width at most doubles in one step of the state tree (about 120 lines: induction along
`explore`; the added vertices are as many as the width of `t` and each has at most two
children). -/
def WidthStepStmt : Prop :=
  ∀ (lam : ℝ) (h : ℕ) (r p τ : ℝ) (t : State h) (c : Option (State h) × Option (State h)),
    1 ≤ h → offAt lam h r p τ t c ≠ 0 →
      c.1.elim 0 stateWidth + c.2.elim 0 stateWidth ≤ 2 * stateWidth t

/-- A branching tree which reaches the weight `M` dies with probability at most that of the
independent extinction of `M / B` subtrees (about 200 lines: Markov property at the first
generation of weight at least `M`). -/
def ExtinctStmt : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (off : S → Option S × Option S → ℝ) (W : S → ℝ)
    (t₀ : S) (B M q : ℝ), IsOff off → 0 < B → 0 ≤ q → q ≤ 1 → (∀ t, 0 ≤ W t ∧ W t ≤ B) →
    (∀ t, 0 < W t → q ≤ (gwLaw off).real {ξ | ∀ n, 0 < genSum t ξ (fun _ => 1) n}) →
    (gwLaw off).real {ξ | (∃ j, M ≤ genSum t₀ ξ W j) ∧ ∃ n, genSum t₀ ξ (fun _ => 1) n = 0}
      ≤ (1 - q) ^ ⌈M / B⌉₊

/-- The time limit is reached with probability `o(ε)` (l.198-200; about 150 lines: `DriftStmt`
for each root state with `V` of `PerronGoal`, `γ - 1 ~ ε` from `RhRootGoal`, then Markov). -/
def NoExitStmt : Prop :=
  DriftStmt → StateTreeStmt → PerronGoal → RhRootGoal → CountStmt → WidthStepStmt →
    ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
      ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → (∀ᶠ d in atTop, tauOf d ^ k ≤ ε d) →
        Tendsto (fun d => (marksLaw d lam (rh d lam h + ε d) 1).real
          {ω | NoExit h ω h ((2 * d) ^ m₀ k) ((2 * d) ^ a₀ k)} / ε d) atTop (𝓝 0)

/-- Extinction after an upper exit has probability `o(ε)` (l.200; about 150 lines: the second
limit of `BranchSurvivalGoal` gives `q` of order `ε`, then `ExtinctStmt` with `M = D^{m₀}`). -/
def SurviveExitStmt : Prop :=
  BranchSurvivalGoal → StateTreeStmt → RhRootGoal → CountStmt → ExtinctStmt →
    ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
      ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → (∀ᶠ d in atTop, tauOf d ^ k ≤ ε d) →
        Tendsto (fun d => (marksLaw d lam (rh d lam h + ε d) 1).real
          {ω | UpAt h ω h ((2 * d) ^ m₀ k) ((2 * d) ^ a₀ k) ∧ ¬ Surv h ω} / ε d) atTop (𝓝 0)

/-- Up to the exit the full history and the depth `h` agree (l.200-201; about 200 lines: up to
the first exit fewer than `D^B` vertices are processed, so `CoupleGoal` applies to their
parents). -/
def CoupleExitStmt : Prop :=
  CoupleGoal →
    ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ d in atTop, ∀ r, |r - sOf lam| ≤ ρ →
        (marksLaw d lam r 1).real {ω | ¬
          ((UpAt ⊤ ω h ((2 * d) ^ m₀ k) ((2 * d) ^ a₀ k) ↔
              UpAt h ω h ((2 * d) ^ m₀ k) ((2 * d) ^ a₀ k)) ∧
            (NoExit ⊤ ω h ((2 * d) ^ m₀ k) ((2 * d) ^ a₀ k) ↔
              NoExit h ω h ((2 * d) ^ m₀ k) ((2 * d) ^ a₀ k)))}
          ≤ tauOf d ^ (2 * k + 1)

end ArwHighDim.Seeded
