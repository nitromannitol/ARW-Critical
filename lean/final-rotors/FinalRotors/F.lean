/-
Symmetry in final rotors: the midpoint construction and the telescoping after it. The intermediate statements are
given as `def ... : Prop`, followed by the proofs that they give `midpointExists` and `midpointBounds`. This file
proves only some lemmas and the two assemblies `midpointExists_of`, `midpointBounds_of`.

The stack cost identity on the torus is the statement `j4_torStack` of J4.lean.

Where Lean differs from the text:
* The medial lattice. A vertex of it is a `MidPos` with one odd coordinate; the arc `m_d → m_{Rd}` around `x` is
  the pair `(x, d)`, `Rd = d - 1`. A closed walk is an `MWalk`, a periodic list of such pairs.
* The costs after subtracting the ramp are `acost`; `ζ` has cancelled. A height is a function `W` on half-edges
  that takes one value at each midpoint and is periodic (`IsHeight`).
* For the potential given by shortest distances, `heightExists` says only that there is a height with
  integral slacks from whose every midpoint a tight path leads to the base midpoint, modulo periods.
* The turning number of a medial walk is `Σ turn / 4`, with `turn` of the library. A switch turns left.
* A clockwise circuit of `T_a` contradicts `|η| = 1/2` alone; `rotorAcyclic` has no other use of the torus
  proposition.
-/
import FinalRotors.C
import FinalRotors.Ready

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

/-! ### The medial lattice -/

/-- An arc of the medial lattice: around `x`, from the midpoint in direction `d` to the next one clockwise. -/
def MedArc (a b : MidPos) : Prop := ∃ x d, a = mpos x d ∧ b = mpos x (d - 1)

/-- A closed medial walk on the torus, given by a periodic lift. Its arc number `n` goes around `x n` from the
midpoint in direction `d n`. -/
structure MWalk (q h : Z2) where
  len : ℕ
  pos : 0 < len
  x : ℕ → Z2
  d : ℕ → Fin 4
  next : ∀ n, mpos (x (n + 1)) (d (n + 1)) = mpos (x n) (d n - 1)
  dper : ∀ n, d (n + len) = d n
  winding : ∀ n, x (n + len) = x n + mulG q h

/-- No midpoint is met twice in one period, on the torus. -/
def MSimple {q h : Z2} (w : MWalk q h) : Prop :=
  ∀ n k, n < w.len → k < w.len → (∃ z, (mpos (w.x n) (w.d n)).1 = (mpos (w.x k) (w.d k)).1 + 2 • mulG q z) → n = k

/-- `(E_k + (ℓ + h - k)/q̄) · d` with the periodic part of `E_k`: what is left of `E_k + ν` when `ζ` cancels. -/
noncomputable def mB {q m : Z2} (T : TorusFields q m) (k ℓ x : Z2) (d : Fin 4) : ℝ :=
  stepVal (T.E0 k) x d + ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d))).re

/-- The cost of the arc `(x, d)`, the right side of the medial arc inequality with the ramp subtracted. -/
noncomputable def acost {q m : Z2} (T : TorusFields q m) (k ℓ x : Z2) (d : Fin 4) : ℝ :=
  1 / 4 + (mB T k ℓ x d - mB T k ℓ x (d - 1)) / 2

/-- The cost of one period of a medial walk. -/
noncomputable def MWalk.cost {q m h : Z2} (w : MWalk q h) (T : TorusFields q m) (k ℓ : Z2) : ℝ :=
  ∑ n ∈ Finset.range w.len, acost T k ℓ (w.x n) (w.d n)

/-- The turning of one period, in quarter-turns. -/
def MWalk.turning {q h : Z2} (w : MWalk q h) : ℤ := ∑ n ∈ Finset.range w.len, turn (w.d n) (w.d (n + 1))

/-- `η` of the pair `(k, ℓ)`; `ζ` cancels. The same as `etaRef`. -/
noncomputable def etaK {q m : Z2} (T : TorusFields q m) (k ℓ : Z2) : Fin 2 → Z2 → ℝ := fun i x =>
  T.E0 k i x + T.al0 ℓ i x + constField ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)) i x

/-- The switches of one period along which `η` is `-1/2`. -/
noncomputable def MWalk.negCount {q h : Z2} (w : MWalk q h) (η : Fin 2 → Z2 → ℝ) : ℕ :=
  {n | n < w.len ∧ w.x (n + 1) ≠ w.x n ∧ stepVal η (w.x n) (w.d n - 1) = -(1 / 2)}.ncard

/-- A height: one value at each midpoint, periodic, and every arc has a slack in `ℕ`. -/
structure IsHeight {q m : Z2} (T : TorusFields q m) (k ℓ : Z2) (W : Z2 → Fin 4 → ℝ) : Prop where
  edge : ∀ x d, W x d = W (x + step d) (d + 2)
  per : ∀ x z d, W (x + mulG q z) d = W x d
  slack : ∀ x d, ∃ n : ℕ, acost T k ℓ x d - (W x (d - 1) - W x d) = n

/-- The arc of the medial lattice on which `W` has slack zero. -/
def ZeroArc {q m : Z2} (T : TorusFields q m) (k ℓ : Z2) (W : Z2 → Fin 4 → ℝ) (a b : MidPos) : Prop :=
  ∃ x d, acost T k ℓ x d = W x (d - 1) - W x d ∧ a = mpos x d ∧ b = mpos x (d - 1)

/-- The translate of a midpoint by `2 q z`, which is the translate of its vertex by `q z`. -/
def shiftM (q z : Z2) (a : MidPos) : MidPos :=
  ⟨a.1 + 2 • mulG q z, by
    have h : ∀ i, (a.1 + 2 • mulG q z) i % 2 = a.1 i % 2 := fun i => by
      simp [Pi.add_apply, Pi.smul_apply, Int.add_emod]
    rcases a.2 with h0 | h1
    · exact Or.inl ((h 0).trans h0)
    · exact Or.inr ((h 1).trans h1)⟩

/-- A path of `r` from `a` to `b` or to a translate of `b`. -/
def Reach (q : Z2) (r : MidPos → MidPos → Prop) (a b : MidPos) : Prop :=
  ∃ z, Relation.ReflTransGen r a (shiftM q z b)

/-! ### The cost of a simple medial walk -/

/-- The costs summed at the midpoints: the switches go along the edges
of the primal walk, the sum of `α` along it vanishes, and the turning number is `(2L' - s)/4`. -/
def medialFormula : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m) (k ℓ : Z2), q ≠ 0 → Compatible k ℓ → ∀ h (w : MWalk q h),
    w.cost T k ℓ = w.negCount (etaK T k ℓ) - (w.turning : ℝ) / 4

/-- A simple closed walk of the plane turns once (`Loop.sum_turn` after a choice of
the first site and of the sense). -/
def latticeLoopTurn : Prop :=
  ∀ c : TorusCycle 0 0, (∑ k ∈ Finset.range c.len, turn (c.d k) (c.d (k + 1))) = 4 ∨
    (∑ k ∈ Finset.range c.len, turn (c.d k) (c.d (k + 1))) = -4

/-- Turned by an eighth, a simple medial walk is
a simple lattice walk for the period `(1+i) q` with the same turns: the arc `(x, d)` starts at the site
`(x₀ - x₁ + (0,-1,-1,0)_d, x₀ + x₁ + (0,0,-1,-1)_d)` and steps in the direction `d - 1`. -/
def medialTurning : Prop :=
  essentialTurning → latticeLoopTurn → ∀ q h : Z2, q ≠ 0 → ∀ w : MWalk q h, MSimple w →
    (h ≠ 0 → w.turning = 0) ∧ (h = 0 → w.turning = 4 ∨ w.turning = -4)

/-- **Topological**: a medial walk that turns once counterclockwise winds about a dual vertex, so its switches, which
are edges of the circuit, contain a simple counterclockwise circuit. -/
def medialCcw : Prop :=
  ∀ q : Z2, q ≠ 0 → ∀ w : MWalk q 0, MSimple w → w.turning = 4 →
    ∃ (n : ℕ) (l : Loop n), ∀ i, ∃ j, l.x i = w.x j ∧ l.d i = w.d j - 1 ∧ w.x (j + 1) ≠ w.x j

/-! ### The rotor field -/

/-- The potential. The torus medial graph is strongly connected and has no negative cycle. -/
def heightExists : Prop :=
  ∀ q m : Z2, 5 ≤ ‖toC q‖ → ∀ (T : TorusFields q m) (k ℓ : Z2), Compatible k ℓ →
    (∀ h (w : MWalk q h), MSimple w → ∃ n : ℕ, w.cost T k ℓ = n) →
    ∀ x0 d0, ∃ W, IsHeight T k ℓ W ∧ ∀ x d, Reach q (ZeroArc T k ℓ W) (mpos x d) (mpos x0 d0)

/-- The rotor and its potential. The four slacks at `x` add up to one, the arc
of slack one starts at `T_a(x)`, and `V` has mean zero (uses `torusBasics`). -/
def rotorsOfHeight : Prop :=
  torusBasics → ∀ q m : Z2, 5 ≤ ‖toC q‖ → ∀ (T : TorusFields q m) (k ℓ : Z2), Compatible k ℓ →
    ∀ W, IsHeight T k ℓ W → ∃ (t : Z2 → Fin 4) (V : Z2 → ℝ),
      (∀ x z, t (x + mulG q z) = t x) ∧ (∀ x z, V (x + mulG q z) = V x) ∧ ∑ᶠ x ∈ fund q, V x = 0 ∧
      (∀ x d, V x + halfStep T (t x) k ℓ x d
        = V (x + step d) + halfStep T (t (x + step d)) k ℓ (x + step d) (d + 2)) ∧
      ∀ x d, t x ≠ d ↔ acost T k ℓ x d = W x (d - 1) - W x d

/-- On a simple cycle of nonzero winding the unit flow is one along every step: no edge is used twice.
40-90 lines. -/
def flowOnStep : Prop :=
  ∀ q h : Z2, 5 ≤ ‖toC q‖ → h ≠ 0 → ∀ c : TorusCycle q h, ∀ n, stepVal c.flow (c.x n) (c.d n) = 1

/-- Along a cycle on which `η` has one sign, followed in the sense of `η`, with
the clockwise arcs between successive steps, runs a medial walk of cost zero through every midpoint of the cycle. -/
def zeroWalk : Prop :=
  essentialTurning → medialFormula → ∀ q m : Z2, 5 ≤ ‖toC q‖ → ∀ (T : TorusFields q m) (k ℓ : Z2),
    Compatible k ℓ → ∀ h : Z2, h ≠ 0 → ∀ c : TorusCycle q h, ∀ s : ℤ, (s = 1 ∨ s = -1) →
    (∀ n, stepVal (etaK T k ℓ) (c.x n) (c.d n) = s / 2) →
    ∃ w : MWalk q (if s = 1 then h else -h), w.cost T k ℓ = 0 ∧
      ∀ n, ∃ i z, (mpos (w.x i) (w.d i)).1 = (mpos (c.x n) (c.d n)).1 + 2 • mulG q z

/-- **Topological**: two closed medial walks whose periods are not parallel meet. -/
def walksMeet : Prop :=
  ∀ q : Z2, q ≠ 0 → ∀ h1 h2 : Z2, det2 h1 h2 ≠ 0 → ∀ (w1 : MWalk q h1) (w2 : MWalk q h2),
    ∃ i j z, (mpos (w1.x i) (w1.d i)).1 = (mpos (w2.x j) (w2.d j)).1 + 2 • mulG q z

/-- **Topological** in the counterclockwise case: the midpoints on and inside the circuit cannot be left on a tight
arc. -/
def rotorAcyclic : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m) (k ℓ : Z2), Compatible k ℓ → ∀ (t : Z2 → Fin 4) (V : Z2 → ℝ),
    (∀ x d, V x + halfStep T (t x) k ℓ x d
      = V (x + step d) + halfStep T (t (x + step d)) k ℓ (x + step d) (d + 2)) →
    (∀ x d (N : ℝ), ∃ y e, Relation.ReflTransGen (TightArc t) (mpos x d) (mpos y e) ∧ N ≤ ‖toC y‖) →
    ∀ x, ¬ Relation.TransGen (fun a b => b = a + step (t a)) x x

/-! ### The increments -/

/-- The increment of the full potential `V(m_d)` from `ℓ` to `ℓ'` at fixed `k`. -/
noncomputable def Ufull {q m : Z2} {T : TorusFields q m} (R : RotorFields T) (k ℓ x : Z2) (d : Fin 4) : ℝ :=
  R.V k ℓ x + halfStep T (R.Ta k ℓ x) k ℓ x d
    + ((toC ℓ + hhalf) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC x + toC (step d) / 2)).re

/-- `k` changes by a unit and `ℓ` is fixed. -/
def incK : Prop :=
  ∃ C : ℝ, ∀ q m : Z2, 5 ≤ ‖toC q‖ → IsCoprime (gi m) (star (gi q)) → ∀ (T : TorusFields q m) (R : RotorFields T),
    TightToChange T R → ∀ k ℓ j, Compatible k ℓ → Compatible (k + unitStep j) ℓ →
    ∀ x, |R.V (k + unitStep j) ℓ x - R.V k ℓ x| ≤ C

/-- `ℓ` changes by a unit and `k` is fixed: the increment of the full potential
has bounded oscillation over each period of each of the two comparison cycles, on every lift. -/
def walkOsc : Prop :=
  ∃ K : ℝ, ∀ q m : Z2, 5 ≤ ‖toC q‖ → IsCoprime (gi m) (star (gi q)) → ∀ (T : TorusFields q m) (R : RotorFields T),
    ∀ (k ℓ : Z2) (i : Fin 2), Compatible k ℓ → Compatible k (ℓ + unitStep i) →
    ∀ (j : Fin 2) (k0 : Z2), (k = k0 ∨ k = k0 + unitStep j) → Compatible k0 ℓ → Compatible (k0 + unitStep j) ℓ →
    ∀ c : TorusCycle q (-unitStep j),
      (∀ i x, T.E0 (k0 + unitStep j) i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x
        - T.E0 k0 i x = c.flow i x) →
    ∀ (z : Z2) (n n' : ℕ) (d d' : Fin 4), n ≤ n' → n' ≤ n + c.len →
      |(Ufull R k (ℓ + unitStep i) (c.x n' + mulG q z) d' - Ufull R k ℓ (c.x n' + mulG q z) d')
        - (Ufull R k (ℓ + unitStep i) (c.x n + mulG q z) d - Ufull R k ℓ (c.x n + mulG q z) d)| ≤ K

/-- **Topological**: a bounded number of periods of each walk
already encircles a fundamental square, and these pieces are joined.
`S` is a set of midpoints at sites of boundedly many periods of lifts of the two cycles. No path from a midpoint of
the fundamental square goes far without leaving from `S`. -/
def walkBound : Prop :=
  ∀ Cf K1 : ℝ, ∃ K2 : ℝ, ∀ q : Z2, 5 ≤ ‖toC q‖ →
    ∀ (c0 : TorusCycle q (-unitStep 0)) (c1 : TorusCycle q (-unitStep 1)), ShortCycle Cf c0 → ShortCycle Cf c1 →
    ∀ f : Z2 → Fin 4 → ℝ, (∀ x d, f x d = f (x + step d) (d + 2)) →
    (∀ (z : Z2) (n n' : ℕ) (d d' : Fin 4), n ≤ n' → n' ≤ n + c0.len →
      |f (c0.x n' + mulG q z) d' - f (c0.x n + mulG q z) d| ≤ K1) →
    (∀ (z : Z2) (n n' : ℕ) (d d' : Fin 4), n ≤ n' → n' ≤ n + c1.len →
      |f (c1.x n' + mulG q z) d' - f (c1.x n + mulG q z) d| ≤ K1) →
    ∃ S : Set MidPos, S.Nonempty ∧ (∀ a ∈ S, ∃ y e, a = mpos y e) ∧
      (∀ x d y e, mpos x d ∈ S → mpos y e ∈ S → |f x d - f y e| ≤ K2) ∧
      ∀ x ∈ fund q, ∀ d y e, Relation.ReflTransGen (fun a b => MedArc a b ∧ a ∉ S) (mpos x d) (mpos y e) →
        ‖toC y‖ ≤ K2 * ‖toC q‖

/-- The telescoping of the increments. -/
def periodicTelescope : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m) (R : RotorFields T) (C : ℝ),
    (∀ k ℓ j, Compatible k ℓ → Compatible (k + unitStep j) ℓ → ∀ x, |R.V (k + unitStep j) ℓ x - R.V k ℓ x| ≤ C) →
    (∀ k ℓ j, Compatible k ℓ → Compatible k (ℓ + unitStep j) → ∀ x, |R.V k (ℓ + unitStep j) x - R.V k ℓ x| ≤ C) →
    ∀ k ℓ k' ℓ', Compatible k ℓ → Compatible k' ℓ' → ∀ x,
      |R.V k' ℓ' x - R.V k ℓ x| ≤ C * (2 * (|k' 0 - k 0| + |k' 1 - k 1| : ℤ) + 2)

/-! ### Translates and paths -/

lemma mulG_add (q a b : Z2) : mulG q (a + b) = mulG q a + mulG q b := by
  ext i; fin_cases i <;> simp [mulG] <;> ring

lemma shiftM_zero (q : Z2) (a : MidPos) : shiftM q 0 a = a := by
  apply Subtype.ext
  show a.1 + 2 • mulG q 0 = a.1
  have : mulG q 0 = 0 := by ext i; fin_cases i <;> simp [mulG]
  rw [this]; simp

lemma shiftM_shiftM (q z z' : Z2) (a : MidPos) : shiftM q z (shiftM q z' a) = shiftM q (z' + z) a := by
  apply Subtype.ext
  show a.1 + 2 • mulG q z' + 2 • mulG q z = a.1 + 2 • mulG q (z' + z)
  rw [mulG_add, smul_add, add_assoc]

lemma shiftM_mpos (q z x : Z2) (d : Fin 4) : shiftM q z (mpos x d) = mpos (x + mulG q z) d := by
  apply Subtype.ext
  show 2 • x + step d + 2 • mulG q z = 2 • (x + mulG q z) + step d
  rw [smul_add]; abel

lemma eq_shiftM {q z : Z2} {a b : MidPos} (h : a.1 = b.1 + 2 • mulG q z) : a = shiftM q z b :=
  Subtype.ext h

/-- A relation that is kept by the translates. -/
def Shifts (q : Z2) (r : MidPos → MidPos → Prop) : Prop := ∀ z a b, r a b → r (shiftM q z a) (shiftM q z b)

lemma path_shift {q : Z2} {r : MidPos → MidPos → Prop} (hr : Shifts q r) (z : Z2) {a b : MidPos}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r (shiftM q z a) (shiftM q z b) :=
  Relation.ReflTransGen.lift (shiftM q z) (hr z) _ _ h

lemma Reach.trans {q : Z2} {r : MidPos → MidPos → Prop} (hr : Shifts q r) {a b c : MidPos}
    (h1 : Reach q r a b) (h2 : Reach q r b c) : Reach q r a c := by
  obtain ⟨z, h1⟩ := h1
  obtain ⟨z', h2⟩ := h2
  refine ⟨z' + z, h1.trans ?_⟩
  have := path_shift hr z h2
  rwa [shiftM_shiftM] at this

lemma shifts_tight {q : Z2} {t : Z2 → Fin 4} (ht : ∀ x z, t (x + mulG q z) = t x) : Shifts q (TightArc t) := by
  rintro z a b ⟨x, d, hd, rfl, rfl⟩
  exact ⟨x + mulG q z, d, by rwa [ht], shiftM_mpos .., shiftM_mpos ..⟩

/-! ### A medial walk whose arcs are all allowed -/

section Walk

variable {q h : Z2} (w : MWalk q h) {r : MidPos → MidPos → Prop}

/-- The midpoint at which arc `n` starts. -/
def MWalk.at (n : ℕ) : MidPos := mpos (w.x n) (w.d n)

lemma MWalk.path (hw : ∀ n, r (w.at n) (w.at (n + 1))) {i j : ℕ} (hij : i ≤ j) :
    Relation.ReflTransGen r (w.at i) (w.at j) := by
  induction hij with
  | refl => exact .refl
  | step _ ih => exact ih.tail (hw _)

lemma MWalk.at_add (M n : ℕ) : w.at (n + M * w.len) = shiftM q (M • h) (w.at n) := by
  induction M with
  | zero => rw [zero_mul, add_zero, zero_smul, shiftM_zero]
  | succ M ih =>
    have e : n + (M + 1) * w.len = n + M * w.len + w.len := by rw [add_mul, one_mul, add_assoc]
    have step1 : w.at (n + M * w.len + w.len) = shiftM q h (w.at (n + M * w.len)) := by
      rw [MWalk.at, MWalk.at, w.winding, w.dper, shiftM_mpos]
    rw [e, step1, ih, shiftM_shiftM, succ_nsmul]

/-- Every point of the walk leads to every point of the walk, modulo periods. -/
lemma MWalk.reach (hw : ∀ n, r (w.at n) (w.at (n + 1))) (i j : ℕ) : Reach q r (w.at i) (w.at j) := by
  refine ⟨i • h, ?_⟩
  rw [← w.at_add]
  have hL : 1 ≤ w.len := w.pos
  exact w.path hw (le_trans (Nat.le_mul_of_pos_right i hL) (Nat.le_add_left _ _))

/-- A walk of nonzero winding leads to infinity. -/
lemma MWalk.far (hr : Shifts q r) (hw : ∀ n, r (w.at n) (w.at (n + 1))) (hq : q ≠ 0) (hh : h ≠ 0)
    {a : MidPos} {i : ℕ} (ha : Reach q r a (w.at i)) (N : ℝ) :
    ∃ y e, Relation.ReflTransGen r a (mpos y e) ∧ N ≤ ‖toC y‖ := by
  obtain ⟨z, ha⟩ := ha
  have hv : toC (mulG q h) = toC q * toC h := by
    simp only [toC, mulG, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hne : ∀ p : Z2, p ≠ 0 → toC p ≠ 0 := by
    intro p hp h0
    apply hp
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [toC] at h1 h2
    ext j; fin_cases j
    · exact h1
    · exact h2
  have hpos : 0 < ‖toC (mulG q h)‖ := by
    rw [hv, norm_mul]
    exact mul_pos (norm_pos_iff.2 (hne q hq)) (norm_pos_iff.2 (hne h hh))
  obtain ⟨M, hM⟩ := exists_nat_ge ((N + ‖toC (w.x i + mulG q z)‖) / ‖toC (mulG q h)‖)
  have hpath : Relation.ReflTransGen r a (shiftM q z (w.at (i + M * w.len))) :=
    ha.trans (path_shift hr z (w.path hw (Nat.le_add_right _ _)))
  have hx : w.x (i + M * w.len) = w.x i + M • mulG q h := by
    clear hpath hM ha
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show i + (M + 1) * w.len = i + M * w.len + w.len by rw [add_mul, one_mul, add_assoc], w.winding, ih,
        succ_nsmul, add_assoc]
  refine ⟨w.x (i + M * w.len) + mulG q z, w.d (i + M * w.len), by rwa [MWalk.at, shiftM_mpos] at hpath, ?_⟩
  have hadd : ∀ a b : Z2, toC (a + b) = toC a + toC b := by
    intro a b; apply Complex.ext <;> simp [toC]
  have hsmul : toC (M • mulG q h) = (M : ℂ) * toC (mulG q h) := by
    apply Complex.ext <;> simp [toC]
  rw [hx, add_right_comm, hadd, hsmul]
  have h1 := norm_sub_norm_le ((M : ℂ) * toC (mulG q h)) (-toC (w.x i + mulG q z))
  rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_natCast, add_comm ((M : ℂ) * toC (mulG q h))] at h1
  have h2 := (div_le_iff₀ hpos).1 hM
  linarith

end Walk

/-! ### The arcs of a walk of cost zero are tight -/

/-- One arc goes from the end of the one before. -/
lemma MWalk.arc {q h : Z2} (w : MWalk q h) (n : ℕ) : w.at (n + 1) = mpos (w.x n) (w.d n - 1) := w.next n

/-- `W` takes the same value on two names of one midpoint. -/
lemma height_mpos {W : Z2 → Fin 4 → ℝ} (hW : ∀ x d, W x d = W (x + step d) (d + 2)) {x y : Z2} {d e : Fin 4}
    (h : mpos x d = mpos y e) : W x d = W y e := by
  have h' : 2 • x + step d = 2 • y + step e := congrArg Subtype.val h
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  have key : (x = y ∧ d = e) ∨ (y = x + step d ∧ e = d + 2) := by
    fin_cases d <;> fin_cases e <;>
      simp [step, Pi.add_apply, Pi.smul_apply] at h0 h1 <;>
      first
        | (left; refine ⟨?_, rfl⟩; ext i; fin_cases i <;> simp <;> omega)
        | (right; refine ⟨?_, by decide⟩; ext i; fin_cases i <;> simp [step] <;> omega)
        | omega
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact hW x d

/-- A walk of cost zero uses only arcs of slack zero. -/
lemma zero_walk_tight {q m h : Z2} (w : MWalk q h) (T : TorusFields q m) (k ℓ : Z2) (W : Z2 → Fin 4 → ℝ)
    (hW : IsHeight T k ℓ W) (h0 : w.cost T k ℓ = 0) (n : ℕ) :
    acost T k ℓ (w.x n) (w.d n) = W (w.x n) (w.d n - 1) - W (w.x n) (w.d n) := by
  set g : ℕ → ℝ := fun n => W (w.x n) (w.d n) with hg
  set s : ℕ → ℝ := fun n => acost T k ℓ (w.x n) (w.d n) - (W (w.x n) (w.d n - 1) - W (w.x n) (w.d n)) with hs
  have hstep : ∀ n, W (w.x n) (w.d n - 1) = g (n + 1) := fun n => (height_mpos hW.edge (w.next n)).symm
  have hper : ∀ n, g (n + w.len) = g n := fun n => by
    simp only [hg, w.winding, w.dper]; exact hW.per _ _ _
  have hsper : ∀ n, s (n + w.len) = s n := by
    intro n
    simp only [hs, acost, mB]
    have hE : ∀ d, stepVal (T.E0 k) (w.x n + mulG q h) d = stepVal (T.E0 k) (w.x n) d := by
      intro d
      have hP : ∀ i y, T.E0 k i (y + mulG q h) = T.E0 k i y := fun i y => T.E0_per k i y h
      unfold stepVal
      simp only [add_sub_right_comm, hP]
    simp only [w.winding, w.dper, hE, hW.per]
  have hsum : ∑ n ∈ Finset.range w.len, s n = 0 := by
    have htel : ∑ n ∈ Finset.range w.len, (g (n + 1) - g n) = 0 := by
      rw [Finset.sum_range_sub, show w.len = 0 + w.len from (zero_add _).symm, hper, sub_self]
    have : ∑ n ∈ Finset.range w.len, s n
        = w.cost T k ℓ - ∑ n ∈ Finset.range w.len, (g (n + 1) - g n) := by
      unfold MWalk.cost
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by simp only [hs, hstep]; rfl
    rw [this, h0, htel, sub_zero]
  have hnn : ∀ n, 0 ≤ s n := fun n => by
    obtain ⟨a, ha⟩ := hW.slack (w.x n) (w.d n)
    simp only [hs, ha]; positivity
  have hmod : ∀ n, s n = s (n % w.len) := fun n => (Function.Periodic.map_mod_nat hsper n).symm
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hsum (n % w.len)
    (Finset.mem_range.2 (Nat.mod_lt _ w.pos))
  have : s n = 0 := (hmod n).trans hz
  simpa only [hs, sub_eq_zero] using this

/-! ### The two comparison cycles of a pair -/

lemma compatible_below {k ℓ : Z2} (hc : Compatible k ℓ) (j : Fin 2) :
    ∃ k0, (k = k0 ∨ k = k0 + unitStep j) ∧ Compatible k0 ℓ ∧ Compatible (k0 + unitStep j) ℓ := by
  rcases hc j with h | h
  · refine ⟨k, Or.inl rfl, hc, fun i => ?_⟩
    by_cases hi : i = j
    · subst hi; simp [unitStep, Pi.add_apply]; omega
    · simpa [unitStep, Pi.add_apply, hi] using hc i
  · refine ⟨k - unitStep j, Or.inr (by rw [sub_add_cancel]), fun i => ?_, by rwa [sub_add_cancel]⟩
    by_cases hi : i = j
    · subst hi; simp [unitStep, Pi.sub_apply]; omega
    · simpa [unitStep, Pi.sub_apply, hi] using hc i

lemma neg_unit_ne (j : Fin 2) : (-unitStep j : Z2) ≠ 0 := by
  intro h
  have := congrFun h j
  simp [unitStep] at this

lemma ne_zero_of_five {q : Z2} (hq : 5 ≤ ‖toC q‖) : q ≠ 0 := by
  rintro rfl
  have : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
  rw [this, norm_zero] at hq
  linarith

/-- Along the cycle that carries the unit change, `η` of the pair with `k` has one sign. -/
lemma eta_on_cycle (hflow : flowOnStep) {q m : Z2} (hq : 5 ≤ ‖toC q‖) (T : TorusFields q m) (k0 k ℓ : Z2)
    (j : Fin 2) (hk : k = k0 ∨ k = k0 + unitStep j) (h0 : Compatible k0 ℓ) (h1 : Compatible (k0 + unitStep j) ℓ)
    (c : TorusCycle q (-unitStep j))
    (hc : ∀ i x, T.E0 (k0 + unitStep j) i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x
      - T.E0 k0 i x = c.flow i x) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ n, stepVal (etaK T k ℓ) (c.x n) (c.d n) = s / 2 := by
  have hdiff : ∀ i x, etaK T (k0 + unitStep j) ℓ i x = etaK T k0 ℓ i x + c.flow i x := by
    intro i x
    have hadd : toC (k0 + unitStep j) = toC k0 + toC (unitStep j) := by
      apply Complex.ext <;> simp [toC]
    have hconst : constField ((toC ℓ + hhalf - toC (k0 + unitStep j)) / (starRingEnd ℂ) (toC q)) i x
        = constField ((toC ℓ + hhalf - toC k0) / (starRingEnd ℂ) (toC q)) i x
          + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x := by
      have e : (toC ℓ + hhalf - toC (k0 + unitStep j)) / (starRingEnd ℂ) (toC q)
          = (toC ℓ + hhalf - toC k0) / (starRingEnd ℂ) (toC q)
            + -(toC (unitStep j)) / (starRingEnd ℂ) (toC q) := by
        rw [hadd]; ring
      rw [e]
      unfold constField
      split <;> simp
    unfold etaK
    rw [← hc i x, hconst]; ring
  have hstep : ∀ n, stepVal (etaK T (k0 + unitStep j) ℓ) (c.x n) (c.d n)
      = stepVal (etaK T k0 ℓ) (c.x n) (c.d n) + 1 := by
    intro n
    have hadd : ∀ (F G : Fin 2 → Z2 → ℝ) x d, stepVal (fun i x => F i x + G i x) x d = stepVal F x d + stepVal G x d := by
      intro F G x d; unfold stepVal; split_ifs <;> ring
    rw [show etaK T (k0 + unitStep j) ℓ = fun i x => etaK T k0 ℓ i x + c.flow i x from
      funext fun i => funext fun x => hdiff i x, hadd, hflow q _ hq (neg_unit_ne j) c n]
  have hhalfv : ∀ k', Compatible k' ℓ → ∀ x d, stepVal (etaK T k' ℓ) x d = 1 / 2 ∨ stepVal (etaK T k' ℓ) x d = -(1 / 2) := by
    intro k' hk' x d
    have H : ∀ i y, etaK T k' ℓ i y = 1 / 2 ∨ etaK T k' ℓ i y = -(1 / 2) := fun i y => T.half k' ℓ hk' i y
    unfold stepVal
    split_ifs
    · exact H 0 x
    · exact H 1 x
    · rcases H 0 (x - unitStep 0) with h | h <;> rw [h] <;> norm_num
    · rcases H 1 (x - unitStep 1) with h | h <;> rw [h] <;> norm_num
  have both : ∀ n, stepVal (etaK T k0 ℓ) (c.x n) (c.d n) = -(1 / 2) ∧
      stepVal (etaK T (k0 + unitStep j) ℓ) (c.x n) (c.d n) = 1 / 2 := by
    intro n
    have e := hstep n
    rcases hhalfv k0 h0 (c.x n) (c.d n) with a | a <;>
      rcases hhalfv _ h1 (c.x n) (c.d n) with b | b <;> rw [a, b] at e <;> norm_num at e
    exact ⟨a, b⟩
  rcases hk with rfl | rfl
  · exact ⟨-1, Or.inr rfl, fun n => by rw [(both n).1]; norm_num⟩
  · exact ⟨1, Or.inl rfl, fun n => by rw [(both n).2]; norm_num⟩

/-- The walk of cost zero on the cycle of the pair in the direction `j`, for the labels `(k, ℓ)`. -/
lemma pair_walk (hzero : zeroWalk) (hturn : essentialTurning) (hform : medialFormula) (hflow : flowOnStep)
    {q m : Z2} (hq : 5 ≤ ‖toC q‖) (T : TorusFields q m) (k0 k ℓ : Z2) (j : Fin 2)
    (hk : k = k0 ∨ k = k0 + unitStep j) (h0 : Compatible k0 ℓ) (h1 : Compatible (k0 + unitStep j) ℓ)
    (hkℓ : Compatible k ℓ) (c : TorusCycle q (-unitStep j))
    (hc : ∀ i x, T.E0 (k0 + unitStep j) i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x
      - T.E0 k0 i x = c.flow i x) :
    ∃ h : Z2, (h = unitStep j ∨ h = -unitStep j) ∧ ∃ w : MWalk q h, w.cost T k ℓ = 0 ∧
      ∀ n, ∃ i z, (w.at i).1 = (mpos (c.x n) (c.d n)).1 + 2 • mulG q z := by
  obtain ⟨s, hs, hsign⟩ := eta_on_cycle hflow hq T k0 k ℓ j hk h0 h1 c hc
  obtain ⟨w, hw, hvis⟩ := hzero hturn hform q m hq T k ℓ hkℓ _ (neg_unit_ne j) c s hs hsign
  refine ⟨_, ?_, w, hw, hvis⟩
  rcases hs with rfl | rfl
  · exact Or.inr (if_pos rfl)
  · refine Or.inl ?_
    rw [if_neg (by decide), neg_neg]

lemma unit_ne {h : Z2} {j : Fin 2} (hh : h = unitStep j ∨ h = -unitStep j) : h ≠ 0 := by
  rcases hh with rfl | rfl
  · intro h0
    have := congrFun h0 j
    simp [unitStep] at this
  · exact neg_unit_ne j

/-! ### The cost of a simple medial walk -/

lemma cost_nat (hform : medialFormula) (htl : latticeLoopTurn) (hmt : medialTurning) (hccw : medialCcw)
    (hturn : essentialTurning) {q m : Z2} (hq : q ≠ 0) (T : TorusFields q m) (k ℓ : Z2) (hc : Compatible k ℓ)
    (h : Z2) (w : MWalk q h) (hw : MSimple w) : ∃ n : ℕ, w.cost T k ℓ = n := by
  have hF := hform q m T k ℓ hq hc h w
  have hT := hmt hturn htl q h hq w hw
  rcases eq_or_ne h 0 with rfl | hh
  · rcases hT.2 rfl with h4 | h4
    · -- the walk turns counterclockwise: one switch has `η = -1/2`
      have hneg : 1 ≤ w.negCount (etaK T k ℓ) := by
        obtain ⟨n, l, hl⟩ := hccw q hq w hw h4
        have hex : ∃ j, w.x (j + 1) ≠ w.x j ∧ stepVal (etaK T k ℓ) (w.x j) (w.d j - 1) = -(1 / 2) := by
          by_contra hno
          apply (T.excl k ℓ hc).1
          refine ⟨n, l, fun i => ?_⟩
          obtain ⟨j, hx, hd, hsw⟩ := hl i
          have hval : stepVal (etaK T k ℓ) (w.x j) (w.d j - 1) = 1 / 2 ∨
              stepVal (etaK T k ℓ) (w.x j) (w.d j - 1) = -(1 / 2) := by
            have H : ∀ i y, etaK T k ℓ i y = 1 / 2 ∨ etaK T k ℓ i y = -(1 / 2) := fun i y => T.half k ℓ hc i y
            unfold stepVal
            split_ifs
            · exact H 0 _
            · exact H 1 _
            · rcases H 0 (w.x j - unitStep 0) with h | h <;> rw [h] <;> norm_num
            · rcases H 1 (w.x j - unitStep 1) with h | h <;> rw [h] <;> norm_num
          rcases hval with h | h
          · show 0 < stepVal (etaK T k ℓ) (l.x i) (l.d i)
            rw [hx, hd, h]; norm_num
          · exact (hno ⟨j, hsw, h⟩).elim
        obtain ⟨j, hsw, hv⟩ := hex
        -- the same switch in the first period
        have hxp : ∀ a t, w.x (a + t * w.len) = w.x a + t • mulG q 0 := by
          intro a t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [show a + (t + 1) * w.len = a + t * w.len + w.len by rw [add_mul, one_mul, add_assoc],
              w.winding, ih, succ_nsmul, add_assoc]
        have h00 : mulG q 0 = 0 := by ext i; fin_cases i <;> simp [mulG]
        have hx : ∀ a, w.x a = w.x (a % w.len) := by
          intro a
          have := hxp (a % w.len) (a / w.len)
          rw [Nat.mod_add_div' a w.len, h00, smul_zero, add_zero] at this
          exact this
        have hd : ∀ a, w.d a = w.d (a % w.len) := fun a => (Function.Periodic.map_mod_nat w.dper a).symm
        have hx1 : w.x (j % w.len + 1) = w.x (j + 1) := by
          rw [hx (j % w.len + 1), hx (j + 1), Nat.mod_add_mod]
        refine Nat.one_le_iff_ne_zero.2 (Set.ncard_ne_zero_of_mem (a := j % w.len) ?_
          ((Set.finite_Iio w.len).subset fun a ha => ha.1))
        refine ⟨Nat.mod_lt _ w.pos, ?_, ?_⟩
        · rw [hx1, ← hx j]; exact hsw
        · rw [← hx j, ← hd j]; exact hv
      refine ⟨w.negCount (etaK T k ℓ) - 1, ?_⟩
      rw [hF, h4, Nat.cast_sub hneg]; norm_num
    · refine ⟨w.negCount (etaK T k ℓ) + 1, ?_⟩
      rw [hF, h4]; push_cast; ring
  · refine ⟨w.negCount (etaK T k ℓ), ?_⟩
    rw [hF, hT.1 hh]; simp

/-! ### The midpoint construction -/

/-- A rotor field and a potential for one compatible pair, from every midpoint of which a tight path reaches the
cycle of each unit change. -/
structure PairRotor {q m : Z2} (T : TorusFields q m) (k ℓ : Z2) (t : Z2 → Fin 4) (V : Z2 → ℝ) : Prop where
  t_per : ∀ x z, t (x + mulG q z) = t x
  V_per : ∀ x z, V (x + mulG q z) = V x
  mean : ∑ᶠ x ∈ fund q, V x = 0
  acyclic : ∀ x, ¬ Relation.TransGen (fun a b => b = a + step (t a)) x x
  grad : ∀ x d, V x + halfStep T (t x) k ℓ x d
    = V (x + step d) + halfStep T (t (x + step d)) k ℓ (x + step d) (d + 2)
  tight : ∀ (j : Fin 2) (k0 : Z2), (k = k0 ∨ k = k0 + unitStep j) → Compatible k0 ℓ → Compatible (k0 + unitStep j) ℓ →
    ∀ cyc : TorusCycle q (-unitStep j),
      (∀ i x, T.E0 (k0 + unitStep j) i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x
        - T.E0 k0 i x = cyc.flow i x) →
      ∀ x d, ∃ y, Relation.ReflTransGen (TightArc t) (mpos x d) y ∧
        ∃ (n : ℕ) (z : Z2), y.1 = (mpos (cyc.x n) (cyc.d n)).1 + 2 • mulG q z

lemma pairRotor_exists (hbas : torusBasics) (hflow : flowOnStep) (hform : medialFormula) (htl : latticeLoopTurn)
    (hmt : medialTurning) (hccw : medialCcw) (hturn : essentialTurning) (hheight : heightExists)
    (hrot : rotorsOfHeight) (hzero : zeroWalk) (hmeet : walksMeet) (hacyc : rotorAcyclic)
    {q m : Z2} (hq : 5 ≤ ‖toC q‖) (T : TorusFields q m) (k ℓ : Z2) (hc : Compatible k ℓ) :
    ∃ (t : Z2 → Fin 4) (V : Z2 → ℝ), PairRotor T k ℓ t V := by
  have hq0 : q ≠ 0 := ne_zero_of_five hq
  -- the two walks of cost zero
  have two : ∀ j : Fin 2, ∃ h : Z2, (h = unitStep j ∨ h = -unitStep j) ∧ ∃ w : MWalk q h, w.cost T k ℓ = 0 := by
    intro j
    obtain ⟨k0, hk, h0, h1⟩ := compatible_below hc j
    obtain ⟨cyc, hcyc⟩ := T.unit_E k0 j
    obtain ⟨h, hh, w, hw, -⟩ := pair_walk hzero hturn hform hflow hq T k0 k ℓ j hk h0 h1 hc cyc hcyc
    exact ⟨h, hh, w, hw⟩
  obtain ⟨h0, hh0, w0, hw0⟩ := two 0
  obtain ⟨h1, hh1, w1, hw1⟩ := two 1
  -- the height, based on the first walk
  obtain ⟨W, hW, hbase⟩ := hheight q m hq T k ℓ hc
    (fun h w hw => cost_nat hform htl hmt hccw hturn hq0 T k ℓ hc h w hw) (w0.x 0) (w0.d 0)
  obtain ⟨t, V, ht, hV, hmean, hgrad, htight⟩ := hrot hbas q m hq T k ℓ hc W hW
  have hs : Shifts q (TightArc t) := shifts_tight ht
  -- every walk of cost zero is tight
  have walk : ∀ {h : Z2} (w : MWalk q h), w.cost T k ℓ = 0 → ∀ n, TightArc t (w.at n) (w.at (n + 1)) := by
    intro h w hw n
    exact ⟨w.x n, w.d n, (htight _ _).2 (zero_walk_tight w T k ℓ W hW hw n), rfl, w.arc n⟩
  have toBase : ∀ x d, Reach q (TightArc t) (mpos x d) (w0.at 0) := by
    intro x d
    obtain ⟨z, hz⟩ := hbase x d
    refine ⟨z, Relation.ReflTransGen.mono (fun a b => ?_) _ _ hz⟩
    rintro ⟨y, e, he, rfl, rfl⟩
    exact ⟨y, e, (htight y e).2 he, rfl, rfl⟩
  have hdet : det2 h0 h1 ≠ 0 := by
    rcases hh0 with rfl | rfl <;> rcases hh1 with rfl | rfl <;> decide
  obtain ⟨i, j, z, hij⟩ := hmeet q hq0 h0 h1 hdet w0 w1
  have h01 : Reach q (TightArc t) (w0.at i) (w1.at j) := ⟨z, by
    rw [show w0.at i = shiftM q z (w1.at j) from eq_shiftM hij]⟩
  have to0 : ∀ x d n, Reach q (TightArc t) (mpos x d) (w0.at n) := fun x d n =>
    (toBase x d).trans hs (w0.reach (walk w0 hw0) 0 n)
  have to1 : ∀ x d n, Reach q (TightArc t) (mpos x d) (w1.at n) := fun x d n =>
    ((to0 x d i).trans hs h01).trans hs (w1.reach (walk w1 hw1) j n)
  refine ⟨t, V, ht, hV, hmean, ?_, hgrad, ?_⟩
  · refine hacyc q m T k ℓ hc t V hgrad fun x d N => ?_
    exact w0.far hs (walk w0 hw0) hq0 (unit_ne hh0) (to0 x d 0) N
  · intro j' k0 hk a b cyc hcyc x d
    obtain ⟨h, hh, w, hw, hvis⟩ := pair_walk hzero hturn hform hflow hq T k0 k ℓ j' hk a b hc cyc hcyc
    obtain ⟨n, z', hn⟩ := hvis 0
    -- `w` crosses the other of the two walks
    have cross : ∀ n, Reach q (TightArc t) (mpos x d) (w.at n) := by
      intro n
      have go : ∀ {h' : Z2} (w' : MWalk q h'), (∀ n, TightArc t (w'.at n) (w'.at (n + 1))) → det2 h' h ≠ 0 →
          (∀ n, Reach q (TightArc t) (mpos x d) (w'.at n)) → Reach q (TightArc t) (mpos x d) (w.at n) := by
        intro h' w' hw' hd hto
        obtain ⟨i', j'', z'', hm⟩ := hmeet q hq0 h' h hd w' w
        have hstep : Reach q (TightArc t) (w'.at i') (w.at j'') := ⟨z'', by
          rw [show w'.at i' = shiftM q z'' (w.at j'') from eq_shiftM hm]⟩
        exact ((hto i').trans hs hstep).trans hs (w.reach (walk w hw) j'' n)
      fin_cases j'
      · have hd : det2 h1 h ≠ 0 := by
          rcases hh1 with rfl | rfl <;> rcases hh with rfl | rfl <;> decide
        exact go w1 (walk w1 hw1) hd (to1 x d)
      · have hd : det2 h0 h ≠ 0 := by
          rcases hh0 with rfl | rfl <;> rcases hh with rfl | rfl <;> decide
        exact go w0 (walk w0 hw0) hd (to0 x d)
    obtain ⟨z'', hz⟩ := cross n
    refine ⟨_, hz, 0, z' + z'', ?_⟩
    show (w.at n).1 + 2 • mulG q z'' = _
    rw [hn, mulG_add, smul_add, add_assoc]

/-- **The midpoint construction, from the statements above.** -/
theorem midpointExists_of (hbas : torusBasics) (hflow : flowOnStep) (hform : medialFormula)
    (htl : latticeLoopTurn) (hmt : medialTurning) (hccw : medialCcw) (hturn : essentialTurning)
    (hheight : heightExists) (hrot : rotorsOfHeight) (hzero : zeroWalk) (hmeet : walksMeet)
    (hacyc : rotorAcyclic) : midpointExists := by
  intro q m hq _ T
  classical
  have H : ∀ a : Z2 × Z2, ∃ p : (Z2 → Fin 4) × (Z2 → ℝ),
      (∀ x z, p.1 (x + mulG q z) = p.1 x) ∧ (∀ x z, p.2 (x + mulG q z) = p.2 x) ∧ (∑ᶠ x ∈ fund q, p.2 x = 0) ∧
      (Compatible a.1 a.2 → PairRotor T a.1 a.2 p.1 p.2) := by
    intro a
    by_cases hc : Compatible a.1 a.2
    · obtain ⟨t, V, h⟩ := pairRotor_exists hbas hflow hform htl hmt hccw hturn hheight hrot hzero hmeet hacyc
        hq T a.1 a.2 hc
      exact ⟨(t, V), h.t_per, h.V_per, h.mean, fun _ => h⟩
    · exact ⟨(fun _ => 0, fun _ => 0), fun _ _ => rfl, fun _ _ => rfl, by simp, fun h => (hc h).elim⟩
  choose p hp using H
  refine ⟨{ Ta := fun k ℓ => (p (k, ℓ)).1
            V := fun k ℓ => (p (k, ℓ)).2
            Ta_per := fun k ℓ => (hp (k, ℓ)).1
            V_per := fun k ℓ => (hp (k, ℓ)).2.1
            V_mean := fun k ℓ => (hp (k, ℓ)).2.2.1
            acyclic := fun k ℓ hc => ((hp (k, ℓ)).2.2.2 hc).acyclic
            grad := fun k ℓ hc => ((hp (k, ℓ)).2.2.2 hc).grad }, ?_⟩
  intro k0 ℓ k j hk a b cyc hcyc x d
  have hc : Compatible k ℓ := by rcases hk with rfl | rfl <;> assumption
  exact ((hp (k, ℓ)).2.2.2 hc).tight j k0 hk a b cyc hcyc x d

/-! ### The increments -/

section Incr

variable {q m : Z2} {T : TorusFields q m} (R : RotorFields T)

/-- One value of the full potential at each midpoint. -/
lemma Ufull_edge {k ℓ : Z2} (hc : Compatible k ℓ) (x : Z2) (d : Fin 4) :
    Ufull R k ℓ x d = Ufull R k ℓ (x + step d) (d + 2) := by
  have hg := R.grad k ℓ hc x d
  have hp : toC (x + step d) + toC (step (d + 2)) / 2 = toC x + toC (step d) / 2 := by
    have h2 : step (d + 2) = -step d := by fin_cases d <;> decide
    have hn : toC (-step d) = -toC (step d) := by apply Complex.ext <;> simp [toC]
    have ha : toC (x + step d) = toC x + toC (step d) := by apply Complex.ext <;> simp [toC]
    rw [h2, hn, ha]; ring
  unfold Ufull
  rw [hp, hg]

/-- The full potential: `ℓ` enters only through the rotor, `V` and a ramp in `x`. -/
lemma Ufull_eq (k ℓ x : Z2) (e : Fin 4) : Ufull R k ℓ x e
    = R.V k ℓ x + pdir e (R.Ta k ℓ x) - stepVal (T.E0 k) x e / 2
      + (toC k / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step e))).re / 2
      + ((toC ℓ + hhalf) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC x)).re := by
  unfold Ufull halfStep
  rw [map_add, map_div₀, map_ofNat]
  have e1 : (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)
      = (toC ℓ + hhalf) / (starRingEnd ℂ) (toC q) - toC k / (starRingEnd ℂ) (toC q) := by ring
  rw [e1]
  generalize (toC ℓ + hhalf) / (starRingEnd ℂ) (toC q) = a
  generalize toC k / (starRingEnd ℂ) (toC q) = b
  generalize (starRingEnd ℂ) (toC (step e)) = s
  generalize (starRingEnd ℂ) (toC x) = y
  have : (a * (y + s / 2)).re = (a * y).re + (a * s).re / 2 := by
    rw [mul_add, Complex.add_re, mul_div_assoc', Complex.div_ofNat_re]
  rw [this, sub_mul, Complex.sub_re]; ring

/-- The step of the full potential along an arc: the part that depends on `ℓ` is the rotor. -/
lemma Ufull_arc (k ℓ x : Z2) (d : Fin 4) :
    Ufull R k ℓ x (d - 1) - Ufull R k ℓ x d
      = (stepVal (T.E0 k) x d - stepVal (T.E0 k) x (d - 1)) / 2
        + ((toC k / (starRingEnd ℂ) (toC q))
            * (starRingEnd ℂ) (toC (step (d - 1)) - toC (step d))).re / 2
        + (pdir (d - 1) (R.Ta k ℓ x) - pdir d (R.Ta k ℓ x)) := by
  rw [Ufull_eq, Ufull_eq, map_sub, mul_sub, Complex.sub_re]; ring

/-- `p_{Rd}(t) - p_d(t) = 1/4 - 1_{t = d}`. -/
lemma pdir_arc (d t : Fin 4) : pdir (d - 1) t - pdir d t = 1 / 4 - (if t = d then 1 else 0) := by
  have e2 : ((-2 : Fin 4) : ℕ) = 2 := by decide
  have e3 : ((-3 : Fin 4) : ℕ) = 1 := by decide
  fin_cases d <;> fin_cases t <;> simp [pdir] <;> norm_num [Fin.val_sub, e2, e3]

/-- The increment from `ℓ` to `ℓ'` does not decrease along a tight arc of the second rotor. -/
lemma inc_up (k ℓ ℓ' : Z2) {a b : MidPos} {f : MidPos → ℝ}
    (hf : ∀ x d, f (mpos x d) = Ufull R k ℓ' x d - Ufull R k ℓ x d) (h : TightArc (R.Ta k ℓ') a b) :
    f a ≤ f b := by
  obtain ⟨x, d, hd, rfl, rfl⟩ := h
  have h1 := Ufull_arc R k ℓ x d
  have h2 := Ufull_arc R k ℓ' x d
  rw [pdir_arc] at h1 h2
  rw [if_neg hd] at h2
  have : (0 : ℝ) ≤ if R.Ta k ℓ x = d then 1 else 0 := by split <;> norm_num
  rw [hf, hf]; linarith

lemma inc_down (k ℓ ℓ' : Z2) {a b : MidPos} {f : MidPos → ℝ}
    (hf : ∀ x d, f (mpos x d) = Ufull R k ℓ' x d - Ufull R k ℓ x d) (h : TightArc (R.Ta k ℓ) a b) :
    f b ≤ f a := by
  obtain ⟨x, d, hd, rfl, rfl⟩ := h
  have h1 := Ufull_arc R k ℓ x d
  have h2 := Ufull_arc R k ℓ' x d
  rw [pdir_arc] at h1 h2
  rw [if_neg hd] at h1
  have : (0 : ℝ) ≤ if R.Ta k ℓ' x = d then 1 else 0 := by split <;> norm_num
  rw [hf, hf]; linarith

/-- From every midpoint a tight path goes to infinity. -/
lemma tight_far (hflow : flowOnStep) (hform : medialFormula) (hturn : essentialTurning) (hzero : zeroWalk)
    (hq : 5 ≤ ‖toC q‖) (hT : TightToChange T R) (k ℓ : Z2) (hc : Compatible k ℓ) (x : Z2) (d : Fin 4) (N : ℝ) :
    ∃ y e, Relation.ReflTransGen (TightArc (R.Ta k ℓ)) (mpos x d) (mpos y e) ∧ N ≤ ‖toC y‖ := by
  have hq0 : q ≠ 0 := ne_zero_of_five hq
  obtain ⟨k0, hk, h0, h1⟩ := compatible_below hc 0
  obtain ⟨cyc, hcyc⟩ := T.unit_E k0 0
  obtain ⟨h, hh, w, hw, hvis⟩ := pair_walk hzero hturn hform hflow hq T k0 k ℓ 0 hk h0 h1 hc cyc hcyc
  have hs : Shifts q (TightArc (R.Ta k ℓ)) := shifts_tight (R.Ta_per k ℓ)
  -- the periodic potential is a height, up to the slack of its own rotor
  set W : Z2 → Fin 4 → ℝ := fun x d => R.V k ℓ x + halfStep T (R.Ta k ℓ x) k ℓ x d with hWdef
  have hslack : ∀ x d, acost T k ℓ x d - (W x (d - 1) - W x d) = if R.Ta k ℓ x = d then 1 else 0 := by
    intro x d
    have hp := pdir_arc d (R.Ta k ℓ x)
    have key : ∀ e, halfStep T (R.Ta k ℓ x) k ℓ x e = pdir e (R.Ta k ℓ x) - mB T k ℓ x e / 2 := by
      intro e; unfold halfStep mB; ring
    simp only [hWdef, acost, key]
    linarith
  have hW : IsHeight T k ℓ W :=
    { edge := fun x d => R.grad k ℓ hc x d
      per := fun x z d => by
        have hE : stepVal (T.E0 k) (x + mulG q z) d = stepVal (T.E0 k) x d := by
          have hP : ∀ i y, T.E0 k i (y + mulG q z) = T.E0 k i y := fun i y => T.E0_per k i y z
          unfold stepVal
          simp only [add_sub_right_comm, hP]
        simp only [hWdef, halfStep, R.V_per, R.Ta_per, hE]
      slack := fun x d => by
        rw [hslack]
        by_cases h : R.Ta k ℓ x = d
        · exact ⟨1, by rw [if_pos h, Nat.cast_one]⟩
        · exact ⟨0, by rw [if_neg h, Nat.cast_zero]⟩ }
  have walk : ∀ n, TightArc (R.Ta k ℓ) (w.at n) (w.at (n + 1)) := by
    intro n
    refine ⟨w.x n, w.d n, fun heq => ?_, rfl, w.arc n⟩
    have h1 := hslack (w.x n) (w.d n)
    rw [if_pos heq, zero_walk_tight w T k ℓ W hW hw n, sub_self] at h1
    exact one_ne_zero h1.symm
  obtain ⟨y, hy, n, z, hn⟩ := hT k0 ℓ k 0 hk h0 h1 cyc hcyc x d
  obtain ⟨i, z', hi⟩ := hvis n
  have : Reach q (TightArc (R.Ta k ℓ)) (mpos x d) (w.at i) := by
    refine Reach.trans hs ⟨z, ?_⟩ (b := mpos (cyc.x n) (cyc.d n)) ⟨-z', ?_⟩
    · rwa [show shiftM q z (mpos (cyc.x n) (cyc.d n)) = y from (eq_shiftM hn).symm]
    · have e : shiftM q (-z') (w.at i) = mpos (cyc.x n) (cyc.d n) := by
        rw [show w.at i = shiftM q z' (mpos (cyc.x n) (cyc.d n)) from eq_shiftM hi, shiftM_shiftM, add_neg_cancel,
          shiftM_zero]
      rw [e]
  exact w.far hs walk hq0 (unit_ne hh) this N

end Incr

/-- A site of the fundamental square has norm at most `2 |q|`. -/
lemma fund_norm {q x : Z2} (hq : q ≠ 0) (hx : x ∈ fund q) : ‖toC x‖ ≤ 2 * ‖toC q‖ := by
  have hq' : toC q ≠ 0 := by
    intro h0
    apply hq
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [toC] at h1 h2
    ext j; fin_cases j
    · exact h1
    · exact h2
  obtain ⟨a, b, c, d⟩ := hx
  have h1 := Complex.norm_le_abs_re_add_abs_im (toC x * (starRingEnd ℂ) (toC q))
  rw [abs_of_nonneg a, abs_of_nonneg c, norm_mul, Complex.norm_conj] at h1
  have h2 : NN q = ‖toC q‖ * ‖toC q‖ := by rw [NN, Complex.normSq_eq_norm_sq, sq]
  have h3 : ‖toC x‖ * ‖toC q‖ ≤ (2 * ‖toC q‖) * ‖toC q‖ := by nlinarith [b, d]
  exact le_of_mul_le_mul_right h3 (norm_pos_iff.2 hq')

/-- **The last sentence of the midpoint construction, from the statements above.** -/
theorem midpointBounds_of (hbas : torusBasics) (hflow : flowOnStep) (hform : medialFormula)
    (hturn : essentialTurning) (hzero : zeroWalk) (hk : incK) (hosc : walkOsc) (hsq : walkBound) :
    midpointBounds := by
  intro c0' Cf _
  obtain ⟨Ck, hCk⟩ := hk
  obtain ⟨K1, hK1⟩ := hosc
  obtain ⟨K2, hK2⟩ := hsq Cf K1
  refine ⟨max Ck (2 * (|K2| + 3)), fun q m hq hco _ T R hF hT => ⟨?_, ?_⟩⟩
  · exact fun k ℓ j a b x => (hCk q m hq hco T R hT k ℓ j a b x).trans (le_max_left _ _)
  intro k ℓ i hc hc' x
  refine le_trans ?_ (le_max_right _ _)
  have hq0 : q ≠ 0 := ne_zero_of_five hq
  obtain ⟨hfin, hcard, hrep, -, -⟩ := hbas q hq0
  -- the increment of the full potential, on the midpoints
  set f : Z2 → Fin 4 → ℝ := fun x d => Ufull R k (ℓ + unitStep i) x d - Ufull R k ℓ x d with hfdef
  have hfe : ∀ x d, f x d = f (x + step d) (d + 2) := by
    intro x d
    simp only [hfdef]
    rw [← Ufull_edge R hc x d, ← Ufull_edge R hc' x d]
  classical
  set F : MidPos → ℝ := fun a => if h : ∃ p : Z2 × Fin 4, a = mpos p.1 p.2 then f h.choose.1 h.choose.2 else 0
    with hFdef
  have hF' : ∀ x d, F (mpos x d) = f x d := by
    intro x d
    have h : ∃ p : Z2 × Fin 4, mpos x d = mpos p.1 p.2 := ⟨(x, d), rfl⟩
    simp only [hFdef, dif_pos h]
    exact (height_mpos hfe h.choose_spec).symm
  -- the two comparison cycles
  have cyc : ∀ j : Fin 2, ∃ c : TorusCycle q (-unitStep j), ShortCycle Cf c ∧
      ∀ (z : Z2) (n n' : ℕ) (d d' : Fin 4), n ≤ n' → n' ≤ n + c.len →
        |f (c.x n' + mulG q z) d' - f (c.x n + mulG q z) d| ≤ K1 := by
    intro j
    obtain ⟨k0, hkk, h0, h1⟩ := compatible_below hc j
    obtain ⟨c, hcyc⟩ := T.unit_E k0 j
    exact ⟨c, hF.cycle_E k0 j c hcyc, fun z n n' d d' a b =>
      hK1 q m hq hco T R k ℓ i hc hc' j k0 hkk h0 h1 c hcyc z n n' d d' a b⟩
  obtain ⟨c0, s0, o0⟩ := cyc 0
  obtain ⟨c1, s1, o1⟩ := cyc 1
  obtain ⟨S, ⟨a0, ha0⟩, hSm, hSf, hsep⟩ := hK2 q hq c0 c1 s0 s1 f hfe o0 o1
  have hmid : ∀ a ∈ S, ∀ b ∈ S, ∀ x d y e, a = mpos x d → b = mpos y e → |F a - F b| ≤ K2 := by
    rintro a ha b hb x d y e rfl rfl
    rw [hF', hF']
    exact hSf x d y e ha hb
  -- every tight path to infinity leaves from `S`
  have hit : ∀ (t : Z2 → Fin 4) (x : Z2) (d : Fin 4), x ∈ fund q →
      (∀ N : ℝ, ∃ y e, Relation.ReflTransGen (TightArc t) (mpos x d) (mpos y e) ∧ N ≤ ‖toC y‖) →
      ∃ a ∈ S, Relation.ReflTransGen (TightArc t) (mpos x d) a := by
    intro t x d hx hfar
    by_contra hno
    obtain ⟨y, e, hp, hN⟩ := hfar (K2 * ‖toC q‖ + 1)
    have hrestr : ∀ b, Relation.ReflTransGen (TightArc t) (mpos x d) b →
        Relation.ReflTransGen (fun a b => MedArc a b ∧ a ∉ S) (mpos x d) b := by
      intro b hb
      induction hb with
      | refl => exact .refl
      | @tail b c hb hbc ih =>
        obtain ⟨u, v, _, hbu, hcu⟩ := hbc
        refine ih.tail ⟨⟨u, v, hbu, hcu⟩, fun hbS => hno ⟨b, hbS, hb⟩⟩
    have := hsep x hx d y e (hrestr _ hp)
    linarith
  have bound : ∀ x ∈ fund q, ∀ d, |F (mpos x d) - F a0| ≤ K2 := by
    intro x hx d
    obtain ⟨a, haS, hpa⟩ := hit (R.Ta k (ℓ + unitStep i)) x d hx
      (fun N => tight_far R hflow hform hturn hzero hq hT k _ hc' x d N)
    obtain ⟨b, hbS, hpb⟩ := hit (R.Ta k ℓ) x d hx
      (fun N => tight_far R hflow hform hturn hzero hq hT k ℓ hc x d N)
    have up : F (mpos x d) ≤ F a := by
      clear haS
      induction hpa with
      | refl => exact le_rfl
      | tail _ h ih =>
        exact ih.trans (inc_up R k ℓ (ℓ + unitStep i) (fun x d => hF' x d) h)
    have down : F b ≤ F (mpos x d) := by
      clear hbS
      induction hpb with
      | refl => exact le_rfl
      | tail _ h ih =>
        exact (inc_down R k ℓ (ℓ + unitStep i) (fun x d => hF' x d) h).trans ih
    obtain ⟨y, e, hay⟩ := hSm a haS
    obtain ⟨y', e', hby⟩ := hSm b hbS
    obtain ⟨y0, e0, ha0e⟩ := hSm a0 ha0
    have h1 := abs_le.1 (hmid a haS a0 ha0 y e y0 e0 hay ha0e)
    have h2 := abs_le.1 (hmid b hbS a0 ha0 y' e' y0 e0 hby ha0e)
    rw [abs_le]
    exact ⟨by linarith [h2.1], by linarith [h1.2]⟩
  -- take off the ramp; the mean of `V` is zero
  set D : Z2 → ℝ := fun x => R.V k (ℓ + unitStep i) x - R.V k ℓ x with hD
  have near : ∀ x ∈ fund q, |D x - F a0| ≤ |K2| + 3 := by
    intro x hx
    have hb := bound x hx 0
    rw [hF'] at hb
    have hrest : |f x 0 - D x| ≤ 3 := by
      have e : f x 0 - D x = (pdir 0 (R.Ta k (ℓ + unitStep i) x) - pdir 0 (R.Ta k ℓ x))
          + (toC (unitStep i) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC x)).re := by
        have hadd : toC (ℓ + unitStep i) = toC ℓ + toC (unitStep i) := by
          apply Complex.ext <;> simp [toC]
        have hr : (toC (ℓ + unitStep i) + hhalf) / (starRingEnd ℂ) (toC q)
            = (toC ℓ + hhalf) / (starRingEnd ℂ) (toC q) + toC (unitStep i) / (starRingEnd ℂ) (toC q) := by
          rw [hadd]; ring
        simp only [hfdef, hD, Ufull_eq]
        rw [hr, add_mul, Complex.add_re]; ring
      have hp : ∀ t t' : Fin 4, |pdir 0 t - pdir 0 t'| ≤ 1 := by
        intro t t'
        have e2 : ((-2 : Fin 4) : ℕ) = 2 := by decide
        have e3 : ((-3 : Fin 4) : ℕ) = 1 := by decide
        fin_cases t <;> fin_cases t' <;> simp [pdir] <;> norm_num [Fin.val_sub, abs_le, e2, e3]
      have hr : |(toC (unitStep i) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC x)).re| ≤ 2 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        have h1 : ‖toC (unitStep i)‖ = 1 := by
          fin_cases i <;> simp [toC, unitStep, Complex.norm_def, Complex.normSq_apply]
        have hq' : (0 : ℝ) < ‖toC q‖ := by linarith
        rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_conj, h1, one_div, inv_mul_eq_div,
          div_le_iff₀ hq']
        exact fund_norm hq0 hx
      rw [e]
      refine (abs_add_le _ _).trans ?_
      linarith [hp (R.Ta k (ℓ + unitStep i) x) (R.Ta k ℓ x)]
    have h1 := abs_le.1 hb
    have h2 := abs_le.1 hrest
    have h3 := le_abs_self K2
    rw [abs_le]
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hmean : ∑ x ∈ hfin.toFinset, D x = 0 := by
    have h1 := R.V_mean k (ℓ + unitStep i)
    have h2 := R.V_mean k ℓ
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h1 h2
    simp only [hD, Finset.sum_sub_distrib, h1, h2, sub_zero]
  have hNpos : (0 : ℝ) < hfin.toFinset.card := by
    have hq' : toC q ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hq
      linarith
    rw [← Set.ncard_eq_toFinset_card _ hfin, hcard]
    exact Complex.normSq_pos.2 hq'
  have ha0D : |F a0| ≤ |K2| + 3 := by
    have h1 : |∑ x ∈ hfin.toFinset, (D x - F a0)| ≤ ∑ x ∈ hfin.toFinset, (|K2| + 3) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x hx => near x (hfin.mem_toFinset.1 hx))
    rw [Finset.sum_sub_distrib, hmean, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      zero_sub, abs_neg, abs_mul, Nat.abs_cast] at h1
    exact le_of_mul_le_mul_left h1 hNpos
  obtain ⟨y, hy, z, hxy⟩ := hrep x
  have hDx : D x = D y := by simp only [hD, hxy, R.V_per]
  show |D x| ≤ _
  rw [hDx]
  have h1 := abs_le.1 (near y hy)
  have h2 := abs_le.1 ha0D
  rw [abs_le]
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

end FinalRotors

#print axioms FinalRotors.midpointExists_of
#print axioms FinalRotors.midpointBounds_of
