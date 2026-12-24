/-
The truncated-history branching model of activated random walk and its critical density.
DEFINITIONS ONLY, apart from the facts that the laws used are probability laws.

The vertices of the binary tree are numbered as in a heap: the root is `0` and the children of `k`
are `2k+1` and `2k+2`. The order of the numbers is then the breadth-first order (by generation,
and from left to right within a generation).
-/
import Threshold.Statements

open MeasureTheory ArwMonotonicity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

/-! ## The tree -/

/-- The parent of a vertex. -/
def parent (k : ℕ) : ℕ := (k - 1) / 2

/-- The generation of a vertex. -/
def gen (k : ℕ) : ℕ := Nat.log2 (k + 1)

/-- Which child of its parent the vertex `k ≠ 0` is: `0` or `1`. -/
def childNo (k : ℕ) : ℕ := (k - 1) % 2

/-- The ancestor of `k` at generation `(gen k - h)_+`. With `h = ⊤` it is the root. -/
noncomputable def top (h : ℕ∞) (k : ℕ) : ℕ := parent^[(min h (gen k : ℕ∞)).toNat] k

/-- `j` lies in the subtree of `u` (`u` itself included). -/
def Below (u j : ℕ) : Prop := gen u ≤ gen j ∧ parent^[gen j - gen u] j = u

instance (u j : ℕ) : Decidable (Below u j) := by unfold Below; infer_instance

/-! ## The randomness -/

variable {d : ℕ}

/-- The randomness of one potential vertex: the step from its parent, the fresh bit drawn when the
vertex is processed, the old bit used if the visit is new, and whether the jump which creates the
vertex is retained. -/
abbrev Mark (d : ℕ) := Site d × Bool × Bool × Bool

/-- One mark at every potential vertex. -/
abbrev Marks (d : ℕ) := ℕ → Mark d

/-- A uniform step to a nearest neighbour; the zero step if `d = 0`. -/
noncomputable def stepLaw (d : ℕ) : Measure (Site d) :=
  if 0 < d then ((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac (nbr (0 : Site d) e)
  else Measure.dirac 0

/-- The coin of `ArwThreshold` with its parameter brought into `[0, 1]`. -/
noncomputable def coin01 (x : ℝ) : Measure Bool := coin (max 0 (min x 1))

instance (x : ℝ) : IsProbabilityMeasure (coin01 x) := by
  have h0 : 0 ≤ max 0 (min x 1) := le_max_left _ _
  have h1 : max 0 (min x 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  constructor
  simp only [coin01, coin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

instance (d : ℕ) : IsProbabilityMeasure (stepLaw d) := by
  unfold stepLaw
  split
  · rename_i hd
    constructor
    have h2 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * d ≠ 0)
    simp only [Measure.coe_smul, Pi.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [mul_comm d 2]
    exact ENNReal.inv_mul_cancel h2 (ENNReal.natCast_ne_top _)
  · infer_instance

/-- The law of one mark: sleep parameter `lam`, density `r` of old bits, retention `p`. -/
noncomputable def markLaw (d : ℕ) (lam r p : ℝ) : Measure (Mark d) :=
  (stepLaw d).prod ((coin01 (sOf lam)).prod ((coin01 r).prod (coin01 p)))

instance (d : ℕ) (lam r p : ℝ) : IsProbabilityMeasure (markLaw d lam r p) := by
  unfold markLaw; infer_instance

/-- Independent marks. -/
noncomputable def marksLaw (d : ℕ) (lam r p : ℝ) : Measure (Marks d) :=
  Measure.infinitePi fun _ : ℕ => markLaw d lam r p

/-! ## The exploration with truncated history -/

/-- The position of a vertex relative to the root. -/
def pos (ω : Marks d) : ℕ → Site d
  | 0 => 0
  | k + 1 => pos ω (parent (k + 1)) + (ω (k + 1)).1
  termination_by k => k
  decreasing_by unfold parent; omega

/-- For the vertex `k`: whether it exists, and the old bit found there.
`h` is the lookback depth. With `seed = true` the old bit at the root is `0`.
The old bit is the fresh bit of the last earlier vertex at the same position in the subtree of
`top h k`; if there is none the visit is new and the old bit is the proposed one. -/
noncomputable def data (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) : Bool × Bool :=
  let prior : Finset ℕ :=
    (((Finset.range k).attach.filter fun j =>
      (data seed h ω j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω j.1 = pos ω k).map
      ⟨Subtype.val, Subtype.val_injective⟩)
  let old : Bool :=
    if hp : prior.Nonempty then (ω (prior.max' hp)).2.1
    else if seed && k == 0 then false else (ω k).2.2.1
  let alive : Bool :=
    if hk : k = 0 then true
    else
      have : parent k < k := by unfold parent; omega
      (data seed h ω (parent k)).1 && (ω k).2.2.2 &&
        decide (childNo k + (ω (parent k)).2.1.toNat < 1 + (data seed h ω (parent k)).2.toNat)
  (alive, old)
  termination_by k
  decreasing_by
    all_goals first | assumption | exact Finset.mem_range.1 (Subtype.property _)

/-- The vertex `k` exists. -/
def Alive (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) : Prop := (data seed h ω k).1 = true

/-- No earlier vertex of the consulted subtree has the position of `k`. -/
def IsNew (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) : Prop :=
  ∀ j < k, Alive seed h ω j → Below (top h k) j → pos ω j ≠ pos ω k

/-- The number of jumps which the vertex `k` emits (killed jumps included): `1 + a - b`. -/
noncomputable def emitted (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) : ℕ :=
  1 + (data seed h ω k).2.toNat - (ω k).2.1.toNat

open scoped Classical in
/-- The number of visits marked new. -/
noncomputable def newCount (seed : Bool) (h : ℕ∞) (ω : Marks d) : ℝ≥0∞ :=
  ∑' k, if Alive seed h ω k ∧ IsNew seed h ω k then 1 else 0

open scoped Classical in
/-- The number of emitted jumps, killed jumps included. -/
noncomputable def jumpTotal (seed : Bool) (h : ℕ∞) (ω : Marks d) : ℝ≥0∞ :=
  ∑' k, if Alive seed h ω k then (emitted seed h ω k : ℝ≥0∞) else 0

/-! ## What the other parts use -/

/-- `T_h`: the expected number of new visits, root with an independent old bit of density `r`. -/
noncomputable def newMean (d : ℕ) (lam : ℝ) (h : ℕ∞) (r p : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, newCount false h ω ∂marksLaw d lam r p

/-- `J_h`: the expected number of emitted jumps, same root. -/
noncomputable def jumpMean (d : ℕ) (lam : ℝ) (h : ℕ∞) (r p : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, jumpTotal false h ω ∂marksLaw d lam r p

/-- `r_h`: the smallest density in `[0, 1]` at which the model with lookback depth `h` and no
killing visits infinitely many new sites on average. -/
noncomputable def rh (d : ℕ) (lam : ℝ) (h : ℕ) : ℝ :=
  sInf {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ newMean d lam h r 1 = ⊤}

end ArwHighDim.Seeded
