/-
The divisible sandpile on cones. The statements of `Statements.lean` follow from the eight
intermediate statements below ("pieces"), which are proved in the other files.
-/
import ConeSandpile.Statements

open Filter Topology

namespace ConeSandpile

/-! ### The test function of the converse

`D = {y > |x|}`, `P = y² - x²`, `N = x² + y²`. -/

/-- `y² - x²`; its discrete Laplacian is 0. -/
def PP (z : Site) : ℝ := (z.2 : ℝ) ^ 2 - (z.1 : ℝ) ^ 2

/-- `x² + y²`. -/
def NN (z : Site) : ℝ := (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2

/-- `h = P (N⁻² + 20 N⁻³)` on `D`, 0 outside. -/
noncomputable def hh (z : Site) : ℝ :=
  if |z.1| < z.2 then PP z * (1 / NN z ^ 2 + 20 / NN z ^ 3) else 0

/-- `P (N⁻² + 20 N⁻³ - c)₊` on `D`, 0 outside. -/
noncomputable def GG (c : ℝ) (z : Site) : ℝ :=
  if |z.1| < z.2 then PP z * max (1 / NN z ^ 2 + 20 / NN z ^ 3 - c) 0 else 0

/-- `{z ∈ D : N ≤ 81}`. -/
def EE : Finset Site :=
  ((Finset.Icc (-9 : ℤ) 9) ×ˢ (Finset.Icc (0 : ℤ) 9)).filter
    fun z => |z.1| < z.2 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ 81

/-! ### Pieces -/

/-- P1: the supersolution criterion. -/
def ProcedurePiece : Prop := SupersolutionCriterion

/-- P2: parallel toppling and legal procedures. -/
def ParallelPiece : Prop := SupersolutionCriterion → ParallelCriterion ∧ LegalCriterion

/-- P3 (sufficiency): at the critical slope there is a supersolution. -/
def BarrierPiece : Prop :=
  ∀ m : ℝ, 1 < m → ∃ u, Supersolution (coneConfig (m + Real.sqrt (m ^ 2 - 1)) m) u

/-- P4: the test function is subharmonic outside `EE`, and not much less on `EE`. -/
def SubharmPiece : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ z : Site, -4 * (if z ∈ EE then hh z else 0) ≤ lap (GG c) z

/-- P5: summation by parts against a supersolution; the bound does not depend on `c`. -/
def PartsPiece : Prop :=
  SubharmPiece → ∀ s u : Site → ℝ, Supersolution s u → ∀ c : ℝ, 0 < c →
    (Function.support (GG c)).Finite ∧
      ∑' z, GG c z * (s z - 1) ≤ 4 * ∑ z ∈ EE, hh z * u z

/-- The bound for the row at height `n`, with constant `A`. -/
def RowBound (a m A : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    A / n - (m + 1) / (n : ℝ) ^ 2 ≤
      ∑ x ∈ Finset.Ioo (-(n : ℤ)) n,
        PP (x, n) / NN (x, n) ^ 2 * (coneConfig a m (x, n) - 1)

/-- P6: below the critical slope the rows have a positive constant. -/
def RowPiece : Prop :=
  ∀ a m : ℝ, 0 < a → 1 < m → a < m + Real.sqrt (m ^ 2 - 1) → ∃ A, 0 < A ∧ RowBound a m A

/-- P7: the rows up to `M` give `A log M`; the rest of the sum is bounded. -/
def SumPiece : Prop :=
  ∀ a m A : ℝ, 0 < a → 1 < m → 0 ≤ A → RowBound a m A → ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    A * (∑ n ∈ Finset.range M, 1 / ((n : ℝ) + 1)) - C ≤
      ∑' z, GG (1 / (16 * (M : ℝ) ^ 4)) z * (coneConfig a m z - 1)

/-- P8: the cone of LMPU is the cone of the text with `a = 1 / b`, with the coordinates swapped. -/
def SwapPiece : Prop := SupersolutionCriterion → ConeTheorem → PaperConeHalf

/-! ### Root -/

theorem no_supersolution (p4 : SubharmPiece) (p5 : PartsPiece) (p6 : RowPiece) (p7 : SumPiece)
    (a m : ℝ) (ha : 0 < a) (hm : 1 < m) (h : a < m + Real.sqrt (m ^ 2 - 1)) :
    ¬ ∃ u, Supersolution (coneConfig a m) u := by
  rintro ⟨u, hu⟩
  obtain ⟨A, hA, hrow⟩ := p6 a m ha hm h
  obtain ⟨C, hC⟩ := p7 a m A ha hm hA.le hrow
  set B := 4 * ∑ z ∈ EE, hh z * u z
  have hbd : ∀ M : ℕ, 0 < M → ∑ n ∈ Finset.range M, 1 / ((n : ℝ) + 1) ≤ (B + C) / A := by
    intro M hM
    have hc : (0 : ℝ) < 1 / (16 * (M : ℝ) ^ 4) := by
      have : (0 : ℝ) < M := by exact_mod_cast hM
      positivity
    have h1 := (p5 p4 _ u hu _ hc).2
    have h2 := hC M hM
    rw [le_div_iff₀ hA]
    nlinarith
  obtain ⟨M, hM1, hM2⟩ :=
    ((Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop ((B + C) / A)).and
      (eventually_gt_atTop 0)).exists
  exact absurd (hbd M hM2) (not_le.mpr hM1)

theorem coneTheorem_of_pieces (p1 : ProcedurePiece) (p3 : BarrierPiece) (p4 : SubharmPiece)
    (p5 : PartsPiece) (p6 : RowPiece) (p7 : SumPiece) : ConeTheorem := by
  intro a m ha hm
  rw [p1 (coneConfig a m)]
  constructor
  · intro hu
    by_cases h1 : m ≤ 1
    · exact Or.inl h1
    · have h1' : 1 < m := not_le.mp h1
      refine Or.inr ⟨h1', ?_⟩
      by_contra h
      exact no_supersolution p4 p5 p6 p7 a m ha h1' (not_le.mp h) hu
  · rintro (h1 | ⟨h1, h2⟩)
    · refine ⟨fun _ => 0, fun _ => le_rfl, fun x => ?_⟩
      have : coneConfig a m x ≤ 1 := by
        unfold coneConfig; split_ifs
        · exact h1
        · exact zero_le_one
      simpa [lap] using this
    · obtain ⟨u, hu0, hu1⟩ := p3 m h1
      refine ⟨u, hu0, fun x => le_trans ?_ (hu1 x)⟩
      have : coneConfig a m x ≤ coneConfig (m + Real.sqrt (m ^ 2 - 1)) m x := by
        unfold coneConfig
        split_ifs with h3 h4
        · exact le_rfl
        · exact absurd (le_trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) h3) h4
        · exact hm.le
        · exact le_rfl
      linarith

/-- All statements, from the pieces. -/
theorem cone_of_pieces (p1 : ProcedurePiece) (p2 : ParallelPiece) (p3 : BarrierPiece)
    (p4 : SubharmPiece) (p5 : PartsPiece) (p6 : RowPiece) (p7 : SumPiece) (p8 : SwapPiece) :
    SupersolutionCriterion ∧ ParallelCriterion ∧ LegalCriterion ∧ ConeTheorem ∧
      ConeTheoremTwo ∧ PaperConeHalf := by
  have hthm : ConeTheorem := coneTheorem_of_pieces p1 p3 p4 p5 p6 p7
  have htwo : ConeTheoremTwo := by
    intro a ha
    rw [hthm a 2 ha two_pos]
    have h3 : Real.sqrt ((2 : ℝ) ^ 2 - 1) = Real.sqrt 3 := by norm_num
    rw [h3]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (by norm_num)
      · exact h
    · exact fun h => Or.inr ⟨one_lt_two, h⟩
  exact ⟨p1, (p2 p1).1, (p2 p1).2, hthm, htwo, p8 p1 hthm⟩

#print axioms cone_of_pieces

end ConeSandpile
