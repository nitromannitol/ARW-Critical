/-
The potential kernel of the plane differs from `(2 / π) log (1 + |x|)` by at most a constant.
-/
import ArwStacks.GreenPointwiseCut

open ArwMonotonicity ArwDensity

namespace ArwStacks

private lemma natAbs_le_supNorm (x : Site 2) (i : Fin 2) : (x i).natAbs ≤ supNorm x :=
  Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ i)

private lemma supNorm_le_euclidNorm (x : Site 2) :
    (supNorm x : ℝ) ≤ LatticeProb.euclidNorm x := by
  have h : ∀ i, ((x i).natAbs : ℝ) ≤ LatticeProb.euclidNorm x := by
    intro i
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact LatticeProb.abs_coord_le_euclidNorm x i
  have h' : supNorm x ≤ ⌊LatticeProb.euclidNorm x⌋₊ :=
    Finset.sup_le fun i _ => Nat.le_floor (h i)
  exact (Nat.cast_le.2 h').trans (Nat.floor_le (Real.sqrt_nonneg _))

private lemma euclidNorm_le_two_mul (x : Site 2) :
    LatticeProb.euclidNorm x ≤ 2 * (supNorm x : ℝ) := by
  have hs : (0 : ℝ) ≤ (supNorm x : ℝ) := Nat.cast_nonneg _
  have h : ∀ i, ((x i : ℤ) : ℝ) ^ 2 ≤ (supNorm x : ℝ) ^ 2 := by
    intro i
    have h1 : |((x i : ℤ) : ℝ)| ≤ (supNorm x : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.cast_le.2 (natAbs_le_supNorm x i)
    exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  unfold LatticeProb.euclidNorm
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  rw [Fin.sum_univ_two]
  nlinarith [h 0, h 1]

/-- Away from the origin the logarithms of the two norms differ by at most `log 2`. -/
private lemma abs_log_sub_log_le {e s : ℝ} (he : 1 ≤ e) (_hs : 0 ≤ s) (h1 : s ≤ e)
    (h2 : e ≤ 2 * s) : |Real.log e - Real.log (1 + s)| ≤ Real.log 2 := by
  have he0 : 0 < e := by linarith
  have hs1 : 0 < 1 + s := by linarith
  have ha : Real.log e ≤ Real.log 2 + Real.log (1 + s) := by
    rw [← Real.log_mul (by norm_num) hs1.ne']
    exact Real.log_le_log he0 (by linarith)
  have hb : Real.log (1 + s) ≤ Real.log 2 + Real.log e := by
    rw [← Real.log_mul (by norm_num) he0.ne']
    exact Real.log_le_log hs1 (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- The potential kernel of the plane differs from `(2 / π) log (1 + |x|)` by at most a
constant. -/
theorem PotentialLogBound_of : PotentialLogBound := by
  obtain ⟨κ, C, R, hR, h⟩ := LatticeProb.exists_abs_potentialKernel_sub_log_le
  set N : ℕ := ⌈R⌉₊ with hN
  set F : Site 2 → ℝ := fun y =>
    |LatticeProb.potentialKernel y - 2 / Real.pi * Real.log (1 + (supNorm y : ℝ))| with hF
  set M : ℝ := ∑ y ∈ box 2 N, F y with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpi : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : 0 ≤ 2 / Real.pi * Real.log 2 := mul_nonneg hpi.le hlog2
  refine ⟨|κ| + |C| + 2 / Real.pi * Real.log 2 + M + 1, by positivity, fun x => ?_⟩
  by_cases hx : R ≤ LatticeProb.euclidNorm x
  · have he : 1 ≤ LatticeProb.euclidNorm x := hR.trans hx
    have h1 := h x hx
    have h2 : C * LatticeProb.euclidNorm x ^ (-2 : ℝ) ≤ |C| := by
      have h3 : LatticeProb.euclidNorm x ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos he (by norm_num)
      exact (mul_le_mul (le_abs_self C) h3 (Real.rpow_nonneg (zero_le_one.trans he) _)
        (abs_nonneg _)).trans_eq (mul_one _)
    have h4 := mul_le_mul_of_nonneg_left
      (abs_log_sub_log_le he (Nat.cast_nonneg _) (supNorm_le_euclidNorm x)
        (euclidNorm_le_two_mul x)) hpi.le
    have h5 : |2 / Real.pi
        * (Real.log (LatticeProb.euclidNorm x) - Real.log (1 + (supNorm x : ℝ)))|
        ≤ 2 / Real.pi * Real.log 2 := by
      rwa [abs_mul, abs_of_pos hpi]
    have h6 := abs_le.1 (h1.trans h2)
    have h7 := abs_le.1 h5
    rw [mul_sub] at h7
    have h8 := neg_abs_le κ
    have h9 := le_abs_self κ
    rw [abs_le]
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  · have hsN : supNorm x ≤ N := by
      have : (supNorm x : ℝ) ≤ (N : ℝ) := by
        linarith [supNorm_le_euclidNorm x, Nat.le_ceil R]
      exact_mod_cast this
    have hmem : x ∈ box 2 N := by
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have := (natAbs_le_supNorm x i).trans hsN
      omega
    have h1 : F x ≤ M := Finset.single_le_sum (f := F) (fun _ _ => abs_nonneg _) hmem
    change F x ≤ _
    linarith [abs_nonneg κ, abs_nonneg C]

end ArwStacks
