/-
In dimension at least three the Green function of the whole lattice decays like the distance to
the power `2 - d`.
-/
import ArwStacks.GreenPointwiseCut
import LatticeProb.Walk.GreenAndPotential.GreenAsymptotic

open ArwMonotonicity ArwDensity

namespace ArwStacks

private lemma natAbs_le_supNorm {d : ℕ} (x : Site d) (i : Fin d) : (x i).natAbs ≤ supNorm x :=
  Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ i)

private lemma supNorm_le_euclidNorm {d : ℕ} (x : Site d) :
    (supNorm x : ℝ) ≤ LatticeProb.euclidNorm x := by
  have h : ∀ i, ((x i).natAbs : ℝ) ≤ LatticeProb.euclidNorm x := by
    intro i
    rw [Nat.cast_natAbs, Int.cast_abs, LatticeProb.euclidNorm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin d => ((x j : ℤ) : ℝ) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have h' : supNorm x ≤ ⌊LatticeProb.euclidNorm x⌋₊ :=
    Finset.sup_le fun i _ => Nat.le_floor (h i)
  exact (Nat.cast_le.2 h').trans (Nat.floor_le (Real.sqrt_nonneg _))

/-- Far from the origin, from the asymptotics of the library. -/
private lemma srwGreenInf_far {d : ℕ} (hd : 3 ≤ d) :
    ∃ B R : ℝ, 0 ≤ B ∧ 1 ≤ R ∧ ∀ x : Site d, R ≤ LatticeProb.euclidNorm x →
      LatticeProb.srwGreenInf d x ≤ B * LatticeProb.euclidNorm x ^ (2 - (d : ℝ)) := by
  obtain ⟨C, R, hR, h⟩ := LatticeProb.exists_abs_srwGreenInf_sub_le hd
  refine ⟨|2 / (((d : ℝ) - 2)
      * (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)| + |C|,
    R, add_nonneg (abs_nonneg _) (abs_nonneg _), hR, fun x hx => ?_⟩
  have he : 1 ≤ LatticeProb.euclidNorm x := hR.trans hx
  have he0 : 0 ≤ LatticeProb.euclidNorm x := zero_le_one.trans he
  have h1 := (abs_le.1 (h x hx)).2
  have h2 : LatticeProb.euclidNorm x ^ (-(d : ℝ))
      ≤ LatticeProb.euclidNorm x ^ (2 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le he (by linarith)
  have h3 : C * LatticeProb.euclidNorm x ^ (-(d : ℝ))
      ≤ |C| * LatticeProb.euclidNorm x ^ (2 - (d : ℝ)) :=
    mul_le_mul (le_abs_self C) h2 (Real.rpow_nonneg he0 _) (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right
    (le_abs_self (2 / (((d : ℝ) - 2)
      * (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)))
    (Real.rpow_nonneg he0 (2 - (d : ℝ)))
  rw [add_mul]
  linarith

/-- In dimension at least three the Green function of the whole lattice at `x` is at most
`C (1 + |x|)^(2-d)`. -/
theorem FreeGreenUpper_of : FreeGreenUpper := by
  intro d hd
  obtain ⟨B, R, hB, hR, hfar⟩ := srwGreenInf_far hd
  set p : ℝ := 2 - (d : ℝ) with hp
  have hp0 : p ≤ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set N : ℕ := ⌈R⌉₊ with hN
  set M : ℝ := ∑ y ∈ box d N, |LatticeProb.srwGreenInf d y| with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hNp : (0 : ℝ) < (1 + (N : ℝ)) ^ p := Real.rpow_pos_of_pos (by positivity) _
  have h2p : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨B * (1 / 2 : ℝ) ^ p + M / (1 + (N : ℝ)) ^ p + 1, by positivity, fun x => ?_⟩
  set s : ℝ := (supNorm x : ℝ) with hs
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hsp : 0 ≤ (1 + s) ^ p := Real.rpow_nonneg (by linarith) _
  have hz : (((2 : ℤ) - d : ℤ) : ℝ) = p := by
    rw [hp]
    push_cast
    ring
  rw [← Real.rpow_intCast, hz, add_mul, add_mul, one_mul]
  have hA : 0 ≤ B * (1 / 2 : ℝ) ^ p * (1 + s) ^ p := mul_nonneg (mul_nonneg hB h2p.le) hsp
  have hC : 0 ≤ M / (1 + (N : ℝ)) ^ p * (1 + s) ^ p := mul_nonneg (div_nonneg hM hNp.le) hsp
  have hse : s ≤ LatticeProb.euclidNorm x := supNorm_le_euclidNorm x
  by_cases hx : R ≤ LatticeProb.euclidNorm x
  · have he : (1 + s) * (1 / 2) ≤ LatticeProb.euclidNorm x := by linarith [hR.trans hx]
    have h1 : LatticeProb.euclidNorm x ^ p ≤ (1 / 2 : ℝ) ^ p * (1 + s) ^ p := by
      rw [mul_comm, ← Real.mul_rpow (by linarith) (by norm_num)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) he hp0
    have h2 := (hfar x hx).trans (mul_le_mul_of_nonneg_left h1 hB)
    rw [← mul_assoc] at h2
    linarith
  · have hsN : supNorm x ≤ N := by
      have : s ≤ (N : ℝ) := by linarith [Nat.le_ceil R]
      rw [hs] at this
      exact_mod_cast this
    have hmem : x ∈ box d N := by
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have := (natAbs_le_supNorm x i).trans hsN
      omega
    have h1 : LatticeProb.srwGreenInf d x ≤ M :=
      (le_abs_self _).trans (Finset.single_le_sum
        (f := fun y => |LatticeProb.srwGreenInf d y|) (fun _ _ => abs_nonneg _) hmem)
    have h2 : (1 + (N : ℝ)) ^ p ≤ (1 + s) ^ p := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hp0
      have : s ≤ (N : ℝ) := by
        rw [hs]
        exact_mod_cast hsN
      linarith
    have h3 : M ≤ M / (1 + (N : ℝ)) ^ p * (1 + s) ^ p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hNp]
      exact mul_le_mul_of_nonneg_left h2 hM
    linarith

end ArwStacks
