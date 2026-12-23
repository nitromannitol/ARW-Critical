/-
Step 2 of `t:thermo` (l.633-642): the union over the net.  Arbitrarily large sides `r` for which
the density on the cube of side `r ^ (d + 2)` deviates with probability at most
`exp (-r ^ (d (d + 1)))`.
-/
import ArwStacks.ThermoCut

open MeasureTheory Filter
open ArwMonotonicity ArwDensity
open scoped Matrix ENNReal Topology Classical

namespace ArwStacks

namespace Th

namespace AmpAux

variable {d : ℕ}

lemma shift_zero (V : Finset (Site d)) : ArwDensity.shift d 0 V = V := by
  unfold ArwDensity.shift
  ext x
  rw [Finset.mem_map_equiv]
  simp
  rfl

lemma adj_add (x y z : Site d) : Adj (x + z) (y + z) ↔ Adj x y := by
  unfold Adj
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

/-- The potential on a translate, read on the original set. -/
lemma pot_moved {V W : Finset (Site d)} {z : Site d} (e : V ≃ W)
    (he : ∀ i, (e i : Site d) = (i : Site d) + z) (u : W → ℝ) (x : W) :
    pot d W u x = pot d V (u ∘ e) (e.symm x) := by
  have hw : walk d W = (walk d V).submatrix e.symm e.symm := by
    ext i j
    have hi : (i : Site d) = (e.symm i : Site d) + z := by rw [← he, e.apply_symm_apply]
    have hj : (j : Site d) = (e.symm j : Site d) + z := by rw [← he, e.apply_symm_apply]
    have h : Adj (i : Site d) (j : Site d)
        ↔ Adj (e.symm i : Site d) (e.symm j : Site d) := by
      rw [hi, hj, adj_add]
    simp only [walk, Matrix.of_apply, Matrix.submatrix_apply, h]
  have hg : greenMat d W = (greenMat d V).submatrix e.symm e.symm := by
    unfold greenMat
    rw [hw, ← Matrix.inv_submatrix_equiv, Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply,
      Matrix.submatrix_one_equiv]
  unfold pot
  rw [hg, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  rfl

/-- `p_r` on a translate is at most the probability on the cube at the origin. -/
lemma moved_le [NeZero d] (hMov : Moved) (β : Option ℝ) (ρ c : ℝ) (hc : 0 < c) (r : ℕ) (z : Site d) :
    law d β (ArwDensity.shift d z (cube d r))
        {ζ | c / 4 ≤ dAbs r (ArwDensity.shift d z (cube d r)) (fun x => bitReal (ζ x) - ρ)}
      ≤ law d β (cube d r) {ζ | c / 8 < meanPot d r ρ ζ} := by
  obtain ⟨e, he, hlaw⟩ := hMov d β (cube d r) z
  rw [hlaw, Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  refine measure_mono fun ζ hζ => ?_
  have h : dAbs r (ArwDensity.shift d z (cube d r)) (fun x => bitReal (relabel e ζ x) - ρ)
      = meanPot d r ρ ζ := by
    unfold dAbs meanPot
    congr 1
    refine Fintype.sum_equiv e.symm _ _ fun x => ?_
    rw [pot_moved e he]
    have hfun : (fun x => bitReal (relabel e ζ x) - ρ) ∘ e = fun y => bitReal (ζ y) - ρ := by
      funext y
      simp [relabel]
    rw [hfun]
  rw [Set.mem_preimage, Set.mem_ofPred_eq, h] at hζ
  rw [Set.mem_ofPred_eq]
  linarith

/-- The numbers of the union bound. -/
lemma count_le {Cn δ N : ℝ} {H n : ℕ} (hH : 1 ≤ H) (hδ : 0 < δ) (hCn : 0 < Cn)
    (hlog : Real.log N ≤ Cn * H) (hn : δ / 2 * H ≤ n) :
    N * (4 * Real.exp (-2 * (Cn + 1 + Real.log 4) / δ) ^ n) ≤ Real.exp (-(H : ℝ)) := by
  set K := Cn + 1 + Real.log 4 with hK
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK0 : 0 ≤ K := by linarith
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h1 : N ≤ Real.exp (Cn * H) := (Real.le_exp_log N).trans (Real.exp_le_exp.2 hlog)
  have h2 : (4 : ℝ) ≤ Real.exp (Real.log 4 * H) := by
    refine le_trans (le_of_eq (Real.exp_log (by norm_num : (0 : ℝ) < 4)).symm) ?_
    exact Real.exp_le_exp.2 (le_mul_of_one_le_right hlog4 hH1)
  have h3 : Real.exp (-2 * K / δ) ^ n ≤ Real.exp (-(K * H)) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h4 : (δ / 2 * H) * (2 * K / δ) ≤ (n : ℝ) * (2 * K / δ) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    have h5 : (δ / 2 * H) * (2 * K / δ) = K * H := by
      field_simp
    have h6 : (n : ℝ) * (-2 * K / δ) = -((n : ℝ) * (2 * K / δ)) := by ring
    rw [h6]
    linarith
  calc N * (4 * Real.exp (-2 * K / δ) ^ n)
      ≤ Real.exp (Cn * H) * (Real.exp (Real.log 4 * H) * Real.exp (-(K * H))) :=
        mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le
    _ = Real.exp (-(H : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, hK]
        congr 1
        ring

end AmpAux

open AmpAux in
/-- `Amplify` from the net, the detection and `OneConfig`. -/
theorem Amplify_of (hNet : PotentialNet) (hDet : Detect) (hMov : Moved) (hOne : OneConfig) :
    Amplify := by
  intro d _ hd β hTest ρ hρ r hr hmean δ hδ hδ1 r2
  obtain ⟨C, hC, htest⟩ := hTest
  obtain ⟨c, hc, r1, -, Hdet⟩ := hDet d hd (δ / 2) (by positivity)
  set ε : ℝ := min (min (c / 4) (c / (4 * C))) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h2ε : 2 * ε ≤ c / 2 := by
    have : ε ≤ c / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hCε : C * ε ≤ c / 4 := by
    have h : ε ≤ c / (4 * C) := (min_le_left _ _).trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_left h hC.le).trans_eq ?_
    field_simp
  obtain ⟨Cn, hCn, rn, -, Hnet⟩ := hNet d hd ε hε
  have H := fun (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) =>
    hOne d hd C β hC htest ρ hρ δ c ε σ hδ hc hε hε1 h2ε hCε hσ
  obtain ⟨δ1, hδ1t, r01, H1⟩ := H 1 (Or.inl rfl)
  obtain ⟨δ2, hδ2t, r02, H2⟩ := H (-1) (Or.inr rfl)
  set q : ℝ := Real.exp (-2 * (Cn + 1 + Real.log 4) / δ) with hqdef
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : ENNReal.ofReal q ≤ 1 := by
    refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ hδ.le))
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  -- a side at which the probability of a detection is small
  have hlim : Tendsto (fun j =>
      law d β (cube d (r j)) {η | c / 8 < meanPot d (r j) ρ η}
        + ENNReal.ofReal (δ1 (r j)) + ENNReal.ofReal (δ2 (r j))) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (hδ1t.comp hr)
    have h2 := ENNReal.tendsto_ofReal (hδ2t.comp hr)
    rw [ENNReal.ofReal_zero] at h1 h2
    have h := ((hmean (c / 8) (by positivity)).add h1).add h2
    simpa only [add_zero, Function.comp_def] using h
  obtain ⟨j, hp, hj⟩ := ((hlim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hq0))).and
    (hr.eventually_ge_atTop (max r2 (max r01 (max r02 (max r1 (max rn 1))))))).exists
  simp only [max_le_iff] at hj
  obtain ⟨hj2, hj01, hj02, hj1, hjn, hj0⟩ := hj
  refine ⟨r j, hj2, ?_⟩
  set R := r j
  have hfac1 : ∀ z : Site d, law d β (ArwDensity.shift d z (cube d R))
        {ζ | c / 4 ≤ dAbs R (ArwDensity.shift d z (cube d R)) (fun x => bitReal (ζ x) - ρ)}
      + ENNReal.ofReal (δ1 R) ≤ ENNReal.ofReal q := fun z =>
    (add_le_add (moved_le hMov β ρ c hc R z) le_rfl).trans (le_self_add.trans hp)
  have hfac2 : ∀ z : Site d, law d β (ArwDensity.shift d z (cube d R))
        {ζ | c / 4 ≤ dAbs R (ArwDensity.shift d z (cube d R)) (fun x => bitReal (ζ x) - ρ)}
      + ENNReal.ofReal (δ2 R) ≤ ENNReal.ofReal q := fun z =>
    (add_le_add (moved_le hMov β ρ c hc R z) le_rfl).trans
      ((add_le_add le_self_add le_rfl).trans hp)
  have hnet := Hnet R (R ^ (d + 2)) hjn (Nat.le_self_pow (by omega) R) 0
  rw [shift_zero] at hnet
  obtain ⟨Xi, hXi, hcover⟩ := hnet
  set H0 : ℕ := R ^ (d * (d + 1)) with hH0
  set n : ℕ := ⌈δ / 2 * (H0 : ℝ)⌉₊ with hn
  have hsub : {η : cube d (R ^ (d + 2)) → Bool | δ < |dev d (cube d (R ^ (d + 2))) ρ η|}
      ⊆ ⋃ ξ ∈ Xi,
        ({η | (∀ x, |pot d (cube d (R ^ (d + 2))) (fun y => bitReal (η y) - bitReal (ξ y)) x|
              ≤ ε * (R : ℝ) ^ 2) ∧ δ < 1 * dev d (cube d (R ^ (d + 2))) ρ η} ∪
         {η | (∀ x, |pot d (cube d (R ^ (d + 2))) (fun y => bitReal (η y) - bitReal (ξ y)) x|
              ≤ ε * (R : ℝ) ^ 2) ∧ δ < -1 * dev d (cube d (R ^ (d + 2))) ρ η}) := by
    intro η hη
    rw [Set.mem_ofPred_eq, lt_abs] at hη
    obtain ⟨ξ, hξ, hfit⟩ := hcover η
    refine Set.mem_iUnion₂.2 ⟨ξ, hξ, ?_⟩
    rcases hη with h | h
    · exact Or.inl ⟨hfit, by rwa [one_mul]⟩
    · exact Or.inr ⟨hfit, by rwa [neg_one_mul]⟩
  have hbound : law d β (cube d (R ^ (d + 2)))
        {η | δ < |dev d (cube d (R ^ (d + 2))) ρ η|}
      ≤ (Xi.card : ℝ≥0∞) * (4 * ENNReal.ofReal q ^ n) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ξ _ => (measure_union_le _ _).trans ?_
    refine (add_le_add (H1 R hj01 (Hdet R hj1) _ hq1 hfac1 ξ)
      (H2 R hj02 (Hdet R hj1) _ hq1 hfac2 ξ)).trans_eq ?_
    rw [← add_mul]
    norm_num [hn, hH0]
  refine hbound.trans ?_
  have hcast : (Xi.card : ℝ≥0∞) * (4 * ENNReal.ofReal q ^ n)
      = ENNReal.ofReal ((Xi.card : ℝ) * (4 * q ^ n)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow hq0.le, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [hcast]
  refine ENNReal.ofReal_le_ofReal ?_
  refine count_le (Nat.one_le_pow _ _ hj0) hδ hCn ?_ (Nat.le_ceil _)
  refine hXi.trans_eq ?_
  have hR : (R : ℝ) ≠ 0 := by
    have : 0 < R := hj0
    positivity
  have h : ((R ^ (d + 2) : ℕ) : ℝ) / R = (R : ℝ) ^ (d + 1) := by
    rw [Nat.cast_pow, pow_succ, mul_div_cancel_right₀ _ hR]
  rw [h, ← pow_mul, hH0, Nat.cast_pow, Nat.mul_comm (d + 1)]

end Th

end ArwStacks
