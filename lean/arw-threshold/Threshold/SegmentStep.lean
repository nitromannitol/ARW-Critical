/-
Two paths in one segment. The weight at the end of the segment is split into the constant, the
indicator of the other vertex set and the indicator of the endpoint, and each is bounded at the
vertices of the path and then, after the last followed step, everywhere.
-/
import Threshold.SegmentBounds

open ArwMonotonicity ArwDensity

namespace ArwThreshold

open SegStep in
theorem SegmentStep_holds : SegmentStep := by
  classical
  intro hops ε C0 hε hε4 hC0
  refine ⟨24 + (96 + 16 * C0) / ε, by positivity, ?_⟩
  intro b ℓ q w S' a c h hb hℓ hℓ1 hℓ2 hℓq hq hg hS hS' hcard hh hhb h8 ha0 ha hc0 hc y
  obtain ⟨hP, hmono, hlin, -⟩ := hops b q w
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have hCb : 0 ≤ C0 / b := by positivity
  have hhC : h * (C0 / b) ≤ 1 / 8 := by
    rw [mul_div_assoc', div_le_iff₀ hb0]
    linarith
  have hCb1 : C0 / b ≤ C0 := div_le_self hC0.le hbR
  have hgeom : ∀ i, ∑ j ∈ Finset.Icc i q, a ^ (j - i) ≤ 4 * h :=
    fun i => geom ha0 ha hh0 i q
  have hind : ∀ (S : Finset (Site b)) (r : ℕ) (z : Site b), Pop^[r] (ind S) z = hit z S r := by
    intro S r z
    rw [← hP S r z]
    rfl
  have h0 : ∀ (S : Finset (Site b)) (z : Site b), hit z S 0 = ind S z :=
    fun S z => (hind S 0 z).symm
  set e := pos w q with he
  set V := ind (vset w) with hV
  have hV0 : ∀ z, 0 ≤ V z := ind_nonneg _
  have heV : ({e} : Finset (Site b)) ⊆ vset w := by
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_image.2 ⟨q, Finset.mem_range.2 (by omega), rfl⟩
  have hbound : ∀ (f : Site b → ℝ), (∀ z, 0 ≤ f z) → ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ q, ∑ j ∈ Finset.Icc i q,
        a ^ (j - i) * ∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] f (pos w j) ≤ B) →
      segSum a w ℓ f y ≤ (∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] f y)
        + 2 * B * (V y + C0 / b) :=
    fun f hf B hB0 hB => seg_le hops w hg hS hC0.le hq hh h8 ha0 ha f hf B hB0 hB y
  -- the constant
  have hone : ∀ (r : ℕ), Pop^[r] (fun _ : Site b => (1 : ℝ)) = fun _ => 1 := by
    intro r
    refine Function.iterate_fixed ?_ r
    funext z
    change (∑ _p : Fin b × Bool, (1 : ℝ)) / (2 * b) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one, div_eq_one_iff_eq (by positivity)]
    push_cast
    ring
  have h1 : segSum a w ℓ (fun _ => 1) y ≤ (2 * ℓ + 1) + 2 * (4 * h * (2 * ℓ + 1))
      * (V y + C0 / b) := by
    have e1 : ∀ z : Site b,
        ∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] (fun _ : Site b => (1 : ℝ)) z = 2 * ℓ + 1 := by
      intro z
      simp only [hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      ring
    refine (hbound _ (fun _ => zero_le_one) (4 * h * (2 * ℓ + 1)) (by positivity)
      fun i _ => ?_).trans_eq (by rw [e1])
    simp only [e1, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hgeom i) (by positivity)
  -- the other vertex set
  have h2 : segSum a w ℓ (ind S') y ≤ (1 + C0 / b)
      + 2 * (4 * h * (1 + C0 / b)) * (V y + C0 / b) := by
    have e1 : ∀ z, ∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] (ind S') z ≤ 1 + C0 / b := by
      intro z
      simp only [hind]
      refine (sum_hit le_rfl z (h0 S' z) (Finset.Subset.refl _) hC0.le hS').trans
        (add_le_add ?_ le_rfl)
      unfold ind
      split_ifs <;> norm_num
    refine (hbound _ (ind_nonneg S') (4 * h * (1 + C0 / b)) (by positivity)
      fun i _ => ?_).trans (add_le_add (e1 y) le_rfl)
    refine (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (e1 (pos w j)) (pow_nonneg ha0 _)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hgeom i) (by positivity)
  -- the endpoint
  have h3 : segSum a w ℓ (ind {e}) y ≤ (V y + C0 / b) + 2 * 2 * (V y + C0 / b) := by
    have e1 : ∀ z, ∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] (ind {e}) z
        ≤ ind {e} z + C0 / b := by
      intro z
      simp only [hind]
      exact sum_hit le_rfl z (h0 _ z) heV hC0.le (Or.inr hS)
    have heV' : ind {e} y ≤ V y := by
      rw [hV]
      unfold ind
      split_ifs with h4 h5 <;> try norm_num
      exact h5 (heV h4)
    refine (hbound _ (ind_nonneg _) 2 (by norm_num) fun i hi => ?_).trans
      (add_le_add ((e1 y).trans (add_le_add heV' le_rfl)) le_rfl)
    refine (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (e1 (pos w j)) (pow_nonneg ha0 _)).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have h4 : ∑ j ∈ Finset.Icc i q, a ^ (j - i) * ind {e} (pos w j) ≤ 1 := by
      rw [Finset.sum_eq_single q]
      · have h5 : ind {e} (pos w q) = 1 := by
          unfold ind
          exact ite_eq_left (Finset.mem_singleton.2 he.symm)
        rw [h5, mul_one]
        have : 0 < 1 / (4 * h) := by positivity
        exact pow_le_one₀ ha0 (by linarith)
      · intro j hj hjq
        have hj' := Finset.mem_Icc.1 hj
        have h5 : ind {e} (pos w j) = 0 := by
          unfold ind
          refine ite_eq_right fun h6 => ?_
          exact hg.1 j q (by omega) le_rfl (Finset.mem_singleton.1 h6)
        rw [h5, mul_zero]
      · intro h5
        exact absurd (Finset.mem_Icc.2 ⟨hi, le_rfl⟩) h5
    have h5 := mul_le_mul_of_nonneg_right (hgeom i) hCb
    linarith
  -- assembly
  set f : Site b → ℝ := fun z =>
    (open Classical in 1 + c * (if z = e then 1 else 0)) * vS h S' z with hf
  set G : Site b → ℝ := ((fun _ => 1) + h • ind S') + (c * (1 + h)) • ind {e} with hG
  have hk : 0 ≤ c * (1 + h) := mul_nonneg hc0 (by linarith)
  have hf0 : ∀ z, 0 ≤ f z := by
    intro z
    simp only [hf, vS]
    refine mul_nonneg (add_nonneg zero_le_one (mul_nonneg hc0 ?_))
      (add_nonneg zero_le_one (mul_nonneg hh0.le ?_)) <;> split_ifs <;> norm_num
  have hfG : ∀ z, f z ≤ G z := by
    intro z
    have hi : ind {e} z = if z = e then 1 else 0 := by
      unfold ind
      simp only [Finset.mem_singleton]
    have hj : vS h S' z = 1 + h * ind S' z := by
      unfold vS ind
      congr
    have hj1 : ind S' z ≤ 1 := by
      unfold ind
      split_ifs <;> norm_num
    simp only [hf, hG, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, hj]
    have hj0 := ind_nonneg S' z
    split_ifs
    · have := mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (1 : ℝ)) (mul_le_of_le_one_right hh0.le hj1)) hc0
      nlinarith
    · simp
  have hT0 : ∀ n, 0 ≤ (segOp a w)^[n] f y := by
    intro n
    have := iter_mono (hmono a ha0) (f := 0) (g := f) hf0 n y
    rwa [iter_zero (hlin a)] at this
  have hsum : ∑ n ∈ Finset.Ico ℓ (2 * ℓ), (segOp a w)^[n] f y ≤ segSum a w ℓ G y := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (2 * ℓ + 1)) ?_
      fun n _ _ => hT0 n).trans (Finset.sum_le_sum fun n _ => iter_mono (hmono a ha0) hfG n y)
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_range]
    omega
  have hsplit : segSum a w ℓ G y = segSum a w ℓ (fun _ => 1) y + h * segSum a w ℓ (ind S') y
      + c * (1 + h) * segSum a w ℓ (ind {e}) y := by
    simp only [segSum, hG, iter_lin (hlin a), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hvS : vS h (vset w) y = 1 + h * V y := by
    rw [hV]
    unfold vS ind
    congr
  rw [hvS, div_le_iff₀ hℓ0]
  refine hsum.trans (hsplit.trans_le ?_)
  -- the three terms
  have hV1 := hV0 y
  have hεℓ : h ≤ 2 / ε * ℓ := by
    have : (b : ℝ) ≤ 2 / ε * ℓ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      linarith
    linarith
  set L : ℝ := 2 / ε * ℓ with hL
  have hL0 : 0 ≤ L := by positivity
  set X : ℝ := h * V y with hX
  have hX0 : 0 ≤ X := mul_nonneg hh0.le hV1
  have t1 : segSum a w ℓ (fun _ => 1) y ≤ ℓ * (6 + 24 * X) := by
    have e1 : 2 * (4 * h * (2 * ℓ + 1)) * (V y + C0 / b)
        = 8 * (2 * ℓ + 1) * (X + h * (C0 / b)) := by
      rw [hX]
      ring
    have h4 : 8 * (2 * ℓ + 1) * (X + h * (C0 / b)) ≤ 8 * (3 * ℓ) * (X + 1 / 8) :=
      mul_le_mul (by linarith) (add_le_add le_rfl hhC)
        (add_nonneg hX0 (mul_nonneg hh0.le hCb)) (by positivity)
    linarith
  have t2 : h * segSum a w ℓ (ind S') y ≤ L * ((1 + C0) * (2 + 8 * X)) := by
    have h4 : h * segSum a w ℓ (ind S') y
        ≤ h * (1 + C0 / b) * (1 + 8 * (X + h * (C0 / b))) := by
      refine (mul_le_mul_of_nonneg_left h2 hh0.le).trans_eq ?_
      rw [hX]
      ring
    have h5 : h * (1 + C0 / b) ≤ L * (1 + C0) :=
      mul_le_mul hεℓ (by linarith) (by positivity) hL0
    have h6 : 1 + 8 * (X + h * (C0 / b)) ≤ 2 + 8 * X := by linarith
    have h7 := mul_le_mul h5 h6 (by positivity) (by positivity)
    linarith
  have t3 : c * (1 + h) * segSum a w ℓ (ind {e}) y ≤ L * (40 * X + 5) := by
    have h4 : c * (1 + h) ≤ 8 * b * h := by
      have := mul_le_mul hc (show 1 + h ≤ 2 * h by linarith) (by positivity) (by positivity)
      linarith
    have h5 : segSum a w ℓ (ind {e}) y ≤ 5 * (V y + C0 / b) := by linarith
    have h6 : 0 ≤ segSum a w ℓ (ind {e}) y := by
      refine Finset.sum_nonneg fun n _ => ?_
      have := iter_mono (hmono a ha0) (f := 0) (g := ind {e}) (ind_nonneg _) n y
      rwa [iter_zero (hlin a)] at this
    have h7 := mul_le_mul h4 h5 h6 (by positivity)
    have e1 : 8 * b * h * (5 * (V y + C0 / b)) = b * (40 * X) + 40 * (h * C0) := by
      rw [hX]
      field_simp
      ring
    have hbL : (b : ℝ) ≤ L := by
      rw [hL, div_mul_eq_mul_div, le_div_iff₀ hε]
      linarith
    have h8' : b * (40 * X) ≤ L * (40 * X) := mul_le_mul_of_nonneg_right hbL (by positivity)
    have h9 : 40 * (h * C0) ≤ L * 5 := by linarith
    linarith
  have hfin : (24 + (96 + 16 * C0) / ε) * (1 + X) * ℓ
      = 24 * (1 + X) * ℓ + L * ((48 + 8 * C0) * (1 + X)) := by
    rw [hL]
    field_simp
    ring
  have h4 : L * ((1 + C0) * (2 + 8 * X)) + L * (40 * X + 5)
      ≤ L * ((48 + 8 * C0) * (1 + X)) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    have h5 := mul_nonneg hC0.le hX0
    linarith
  have h6 : ℓ * (6 + 24 * X) ≤ 24 * (1 + X) * ℓ := by linarith
  rw [hfin]
  linarith

end ArwThreshold
