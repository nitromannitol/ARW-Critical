/-
Two oriented walks in `ℤ^k` have few expected meetings when `k` is large.

By the Fourier formula the expected number of meetings is at most the mean of `Q / (1 - Q)`
over the torus, which is at most the mean of `(k Q^2 + (1 - Q)^{-2} / k) / 2`. The mean of `Q^2`
is at most `2 / k^2`. With `k = 6 m` the angles fall into `m` blocks of six, and by convexity
the mean of `(1 - Q)^{-2}` is at most that of six angles.
-/
import Threshold.OrientedFourier

open MeasureTheory ProbabilityTheory
open scoped ENNReal Real

namespace ArwThreshold

namespace Oriented

/-! ## The bounds -/

/-- Two words of length two meet only if one is the other or its reverse. -/
private lemma meetP_two {k : ℕ} (hk : 1 ≤ k) : meetP k 2 ≤ 2 / (k : ℝ) ^ 2 := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h : (Finset.univ.filter fun z : (Fin 2 → Fin k) × (Fin 2 → Fin k) => ∀ i : Fin k,
      (Finset.univ.filter fun j => z.1 j = i).card
        = (Finset.univ.filter fun j => z.2 j = i).card).card ≤ 2 * k ^ 2 := by
    refine (Finset.card_le_card (t := Finset.univ.image
      fun q : (Fin 2 → Fin k) × Equiv.Perm (Fin 2) => (q.1, q.1 ∘ q.2)) fun z hz => ?_).trans
      (Finset.card_image_le.trans ?_)
    · rw [Finset.mem_filter] at hz
      have h : ∀ i, Nonempty ({j // z.2 j = i} ≃ {j // z.1 j = i}) := fun i =>
        ⟨Fintype.equivOfCardEq (by
          rw [Fintype.card_subtype, Fintype.card_subtype]
          exact (hz.2 i).symm)⟩
      let E := Equiv.ofFiberEquiv fun i => (h i).some
      refine Finset.mem_image.2 ⟨(z.1, E), Finset.mem_univ _, Prod.ext rfl ?_⟩
      funext j
      exact Equiv.ofFiberEquiv_map _ j
    · simp [Fintype.card_perm, mul_comm]
  unfold meetP
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' := mul_le_mul_of_nonneg_right
    (show ((Finset.univ.filter fun z : (Fin 2 → Fin k) × (Fin 2 → Fin k) => ∀ i : Fin k,
      (Finset.univ.filter fun j => z.1 j = i).card
        = (Finset.univ.filter fun j => z.2 j = i).card).card : ℝ) ≤ 2 * (k : ℝ) ^ 2 by
      exact_mod_cast h) (sq_nonneg (k : ℝ))
  refine h'.trans_eq ?_
  ring

/-- Almost surely no two angles are equal. -/
private lemma ae_injective (k : ℕ) : ∀ᵐ t ∂angles k,
    (∀ j, t j ∈ Set.Ioc (0 : ℝ) (2 * π)) ∧ Function.Injective t := by
  have hac : angles k ≪ volume.restrict
      (Set.univ.pi fun _ : Fin k => Set.Ioc (0 : ℝ) (2 * π)) := by
    rw [angles_eq]
    exact Measure.smul_absolutelyContinuous
  refine hac.ae_le ?_
  have hbox : ∀ᵐ t ∂(volume.restrict (Set.univ.pi fun _ : Fin k => Set.Ioc (0 : ℝ) (2 * π))),
      ∀ j, t j ∈ Set.Ioc (0 : ℝ) (2 * π) := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
      with t ht j using ht j (Set.mem_univ j)
  have hne : ∀ᵐ t : Fin k → ℝ, ∀ i j : Fin k, i ≠ j → t i ≠ t j := by
    simp only [ae_all_iff]
    intro i j hij
    let S : Submodule ℝ (Fin k → ℝ) :=
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i - LinearMap.proj j)
    have hS : S ≠ ⊤ := by
      intro h
      have : Pi.single i (1 : ℝ) ∈ S := h ▸ Submodule.mem_top
      simp [S, Pi.single_eq_of_ne hij.symm] at this
    refine measure_mono_null (fun t ht => ?_) (Measure.addHaar_submodule volume S hS)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at ht
    simp [S, ht]
  filter_upwards [hbox, ae_restrict_of_ae hne] with t h1 h2
  exact ⟨h1, fun i j h => by_contra fun hij => h2 i j hij h⟩

private lemma torusQ_lt_one {k : ℕ} (hk : 2 ≤ k) {t : Fin k → ℝ}
    (hb : ∀ j, t j ∈ Set.Ioc (0 : ℝ) (2 * π)) (hi : Function.Injective t) : torusQ k t < 1 := by
  have h : 0 < 1 - torusQ k t := by
    rw [one_sub_torusQ (by omega)]
    refine div_pos ?_ (by positivity)
    have hnn : ∀ i j, 0 ≤ 1 - Real.cos (t i - t j) := fun i j =>
      sub_nonneg.2 (Real.cos_le_one _)
    let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)
      ⟨a, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hnn a j) ⟨b, Finset.mem_univ _, ?_⟩⟩
    refine (hnn a b).lt_of_ne fun h0 => ?_
    have h1 : Real.cos (t a - t b) = 1 := by linarith
    have ha := hb a
    have hb' := hb b
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [ha.1, hb'.2])
      (by linarith [ha.2, hb'.1]), sub_eq_zero] at h1
    exact absurd (congrArg Fin.val (hi h1)) (by simp [a, b])
  linarith

/-- The block of six angles with number `b`. -/
private def block {m : ℕ} (b : Fin m) (r : Fin 6) : Fin (m * 6) := finProdFinEquiv (b, r)

private lemma block_injective {m : ℕ} (b : Fin m) : Function.Injective (block b) :=
  fun _ _ h => (Prod.ext_iff.1 (finProdFinEquiv.injective h)).2

private lemma torusQ_le_blocks {m : ℕ} (hm : 1 ≤ m) (t : Fin (m * 6) → ℝ) :
    torusQ (m * 6) t ≤ ∑ b : Fin m, (m : ℝ)⁻¹ * torusQ 6 (t ∘ block b) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : ∀ f : ℝ → ℝ, ∑ j, f (t j) = ∑ b : Fin m, ∑ r, f ((t ∘ block b) r) := by
    intro f
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rfl
  have hcs : ∀ a : Fin m → ℝ, (∑ b, a b) ^ 2 ≤ m * ∑ b, a b ^ 2 := fun a => by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  unfold torusQ
  rw [hs, hs, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
  refine (div_le_div_of_nonneg_right (add_le_add (hcs _) (hcs _)) (by positivity)).trans_eq ?_
  push_cast
  field_simp

/-- Six of the angles have the law of six angles. -/
private lemma measurePreserving_block {m : ℕ} (b : Fin m) :
    MeasurePreserving (fun t : Fin (m * 6) → ℝ => t ∘ block b) (angles (m * 6)) (angles 6) := by
  have hmeas : Measurable fun t : Fin (m * 6) → ℝ => t ∘ block b :=
    Measurable.of_eval fun r => measurable_pi_apply _
  refine ⟨hmeas, ?_⟩
  have h : iIndepFun (fun i (t : Fin (m * 6) → ℝ) => t i) (angles (m * 6)) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h' := (iIndepFun_iff_map_fun_eq_pi_map
    fun r => (measurable_pi_apply (block b r)).aemeasurable).1
    (h.precomp (block_injective b))
  have e : ∀ r, (angles (m * 6)).map (fun t => t (block b r)) = angle := fun r =>
    (measurePreserving_eval (fun _ : Fin (m * 6) => angle) (block b r)).map_eq
  simp_rw [e] at h'
  exact h'

private lemma mul_le_of_amgm {K : ℝ} (hK : 0 < K) (a b : ℝ) :
    a * b ≤ (K * a ^ 2 + K⁻¹ * b ^ 2) / 2 := by
  have h := mul_nonneg (inv_nonneg.2 hK.le) (sq_nonneg (K * a - b))
  have e : K⁻¹ * (K * a - b) ^ 2 = K * a ^ 2 + K⁻¹ * b ^ 2 - 2 * (a * b) := by
    field_simp
    ring
  linarith

end Oriented

open Oriented

theorem OrientedReturnStep_holds : OrientedReturnStep := by
  intro h6 η hη
  obtain ⟨g, hg⟩ : ∃ g : (Fin 6 → ℝ) → ℝ, g = fun t => ((1 - torusQ 6 t) ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  have hg6 : Integrable g (angles 6) := by
    rw [angles_eq, hg]
    exact Integrable.smul_measure h6
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by simp [Real.pi_pos])))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ t, g t ∂angles 6 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA, hg]
    exact integral_nonneg fun t => inv_nonneg.2 (sq_nonneg _)
  obtain ⟨m, hm, hmA⟩ : ∃ m : ℕ, 1 ≤ m ∧ (2 + A) / η ≤ m :=
    ⟨⌈(2 + A) / η⌉₊ + 1, by omega, (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)⟩
  have hk1 : 1 ≤ m * 6 := by omega
  have hk0 : (0 : ℝ) < (m * 6 : ℕ) := by exact_mod_cast hk1
  refine ⟨m * 6, hk1, fun N => ?_⟩
  -- the mean of `(1 - Q)^{-2}` is at most that of six angles
  obtain ⟨G, hG⟩ : ∃ G : (Fin (m * 6) → ℝ) → ℝ,
      G = fun t => ∑ b : Fin m, (m : ℝ)⁻¹ * g (t ∘ block b) := ⟨_, rfl⟩
  have hGi : ∀ b : Fin m, Integrable (fun t => (m : ℝ)⁻¹ * g (t ∘ block b)) (angles (m * 6)) :=
    fun b => ((measurePreserving_block b).integrable_comp_of_integrable hg6).const_mul _
  have hGint : Integrable G (angles (m * 6)) := by
    rw [hG]
    exact integrable_finsetSum _ fun b _ => hGi b
  have hGA : ∫ t, G t ∂angles (m * 6) = A := by
    rw [hG, integral_finsetSum _ fun b _ => hGi b]
    have : ∀ b : Fin m, ∫ t, (m : ℝ)⁻¹ * g (t ∘ block b) ∂angles (m * 6) = (m : ℝ)⁻¹ * A := by
      intro b
      have hp := measurePreserving_block (m := m) b
      rw [integral_const_mul, hA, ← hp.map_eq, integral_map hp.measurable.aemeasurable]
      rw [hp.map_eq]
      exact hg6.aestronglyMeasurable
    simp_rw [this]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    simp [hm0]
  have hpt : ∀ᵐ t ∂angles (m * 6), ∑ n ∈ Finset.Icc 1 N, torusQ (m * 6) t ^ n
      ≤ ((m * 6 : ℕ) * torusQ (m * 6) t ^ 2 + ((m * 6 : ℕ) : ℝ)⁻¹ * G t) / 2 := by
    filter_upwards [ae_injective (m * 6)] with t ⟨hb, hi⟩
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = torusQ (m * 6) t := ⟨_, rfl⟩
    simp only [← hq]
    have hq0 : 0 ≤ q := hq ▸ torusQ_nonneg _ t
    have hq1 : q < 1 := hq ▸ torusQ_lt_one (by omega) hb hi
    have h1 : 0 < 1 - q := by linarith
    have hgeom : ∑ n ∈ Finset.Icc 1 N, q ^ n ≤ q * (1 - q)⁻¹ := by
      have e : ∑ n ∈ Finset.Icc 1 N, q ^ n = q * ∑ n ∈ Finset.range N, q ^ n := by
        rw [Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr (by simp) fun n _ => by rw [add_comm, pow_succ']
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hq0
      rw [← one_div, le_div_iff₀ h1, geom_sum_mul_neg]
      linarith [pow_nonneg hq0 N]
    have hb6 : ∀ b : Fin m, 0 < 1 - torusQ 6 (t ∘ block b) := fun b => by
      have := torusQ_lt_one (k := 6) (by norm_num) (t := t ∘ block b) (fun r => hb _)
        (hi.comp (block_injective b))
      linarith
    have hconv : ((1 - q) ^ 2)⁻¹ ≤ G t := by
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have hw : ∑ _b : Fin m, (m : ℝ)⁻¹ = 1 := by simp [hm0.ne']
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ∑ b : Fin m, (m : ℝ)⁻¹ * (1 - torusQ 6 (t ∘ block b)) :=
        ⟨_, rfl⟩
      have hy0 : 0 < y := hy ▸ Finset.sum_pos (fun b _ => mul_pos (inv_pos.2 hm0) (hb6 b))
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      have hyq : y ≤ 1 - q := by
        have := torusQ_le_blocks hm t
        simp only [hy, mul_sub, mul_one, Finset.sum_sub_distrib, hw]
        exact hq ▸ sub_le_sub_left this 1
      have hj := (convexOn_zpow (𝕜 := ℝ) (-2)).map_sum_le (t := Finset.univ)
        (w := fun _ : Fin m => (m : ℝ)⁻¹) (p := fun b => 1 - torusQ 6 (t ∘ block b))
        (fun _ _ => by positivity) hw (fun b _ => hb6 b)
      simp only [smul_eq_mul, zpow_neg, zpow_ofNat] at hj
      rw [hG, hg]
      rw [← hy] at hj
      exact (inv_anti₀ (pow_pos hy0 2) (pow_le_pow_left₀ hy0.le hyq 2)).trans hj
    have ham : q * (1 - q)⁻¹
        ≤ ((m * 6 : ℕ) * q ^ 2 + ((m * 6 : ℕ) : ℝ)⁻¹ * ((1 - q)⁻¹) ^ 2) / 2 :=
      mul_le_of_amgm hk0 _ _
    refine hgeom.trans (ham.trans ?_)
    rw [inv_pow]
    gcongr
  have hsum : ∑ n ∈ Finset.Icc 1 N, meetP (m * 6) n
      = ∫ t, ∑ n ∈ Finset.Icc 1 N, torusQ (m * 6) t ^ n ∂angles (m * 6) := by
    rw [integral_finsetSum _ fun n _ => integrable_pow (m * 6) n hk1]
    exact Finset.sum_congr rfl fun n _ => meetP_eq (m * 6) n
  have hrhs : Integrable (fun t => ((m * 6 : ℕ) * torusQ (m * 6) t ^ 2
      + ((m * 6 : ℕ) : ℝ)⁻¹ * G t) / 2) (angles (m * 6)) :=
    (((integrable_pow (m * 6) 2 hk1).const_mul _).add (hGint.const_mul _)).div_const _
  have hbound : ∑ n ∈ Finset.Icc 1 N, meetP (m * 6) n
      ≤ ((m * 6 : ℕ) * meetP (m * 6) 2 + ((m * 6 : ℕ) : ℝ)⁻¹ * A) / 2 := by
    rw [hsum]
    refine (integral_mono_ae (integrable_finsetSum _ fun n _ => integrable_pow (m * 6) n hk1)
      hrhs hpt).trans_eq ?_
    rw [integral_div, integral_add ((integrable_pow (m * 6) 2 hk1).const_mul _) (hGint.const_mul _),
      integral_const_mul, integral_const_mul, ← meetP_eq, hGA]
  have h2 : ((m * 6 : ℕ) : ℝ) * meetP (m * 6) 2 ≤ 2 * ((m * 6 : ℕ) : ℝ)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (meetP_two hk1) hk0.le).trans_eq ?_
    field_simp
  have hbig : (2 + A) / η ≤ (m * 6 : ℕ) :=
    hmA.trans (by exact_mod_cast Nat.le_mul_of_pos_right m (by norm_num : 0 < 6))
  have h4 : ((m * 6 : ℕ) : ℝ)⁻¹ * (2 + A) ≤ η := by
    rw [div_le_iff₀ hη] at hbig
    rw [inv_mul_le_iff₀ hk0]
    exact hbig
  have h5 : 0 ≤ ((m * 6 : ℕ) : ℝ)⁻¹ * (2 + A) := mul_nonneg (inv_nonneg.2 hk0.le) (by linarith)
  refine hbound.trans ?_
  nlinarith

end ArwThreshold
