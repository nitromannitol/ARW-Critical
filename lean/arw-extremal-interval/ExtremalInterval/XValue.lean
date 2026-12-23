/-
The first limit is a constant below one: it does not decrease under the unit shift, hence it is
invariant and constant, and two sites already give the bound.
-/
import ExtremalInterval.Pieces

open MeasureTheory Filter
open scoped Topology

namespace ArwExtremal

private lemma integral_shift {S : Instrs → Instrs} {μ : Measure Instrs} (hS : MeasurePreserving S μ μ)
    {u : Instrs → ℝ} (hu : Measurable u) : ∫ I, u (S I) ∂μ = ∫ I, u I ∂μ := by
  have h := integral_map (μ := μ) hS.measurable.aemeasurable (f := u)
    hu.aestronglyMeasurable
  rw [hS.map_eq] at h
  exact h.symm

private lemma sum_two (hg : XGlueClaim) (I : Instrs) (k : ℕ) :
    Xn (2 * k) I ≤ ∑ j ∈ Finset.range k, Xn 2 (shiftI ((2 * j : ℕ) : ℤ) I) := by
  induction k with
  | zero => simpa using hg.1 0 I
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ]
    exact (hg.2 (2 * k) 2 I).trans (Nat.add_le_add_right ih _)

private lemma lim_le_shift (hg : XGlueClaim) (I : Instrs) {a b : ℝ}
    (ha : Tendsto (fun n : ℕ => (Xn n I : ℝ) / n) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ => (Xn n (shiftI 1 I) : ℝ) / n) atTop (𝓝 b)) : a ≤ b := by
  have ha' := ha.comp (tendsto_add_atTop_nat 1)
  have hu := hb.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at hu
  refine le_of_tendsto_of_tendsto ha' hu ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 : Xn (n + 1) I ≤ 1 + Xn n (shiftI 1 I) := by
    have h := hg.2 1 n I
    rw [Nat.add_comm 1 n, Nat.cast_one] at h
    exact h.trans (Nat.add_le_add_right (hg.1 1 I) _)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h2 : (Xn (n + 1) I : ℝ) ≤ 1 + Xn n (shiftI 1 I) := by exact_mod_cast h1
  have h3 : (Xn n (shiftI 1 I) : ℝ) / (n + 1) ≤ (Xn n (shiftI 1 I) : ℝ) / n :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn' (by linarith)
  show (Xn (n + 1) I : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (Xn n (shiftI 1 I) : ℝ) / n + 1 / ((n : ℝ) + 1)
  rw [Nat.cast_add_one]
  refine (div_le_div_of_nonneg_right h2 (by positivity)).trans ?_
  rw [add_div]
  linarith

theorem pXValue_holds : pXValue := by
  intro hg hm hlaw hlim htwo lam hlam
  obtain ⟨hprob, hmp, herg⟩ := hlaw lam hlam
  set f : ℕ → Instrs → ℝ := fun n I => (Xn n I : ℝ) / n with hf
  set L : Instrs → ℝ := fun I => limsup (fun n => f n I) atTop with hL
  have hXm : ∀ n, Measurable fun I => (Xn n I : ℝ) := fun n =>
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (hm n).1
  have hfm : ∀ n, Measurable (f n) := fun n => (hXm n).div_const _
  have hfb : ∀ n I, f n I ∈ Set.Icc (0 : ℝ) 1 := fun n I =>
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.2 (hg.1 n I)) (Nat.cast_nonneg _)⟩
  have hae : ∀ᵐ I ∂instrMeasure lam, Tendsto (fun n => f n I) atTop (𝓝 (L I)) := by
    filter_upwards [hlim lam hlam] with I hI
    obtain ⟨c, hc⟩ := hI
    have : L I = c := hc.limsup_eq
    rw [this]
    exact hc
  have hLm : Measurable L := Measurable.limsup hfm
  have hLi : Integrable L (instrMeasure lam) := by
    refine Integrable.of_bound hLm.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with I hI
    have h : L I ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hI (Eventually.of_forall fun n => hfb n I)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hdct : Tendsto (fun n => ∫ I, f n I ∂instrMeasure lam) atTop
      (𝓝 (∫ I, L I ∂instrMeasure lam)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hfm n).aestronglyMeasurable) (integrable_const _) (fun n => ?_) hae
    refine Eventually.of_forall fun I => ?_
    rw [Real.norm_of_nonneg (hfb n I).1]
    exact (hfb n I).2
  have hS : MeasurePreserving (shiftI 1) (instrMeasure lam) (instrMeasure lam) := hmp 1
  have hinv : L ∘ shiftI 1 =ᵐ[instrMeasure lam] L := by
    have hle : ∀ᵐ I ∂instrMeasure lam, L I ≤ L (shiftI 1 I) := by
      filter_upwards [hae, hS.quasiMeasurePreserving.ae hae] with I h1 h2
      exact lim_le_shift hg I h1 h2
    have hLSi : Integrable (fun I => L (shiftI 1 I)) (instrMeasure lam) :=
      hS.integrable_comp_of_integrable hLi
    have hz : ∫ I, (L (shiftI 1 I) - L I) ∂instrMeasure lam = 0 := by
      rw [integral_sub hLSi hLi, integral_shift hS hLm, sub_self]
    have hnn : 0 ≤ᵐ[instrMeasure lam] fun I => L (shiftI 1 I) - L I :=
      hle.mono fun I h => sub_nonneg.2 h
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hLSi.sub hLi)).1 hz] with I hI
    exact sub_eq_zero.1 hI
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae hLm.aestronglyMeasurable hinv
  refine ⟨c, ?_, ?_⟩
  · filter_upwards [hae, hc] with I h1 h2
    have h3 : L I = c := h2
    rwa [h3] at h1
  have hcint : ∫ I, L I ∂instrMeasure lam = c := by
    rw [integral_congr_ae hc]
    simp
  rw [hcint] at hdct
  have heven : Tendsto (fun k : ℕ => ∫ I, f (2 * k) I ∂instrMeasure lam) atTop (𝓝 c) :=
    hdct.comp (tendsto_atTop_mono (fun k : ℕ => (by omega : k ≤ 2 * k)) tendsto_id)
  refine le_of_tendsto heven ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hXi : ∀ n, Integrable (fun I => (Xn n I : ℝ)) (instrMeasure lam) := fun n => by
    refine Integrable.of_bound (hXm n).aestronglyMeasurable n (Eventually.of_forall fun I => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 (hg.1 n I)
  have hsi : ∀ j : ℕ, Integrable (fun I => (Xn 2 (shiftI ((2 * j : ℕ) : ℤ) I) : ℝ))
      (instrMeasure lam) := fun j => (hmp _).integrable_comp_of_integrable (hXi 2)
  have hsum : ∫ I, (Xn (2 * k) I : ℝ) ∂instrMeasure lam
      ≤ k * ∫ I, (Xn 2 I : ℝ) ∂instrMeasure lam := by
    refine (integral_mono (hXi _) (integrable_finsetSum (Finset.range k) fun j _ => hsi j)
      fun I => ?_).trans (le_of_eq ?_)
    · rw [← Nat.cast_sum]
      exact Nat.cast_le.2 (sum_two hg I k)
    · rw [integral_finsetSum (Finset.range k) fun j _ => hsi j,
        Finset.sum_congr rfl fun j _ => integral_shift (hmp ((2 * j : ℕ) : ℤ)) (hXm 2)]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hE := htwo lam hlam
  show ∫ I, (Xn (2 * k) I : ℝ) / ((2 * k : ℕ) : ℝ) ∂instrMeasure lam ≤ 1 - 1 / (4 * (1 + lam))
  have h4 : 1 / (4 * (1 + lam)) = 1 / (2 * (1 + lam)) / 2 := by
    rw [div_div]
    congr 1
    ring
  rw [integral_div, div_le_iff₀ (by positivity), h4]
  refine hsum.trans ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hE hk'.le]

end ArwExtremal
