/-
Lemma final, Step 1: the box means of `η` (eq. eta-sum).
-/
import DirectedSandpile.Defs
import Mathlib
import DirectedSandpile.Proofs.Shared.BoxCount
import DirectedSandpile.Proofs.ergodic

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The additive function `m(A) = ∑_{z ∈ A} (η z - ηmin)`, cut off at `0`. -/
private noncomputable def eta_box_means_m (ηmin : ℤ) (A : Finset (Pt d)) (η : Config d) : ℝ :=
  ∑ z ∈ A, max ((η z : ℝ) - ηmin) 0

private theorem eta_box_means_meas (z : Pt d) : Measurable fun η : Config d => (η z : ℝ) :=
  (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (measurable_pi_apply z)

private theorem eta_box_means_subadd (ηmin ηmax : ℤ) :
    SubaddFn (d := d) ηmin ηmax (max ((ηmax : ℝ) - ηmin) 0) (eta_box_means_m ηmin) where
  meas A := Finset.measurable_sum A fun z _ =>
    ((eta_box_means_meas z).sub_const _).max measurable_const
  nonneg A η := Finset.sum_nonneg fun z _ => le_max_right _ _
  le A η h := by
    unfold eta_box_means_m
    rw [mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul A _ _ fun z _ => max_le_max ?_ le_rfl
    have h2 : (η z : ℝ) ≤ ηmax := by exact_mod_cast (h z).2
    linarith
  empty η := Finset.sum_empty
  union A B η := by
    unfold eta_box_means_m
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
      (f := fun z => max ((η z : ℝ) - ηmin) 0)
    have h0 : 0 ≤ ∑ z ∈ A ∩ B, max ((η z : ℝ) - ηmin) 0 :=
      Finset.sum_nonneg fun z _ => le_max_right _ _
    linarith
  cov y A η := by
    unfold eta_box_means_m
    rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
    rfl

theorem eta_box_means (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ)
    (hP : Hyp P ηmin ηmax) :
    ∀ᵐ η ∂P, ∀ W : Box d,
      Tendsto (fun R : ℝ => (∑ z ∈ W.lattice R, (η z : ℝ)) / R ^ (d + 2)) atTop
        (𝓝 ((∫ η', (η' 0 : ℝ) ∂P) * W.vol)) := by
  have := hP.prob
  obtain ⟨γ, -, hae, hexp⟩ := DirectedSandpile.ergodic_subadd hd P ηmin ηmax hP _
    (le_max_right _ _) _ (eta_box_means_subadd (d := d) ηmin ηmax)
  have hbd : ∀ᵐ η ∂P, ∀ z : Pt d, max ((η z : ℝ) - ηmin) 0 = (η z : ℝ) - ηmin := by
    filter_upwards [hP.bounds] with η h z
    have h1 : (ηmin : ℝ) ≤ η z := by exact_mod_cast (h z).1
    exact max_eq_left (by linarith)
  have hint : ∀ z : Pt d, Integrable (fun η : Config d => (η z : ℝ)) P := by
    intro z
    refine Integrable.of_bound (eta_box_means_meas z).aestronglyMeasurable
      (max |(ηmin : ℝ)| |(ηmax : ℝ)|) ?_
    filter_upwards [hP.bounds] with η h
    have h1 : (ηmin : ℝ) ≤ η z := by exact_mod_cast (h z).1
    have h2 : (η z : ℝ) ≤ ηmax := by exact_mod_cast (h z).2
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs h1 h2
  have hstat : ∀ z : Pt d, ∫ η, (η z : ℝ) ∂P = ∫ η, (η 0 : ℝ) ∂P := by
    intro z
    have hz := hP.stationary z
    conv_rhs => rw [← hz.map_eq]
    rw [integral_map hz.measurable.aemeasurable (eta_box_means_meas 0).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun η => by simp [shift])
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∫ η, (η 0 : ℝ) ∂P := ⟨_, rfl⟩
  have hmean : ∀ A : Finset (Pt d),
      ∫ η, eta_box_means_m ηmin A η ∂P = (A.card : ℝ) * (a - ηmin) := by
    intro A
    have e : ∫ η, eta_box_means_m ηmin A η ∂P = ∫ η, ∑ z ∈ A, ((η z : ℝ) - ηmin) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hbd] with η h
      exact Finset.sum_congr rfl fun z _ => h z
    rw [e, integral_finsetSum A (f := fun z (η : Config d) => (η z : ℝ) - ηmin)
      fun z _ => (hint z).sub (integrable_const _), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_sub (hint z) (integrable_const _), hstat z, ← ha, integral_const,
      probReal_univ, one_smul]
  have hγ : γ = a - ηmin := by
    refine tendsto_nhds_unique hexp (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hcard : (cube d k).card = k ^ (d + 2) := by
      rw [cube, Finset.card_product, Fintype.card_piFinset]
      have e : ((k : ℤ) ^ 2).toNat = k ^ 2 := by
        exact_mod_cast Int.toNat_natCast (k ^ 2)
      simp only [Int.card_Ioc, sub_zero, Int.toNat_natCast, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [e, ← pow_add, add_comm]
    have hk0 : (k : ℝ) ^ (d + 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    rw [hmean, hcard]
    push_cast
    rw [mul_div_cancel_left₀ _ hk0]
  filter_upwards [hae, hbd] with η h hb W
  have h1 := ((h W).add_const (ηmin : ℝ)).mul (box_card_tendsto W)
  rw [hγ, sub_add_cancel, ha] at h1
  refine h1.congr' ?_
  filter_upwards [box_card_pos W] with R hR
  have e : eta_box_means_m ηmin (W.lattice R) η
      = (∑ z ∈ W.lattice R, (η z : ℝ)) - ((W.lattice R).card : ℝ) * ηmin := by
    unfold eta_box_means_m
    rw [Finset.sum_congr rfl fun z _ => hb z, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
  rw [e]
  field_simp
  ring

end DirectedSandpile
