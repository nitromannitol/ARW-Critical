/-
The mean of the weights of the returns along squares (o.253-266).  A site of a square which the
weak stabilization has not visited keeps its Bernoulli bit, so the product of the three factors
has mean `(u + r)^3` off the event that one of the three sites was visited.  A visited site lies
on `O(D)` squares, and the square of the range has bounded mean.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.ReleaseDet
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

namespace ThreeMean

variable {d : ℕ}

private lemma nbr_apply_ne (x : Site d) (e : Fin d × Bool) {i : Fin d} (h : i ≠ e.1) :
    nbr x e i = x i := Function.update_of_ne h _ _

private lemma nbr_apply_ne_self (x : Site d) (e : Fin d × Bool) : nbr x e e.1 ≠ x e.1 := by
  unfold nbr
  rw [Function.update_self]
  split <;> omega

private lemma nbr_injective (x : Site d) : Function.Injective (nbr x) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hij : i = j := by
    by_contra hne
    exact nbr_apply_ne_self x (i, a) ((congrFun h i).trans (nbr_apply_ne x (j, b) hne))
  subst hij
  have := congrFun h i
  simp only [nbr, Function.update_self] at this
  cases a <;> cases b <;> simp at this ⊢

private lemma distinct (v : Site d) {e f : Fin d × Bool} (h : f.1 ≠ e.1) :
    nbr v e ≠ nbr (nbr v e) f ∧ nbr v e ≠ nbr v f ∧ nbr (nbr v e) f ≠ nbr v f := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · exact nbr_apply_ne_self (nbr v e) f (congrFun hc f.1).symm
  · exact nbr_apply_ne_self v e ((congrFun hc e.1).trans (nbr_apply_ne v f h.symm))
  · have h1 := congrFun hc e.1
    rw [nbr_apply_ne (nbr v e) f h.symm, nbr_apply_ne v f h.symm] at h1
    exact nbr_apply_ne_self v e h1

private lemma sum_off (e : Fin d × Bool) (c : ℝ) :
    ∑ f : Fin d × Bool, (if f.1 = e.1 then 0 else c) = (2 * d - 2) * c := by
  have h : ∀ f : Fin d × Bool,
      (if f.1 = e.1 then 0 else c) = c - (if f.1 = e.1 then c else 0) := by
    intro f
    split <;> ring
  have h2 : ∑ f : Fin d × Bool, (if f.1 = e.1 then c else 0) = 2 * c := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_add_distrib, two_mul]
  rw [Finset.sum_congr rfl fun f _ => h f, Finset.sum_sub_distrib, h2, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

private lemma sum_nbr_le (S : Set (Site d)) (x : Site d) :
    ∑ e : Fin d × Bool, S.indicator (1 : Site d → ℝ≥0∞) (nbr x e) ≤ (S.encard : ℝ≥0∞) := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  refine (ENNReal.tsum_comp_le_tsum_of_injective (nbr_injective x) _).trans_eq ?_
  rw [← tsum_subtype]
  exact ENNReal.tsum_set_one S

/-- A set of sites meets the three other corners of the squares at most `3 D` times each. -/
private lemma count (v : Site d) (S : Set (Site d)) :
    ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
        (S.indicator (1 : Site d → ℝ≥0∞) (nbr v e)
          + S.indicator (1 : Site d → ℝ≥0∞) (nbr (nbr v e) f)
          + S.indicator (1 : Site d → ℝ≥0∞) (nbr v f))
      ≤ 3 * (2 * d) * (S.encard : ℝ≥0∞) := by
  have hc : (Fintype.card (Fin d × Bool) : ℝ≥0∞) = 2 * d := by simp [mul_comm]
  have hconst : ∀ a : ℝ≥0∞, ∑ _e : Fin d × Bool, a = 2 * d * a := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  have h1 : ∑ e : Fin d × Bool, ∑ _f : Fin d × Bool,
      S.indicator (1 : Site d → ℝ≥0∞) (nbr v e) ≤ 2 * d * (S.encard : ℝ≥0∞) := by
    simp only [hconst (S.indicator (1 : Site d → ℝ≥0∞) _)]
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (sum_nbr_le S v) _
  have h2 : ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
      S.indicator (1 : Site d → ℝ≥0∞) (nbr (nbr v e) f) ≤ 2 * d * (S.encard : ℝ≥0∞) :=
    (Finset.sum_le_sum fun e _ => sum_nbr_le S (nbr v e)).trans_eq (hconst _)
  have h3 : ∑ _e : Fin d × Bool, ∑ f : Fin d × Bool,
      S.indicator (1 : Site d → ℝ≥0∞) (nbr v f) ≤ 2 * d * (S.encard : ℝ≥0∞) :=
    (Finset.sum_le_sum fun _ _ => sum_nbr_le S v).trans_eq (hconst _)
  simp only [Finset.sum_add_distrib]
  refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
  ring

private lemma subset_visited (v : Site d) (κ : KEnv d) :
    VisitedW nbr Set.univ {v} (δ₀ d) κ ⊆ VisitedK nbr (δ₀ d) κ := by
  rintro x ⟨-, l, hl, hx⟩
  exact ⟨l, fun k h => lt_of_le_of_lt (Nat.zero_le _) (hl k h).2, hx⟩

private lemma visited_eq (κ : KEnv d) :
    VisitedK nbr (δ₀ d) κ = VisitedW nbr Set.univ ∅ (δ₀ d) κ := by
  have h0 : ∀ x : Site d, keepsW (∅ : Set (Site d)) x = 0 := fun x => by simp [keepsW]
  ext x
  constructor
  · rintro ⟨l, hl, hx⟩
    exact ⟨trivial, l, fun k h => ⟨trivial, by rw [h0]; exact hl k h⟩, hx⟩
  · rintro ⟨-, l, hl, hx⟩
    exact ⟨l, fun k h => lt_of_le_of_lt (Nat.zero_le _) (hl k h).2, hx⟩

private lemma integral_bit {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    ∫ x : Bool, (u + (x.toNat : ℝ)) ∂coin01 r = u + r := by
  have hc : coin01 r = coin r := by
    unfold coin01
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have h1 : (coin01 r).real {true} = r := by
    rw [hc]
    simp [coin, measureReal_def, hr.1]
  have h2 : (coin01 r).real {false} = 1 - r := by
    rw [hc]
    simp [coin, measureReal_def, sub_nonneg.2 hr.2]
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, h1, h2]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, smul_eq_mul]
  ring

/-- The bit at `x` after the weak stabilization with `v` held. -/
private noncomputable def bit (v : Site d) (κ : KEnv d) (x : Site d) : ℝ :=
  ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 x).toNat : ℝ)

private lemma bit_mem (v : Site d) (κ : KEnv d) (x : Site d) :
    0 ≤ bit v κ x ∧ bit v κ x ≤ 1 := by
  unfold bit
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast Bool.toNat_le _⟩

private lemma measurable_bit (meas : MeasWStmt) (v x : Site d) :
    Measurable fun κ : KEnv d => bit v κ x := by
  have h : (fun κ : KEnv d => bit v κ x) = fun κ =>
      if (holdK nbr Set.univ {v} (δ₀ d) κ).1 x = some 0 then 0 else 1 := by
    funext κ
    unfold bit occW
    by_cases h : (holdK nbr Set.univ {v} (δ₀ d) κ).1 x = some 0 <;> simp [h]
  rw [h]
  exact Measurable.ite (((meas (Site d) d nbr Set.univ {v} (δ₀ d)).2 x).2.1 (some 0))
    measurable_const measurable_const

/-- One square: off the event that a corner was visited the mean of the product is `(u + r)^3`. -/
private lemma square {lam r p u : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (meas : MeasWStmt) (unv : UnvisitedGoal)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) [IsProbabilityMeasure (lawK d lam r p)]
    (v : Site d) {e f : Fin d × Bool} (hef : f.1 ≠ e.1) :
    let H := {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ}
    let V := fun w => {κ : KEnv d | w ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ}
    let F := fun κ : KEnv d => (u + bit v κ (nbr v e)) * (u + bit v κ (nbr (nbr v e) f))
      * (u + bit v κ (nbr v f))
    Integrable F (lawK d lam r p) ∧
    |(∫ κ in H, F κ ∂lawK d lam r p) - (u + r) ^ 3 * (lawK d lam r p).real H|
      ≤ 8 * ((lawK d lam r p).real (H ∩ V (nbr v e))
        + (lawK d lam r p).real (H ∩ V (nbr (nbr v e) f))
        + (lawK d lam r p).real (H ∩ V (nbr v f))) := by
  intro H V F
  have hFm : Measurable F :=
    (((measurable_bit meas v _).const_add u).mul ((measurable_bit meas v _).const_add u)).mul
      ((measurable_bit meas v _).const_add u)
  have h2 : ∀ (κ : KEnv d) (x : Site d), 0 ≤ u + bit v κ x ∧ u + bit v κ x ≤ 2 := fun κ x =>
    ⟨add_nonneg hu (bit_mem v κ x).1, by linarith [(bit_mem v κ x).2]⟩
  have hF0 : ∀ κ, 0 ≤ F κ := fun κ => mul_nonneg (mul_nonneg (h2 κ _).1 (h2 κ _).1) (h2 κ _).1
  have hF8 : ∀ κ, F κ ≤ 8 := by
    intro κ
    have := mul_le_mul (mul_le_mul (h2 κ (nbr v e)).2 (h2 κ (nbr (nbr v e) f)).2 (h2 κ _).1
      zero_le_two) (h2 κ (nbr v f)).2 (h2 κ _).1 (by norm_num : (0 : ℝ) ≤ 2 * 2)
    exact this.trans (by norm_num)
  have hFn : ∀ κ, ‖F κ‖ ≤ 8 := fun κ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 κ)]
    exact hF8 κ
  have hFi : Integrable F (lawK d lam r p) :=
    Integrable.of_bound hFm.aestronglyMeasurable 8 (ae_of_all _ hFn)
  refine ⟨hFi, ?_⟩
  obtain ⟨h12, h13, h23⟩ := distinct v hef
  obtain ⟨W, hW⟩ : ∃ W : Finset (Site d),
      W = {nbr v e, nbr (nbr v e) f, nbr v f} := ⟨_, rfl⟩
  have hcard : W.card = 3 := by
    rw [hW]
    exact Finset.card_eq_three.2 ⟨_, _, _, h12, h13, h23, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Set (KEnv d),
      T = {κ | ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ} := ⟨_, rfl⟩
  have hHm : MeasurableSet H := by
    have : H = {κ : KEnv d | v ∈ VisitedW nbr Set.univ ∅ (δ₀ d) κ} := by
      ext κ
      exact Set.ext_iff.1 (visited_eq κ) v
    rw [this]
    exact ((meas (Site d) d nbr Set.univ ∅ (δ₀ d)).2 v).1
  have hTm : MeasurableSet T := by
    have : T = ⋂ w ∈ W, (V w)ᶜ := by
      rw [hT]
      ext κ
      simp only [Set.mem_iInter]
      rfl
    rw [this]
    exact W.measurableSet_biInter fun w _ =>
      (((meas (Site d) d nbr Set.univ {v} (δ₀ d)).2 w).1).compl
  have hprod : ∀ κ, F κ = ∏ w : W, (u + bit v κ w) := by
    intro κ
    rw [Finset.prod_coe_sort W fun w => u + bit v κ w, hW,
      Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
      Finset.prod_singleton]
    exact mul_assoc _ _ _
  have hA : ∫ κ in H ∩ T, F κ ∂lawK d lam r p
      = (lawK d lam r p).real (H ∩ T) * (u + r) ^ 3 := by
    have key := unv d lam r p hd hlam hr hp hfin v W
      (fun b => ∏ w : W, (u + ((b w).toNat : ℝ)))
    have hset : {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ ∧
        ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ} = H ∩ T := by
      rw [hT]
      rfl
    rw [hset, integral_fintype_prod_eq_pow (fun x : Bool => u + (x.toNat : ℝ)),
      integral_bit hr, Fintype.card_coe, hcard] at key
    rw [← key, ← integral_indicator (hHm.inter hTm)]
    refine integral_congr_ae (ae_of_all _ fun κ => ?_)
    have hiff : κ ∈ H ∩ T ↔ (v ∈ VisitedK nbr (δ₀ d) κ ∧
        ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ) := by
      rw [← hset]
      rfl
    dsimp only
    by_cases h : κ ∈ H ∩ T
    · rw [Set.indicator_of_mem h, ite_eq_left (hiff.1 h), hprod]
      rfl
    · rw [Set.indicator_of_notMem h, ite_eq_right (mt hiff.2 h)]
  have hsplit := integral_inter_add_sdiff (s := H) hTm hFi.integrableOn
  have hmeas := measureReal_inter_add_sdiff (μ := lawK d lam r p) (s := H) hTm
  have hD0 : 0 ≤ ∫ κ in H \ T, F κ ∂lawK d lam r p := integral_nonneg hF0
  have hD8 : ∫ κ in H \ T, F κ ∂lawK d lam r p ≤ 8 * (lawK d lam r p).real (H \ T) :=
    (Real.le_norm_self _).trans
      (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun κ _ => hFn κ)
  have hm0 : 0 ≤ u + r := add_nonneg hu hr.1
  have hm8 : (u + r) ^ 3 ≤ 8 :=
    (pow_le_pow_left₀ hm0 (by linarith [hr.2] : u + r ≤ 2) 3).trans (by norm_num)
  have hD : |(∫ κ in H, F κ ∂lawK d lam r p) - (u + r) ^ 3 * (lawK d lam r p).real H|
      ≤ 8 * (lawK d lam r p).real (H \ T) := by
    have e1 : (∫ κ in H, F κ ∂lawK d lam r p) - (u + r) ^ 3 * (lawK d lam r p).real H
        = (∫ κ in H \ T, F κ ∂lawK d lam r p)
          - (u + r) ^ 3 * (lawK d lam r p).real (H \ T) := by
      rw [← hsplit, ← hmeas, hA]
      ring
    have h3 := mul_le_mul_of_nonneg_right hm8
      (measureReal_nonneg (μ := lawK d lam r p) (s := H \ T))
    have h4 := mul_nonneg (pow_nonneg hm0 3)
      (measureReal_nonneg (μ := lawK d lam r p) (s := H \ T))
    rw [e1, abs_le]
    constructor <;> linarith
  refine hD.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hsub : H \ T ⊆ (H ∩ V (nbr v e)) ∪ (H ∩ V (nbr (nbr v e) f)) ∪ (H ∩ V (nbr v f)) := by
    rintro κ ⟨hH, hn⟩
    rw [hT] at hn
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hn
    obtain ⟨w, hw, hv⟩ := hn
    rw [hW] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨hH, hv⟩)
    · exact Or.inl (Or.inr ⟨hH, hv⟩)
    · exact Or.inr ⟨hH, hv⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)

end ThreeMean

open ThreeMean

open scoped Classical in
theorem ThreeMeanStmt_holds : ThreeMeanStmt := by
  intro conserv _ fin least meas unv lam hlam p hp0 hp8
  obtain ⟨_, ρ, d₀, hρ, H⟩ := conserv lam hlam p hp0 hp8
  obtain ⟨C₁, hC₁⟩ := fin lam hlam p hp0 hp8 1
  obtain ⟨C₂, hC₂⟩ := fin lam hlam p hp0 hp8 2
  have hs0 : 0 < sOf lam := by
    unfold sOf
    positivity
  have hu0 : 0 < uOf lam := by
    unfold uOf sOf
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hu1 : uOf lam ≤ 1 := by
    unfold uOf
    linarith
  refine ⟨24 * max C₂ 0 + 16 * max C₁ 0, min ρ (min (sOf lam) (uOf lam)), max d₀ 1,
    lt_min hρ (lt_min hs0 hu0), fun d hd r hr => ?_⟩
  have hd0 : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 0 < d := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hd)
  have hrρ : |r - sOf lam| ≤ ρ := hr.trans (min_le_left _ _)
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h3 : uOf lam = 1 - sOf lam := rfl
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  obtain ⟨hsum, hTm, -, -⟩ := H d hd0 r hrρ
  obtain ⟨hfin, hm1⟩ := hC₁ d r hd1 hr01
  obtain ⟨-, hm2⟩ := hC₂ d r hd1 hr01
  have : IsProbabilityMeasure (lawK d lam r p) := by
    have := isProbabilityMeasure_instrLaw d lam hd1 hlam
    have hc : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr01.2, max_eq_right hr01.1]
    have : IsProbabilityMeasure (coin r) := by
      rw [hc]
      infer_instance
    unfold lawK lawKV
    infer_instance
  have det := ReleaseDetStmt_holds least
  have hae : ∀ᵐ κ ∂lawK d lam r p, ∀ v : Site d,
      Held v 0 κ ↔ v ∈ VisitedK nbr (δ₀ d) κ := by
    filter_upwards [hfin] with κ hκ v
    exact ((det d κ hκ v).1 0).trans (det d κ hκ v).2.2.2.1.symm
  -- the sites visited, and their number
  have hHm : ∀ v : Site d, MeasurableSet {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ} := by
    intro v
    have : {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ}
        = {κ : KEnv d | v ∈ VisitedW nbr Set.univ ∅ (δ₀ d) κ} := by
      ext κ
      exact Set.ext_iff.1 (visited_eq κ) v
    rw [this]
    exact ((meas (Site d) d nbr Set.univ ∅ (δ₀ d)).2 v).1
  obtain ⟨R, hR⟩ : ∃ R : KEnv d → ℝ≥0∞,
      R = fun κ => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) := ⟨_, rfl⟩
  have hRsum : ∀ κ : KEnv d, R κ
      = ∑' v : Site d, {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ}.indicator 1 κ := by
    intro κ
    have h1 : R κ = ∑' v : Site d,
        (VisitedK nbr (δ₀ d) κ).indicator (1 : Site d → ℝ≥0∞) v := by
      rw [hR, ← tsum_subtype]
      exact (ENNReal.tsum_set_one _).symm
    rw [h1]
    rfl
  have hRm : Measurable R := by
    rw [funext hRsum]
    exact Measurable.tsum fun v => measurable_one.indicator (hHm v)
  obtain ⟨E, hE⟩ : ∃ E : Site d → ℝ≥0∞, E = fun v =>
      ∫⁻ κ, {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ}.indicator R κ ∂lawK d lam r p := ⟨_, rfl⟩
  have hEsum : ∑' v, E v ≤ ENNReal.ofReal C₂ := by
    rw [hE, ← lintegral_tsum fun v => (hRm.indicator (hHm v)).aemeasurable]
    refine le_trans (le_of_eq (lintegral_congr fun κ => ?_)) hm2
    have h1 : ∀ v : Site d, {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ}.indicator R κ
        = {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ}.indicator 1 κ * R κ := by
      intro v
      by_cases h : κ ∈ {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ}
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
    rw [tsum_congr h1, ENNReal.tsum_mul_right, ← hRsum, sq, hR]
  have hPsum : ∑' v : Site d, lawK d lam r p {κ | v ∈ VisitedK nbr (δ₀ d) κ}
      ≤ ENNReal.ofReal C₁ := by
    have h1 : ∀ v : Site d, lawK d lam r p {κ | v ∈ VisitedK nbr (δ₀ d) κ}
        = ∫⁻ κ, {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ}.indicator 1 κ ∂lawK d lam r p :=
      fun v => (lintegral_indicator_one (hHm v)).symm
    rw [tsum_congr h1,
      ← lintegral_tsum fun v => (measurable_one.indicator (hHm v)).aemeasurable]
    refine le_trans (le_of_eq (lintegral_congr fun κ => ?_)) hm1
    rw [← hRsum, pow_one, hR]
  have hEtop : ∑' v, E v ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEsum
  have hEv : ∀ v, E v ≠ ∞ := fun v => ENNReal.ne_top_of_tsum_ne_top hEtop v
  have hPtop : ∑' v : Site d, lawK d lam r p {κ | v ∈ VisitedK nbr (δ₀ d) κ} ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPsum
  obtain ⟨P, hP⟩ : ∃ P : Site d → ℝ,
      P = fun v => (lawK d lam r p).real {κ | v ∈ VisitedK nbr (δ₀ d) κ} := ⟨_, rfl⟩
  have hP0 : ∀ v, 0 ≤ P v := fun v => by
    rw [hP]
    exact measureReal_nonneg
  have hPs : Summable P := by
    rw [hP]
    exact ENNReal.summable_toReal hPtop
  have hPC : ∑' v, P v ≤ max C₁ 0 := by
    rw [hP]
    simp only [measureReal_def]
    rw [← ENNReal.tsum_toReal_eq fun v => measure_ne_top _ _, ← ENNReal.toReal_ofReal']
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hPsum
  have hEs : Summable fun v => (E v).toReal := ENNReal.summable_toReal hEtop
  have hEC : ∑' v, (E v).toReal ≤ max C₂ 0 := by
    rw [← ENNReal.tsum_toReal_eq hEv, ← ENNReal.toReal_ofReal']
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hEsum
  have hTP : Tm d lam r p = ∑' v, P v := by
    rw [hTm, hP]
    refine tsum_congr fun v => measureReal_congr ?_
    filter_upwards [hae] with κ hκ
    exact propext (hκ v)
  have hτ0 : 0 ≤ tauOf d := by
    unfold tauOf
    positivity
  have hDτ : (2 * d : ℝ) * tauOf d = 1 := by
    unfold tauOf
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
    field_simp
  obtain ⟨u, hu⟩ : ∃ u, u = uOf lam := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = u * p ^ 4 * (u + r) ^ 3 * tauOf d ^ 2 := ⟨_, rfl⟩
  -- one site
  have hsite : ∀ v : Site d,
      |(∫ κ, (if Held v 0 κ then squareSum lam p v κ else 0) ∂lawK d lam r p) - a * P v|
        ≤ tauOf d ^ 3 * (24 * (E v).toReal + 16 * P v) := by
    intro v
    obtain ⟨Hv, hHv⟩ : ∃ Hv : Set (KEnv d),
        Hv = {κ | v ∈ VisitedK nbr (δ₀ d) κ} := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : Site d → Set (KEnv d),
        V = fun w => {κ | w ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ} := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : Fin d × Bool → Fin d × Bool → KEnv d → ℝ, F = fun e f κ =>
        (u + bit v κ (nbr v e)) * (u + bit v κ (nbr (nbr v e) f)) * (u + bit v κ (nbr v f)) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = u * (p * tauOf d) ^ 4 := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : Fin d × Bool → Fin d × Bool → ℝ, Q = fun e f =>
        (lawK d lam r p).real (Hv ∩ V (nbr v e))
          + (lawK d lam r p).real (Hv ∩ V (nbr (nbr v e) f))
          + (lawK d lam r p).real (Hv ∩ V (nbr v f)) := ⟨_, rfl⟩
    have hPv : P v = (lawK d lam r p).real Hv := by rw [hP, hHv]
    have hu' : 0 ≤ u := hu ▸ hu0.le
    have hu1' : u ≤ 1 := hu ▸ hu1
    have hc0 : 0 ≤ c := by
      rw [hc]
      exact mul_nonneg hu' (pow_nonneg (mul_nonneg hp0.le hτ0) 4)
    have hQ0 : ∀ e f, 0 ≤ Q e f := fun e f => by
      rw [hQ]
      exact add_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
    have hHvm : MeasurableSet Hv := hHv ▸ hHm v
    have hVm : ∀ w, MeasurableSet (V w) := fun w => by
      rw [hV]
      exact ((meas (Site d) d nbr Set.univ {v} (δ₀ d)).2 w).1
    have hsq : ∀ e f : Fin d × Bool, f.1 ≠ e.1 → Integrable (F e f) (lawK d lam r p) ∧
        |(∫ κ in Hv, F e f κ ∂lawK d lam r p) - (u + r) ^ 3 * P v| ≤ 8 * Q e f := by
      intro e f hef
      have := square (u := u) hd1 hlam hr01 hp01 hu' hu1' meas unv hfin v hef
      rw [hF, hQ, hPv, hHv, hV]
      exact this
    have hint : ∀ e f : Fin d × Bool, Integrable
        (fun κ => if f.1 = e.1 then 0 else c * F e f κ) ((lawK d lam r p).restrict Hv) := by
      intro e f
      by_cases h : f.1 = e.1
      · simp [h]
      · simp only [ite_eq_right h]
        exact ((hsq e f h).1.const_mul c).integrableOn
    have hI : (∫ κ, (if Held v 0 κ then squareSum lam p v κ else 0) ∂lawK d lam r p)
        = ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
          if f.1 = e.1 then 0 else c * ∫ κ in Hv, F e f κ ∂lawK d lam r p := by
      have h1 : (∫ κ, (if Held v 0 κ then squareSum lam p v κ else 0) ∂lawK d lam r p)
          = ∫ κ in Hv, (∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
              if f.1 = e.1 then 0 else c * F e f κ) ∂lawK d lam r p := by
        rw [← integral_indicator hHvm]
        refine integral_congr_ae ?_
        filter_upwards [hae] with κ hκ
        have hiff : Held v 0 κ ↔ κ ∈ Hv := by
          rw [hHv]
          exact hκ v
        have hsqs : squareSum lam p v κ = ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
            if f.1 = e.1 then 0 else c * F e f κ := by
          rw [hc, hF, hu]
          rfl
        by_cases h : κ ∈ Hv
        · rw [Set.indicator_of_mem h, ite_eq_left (hiff.2 h), hsqs]
        · rw [Set.indicator_of_notMem h, ite_eq_right (mt hiff.1 h)]
      rw [h1, integral_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ => hint e f]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [integral_finsetSum _ fun f _ => hint e f]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h : f.1 = e.1
      · simp [h]
      · simp only [ite_eq_right h]
        exact integral_const_mul _ _
    -- the main term has `D (D - 2)` squares
    have hmain : ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
        (if f.1 = e.1 then 0 else c * ((u + r) ^ 3 * P v))
          = a * P v - 2 * u * p ^ 4 * (u + r) ^ 3 * tauOf d ^ 3 * P v := by
      simp only [sum_off]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, hc, ha]
      push_cast
      linear_combination (u * p ^ 4 * (u + r) ^ 3 * tauOf d ^ 2 * P v
        * ((2 * d : ℝ) * tauOf d + 1 - 2 * tauOf d)) * hDτ
    have hQE : ∑ e : Fin d × Bool, ∑ f : Fin d × Bool, Q e f
        ≤ 3 * (2 * d) * (E v).toReal := by
      have h1 : ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
          (lawK d lam r p (Hv ∩ V (nbr v e)) + lawK d lam r p (Hv ∩ V (nbr (nbr v e) f))
            + lawK d lam r p (Hv ∩ V (nbr v f))) ≤ 3 * (2 * d) * E v := by
        have hm : ∀ w, Measurable fun κ => (Hv ∩ V w).indicator (1 : KEnv d → ℝ≥0∞) κ :=
          fun w => measurable_one.indicator (hHvm.inter (hVm w))
        have h2 : ∀ w, lawK d lam r p (Hv ∩ V w)
            = ∫⁻ κ, (Hv ∩ V w).indicator 1 κ ∂lawK d lam r p :=
          fun w => (lintegral_indicator_one (hHvm.inter (hVm w))).symm
        have h3 : ∀ e f : Fin d × Bool,
            lawK d lam r p (Hv ∩ V (nbr v e)) + lawK d lam r p (Hv ∩ V (nbr (nbr v e) f))
              + lawK d lam r p (Hv ∩ V (nbr v f))
            = ∫⁻ κ, ((Hv ∩ V (nbr v e)).indicator 1 κ
                + (Hv ∩ V (nbr (nbr v e) f)).indicator 1 κ
                + (Hv ∩ V (nbr v f)).indicator 1 κ) ∂lawK d lam r p := by
          intro e f
          rw [lintegral_add_right _ (hm _), lintegral_add_right _ (hm _), h2, h2, h2]
        have hmm : ∀ e f : Fin d × Bool, Measurable fun κ =>
            (Hv ∩ V (nbr v e)).indicator (1 : KEnv d → ℝ≥0∞) κ
              + (Hv ∩ V (nbr (nbr v e) f)).indicator 1 κ
              + (Hv ∩ V (nbr v f)).indicator 1 κ :=
          fun e f => ((hm _).add (hm _)).add (hm _)
        simp only [h3]
        have h4 : ∀ e : Fin d × Bool, ∑ f : Fin d × Bool,
            ∫⁻ κ, ((Hv ∩ V (nbr v e)).indicator 1 κ
              + (Hv ∩ V (nbr (nbr v e) f)).indicator 1 κ
              + (Hv ∩ V (nbr v f)).indicator 1 κ) ∂lawK d lam r p
            = ∫⁻ κ, ∑ f : Fin d × Bool, ((Hv ∩ V (nbr v e)).indicator 1 κ
              + (Hv ∩ V (nbr (nbr v e) f)).indicator 1 κ
              + (Hv ∩ V (nbr v f)).indicator 1 κ) ∂lawK d lam r p :=
          fun e => (lintegral_finsetSum _ fun f _ => hmm e f).symm
        simp only [h4]
        rw [← lintegral_finsetSum _ fun e _ => Finset.measurable_sum _ fun f _ => hmm e f, hE]
        dsimp only
        rw [← hHv, ← lintegral_const_mul _ (hRm.indicator hHvm)]
        refine lintegral_mono fun κ => ?_
        by_cases h : κ ∈ Hv
        · have h5 : ∀ w, (Hv ∩ V w).indicator (1 : KEnv d → ℝ≥0∞) κ
              = (VisitedW nbr Set.univ {v} (δ₀ d) κ).indicator
                (1 : Site d → ℝ≥0∞) w := by
            intro w
            have hiff : κ ∈ Hv ∩ V w ↔ w ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ := by
              rw [hV]
              exact ⟨fun hk => hk.2, fun hk => ⟨h, hk⟩⟩
            by_cases hw : w ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ
            · rw [Set.indicator_of_mem (hiff.2 hw), Set.indicator_of_mem hw]
              rfl
            · rw [Set.indicator_of_notMem (mt hiff.1 hw), Set.indicator_of_notMem hw]
          simp only [h5, Set.indicator_of_mem h]
          refine (count v _).trans (mul_le_mul_right ?_ _)
          rw [hR]
          exact ENat.toENNReal_mono (Set.encard_le_encard (subset_visited v κ))
        · have h5 : ∀ w, (Hv ∩ V w).indicator (1 : KEnv d → ℝ≥0∞) κ = 0 :=
            fun w => Set.indicator_of_notMem (fun hk => h hk.1) _
          simp only [h5, add_zero, Finset.sum_const_zero]
          exact zero_le
      have htop : 3 * (2 * (d : ℝ≥0∞)) * E v ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
          (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top d))) (hEv v)
      have h2 := ENNReal.toReal_mono htop h1
      have hne : ∀ s : Set (KEnv d), lawK d lam r p s ≠ ∞ := fun s => measure_ne_top _ _
      have h3 : ∀ e f : Fin d × Bool,
          lawK d lam r p (Hv ∩ V (nbr v e)) + lawK d lam r p (Hv ∩ V (nbr (nbr v e) f))
            + lawK d lam r p (Hv ∩ V (nbr v f)) ≠ ∞ :=
        fun e f => ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hne _, hne _⟩, hne _⟩
      rw [ENNReal.toReal_sum fun e _ => ENNReal.sum_ne_top.2 fun f _ => h3 e f] at h2
      simp only [ENNReal.toReal_sum fun f _ => h3 _ f] at h2
      simp only [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hne _, hne _⟩) (hne _),
        ENNReal.toReal_add (hne _) (hne _), ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_natCast] at h2
      rw [hQ]
      exact h2
    have herr : |(∫ κ, (if Held v 0 κ then squareSum lam p v κ else 0) ∂lawK d lam r p)
        - (a * P v - 2 * u * p ^ 4 * (u + r) ^ 3 * tauOf d ^ 3 * P v)|
          ≤ c * (8 * (3 * (2 * d) * (E v).toReal)) := by
      rw [hI, ← hmain, ← Finset.sum_sub_distrib]
      have h1 : ∀ e : Fin d × Bool,
          |(∑ f : Fin d × Bool, if f.1 = e.1 then 0
              else c * ∫ κ in Hv, F e f κ ∂lawK d lam r p)
            - ∑ f : Fin d × Bool, (if f.1 = e.1 then 0 else c * ((u + r) ^ 3 * P v))|
          ≤ ∑ f : Fin d × Bool, c * (8 * Q e f) := by
        intro e
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
        by_cases h : f.1 = e.1
        · simp only [ite_eq_left h, sub_self, abs_zero]
          exact mul_nonneg hc0 (mul_nonneg (by norm_num) (hQ0 e f))
        · simp only [ite_eq_right h]
          rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
          exact mul_le_mul_of_nonneg_left (hsq e f h).2 hc0
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun e _ => h1 e).trans ?_)
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQE (by norm_num)) hc0
    have hm0 : 0 ≤ u + r := add_nonneg hu' hr01.1
    have hm8 : (u + r) ^ 3 ≤ 8 :=
      (pow_le_pow_left₀ hm0 (by linarith [hr01.2] : u + r ≤ 2) 3).trans (by norm_num)
    have hup : u * p ^ 4 ≤ 1 :=
      (mul_le_mul hu1' (pow_le_one₀ hp0.le hp01.2) (pow_nonneg hp0.le 4) zero_le_one).trans_eq
        (one_mul _)
    have hup0 : 0 ≤ u * p ^ 4 := mul_nonneg hu' (pow_nonneg hp0.le 4)
    have hτ3 : 0 ≤ tauOf d ^ 3 := pow_nonneg hτ0 3
    have hcD : c * (8 * (3 * (2 * d) * (E v).toReal))
        = u * p ^ 4 * (tauOf d ^ 3 * (24 * (E v).toReal)) := by
      rw [hc]
      linear_combination (24 * u * p ^ 4 * tauOf d ^ 3 * (E v).toReal) * hDτ
    have h24 : c * (8 * (3 * (2 * d) * (E v).toReal))
        ≤ tauOf d ^ 3 * (24 * (E v).toReal) := by
      rw [hcD]
      exact mul_le_of_le_one_left
        (mul_nonneg hτ3 (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)) hup
    have h16 : 2 * u * p ^ 4 * (u + r) ^ 3 * tauOf d ^ 3 * P v ≤ tauOf d ^ 3 * (16 * P v) := by
      have h1 : u * p ^ 4 * (u + r) ^ 3 ≤ 8 :=
        (mul_le_mul hup hm8 (pow_nonneg hm0 3) zero_le_one).trans_eq (one_mul _)
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hτ3 (hP0 v))
      linear_combination 2 * h2
    have h0 : 0 ≤ 2 * u * p ^ 4 * (u + r) ^ 3 * tauOf d ^ 3 * P v := by
      have := mul_nonneg (mul_nonneg (mul_nonneg hup0 (pow_nonneg hm0 3)) hτ3) (hP0 v)
      linear_combination 2 * this
    have herr' := abs_le.1 (herr.trans h24)
    rw [abs_le, mul_add]
    constructor <;> linarith [herr'.1, herr'.2]
  -- summing over the sites
  obtain ⟨I, hIdef⟩ : ∃ I : Site d → ℝ, I = fun v =>
      ∫ κ, (if Held v 0 κ then squareSum lam p v κ else 0) ∂lawK d lam r p := ⟨_, rfl⟩
  have hsite' : ∀ v, ‖I v - a * P v‖ ≤ tauOf d ^ 3 * (24 * (E v).toReal + 16 * P v) := by
    intro v
    rw [hIdef]
    exact hsite v
  have hbs : Summable fun v => tauOf d ^ 3 * (24 * (E v).toReal + 16 * P v) :=
    ((hEs.mul_left 24).add (hPs.mul_left 16)).mul_left _
  have hdiff : Summable fun v => I v - a * P v := Summable.of_norm_bounded hbs hsite'
  have hIs : Summable I :=
    (hdiff.add (hPs.mul_left a)).congr fun v => sub_add_cancel _ _
  have hgoal : (∑' v, I v) - a * ∑' v, P v = ∑' v, (I v - a * P v) := by
    rw [hIs.tsum_sub (hPs.mul_left a), tsum_mul_left]
  have hbound := tsum_of_norm_bounded hbs.hasSum hsite'
  rw [Real.norm_eq_abs, ← hgoal, tsum_mul_left,
    (hEs.mul_left 24).tsum_add (hPs.mul_left 16), tsum_mul_left, tsum_mul_left] at hbound
  have hfinal : (∑' v : Site d,
        ∫ κ, (if Held v 0 κ then squareSum lam p v κ else 0) ∂lawK d lam r p)
      - uOf lam * p ^ 4 * (uOf lam + r) ^ 3 * tauOf d ^ 2 * Tm d lam r p
        = (∑' v, I v) - a * ∑' v, P v := by
    rw [hIdef, ha, hu, hTP]
  dsimp only
  rw [hfinal]
  refine hbound.trans ?_
  rw [mul_comm (24 * max C₂ 0 + 16 * max C₁ 0)]
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hτ0 3)

end ArwHighDim.Seeded
