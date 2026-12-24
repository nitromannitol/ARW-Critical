import HighDimSeeded.Proofs.Shared.FarMeet
import Mathlib.Probability.Independence.Basic

/-!
In one trial no late vertex comes near a vertex of another tree (l.228-236): the other tree is
fixed first, and its vertex is then a fixed point for the first tree.
-/

set_option autoImplicit false

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

namespace CrossFar

variable {d b : ℕ}

/-- Two different trees are independent. -/
theorem measurePreserving_two (lam r : ℝ) {i i' : Fin b} (hii : i ≠ i') :
    MeasurePreserving (fun ω : Fin b → Marks d => (ω i, ω i')) (bLaw d b lam r)
      ((marksLaw d lam r 1).prod (marksLaw d lam r 1)) := by
  have hm : Measurable fun ω : Fin b → Marks d => (ω i, ω i') :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply i')
  have : IsProbabilityMeasure (bLaw d b lam r) := by
    unfold bLaw
    infer_instance
  refine ⟨hm, ?_⟩
  have h1 : iIndepFun (fun (j : Fin b) (ω : Fin b → Marks d) => ω j) (bLaw d b lam r) := by
    unfold bLaw
    exact iIndepFun_pi (μ := fun _ : Fin b => marksLaw d lam r 1) (X := fun _ => id)
      fun _ => aemeasurable_id
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply i').aemeasurable).1 (h1.indepFun hii)
  have h3 : ∀ j : Fin b, (bLaw d b lam r).map (fun ω => ω j) = marksLaw d lam r 1 := by
    intro j
    unfold bLaw
    exact (measurePreserving_eval (μ := fun _ : Fin b => marksLaw d lam r 1) j).map_eq
  rw [h2, h3, h3]

/-- A vertex of one tree which is fixed second: the sum over the first tree has the bound which
holds for every fixed point. -/
theorem two_trees_le (lam r : ℝ) (h R : ℕ) {i i' : Fin b} (hii : i ≠ i') (x x' : Site d)
    (v' : ℕ) (s : Finset ℕ) (t : ℕ → Finset ℕ) (B : ℝ≥0∞)
    (hB : ∀ y : Site d, ∑ g ∈ s, ∑ v ∈ t g,
      marksLaw d lam r 1 {ω | Alive false (h : ℕ∞) ω v ∧ dist1 (x + pos ω v) y ≤ R} ≤ B) :
    ∑ g ∈ s, ∑ v ∈ t g, bLaw d b lam r {ω | (Alive false (h : ℕ∞) (ω i) v ∧
        Alive false (h : ℕ∞) (ω i') v') ∧ dist1 (x + pos (ω i) v) (x' + pos (ω i') v') ≤ R}
      ≤ B * marksLaw d lam r 1 {ω | Alive false (h : ℕ∞) ω v'} := by
  set μ := marksLaw d lam r 1 with hμ
  set E : ℕ → Set (Marks d × Marks d) := fun v => {p | (Alive false (h : ℕ∞) p.1 v ∧
    Alive false (h : ℕ∞) p.2 v') ∧ dist1 (x + pos p.1 v) (x' + pos p.2 v') ≤ R} with hE
  have hEm : ∀ v, MeasurableSet (E v) := by
    intro v
    have he : E v = ⋃ z : Site d,
        {ω | Alive false (h : ℕ∞) ω v ∧ dist1 (x + pos ω v) (x' + z) ≤ R} ×ˢ
          {ω | Alive false (h : ℕ∞) ω v' ∧ pos ω v' = z} := by
      ext p
      simp only [hE, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨_, ⟨h1, h3⟩, h2, rfl⟩
      · rintro ⟨z, ⟨h1, h3⟩, h2, rfl⟩
        exact ⟨⟨h1, h2⟩, h3⟩
    rw [he]
    exact MeasurableSet.iUnion fun z =>
      (FarTools.measurableSet_vertex (h : ℕ∞) v fun p => dist1 (x + p) (x' + z) ≤ R).prod
        (FarTools.measurableSet_vertex (h : ℕ∞) v' (· = z))
  have h1 : ∀ v, bLaw d b lam r {ω | (ω i, ω i') ∈ E v}
      = ∫⁻ η, μ ((fun ω => (ω, η)) ⁻¹' E v) ∂μ := by
    intro v
    rw [← Measure.prod_apply_symm (hEm v)]
    exact (measurePreserving_two lam r hii).measure_preimage (hEm v).nullMeasurableSet
  have hsec : ∀ v, Measurable fun η => μ ((fun ω => (ω, η)) ⁻¹' E v) := fun v =>
    measurable_measure_prodMk_right (hEm v)
  change ∑ g ∈ s, ∑ v ∈ t g, bLaw d b lam r {ω | (ω i, ω i') ∈ E v} ≤ _
  simp only [h1]
  rw [← lintegral_indicator_one (FarTools.measurableSet_exists_vertex (h : ℕ∞) v'),
    ← lintegral_const_mul _ (measurable_one.indicator
      (FarTools.measurableSet_exists_vertex (h : ℕ∞) v'))]
  rw [Finset.sum_congr rfl fun g _ => (lintegral_finsetSum (t g) fun v _ => hsec v).symm,
    ← lintegral_finsetSum s fun g _ => Finset.measurable_sum _ fun v _ => hsec v]
  refine lintegral_mono fun η => ?_
  by_cases hη : Alive false (h : ℕ∞) η v'
  · rw [Set.indicator_of_mem (show η ∈ {ω | Alive false (h : ℕ∞) ω v'} from hη), Pi.one_apply,
      mul_one]
    refine le_trans (Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun v _ =>
      measure_mono ?_) (hB (x' + pos η v'))
    intro ω hω
    exact ⟨hω.1.1, hω.2⟩
  · have h0 : ∀ v, (fun ω => (ω, η)) ⁻¹' E v = ∅ := fun v =>
      Set.eq_empty_of_forall_notMem fun ω hω => hη hω.1.2
    simp [h0]

end CrossFar

theorem CrossFarStmt_holds : CrossFarStmt := by
  intro hF hPB hS hP hR R m hRm lam hlam k h hk h4 hh K R₀ hK hR₀ e he hek
  have hh4 : 4 ≤ h := by omega
  obtain ⟨A, hA, H⟩ :=
    FarTools.tree_far hF hPB hS hP hR lam hlam R m hRm k h h4 hh4 K hK e he hek
  have hq : 6 * k + k + 2 ≤ h / 2 := by omega
  filter_upwards [H, FarTools.eventually_small K ((R₀ + 1) ^ 2 * A ^ 2) (le_trans zero_le_one hK)
    (by positivity) k 6 _ hq, eventually_gt_atTop 0] with d hd hsmall hd0
  intro n L b r γ V hV F U w x _ _ _ _ _ _ _
  obtain ⟨hnK, hdata⟩ := hd
  obtain ⟨hall, hfar⟩ := hdata γ V hV
  have hτ : 0 < tauOf d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    unfold tauOf
    positivity
  set μ := bLaw d b lam r with hμ
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    unfold bLaw
    infer_instance
  set a : ℝ := A * (n + 1) ^ 2 * tauOf d ^ (h / 2) with ha
  set c : ℝ := A * (n + 1) ^ 2 with hc
  have ha0 : 0 ≤ a := by positivity
  have hc0 : 0 ≤ c := by positivity
  set E : Fin b → Fin b → ℕ → ℕ → Set (Fin b → Marks d) := fun i i' v' v =>
    {ω | (Alive false (h : ℕ∞) (ω i) v ∧ Alive false (h : ℕ∞) (ω i') v') ∧
      dist1 (x i + pos (ω i) v) (x i' + pos (ω i') v') ≤ R h} with hE
  have hsub : {ω | farCross R m h d n b F U w L x ω} ⊆ ⋃ i : Fin b,
      ⋃ i' ∈ Finset.univ.erase i, ⋃ g' ∈ Finset.range (n + 1), ⋃ v' ∈ genSet g',
        ⋃ g ∈ Finset.Ico (m h) (n + 1), ⋃ v ∈ genSet g, E i i' v' v := by
    rintro ω ⟨i, i', v, v', hne, h1, h2, h3, h4', h5, h6⟩
    refine Set.mem_iUnion.2 ⟨i, Set.mem_biUnion (x := i')
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩)
      (Set.mem_biUnion (x := gen v') (Finset.mem_range.2 (by omega))
      (Set.mem_biUnion (FarTools.mem_genSet_gen v')
      (Set.mem_biUnion (x := gen v) (Finset.mem_Ico.2 (by omega))
      (Set.mem_biUnion (FarTools.mem_genSet_gen v) ⟨⟨h4', h5⟩, h6⟩))))⟩
  have hpair : ∀ i i' : Fin b, i ≠ i' →
      ∑ g' ∈ Finset.range (n + 1), ∑ v' ∈ genSet g', ∑ g ∈ Finset.Ico (m h) (n + 1),
        ∑ v ∈ genSet g, μ (E i i' v' v) ≤ ENNReal.ofReal a * ENNReal.ofReal c := by
    intro i i' hii
    refine le_trans (Finset.sum_le_sum fun g' _ => Finset.sum_le_sum fun v' _ =>
      CrossFar.two_trees_le lam r h (R h) hii (x i) (x i') v' _ _ _ (hfar (x i))) ?_
    simp only [← Finset.mul_sum]
    exact mul_le_mul' le_rfl hall
  have hmeas : μ {ω | farCross R m h d n b F U w L x ω}
      ≤ ∑ _i : Fin b, ∑ _i' : Fin b, ENNReal.ofReal (a * c) := by
    refine le_trans (measure_mono hsub) (le_trans (measure_iUnion_fintype_le _ _) ?_)
    refine Finset.sum_le_sum fun i _ => le_trans (measure_biUnion_finset_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun i' hi' => ?_)
      (Finset.sum_le_sum_of_subset (Finset.erase_subset i Finset.univ))
    rw [ENNReal.ofReal_mul ha0]
    refine le_trans ?_ (hpair i i' (Finset.ne_of_mem_erase hi').symm)
    refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun g' _ => ?_)
    refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun v' _ => ?_)
    refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun g _ => ?_)
    exact measure_biUnion_finset_le _ _
  have hreal : μ.real {ω | farCross R m h d n b F U w L x ω} ≤ b * b * (a * c) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans hmeas (le_of_eq ?_))
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (p := (b : ℝ) * b) (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine le_trans hreal (le_trans ?_ (hsmall n hnK))
  have hb : (b : ℝ) ≤ (R₀ + 1) * (n + 1) := by
    have h1 : (b : ℝ) < R₀ * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  calc (b : ℝ) * b * (a * c)
      ≤ ((R₀ + 1) * (n + 1)) * ((R₀ + 1) * (n + 1)) * (a * c) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hb hb (Nat.cast_nonneg _) (by positivity)) (mul_nonneg ha0 hc0)
    _ = (R₀ + 1) ^ 2 * A ^ 2 * (n + 1) ^ 6 * tauOf d ^ (h / 2) := by
        rw [ha, hc]
        ring

end ArwHighDim.Seeded
