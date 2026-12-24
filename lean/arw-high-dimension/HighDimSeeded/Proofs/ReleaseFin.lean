/-
Almost surely the walk with retention from one particle makes boundedly many topplings, if
`p < 1/8`: the tree is finite, so the walk has finitely many visited vertices and finitely many
jumps, and every stack has infinitely many jumps.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.Shared.RunK
import HighDimSeeded.Proofs.MeasTree
import ArwPoint.CapStab

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold ArwPoint
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace ReleaseFin

variable {d : ℕ}

lemma retained_of_alive (ω : Marks d) (seed : Bool) (h : ℕ∞) :
    ∀ k, Alive seed h ω k → Retained ω k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk m hm
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have : ∀ m, parent^[m] 0 = 0 := fun m =>
        Function.iterate_fixed (show parent 0 = 0 from rfl) m
      exact absurd (this m) hm
    · unfold Alive at hk
      rw [data] at hk
      simp only [dite_eq_right hk0.ne', Bool.and_eq_true] at hk
      rcases m with _ | m
      · exact hk.1.2
      · rw [Function.iterate_succ_apply] at hm ⊢
        exact ih (parent k) (by unfold parent; omega) hk.1.1 m hm

open scoped Classical in
lemma newCount_le (ω : Marks d) : newCount false ⊤ ω ≤ retN ω := by
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases h : Alive false ⊤ ω k ∧ IsNew false ⊤ ω k
  · rw [ite_eq_left h, ite_eq_left (retained_of_alive ω false ⊤ k h.1)]
  · rw [ite_eq_right h]
    exact zero_le

open scoped Classical in
lemma jumpTotal_le (ω : Marks d) : jumpTotal false ⊤ ω ≤ 2 * retN ω := by
  unfold jumpTotal retN
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases h : Alive false ⊤ ω k
  · rw [ite_eq_left h, ite_eq_left (retained_of_alive ω false ⊤ k h), mul_one]
    have h2 : emitted false ⊤ ω k ≤ 2 := by
      unfold emitted
      have := Bool.toNat_le (data false ⊤ ω k).2
      omega
    exact_mod_cast h2
  · rw [ite_eq_right h]
    exact zero_le

open scoped Classical in
lemma measurable_retN : Measurable (retN : Marks d → ℝ≥0∞) := by
  refine Measurable.tsum fun k => Measurable.ite ?_ measurable_const measurable_const
  show MeasurableSet {ω : Marks d | ∀ m : ℕ, parent^[m] k ≠ 0 →
    (ω (parent^[m] k)).2.2.2 = true}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun m => ?_
  by_cases h : parent^[m] k ≠ 0
  · have hm : Measurable fun ω : Marks d => (ω (parent^[m] k)).2.2.2 := by fun_prop
    have : {ω : Marks d | parent^[m] k ≠ 0 → (ω (parent^[m] k)).2.2.2 = true}
        = (fun ω : Marks d => (ω (parent^[m] k)).2.2.2) ⁻¹' {true} := by
      ext ω
      simp [h]
    rw [this]
    exact hm (measurableSet_singleton _)
  · have : {ω : Marks d | parent^[m] k ≠ 0 → (ω (parent^[m] k)).2.2.2 = true} = Set.univ :=
      Set.eq_univ_of_forall fun ω h' => absurd h' h
    rw [this]
    exact MeasurableSet.univ

/-- A list of instructions with infinitely many jumps and at most `J` of them used has been used
a bounded number of times. -/
lemma le_nth_of_card_le (I : ℕ → Instr d) (hI : {j | I j ≠ none}.Infinite) (c J : ℕ)
    (h : ((Finset.range c).filter fun j => I j ≠ none).card ≤ J) :
    c ≤ Nat.nth (fun j => I j ≠ none) J := by
  classical
  by_contra hc
  rw [not_le] at hc
  have hsub : (Finset.range (J + 1)).image (Nat.nth fun j => I j ≠ none)
      ⊆ (Finset.range c).filter fun j => I j ≠ none := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_le_of_lt ((Nat.nth_le_nth hI).2 hi) hc, Nat.nth_mem_of_infinite hI i⟩
  have := (Finset.card_le_card hsub).trans h
  rw [Finset.card_image_of_injective _ (Nat.nth_injective hI), Finset.card_range] at this
  omega

/-- The deterministic part. -/
lemma walkBounded (κ : KEnv d) (hinf : ∀ x, {j | κ.1.2 x j ≠ none}.Infinite)
    (hR : RK nbr (δ₀ d) κ ≠ ⊤) (hJ : JK nbr (δ₀ d) κ ≠ ⊤) : WalkBounded κ := by
  classical
  obtain ⟨J, hJ'⟩ := ENat.ne_top_iff_exists.1 hJ
  have hfin : (VisitedK nbr (δ₀ d) κ).Finite := Set.encard_ne_top_iff.1 hR
  refine ⟨∑ x ∈ hfin.toFinset, Nat.nth (fun j => κ.1.2 x j ≠ none) J, fun l hl => ?_⟩
  have hsub : l.toFinset ⊆ hfin.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [Set.Finite.mem_toFinset]
    refine ⟨l.take k, fun i hi => ?_, hl k hk⟩
    have hik : i < k := lt_of_lt_of_le hi (List.length_take_le _ _)
    have := hl i (hik.trans hk)
    rwa [List.take_take, min_eq_left hik.le, List.getElem_take]
  have hcount : jumpCountK κ l ≤ J := by
    have : (jumpCountK κ l : ℕ∞) ≤ JK nbr (δ₀ d) κ :=
      le_iSup₂ (f := fun (l : List (Site d)) (_ : LegalK nbr (δ₀ d) κ l) =>
        (jumpCountK κ l : ℕ∞)) l hl
    rw [← hJ'] at this
    exact_mod_cast this
  have hx : ∀ x ∈ l.toFinset, l.count x ≤ Nat.nth (fun j => κ.1.2 x j ≠ none) J := by
    intro x hx
    refine le_nth_of_card_le _ (hinf x) _ _ (le_trans ?_ hcount)
    exact Finset.single_le_sum
      (f := fun x => ((Finset.range (l.count x)).filter fun j => κ.1.2 x j ≠ none).card)
      (fun _ _ => Nat.zero_le _) hx
  calc l.length = ∑ x ∈ l.toFinset, l.count x := (List.sum_toFinset_count_eq_length l).symm
    _ ≤ ∑ x ∈ l.toFinset, Nat.nth (fun j => κ.1.2 x j ≠ none) J := Finset.sum_le_sum hx
    _ ≤ ∑ x ∈ hfin.toFinset, Nat.nth (fun j => κ.1.2 x j ≠ none) J :=
      Finset.sum_le_sum_of_subset hsub

end ReleaseFin

open ReleaseFin in
theorem ReleaseFinStmt_holds : ReleaseFinStmt := by
  intro walk sub d lam r p hd hlam hr hp
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, by linarith [hp.2]⟩
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have := RunK.isProb_coin hr
  have : IsProbabilityMeasure (lawK d lam r p) := RunK.isProb_lawKV hd hlam hr
  -- the tree is finite
  obtain ⟨C, hC⟩ := sub lam hlam p hp.1 hp.2 1
  have hret : ∀ᵐ ω ∂marksLaw d lam r p, retN ω < ⊤ := by
    refine ae_lt_top measurable_retN (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (show ∫⁻ ω, retN ω ∂marksLaw d lam r p ≤ ENNReal.ofReal C from ?_))
    have := (hC d r ⊤ hd hr).2
    simp only [pow_one] at this
    exact this
  have htree : ∀ᵐ ω ∂marksLaw d lam r p,
      newCount false ⊤ ω < ⊤ ∧ jumpTotal false ⊤ ω < ⊤ := by
    filter_upwards [hret] with ω hω
    exact ⟨(newCount_le ω).trans_lt hω,
      (jumpTotal_le ω).trans_lt (ENNReal.mul_lt_top (by norm_num) hω)⟩
  -- and so is the walk
  obtain ⟨hmeas, hmap⟩ := walk d lam r p false hd hlam hr hp1
  have hseed : ∀ κ : KEnv d, seedEnv false κ = κ := fun κ => rfl
  simp only [hseed] at hmap
  set f : KEnv d → ℝ≥0∞ × ℝ≥0∞ := fun κ =>
    ((RK nbr (Finsupp.single 0 1) κ : ℝ≥0∞), (JK nbr (Finsupp.single 0 1) κ : ℝ≥0∞))
    with hf
  set g : Marks d → ℝ≥0∞ × ℝ≥0∞ := fun ω => (newCount false ⊤ ω, jumpTotal false ⊤ ω) with hg
  have hfm : Measurable f := by
    have h := hmeas (Finsupp.single 0 1)
    exact ((measurable_of_countable (fun n : ℕ∞ => (n : ℝ≥0∞))).comp h.1).prodMk
      ((measurable_of_countable (fun n : ℕ∞ => (n : ℝ≥0∞))).comp h.2)
  have hgm : AEMeasurable g (marksLaw d lam r p) := by
    have h := MeasTreeStmt_holds d false ⊤
    exact (h.1.prodMk h.2).aemeasurable
  have hS : MeasurableSet {q : ℝ≥0∞ × ℝ≥0∞ | q.1 < ⊤ ∧ q.2 < ⊤} :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_snd measurable_const)
  have hwalk : ∀ᵐ κ ∂lawK d lam r p, (f κ).1 < ⊤ ∧ (f κ).2 < ⊤ := by
    have h1 : ∀ᵐ q ∂(marksLaw d lam r p).map g, q.1 < ⊤ ∧ q.2 < ⊤ :=
      (ae_map_iff hgm hS).2 htree
    rw [← hmap] at h1
    exact (ae_map_iff hfm.aemeasurable hS).1 h1
  -- every stack has infinitely many jumps
  have hjumps : ∀ᵐ κ ∂lawK d lam r p, ∀ x, {j | κ.1.2 x j ≠ none}.Infinite := by
    have h : ∀ᵐ s ∂instrMeasure d lam, ∀ x, {j | s x j ≠ none}.Infinite :=
      ae_infinite_jumps (Nat.succ_le_of_lt hd) hlam
    have : IsProbabilityMeasure (instrMeasure d lam) := by
      unfold instrMeasure
      infer_instance
    have h1 : ∀ᵐ a ∂(Measure.infinitePi fun _ : Site d => coin r).prod (instrMeasure d lam),
        ∀ x, {j | a.2 x j ≠ none}.Infinite := Measure.quasiMeasurePreserving_snd.ae h
    exact Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [hwalk, hjumps] with κ h1 h2
  refine walkBounded κ h2 ?_ ?_
  · intro h
    have h3 := h1.1
    change ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) < ⊤ at h3
    rw [h] at h3
    exact lt_irrefl _ h3
  · intro h
    have h3 := h1.2
    change ((JK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) < ⊤ at h3
    rw [h] at h3
    exact lt_irrefl _ h3

end ArwHighDim.Seeded
