/-
A lower bound for the range which does not depend on the density: the particle follows a path
whose steps all go in positive directions, with probability at least `(u / 2)^n`.
-/
import Threshold.RunFacts
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold.Path

variable {d n : ℕ}

/-! ### A self-avoiding path -/

/-- The site after `k` steps in the positive directions `w`. -/
private def site (w : Fin n → Fin d) (k : ℕ) : Site d :=
  fun i => ((Finset.univ.filter fun j : Fin n => (j : ℕ) < k ∧ w j = i).card : ℤ)

/-- The instructions which lead the particle along the path. -/
private def Follows (w : Fin n → Fin d) (ins : Site d → ℕ → Instr d) : Prop :=
  ∀ k : Fin n, ins (site w k) 0 = some (w k, true)

private lemma sum_site (w : Fin n → Fin d) {k : ℕ} (hk : k ≤ n) : ∑ i, site w k i = k := by
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) < k).card = k := by
    rw [Fin.card_filter_val_lt, min_eq_right hk]
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := w)
    fun _ _ => Finset.mem_univ _] at h
  simp only [Finset.filter_filter] at h
  unfold site
  exact_mod_cast h

private lemma site_ne (w : Fin n → Fin d) {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) (h : j ≠ k) :
    site w j ≠ site w k := fun e => by
  have := congrArg (fun x : Site d => ∑ i, x i) e
  simp only [sum_site w hj, sum_site w hk, Nat.cast_inj] at this
  exact h this

private lemma site_succ (w : Fin n → Fin d) (k : Fin n) :
    site w (k + 1) = nbr (site w k) (w k, true) := by
  funext i
  have e : (Finset.univ.filter fun j : Fin n => (j : ℕ) < k + 1 ∧ w j = i)
      = (Finset.univ.filter fun j : Fin n => (j : ℕ) < k ∧ w j = i)
        ∪ (if w k = i then {k} else ∅) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.lt_succ_iff_lt_or_eq, Fin.val_inj]
    split_ifs with h
    · rw [Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        exacts [Or.inl ⟨h1, h2⟩, Or.inr h1]
      · rintro (⟨h1, h2⟩ | rfl)
        exacts [⟨Or.inl h1, h2⟩, ⟨Or.inr rfl, h⟩]
    · simp only [Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨h1 | rfl, h2⟩
        exacts [⟨h1, h2⟩, absurd h2 h]
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inl h1, h2⟩
  have hd : Disjoint (Finset.univ.filter fun j : Fin n => (j : ℕ) < k ∧ w j = i)
      (if w k = i then {k} else ∅) := by
    split_ifs
    · rw [Finset.disjoint_singleton_right]
      simp
    · exact Finset.disjoint_empty_right _
  unfold site nbr
  rw [e, Finset.card_union_of_disjoint hd]
  by_cases h : i = w k
  · subst h
    simp
  · rw [Function.update_of_ne h, ite_eq_right (Ne.symm h)]
    simp

private lemma le_range (ω : Env d) (w : Fin n → Fin d) (h : Follows w ω.2) :
    (n : ℕ∞) ≤ R ω := by
  have key : ∀ k, k ≤ n → Legal ω ((List.range k).map (site w)) ∧
      0 < actives ((runList ω ((List.range k).map (site w))).1 (site w k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : site w 0 = 0 := by
        funext i
        simp [site]
      refine ⟨fun j hj => by simp at hj, ?_⟩
      simp [h0, initState, actives]
    | succ k ih =>
      intro hk
      obtain ⟨hl, ha⟩ := ih (by omega)
      rw [List.range_succ, List.map_append, List.map_singleton]
      refine ⟨?_, ?_⟩
      · rw [legal_iff_legalFor, legalFor_snoc]
        exact ⟨legal_iff_legalFor.1 hl, by exact_mod_cast ha⟩
      have hc : ((List.range k).map (site w)).count (site w k) = 0 := by
        rw [List.count_eq_zero, List.mem_map]
        rintro ⟨j, hj, e⟩
        rw [List.mem_range] at hj
        exact site_ne w (by omega) (by omega) hj.ne e
      have hstep : site w (k + 1) = nbr (site w k) (w ⟨k, hk⟩, true) := site_succ w ⟨k, hk⟩
      have hins : ω.2 (site w k) 0 = some (w ⟨k, hk⟩, true) := h ⟨k, hk⟩
      rw [runList_snoc_fst, hc, hins, hstep]
      simp only [useInstr, Function.update_self]
      generalize Function.update _ (site w k) _ (nbr (site w k) (w ⟨k, hk⟩, true)) = o
      cases o <;> simp [arrive, actives]
  have hsub : ((Finset.range n).image (site w) : Set (Site d)) ⊆ Visited ω := by
    intro x hx
    rw [Finset.coe_image, Set.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨_, key k (Finset.mem_range.1 hk).le⟩
  have hcard : ((Finset.range n).image (site w)).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j hj k hk e
    rw [Finset.coe_range, Set.mem_Iio] at hj hk
    exact by_contra fun hne => site_ne w hj.le hk.le hne e
  have := Set.encard_le_encard hsub
  rwa [Set.encard_coe_eq_coe_finsetCard, hcard] at this

private lemma follows_unique (ins : Site d → ℕ → Instr d) (w w' : Fin n → Fin d)
    (h : Follows w ins) (h' : Follows w' ins) : w = w' := by
  have key : ∀ k (hk : k < n), w ⟨k, hk⟩ = w' ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have e : site w k = site w' k := by
        funext i
        unfold site
        congr 2
        refine Finset.filter_congr fun j _ => and_congr_right fun hj => ?_
        rw [ih j hj j.2]
      have h1 := h ⟨k, hk⟩
      rw [e, h' ⟨k, hk⟩] at h1
      exact (congrArg Prod.fst (Option.some.inj h1)).symm
  exact funext fun k => key k k.2

private lemma follows_law (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (w : Fin n → Fin d) :
    MeasurableSet {ins | Follows w ins} ∧
      stacksLaw d lam {ins | Follows w ins} = ENNReal.ofReal (uOf lam / (2 * d)) ^ n := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set idx : Site d → ℕ := fun z => (∑ i, z i).toNat with hidx
  have hi : ∀ k : Fin n, idx (site w k) = k := fun k => by
    rw [hidx]
    simp only [sum_site w k.2.le, Int.toNat_natCast]
  set S := Finset.univ.image fun k : Fin n => site w k with hS
  set T : Site d → Set (ℕ → Instr d) :=
    fun z => {f | ∀ h : idx z < n, f 0 = some (w ⟨idx z, h⟩, true)} with hT
  have hT0 : ∀ k : Fin n, T (site w k) = (fun f => f 0) ⁻¹' {some (w k, true)} := by
    intro k
    ext f
    simp only [hT, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hf
      have := hf (by rw [hi]; exact k.2)
      simpa only [hi, Fin.eta] using this
    · intro hf _
      simpa only [hi, Fin.eta] using hf
  have e : {ins : Site d → ℕ → Instr d | Follows w ins} = Set.pi S T := by
    ext ins
    simp only [Set.mem_ofPred_eq, Set.mem_pi, hS, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.forall_mem_range, hT0, Set.mem_preimage, Set.mem_singleton_iff]
    rfl
  have hm : ∀ z ∈ S, MeasurableSet (T z) := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    rw [hT0]
    exact measurable_pi_apply 0 (MeasurableSet.singleton _)
  rw [e]
  refine ⟨MeasurableSet.pi S.countable_toSet hm, ?_⟩
  unfold stacksLaw
  rw [Measure.infinitePi_pi _ hm, hS, Finset.prod_image]
  · have h1 : ∀ k : Fin n, (Measure.infinitePi fun _ : ℕ => instrLaw d lam) (T (site w k))
        = ENNReal.ofReal (uOf lam / (2 * d)) := by
      intro k
      rw [hT0, ← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton _),
        Measure.infinitePi_map_eval]
      have hu : uOf lam / (2 * d) = 1 / ((1 + lam) * (2 * d)) := by
        have : 1 + lam ≠ 0 := by positivity
        rw [uOf, sOf]
        field_simp
        ring
      have hz : (none : Instr d) ∉ ({some (w k, true)} : Set (Instr d)) := by simp
      rw [hu, instrLaw, Measure.add_apply, Measure.finsetSum_apply,
        Finset.sum_eq_single (w k, true)]
      · simp [hz]
      · intro p _ hp
        simp [hp]
      · simp
    simp [h1]
  · intro j _ k _ h
    exact Fin.val_injective (by rw [← hi j, ← hi k]; exact congrArg idx h)

/-- The range is at least `n` with probability at least `(u / 2)^n`. -/
lemma path_prob (lam ρ : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (hP : IsProbabilityMeasure (law d lam ρ)) (n : ℕ) :
    (uOf lam / 2) ^ n ≤ Pr d lam ρ {ω | (n : ℕ∞) ≤ R ω} := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hst : IsProbabilityMeasure (stacksLaw d lam) := by
    unfold stacksLaw
    infer_instance
  set A : Measure (Site d → Bool) := Measure.infinitePi fun _ : Site d => coin ρ with hA
  have hlaw : law d lam ρ = A.prod (stacksLaw d lam) := rfl
  have hA1 : A Set.univ = 1 := by
    have h := hP.measure_univ
    rwa [hlaw, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := stacksLaw d lam),
      mul_one] at h
  have hu : 0 ≤ uOf lam := by
    have : uOf lam = 1 / (1 + lam) := by
      have : 1 + lam ≠ 0 := by positivity
      rw [uOf, sOf]
      field_simp
      ring
    rw [this]
    positivity
  have hE : ∀ w : Fin n → Fin d,
      (law d lam ρ).real (Prod.snd ⁻¹' {ins | Follows w ins}) = (uOf lam / (2 * d)) ^ n := by
    intro w
    have e : (Prod.snd ⁻¹' {ins | Follows w ins} : Set (Env d))
        = Set.univ ×ˢ {ins | Follows w ins} := by
      ext ω
      simp
    rw [measureReal_def, e, hlaw, Measure.prod_prod, hA1, one_mul, (follows_law lam hd hlam w).2,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  have hsum := measureReal_biUnion_finset (μ := law d lam ρ) (s := Finset.univ)
    (f := fun w : Fin n → Fin d => Prod.snd ⁻¹' {ins | Follows w ins})
    (fun w _ w' _ hne => Set.disjoint_left.2 fun ω h h' =>
      hne (follows_unique ω.2 w w' h h'))
    (fun w _ => measurable_snd (follows_law lam hd hlam w).1)
  have hval : ∑ w : Fin n → Fin d, (law d lam ρ).real (Prod.snd ⁻¹' {ins | Follows w ins})
      = (uOf lam / 2) ^ n := by
    have hd0 : (d : ℝ) ≠ 0 := by
      have : 0 < d := hd
      positivity
    simp only [hE, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
    congr 1
    field_simp
  rw [← hval, ← hsum]
  exact measureReal_mono (Set.iUnion₂_subset fun w _ ω h => le_range ω w h)

end ArwThreshold.Path
