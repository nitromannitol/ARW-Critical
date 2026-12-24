/-
`CrossStep`: the first step of a walk and its first return to the starting point.
-/
import PairedD1.Parity.BranchingCut
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Algebra.Order.Sub.Prod

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ArwPaired.Parity

/-- The directions after time `k`. -/
def shiftDir (k : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun n => ω (n + k)

lemma walkPos_shiftDir (k : ℕ) (ω : ℕ → Bool) (n : ℕ) :
    walkPos (shiftDir k ω) n = walkPos ω (n + k) - walkPos ω k - 1 := by
  induction n with
  | zero => simp [walkPos]
  | succ n ih =>
    have h1 : walkPos (shiftDir k ω) (n + 1)
        = walkPos (shiftDir k ω) n + if ω (n + k) then 1 else -1 := rfl
    have h2 : walkPos ω (n + 1 + k) = walkPos ω (n + k) + if ω (n + k) then 1 else -1 := by
      rw [Nat.add_right_comm n 1 k]; rfl
    rw [h1, h2, ih]
    ring

lemma isProb_fairCoin : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance

lemma isProb_stepLaw : IsProbabilityMeasure stepLaw := by unfold stepLaw fairCoin; infer_instance

lemma measurable_shiftDir (k : ℕ) : Measurable (shiftDir k) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma map_shiftDir (k : ℕ) : stepLaw.map (shiftDir k) = stepLaw := by
  have := isProb_fairCoin
  unfold stepLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_shiftDir k) (.pi s.countable_toSet fun i _ => ht i)]
  have h : shiftDir k ⁻¹' Set.pi s t
      = Set.pi (s.map (addRightEmbedding k)) fun n => t (n - k) := by
    ext ω
    simp [shiftDir, Set.mem_pi]
  rw [h, Measure.infinitePi_pi (fun _ : ℕ => fairCoin) fun i _ => ht (i - k), Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => by simp

/-- The first `k` directions are independent of those after time `k`. -/
lemma stepLaw_inter_shiftDir (k : ℕ) {A F : Set (ℕ → Bool)}
    (hA : ∀ ω ω', (∀ n < k, ω n = ω' n) → ω ∈ A → ω' ∈ A) (hF : MeasurableSet F) :
    stepLaw (A ∩ shiftDir k ⁻¹' F) = stepLaw A * stepLaw F := by
  have := isProb_fairCoin
  have hF' : stepLaw (shiftDir k ⁻¹' F) = stepLaw F := by
    rw [← Measure.map_apply (measurable_shiftDir k) hF, map_shiftDir]
  rw [← hF']
  let m : ℕ → MeasurableSpace (ℕ → Bool) := fun i =>
    MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance
  have hle : ∀ i, m i ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) := fun i =>
    (measurable_pi_apply i).comap_le
  have hind : iIndep m stepLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun _ b => b) fun _ => measurable_id
  have h := indep_iSup_of_disjoint hle hind (S := Set.Iio k) (T := Set.Ici k)
    (Set.disjoint_left.2 fun n h1 h2 => absurd (Set.mem_Iio.1 h1) (not_lt.2 h2))
  have hcoord : ∀ (S : Set ℕ) (i : ℕ), i ∈ S →
      @Measurable _ _ (⨆ j ∈ S, m j) _ (fun ω : ℕ → Bool => ω i) := fun S i hi =>
    Measurable.of_comap_le (le_iSup₂ (f := fun j _ => m j) i hi)
  refine (Indep_iff _ _ _).1 h _ _ ?_ ?_
  · have hres : @Measurable _ _ (⨆ j ∈ Set.Iio k, m j) _ (fun (ω : ℕ → Bool) (i : Fin k) => ω i) :=
      @Measurable.of_eval (ℕ → Bool) (Fin k) (fun _ => Bool) (⨆ j ∈ Set.Iio k, m j) _ _
        fun i => hcoord _ _ i.2
    have e : A = (fun (ω : ℕ → Bool) (i : Fin k) => ω i) ⁻¹'
        ((fun (ω : ℕ → Bool) (i : Fin k) => ω i) '' A) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
      rintro ω ⟨ω', hω', he⟩
      exact hA ω' ω (fun n hn => congrFun he ⟨n, hn⟩) hω'
    rw [e]
    exact hres (Set.toFinite _).measurableSet
  · have hsh : @Measurable _ _ (⨆ j ∈ Set.Ici k, m j) _ (shiftDir k) :=
      @Measurable.of_eval (ℕ → Bool) ℕ (fun _ => Bool) (⨆ j ∈ Set.Ici k, m j) _ _
        fun n => hcoord _ _ (Nat.le_add_left k n)
    exact hsh hF

lemma stepLaw_first (b : Bool) : stepLaw {ω | ω 0 = b} = 2⁻¹ := by
  have := isProb_fairCoin
  have h : {ω : ℕ → Bool | ω 0 = b} = Set.pi ({0} : Finset ℕ) fun _ => {b} := by
    ext ω; simp
  rw [h]
  unfold stepLaw
  rw [Measure.infinitePi_pi (fun _ : ℕ => fairCoin) fun _ _ => measurableSet_singleton b,
    Finset.prod_singleton]
  simp [fairCoin]

lemma crossings_zero (r : ℕ) (ω : ℕ → Bool) (T : ℕ) : crossings r ω T 0 = 1 := by
  simp [crossings]

lemma walkPos_one (ω : ℕ → Bool) : walkPos ω 1 = if ω 0 then 0 else -2 := by
  simp only [walkPos]
  split_ifs <;> rfl

lemma exits_one {r : ℕ} {ω : ℕ → Bool} (h : ω 0 = true) : ExitsRightAt (r + 1) ω 1 := by
  refine ⟨by rw [walkPos_one, ite_eq_left h], fun n hn => ?_⟩
  obtain rfl : n = 0 := by omega
  simp only [walkPos]
  omega

lemma crossings_one {r : ℕ} {ω : ℕ → Bool} (h : ω 0 = true) :
    crossings (r + 1) ω 1 = Fin.cons 1 0 := by
  funext j
  cases j using Fin.cases with
  | zero => simp [crossings_zero]
  | succ i => simp [crossings, Finset.filter_singleton, h]

/-- A first excursion to the left followed by a walk from the start. -/
lemma glue {r S T : ℕ} {ω : ℕ → Bool} (h0 : ω 0 = false)
    (h1 : ExitsRightAt r (shiftDir 1 ω) S) (h2 : ExitsRightAt (r + 1) (shiftDir (S + 1) ω) T) :
    ExitsRightAt (r + 1) ω (S + 1 + T) ∧
      crossings (r + 1) ω (S + 1 + T) = Fin.cons 1
        (crossings r (shiftDir 1 ω) S + Fin.tail (crossings (r + 1) (shiftDir (S + 1) ω) T)) := by
  have hw1 : walkPos ω 1 = -2 := by rw [walkPos_one, h0]; rfl
  have hs1 : ∀ n, walkPos ω (n + 1) = walkPos (shiftDir 1 ω) n - 1 := fun n => by
    rw [walkPos_shiftDir, hw1]; omega
  have hS : walkPos ω (S + 1) = -1 := by rw [hs1, h1.1]; rfl
  have hs2 : ∀ n, walkPos ω (S + 1 + n) = walkPos (shiftDir (S + 1) ω) n := fun n => by
    rw [walkPos_shiftDir, hS, Nat.add_comm n]; omega
  refine ⟨⟨by rw [hs2, h2.1], fun n hn => ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge n (S + 1) with h | h
    · cases n with
      | zero => simp only [walkPos]; omega
      | succ n =>
        have := h1.2 n (by omega)
        rw [hs1]; push_cast; omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hs2]
      exact h2.2 k (by omega)
  · funext j
    cases j using Fin.cases with
    | zero => simp [crossings_zero]
    | succ i =>
      rw [Fin.cons_succ, Pi.add_apply]
      simp only [Fin.tail]
      have hcount : ∀ (R : ℕ) (k : Fin (R + 1)), (k : ℕ) ≠ 0 → ∀ (η : ℕ → Bool) (U : ℕ),
          crossings R η U k = ∑ n ∈ Finset.range U,
            if walkPos η n = -((k : ℕ) : ℤ) ∧ η n = false then 1 else 0 := by
        intro R k hk η U
        rw [crossings, ite_eq_right hk, Finset.card_filter]
      have hi : (i.succ : ℕ) ≠ 0 := by simp
      rw [hcount _ _ hi ω, hcount _ _ hi (shiftDir (S + 1) ω), Finset.sum_range_add,
        Finset.sum_range_succ']
      have hmid : (∑ n ∈ Finset.range S,
            if walkPos ω (n + 1) = -((i.succ : ℕ) : ℤ) ∧ ω (n + 1) = false then 1 else 0)
          + (if walkPos ω 0 = -((i.succ : ℕ) : ℤ) ∧ ω 0 = false then 1 else 0)
          = crossings r (shiftDir 1 ω) S i := by
        have h00 : walkPos ω 0 = -1 := rfl
        by_cases hi0 : (i : ℕ) = 0
        · have hz : (∑ n ∈ Finset.range S,
              if walkPos ω (n + 1) = -((i.succ : ℕ) : ℤ) ∧ ω (n + 1) = false then 1 else 0)
              = 0 := by
            refine Finset.sum_eq_zero fun n hn => ite_eq_right fun h => ?_
            have := h1.2 n (Finset.mem_range.1 hn)
            rw [hs1, Fin.val_succ, hi0] at h
            omega
          rw [hz, h00, ite_eq_left ⟨by rw [Fin.val_succ, hi0]; rfl, h0⟩, crossings, ite_eq_left hi0]
        · have hn0 : ¬ (walkPos ω 0 = -((i.succ : ℕ) : ℤ) ∧ ω 0 = false) := by
            rintro ⟨h, -⟩
            rw [h00, Fin.val_succ] at h
            omega
          rw [ite_eq_right hn0, add_zero, hcount _ _ hi0]
          refine Finset.sum_congr rfl fun n _ => if_congr (and_congr ?_ Iff.rfl) rfl rfl
          rw [hs1, Fin.val_succ]
          push_cast
          omega
      rw [hmid]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hs2, show ω (S + 1 + n) = shiftDir (S + 1) ω n by rw [shiftDir, Nat.add_comm]]

/-- A walk whose first jump is to the left returns to the start before it leaves on the right. -/
lemma split {r T : ℕ} {ω : ℕ → Bool} (h0 : ω 0 = false) (h : ExitsRightAt (r + 1) ω T) :
    ∃ S U, T = S + 1 + U ∧ ExitsRightAt r (shiftDir 1 ω) S ∧
      ExitsRightAt (r + 1) (shiftDir (S + 1) ω) U := by
  classical
  have hw1 : walkPos ω 1 = -2 := by rw [walkPos_one, h0]; rfl
  have hT0 : T ≠ 0 := fun hT => by
    have := h.1
    rw [hT] at this
    exact absurd this (by simp [walkPos])
  have hex : ∃ n, 1 ≤ n ∧ -1 ≤ walkPos ω n :=
    ⟨T, Nat.one_le_iff_ne_zero.2 hT0, by rw [h.1]; omega⟩
  set m := Nat.find hex with hm
  have hm1 := Nat.find_spec hex
  rw [← hm] at hm1
  have hmT : m ≤ T := Nat.find_min' hex ⟨Nat.one_le_iff_ne_zero.2 hT0, by rw [h.1]; omega⟩
  have hm2 : 2 ≤ m := by
    by_contra hc
    have : m = 1 := by omega
    rw [this, hw1] at hm1
    omega
  have hbelow : ∀ n, 1 ≤ n → n < m → walkPos ω n < -1 := fun n hn hnm => by
    have := Nat.find_min hex (hm ▸ hnm)
    omega
  have hwm : walkPos ω m = -1 := by
    have h1 := hbelow (m - 1) (by omega) (by omega)
    have h2 : walkPos ω m ≤ walkPos ω (m - 1) + 1 := by
      conv_lhs => rw [show m = m - 1 + 1 by omega]
      simp only [walkPos]
      split_ifs <;> omega
    omega
  have hlt : m < T := lt_of_le_of_ne hmT fun he => by
    rw [he, h.1] at hwm
    omega
  have hs1 : ∀ n, walkPos (shiftDir 1 ω) n = walkPos ω (n + 1) + 1 := fun n => by
    rw [walkPos_shiftDir, hw1]; omega
  have hmS : m - 1 + 1 = m := by omega
  refine ⟨m - 1, T - m, by omega, ⟨?_, fun n hn => ?_⟩, ?_⟩
  · rw [hs1, hmS, hwm]; rfl
  · have h1 := hbelow (n + 1) (by omega) (by omega)
    have h2 := h.2 (n + 1) (by omega)
    rw [hs1]
    push_cast at h2
    omega
  · rw [hmS]
    have hs2 : ∀ n, walkPos (shiftDir m ω) n = walkPos ω (n + m) := fun n => by
      rw [walkPos_shiftDir, hwm]; omega
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hs2, show T - m + m = T by omega, h.1]
    · rw [hs2]
      exact h.2 (n + m) (by omega)

theorem CrossStep_holds : CrossStep := by
  intro r x
  have := isProb_stepLaw
  split_ifs with hx htail
  rotate_right
  · have he : CrossEvent (r + 1) x = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨T, -, hc⟩ := hω
      exact hx (hc ▸ crossings_zero _ _ _)
    rw [crossLaw, he, measure_empty]
  all_goals
    have hsplit : stepLaw (CrossEvent (r + 1) x)
        = stepLaw (CrossEvent (r + 1) x ∩ {ω | ω 0 = true})
          + stepLaw (CrossEvent (r + 1) x ∩ {ω | ω 0 = false}) := by
      have hm : MeasurableSet {ω : ℕ → Bool | ω 0 = true} :=
        measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
      have he : {ω : ℕ → Bool | ω 0 = false} = {ω : ℕ → Bool | ω 0 = true}ᶜ := by
        ext ω; simp
      rw [he, ← Set.sdiff_eq, measure_inter_add_sdiff _ hm]
    let B : (Fin (r + 1) → ℕ) → ℕ → Set (ℕ → Bool) := fun y S =>
      {ω | ω 0 = false ∧ ExitsRightAt r (shiftDir 1 ω) S ∧ crossings r (shiftDir 1 ω) S = y}
    let C : (Fin (r + 1) → ℕ) → ℕ → Set (ℕ → Bool) := fun y S =>
      if y ≤ Fin.tail x then
        B y S ∩ shiftDir (S + 1) ⁻¹' CrossEvent (r + 1) (Fin.cons 1 (Fin.tail x - y)) else ∅
    have hBdep : ∀ y S ω ω', (∀ n < S + 1, ω n = ω' n) → ω ∈ B y S → ω' ∈ B y S := by
      intro y S ω ω' he hω
      have hsh : ∀ n < S, shiftDir 1 ω n = shiftDir 1 ω' n := fun n hn => he _ (by omega)
      exact ⟨(he 0 (by omega)).symm.trans hω.1, exitsRightAt_congr hsh hω.2.1,
        (crossings_congr hsh).symm.trans hω.2.2⟩
    have hBm : ∀ y S, MeasurableSet (B y S) := fun y S => measurableSet_of_dep _ (hBdep y S)
    have hCm : ∀ y S, MeasurableSet (C y S) := fun y S => by
      simp only [C]
      split_ifs
      · exact (hBm y S).inter (measurable_shiftDir _ (measurableSet_crossEvent _ _))
      · exact MeasurableSet.empty
    have hfalse : CrossEvent (r + 1) x ∩ {ω | ω 0 = false} = ⋃ y, ⋃ S, C y S := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨T, hT, hc⟩, h0⟩
        obtain ⟨S, U, rfl, h1, h2⟩ := split h0 hT
        have hg := (glue h0 h1 h2).2
        rw [hc] at hg
        set y := crossings r (shiftDir 1 ω) S with hy
        set c := crossings (r + 1) (shiftDir (S + 1) ω) U with hcdef
        have htl : Fin.tail x = y + Fin.tail c := by rw [hg, Fin.tail_cons]
        have hle : y ≤ Fin.tail x := htl ▸ le_self_add
        refine ⟨y, S, ?_⟩
        simp only [C, ite_eq_left hle]
        refine ⟨⟨h0, h1, hy.symm⟩, U, h2, ?_⟩
        rw [← hcdef, htl, add_tsub_cancel_left]
        conv_lhs => rw [← Fin.cons_self_tail c]
        rw [hcdef, crossings_zero]
      · rintro ⟨y, S, hC⟩
        by_cases hle : y ≤ Fin.tail x
        · simp only [C, ite_eq_left hle] at hC
          obtain ⟨⟨h0, h1, hy⟩, U, h2, hc⟩ := hC
          have hg := glue h0 h1 h2
          refine ⟨⟨_, hg.1, ?_⟩, h0⟩
          rw [hg.2, hy, hc, Fin.tail_cons, add_tsub_cancel_of_le hle]
          have := Fin.cons_self_tail x
          rwa [hx] at this
        · simp [C, ite_eq_right hle] at hC
    have huniq : ∀ {y y' S S' ω}, ω ∈ C y S → ω ∈ C y' S' → y = y' ∧ S = S' := by
      intro y y' S S' ω h h'
      simp only [C] at h h'
      split_ifs at h h' with a b
      · obtain ⟨⟨-, h1, hy⟩, -⟩ := h
        obtain ⟨⟨-, h1', hy'⟩, -⟩ := h'
        obtain rfl := exitsRightAt_unique h1 h1'
        exact ⟨hy.symm.trans hy', rfl⟩
      all_goals first | exact absurd h (Set.notMem_empty _) | exact absurd h' (Set.notMem_empty _)
    have hterm : ∀ y, stepLaw (⋃ S, C y S) = 2⁻¹ * (if y ≤ Fin.tail x then
        crossLaw r y * crossLaw (r + 1) (Fin.cons 1 (Fin.tail x - y)) else 0) := by
      intro y
      split_ifs with hle
      swap
      · simp [C, ite_eq_right hle]
      have hB1 : ∀ S, stepLaw (B y S)
          = 2⁻¹ * stepLaw {ω | ExitsRightAt r ω S ∧ crossings r ω S = y} := by
        intro S
        have he : B y S = {ω | ω 0 = false} ∩
            shiftDir 1 ⁻¹' {ω | ExitsRightAt r ω S ∧ crossings r ω S = y} := by
          ext ω; simp [B]
        rw [he, stepLaw_inter_shiftDir 1, stepLaw_first]
        · intro ω ω' h hω
          exact (h 0 (by omega)).symm.trans hω
        · exact measurableSet_of_dep S fun ω ω' h hω =>
            ⟨exitsRightAt_congr h hω.1, (crossings_congr h).symm.trans hω.2⟩
      have hsum : ∑' S, stepLaw {ω | ExitsRightAt r ω S ∧ crossings r ω S = y} = crossLaw r y := by
        rw [← measure_iUnion]
        · refine congrArg _ (Set.ext fun ω => ?_)
          simp [CrossEvent]
        · intro S S' hne
          refine Set.disjoint_left.2 fun ω h h' => hne (exitsRightAt_unique h.1 h'.1)
        · exact fun S => measurableSet_of_dep S fun ω ω' h hω =>
            ⟨exitsRightAt_congr h hω.1, (crossings_congr h).symm.trans hω.2⟩
      have hC1 : ∀ S, stepLaw (C y S) = 2⁻¹ * stepLaw {ω | ExitsRightAt r ω S ∧ crossings r ω S = y}
          * crossLaw (r + 1) (Fin.cons 1 (Fin.tail x - y)) := by
        intro S
        simp only [C, ite_eq_left hle]
        rw [stepLaw_inter_shiftDir (S + 1) (hBdep y S) (measurableSet_crossEvent _ _), hB1,
          crossLaw]
      rw [measure_iUnion (fun S S' hne => Set.disjoint_left.2 fun ω h h' => hne (huniq h h').2)
        (hCm y), tsum_congr hC1, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hsum, mul_assoc]
    have hF : stepLaw (CrossEvent (r + 1) x ∩ {ω | ω 0 = false})
        = 2⁻¹ * ∑' y : Fin (r + 1) → ℕ, if y ≤ Fin.tail x then
            crossLaw r y * crossLaw (r + 1) (Fin.cons 1 (Fin.tail x - y)) else 0 := by
      rw [hfalse, measure_iUnion, tsum_congr hterm, ENNReal.tsum_mul_left]
      · intro y y' hne
        refine Set.disjoint_left.2 fun ω h h' => ?_
        obtain ⟨S, hS⟩ := Set.mem_iUnion.1 h
        obtain ⟨S', hS'⟩ := Set.mem_iUnion.1 h'
        exact hne (huniq hS hS').1
      · exact fun y => MeasurableSet.iUnion (hCm y)
    have htrue : CrossEvent (r + 1) x ∩ {ω | ω 0 = true}
        = if Fin.tail x = 0 then {ω | ω 0 = true} else ∅ := by
      have key : ∀ ω : ℕ → Bool, ω 0 = true → (ω ∈ CrossEvent (r + 1) x ↔ Fin.tail x = 0) := by
        intro ω h0
        have hx' : x = Fin.cons 1 (Fin.tail x) := by
          conv_lhs => rw [← Fin.cons_self_tail x]
          rw [hx]
        constructor
        · rintro ⟨T, hT, hc⟩
          obtain rfl := exitsRightAt_unique hT (exits_one (r := r) h0)
          rw [← hc, crossings_one h0, Fin.tail_cons]
        · intro ht
          exact ⟨1, exits_one h0, by rw [crossings_one h0, hx', ht]⟩
      by_cases ht : Fin.tail x = 0
      · rw [ite_eq_left ht]
        ext ω
        exact ⟨fun h => h.2, fun h => ⟨(key ω h).2 ht, h⟩⟩
      · rw [ite_eq_right ht]
        exact Set.eq_empty_of_forall_notMem fun ω h => ht ((key ω h.2).1 h.1)
    rw [crossLaw, hsplit, hF, htrue]
  · rw [ite_eq_left htail, stepLaw_first, mul_one]
  · rw [ite_eq_right htail, measure_empty, mul_zero]

end ArwPaired.Parity

#print axioms ArwPaired.Parity.CrossStep_holds
