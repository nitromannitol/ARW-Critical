/-
A return which is not a two-step one costs `O(1/D²)`.

The releases are reduced to a walk from the state reached, on fresh stacks
(`Proofs/Shared/RetReduce`). Read the walk from a state with `v` held on its tree and take the
first live vertex after the root which is at the starting position. Either its generation is at
least four, or it is two. In the second case the walk comes back through the one neighbour at the
position of its parent, unless the sibling of the parent made the same step.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.InitLaw
import HighDimSeeded.Proofs.Shared.RetReduce
import HighDimSeeded.Proofs.Shared.RunK
import ArwPoint.CapStab

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace NonTwo

variable {d : ℕ}

/-- The unit steps. -/
private abbrev units (d : ℕ) : Set (Site d) := Set.range (nbr (0 : Site d))

private lemma add_nbr_zero (v : Site d) (e : Fin d × Bool) : v + nbr 0 e = nbr v e := by
  funext i
  unfold nbr
  by_cases h : i = e.1
  · subst h
    simp
  · simp [h]

private lemma parity_unit {x : Site d} (hx : x ∈ units d) : ((∑ i, x i : ℤ) : ZMod 2) = 1 := by
  obtain ⟨⟨j, b⟩, rfl⟩ := hx
  rw [Init.nbr_zero, Fintype.sum_pi_single']
  cases b
  · simp only [Bool.false_eq_true, ite_eq_right, not_false_eq_true]
    decide
  · simp

private lemma gen_succ (k : ℕ) : gen (k + 1) = gen (parent (k + 1)) + 1 := by
  unfold gen parent
  have h : (k + 1 - 1) / 2 + 1 = (k + 1 + 1) / 2 := by omega
  rw [h]
  conv_lhs => rw [Nat.log2_def]
  rw [ite_eq_left (by omega)]

/-- With unit steps the parity of a position is that of the generation. -/
private lemma parity_pos (ω : Marks d) (hω : ∀ k, (ω k).1 ∈ units d) :
    ∀ k, ((∑ i, pos ω k i : ℤ) : ZMod 2) = (gen k : ZMod 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [pos, gen, Nat.log2_def]
    | succ k =>
      have h := ih (parent (k + 1)) (by unfold parent; omega)
      rw [pos, gen_succ]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Int.cast_add, Nat.cast_add,
        Nat.cast_one]
      rw [← parity_unit (hω (k + 1)), ← h, Int.cast_sum]

private lemma gen_eq_iff (k n : ℕ) : gen k = n ↔ 2 ^ n ≤ k + 1 ∧ k + 1 < 2 ^ (n + 1) := by
  unfold gen
  rw [Nat.log2_eq_log_two, Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)]

private lemma retFrom_mono {η : Site d → Option ℕ}
    {ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)} {v : Site d} {S T : Set (Site d)}
    (h : S ⊆ T) (hS : RetFrom η ξ v S) : RetFrom η ξ v T := by
  obtain ⟨l, hl, h1, h2⟩ := hS
  exact ⟨l, fun x hx => h (hl x hx), h1, h2⟩

/-- The sibling of the parent of `k` steps as the parent does, and `k` steps back. -/
private def Twin (d k : ℕ) : Set (ℕ → Site d × Bool) :=
  {σ | (σ (3 - parent k)).1 = (σ (parent k)).1 ∧ (σ k).1 = -(σ (parent k)).1}

private def BadSteps (d : ℕ) : Set (ℕ → Site d × Bool) :=
  {σ | ∃ k, (σ k).1 ∉ units d} ∪ ⋃ k ∈ Finset.Icc 3 6, Twin d k

/-- A first return which is not through one neighbour is long, or shows in the steps. -/
private lemma dichotomy (seen : ReturnSeenGoal) (via : ReturnViaGoal) (hd : 0 < d)
    (v : Site d) (η : Site d → Option ℕ) (hη : HeldState v η)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (ω' : Marks d)
    (hξ : ∀ x, {i | ξ.1 x i ≠ none}.Infinite) (hret : RetFrom η ξ v Set.univ)
    (hno : ¬∃ e : Fin d × Bool, RetFrom η ξ v {nbr v e}) :
    (∃ k, 2 * 2 ≤ gen k ∧ Alive false ⊤ (walkMarks false (envFrom η v ξ) ω') k ∧
        pos (walkMarks false (envFrom η v ξ) ω') k = 0) ∨
      skel (walkMarks false (envFrom η v ξ) ω') ∈ BadSteps d := by
  classical
  have hex := seen d v η ξ ω' hd hη hξ Set.univ hret
  have hvia := via d v η ξ ω' hd hη hξ
  simp only at hvia
  set ω := walkMarks false (envFrom η v ξ) ω' with hω
  by_cases hu : ∀ k, (ω k).1 ∈ units d
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 hu
    exact Or.inr (Or.inl ⟨k, hk⟩)
  obtain ⟨hk0, hka, hkp⟩ := Nat.find_spec hex
  set k := Nat.find hex with hk
  have hmin : ∀ j < k, j ≠ 0 → Alive false ⊤ ω j → pos ω j ≠ 0 :=
    fun j hj h0 ha hp => Nat.find_min hex hj ⟨h0, ha, hp⟩
  by_cases hlong : 2 * 2 ≤ gen k
  · exact Or.inl ⟨k, hlong, hka, hkp⟩
  have heven : (gen k : ZMod 2) = 0 := by
    rw [← parity_pos ω hu k, hkp]
    simp
  have h2 : gen k = 2 := by
    have h1 : gen k ≠ 0 := by
      intro h
      have := (gen_eq_iff k 0).1 h
      simp at this
      omega
    have h3 : gen k ≠ 1 := by
      intro h
      rw [h, Nat.cast_one] at heven
      exact one_ne_zero heven
    have h4 : gen k ≠ 3 := by
      intro h
      rw [h] at heven
      exact absurd heven (by decide)
    omega
  have hk36 : 3 ≤ k ∧ k ≤ 6 := by
    have := (gen_eq_iff k 2).1 h2
    omega
  obtain ⟨a, ha⟩ : ∃ a, a = parent k := ⟨_, rfl⟩
  have ha12 : a = 1 ∨ a = 2 := by
    unfold parent at ha
    omega
  have hpa : parent a = 0 := by
    unfold parent
    omega
  have hga : gen a = 1 := (gen_eq_iff a 1).2 (by omega)
  have hg0 : gen 0 = 0 := (gen_eq_iff 0 0).2 (by omega)
  have hposa : pos ω a = (ω a).1 := by
    obtain h | h := ha12
    · rw [h, pos, show parent (0 + 1) = 0 from rfl, pos, zero_add]
    · rw [h, pos, show parent (1 + 1) = 0 from rfl, pos, zero_add]
  have hposk : pos ω k = (ω a).1 + (ω k).1 := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [← hposa, ha, hm, pos]
  have hback : (ω k).1 = -(ω a).1 := by
    rw [hposk] at hkp
    exact eq_neg_of_add_eq_zero_right hkp
  refine Or.inr (Or.inr ?_)
  refine Set.mem_iUnion₂.2 ⟨k, Finset.mem_Icc.2 hk36, ?_⟩
  unfold Twin
  rw [← ha]
  refine ⟨?_, hback⟩
  by_contra hsib
  change (ω (3 - a)).1 ≠ (ω a).1 at hsib
  have hbelow0 : Below 0 k := by
    refine ⟨by omega, ?_⟩
    rw [hg0, h2]
    change parent (parent k) = 0
    rw [← ha, hpa]
  have hbelowa : Below a k := by
    refine ⟨by omega, ?_⟩
    rw [hga, h2]
    exact ha.symm
  have hR := hvia k hk0 hka hkp (by
    intro i j hi hik hj hja hpos
    have hi' : i = 0 ∨ i = a := by
      obtain ⟨hle, hit⟩ := hi
      rw [h2] at hle hit
      obtain h | h | h : gen i = 0 ∨ gen i = 1 ∨ gen i = 2 := by omega
      · left
        rw [h] at hit
        change parent (parent k) = i at hit
        rw [← hit, ← ha, hpa]
      · right
        rw [h] at hit
        change parent k = i at hit
        rw [← hit, ha]
      · rw [h] at hit
        exact absurd hit.symm hik
    obtain h0 | h0 := hi'
    · rw [h0] at hpos
      by_cases hj0 : j = 0
      · rwa [hj0]
      · rw [show pos ω 0 = 0 by rw [pos]] at hpos
        exact absurd hpos (hmin j hj hj0 hja)
    · rw [h0] at hpos
      have hodd : (gen j : ZMod 2) = 1 := by
        rw [← parity_pos ω hu j, hpos, hposa, parity_unit (hu _)]
      have hj2 : gen j ≤ 2 := by
        have : gen j < 3 := by
          by_contra h
          have := (gen_eq_iff j (gen j)).1 rfl
          have h8 : 2 ^ 3 ≤ 2 ^ gen j := Nat.pow_le_pow_right two_pos (by omega)
          omega
        omega
      have hj1 : gen j = 1 := by
        obtain h | h | h : gen j = 0 ∨ gen j = 1 ∨ gen j = 2 := by omega
        · rw [h, Nat.cast_zero] at hodd
          exact absurd hodd zero_ne_one
        · exact h
        · rw [h] at hodd
          exact absurd hodd (by decide)
      have hj12 := (gen_eq_iff j 1).1 hj1
      obtain h | h : j = a ∨ j = 3 - a := by omega
      · rwa [h]
      · have hposj : pos ω j = (ω j).1 := by
          obtain h' | h' : j = 1 ∨ j = 2 := by omega
          · rw [h', pos, show parent (0 + 1) = 0 from rfl, pos, zero_add]
          · rw [h', pos, show parent (1 + 1) = 0 from rfl, pos, zero_add]
        rw [hposj, hposa, h] at hpos
        exact absurd hpos hsib)
  obtain ⟨e, he⟩ := hu a
  refine hno ⟨e, retFrom_mono ?_ hR⟩
  rintro x ⟨i, ⟨hi, hik, hi0⟩, rfl⟩
  have : i = a := by
    obtain ⟨hle, hit⟩ := hi
    rw [h2] at hle hit
    obtain h | h | h : gen i = 0 ∨ gen i = 1 ∨ gen i = 2 := by omega
    · have := (gen_eq_iff i 0).1 h
      simp at this
      omega
    · rw [h] at hit
      change parent k = i at hit
      rw [← hit, ha]
    · rw [h] at hit
      exact absurd hit.symm hik
  change v + pos ω i = nbr v e
  rw [this, hposa, ← he, add_nbr_zero]

private lemma measurable_skel : Measurable (skel (d := d)) :=
  Measurable.of_eval fun k =>
    ((measurable_pi_apply k).fst).prodMk (measurable_pi_apply k).snd.snd.snd

private lemma measurableSet_badSteps : MeasurableSet (BadSteps d) := by
  have h1 : ∀ k, Measurable fun σ : ℕ → Site d × Bool => (σ k).1 :=
    fun k => (measurable_pi_apply k).fst
  have hn : Measurable fun x : Site d => -x := measurable_of_countable _
  refine MeasurableSet.union ?_ ?_
  · have : {σ : ℕ → Site d × Bool | ∃ k, (σ k).1 ∉ units d}
        = ⋃ k, (fun σ => (σ k).1) ⁻¹' (units d)ᶜ := by
      ext σ
      simp
    rw [this]
    exact MeasurableSet.iUnion fun k => h1 k (Set.to_countable _).measurableSet
  · exact Finset.measurableSet_biUnion _ fun k _ =>
      (measurableSet_eq_fun (h1 _) (h1 _)).inter (measurableSet_eq_fun (h1 _) (hn.comp (h1 _)))

section Law

variable (lam r p : ℝ)

private lemma measure_step_mem (k : ℕ) (S : Set (Site d)) :
    marksLaw d lam r p {ω | (ω k).1 ∈ S} = stepLaw d S := by
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r p) k
  have hm : {m : Mark d | m.1 ∈ S} = S ×ˢ Set.univ := by
    ext m
    simp
  have hS : MeasurableSet {m : Mark d | m.1 ∈ S} :=
    measurable_fst (Set.to_countable S).measurableSet
  have h' := h.measure_preimage hS.nullMeasurableSet
  change marksLaw d lam r p ((fun ω => ω k) ⁻¹' {m : Mark d | m.1 ∈ S}) = _
  unfold marksLaw
  rw [h', hm]
  unfold markLaw
  rw [Measure.prod_prod, measure_univ, mul_one]

private lemma measure_three (hd : 0 < d) {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : Fin d × Bool) :
    marksLaw d lam r p {ω | (ω a).1 = nbr 0 x ∧ (ω b).1 = nbr 0 y ∧ (ω c).1 = nbr 0 z}
      = (((2 * d : ℕ) : ℝ≥0∞)⁻¹) ^ 3 := by
  classical
  let t : ℕ → Set (Mark d) := fun i =>
    {m | m.1 = nbr 0 (if i = a then x else if i = b then y else z)}
  have ht : ∀ i, MeasurableSet (t i) := fun i =>
    measurable_fst (MeasurableSet.singleton _)
  have hset : {ω : Marks d | (ω a).1 = nbr 0 x ∧ (ω b).1 = nbr 0 y ∧ (ω c).1 = nbr 0 z}
      = Set.pi ({a, b, c} : Finset ℕ) t := by
    ext ω
    simp [t, hab.symm, hac.symm, hbc.symm]
  have hm : ∀ e : Fin d × Bool, markLaw d lam r p {m | m.1 = nbr 0 e}
      = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
    intro e
    have : {m : Mark d | m.1 = nbr 0 e} = {nbr 0 e} ×ˢ Set.univ := by
      ext m
      simp
    rw [this]
    unfold markLaw
    rw [Measure.prod_prod, measure_univ, mul_one, Init.stepLaw_nbr hd]
  rw [hset]
  unfold marksLaw
  rw [Measure.infinitePi_pi _ fun i _ => ht i]
  simp only [t, hm]
  rw [Finset.prod_const, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]

private lemma measure_badSteps (hd : 0 < d) :
    marksLaw d lam r p (skel ⁻¹' BadSteps d) ≤ 4 * (((2 * d : ℕ) : ℝ≥0∞)⁻¹) ^ 2 := by
  set q : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)⁻¹ with hq
  have hnull : marksLaw d lam r p {ω | ∃ k, (ω k).1 ∉ units d} = 0 := by
    rw [Set.ofPred_exists]
    refine measure_iUnion_null fun k => ?_
    change marksLaw d lam r p {ω | (ω k).1 ∈ (units d)ᶜ} = 0
    rw [measure_step_mem, Init.stepLaw_compl hd]
  have htwin : ∀ k ∈ Finset.Icc 3 6, marksLaw d lam r p (skel ⁻¹' Twin d k) ≤ q ^ 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have ha : parent k = 1 ∨ parent k = 2 := by
      unfold parent
      omega
    have hsub : skel ⁻¹' Twin d k ⊆ {ω | ∃ j, (ω j).1 ∉ units d} ∪
        ⋃ e : Fin d × Bool, {ω | (ω (parent k)).1 = nbr 0 e ∧
          (ω (3 - parent k)).1 = nbr 0 e ∧ (ω k).1 = nbr 0 (e.1, !e.2)} := by
      intro ω hω
      by_cases hu : (ω (parent k)).1 ∈ units d
      swap
      · exact Or.inl ⟨_, hu⟩
      obtain ⟨e, he⟩ := hu
      obtain ⟨h1, h2⟩ := hω
      change (ω (3 - parent k)).1 = (ω (parent k)).1 at h1
      change (ω k).1 = -(ω (parent k)).1 at h2
      refine Or.inr (Set.mem_iUnion.2 ⟨e, he.symm, h1.trans he.symm, ?_⟩)
      have hneg : -nbr (0 : Site d) e = nbr 0 (e.1, !e.2) := by
        rw [Init.nbr_zero, Init.nbr_zero, ← Pi.single_neg]
        cases e.2 <;> simp
      rw [h2, ← he, hneg]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, zero_add]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun e _ => measure_three lam r p hd
      (a := parent k) (b := 3 - parent k) (c := k) (by omega) (by omega) (by omega)
      e e (e.1, !e.2)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, ← hq, pow_succ' q 2, ← mul_assoc,
      show d * 2 = 2 * d by ring, hq,
      ENNReal.mul_inv_cancel (by simp; omega) (ENNReal.natCast_ne_top _), one_mul]
  unfold BadSteps
  rw [Set.preimage_union, Set.preimage_iUnion₂]
  refine (measure_union_le _ _).trans ?_
  have h0 : marksLaw d lam r p (skel ⁻¹' {σ | ∃ k, (σ k).1 ∉ units d}) = 0 := hnull
  rw [h0, zero_add]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum htwin).trans ?_)
  simp

end Law

/-- For a state with `v` held and fresh stacks. -/
private lemma core (long : ReturnLongGoal) (seen : ReturnSeenGoal) (via : ReturnViaGoal)
    (law : ReturnLawGoal) (p : ℝ) (hp0 : 0 < p) (hp8 : p < 1 / 8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (lam : ℝ), 0 < d → 0 < lam →
      ∀ (v : Site d) (η : Site d → Option ℕ), HeldState v η →
        stackLaw d lam p
            {ξ | RetFrom η ξ v Set.univ ∧ ¬∃ e : Fin d × Bool, RetFrom η ξ v {nbr v e}}
          ≤ ENNReal.ofReal (C * tauOf d ^ 2) := by
  obtain ⟨C, hC⟩ := long p hp0 hp8 2
  refine ⟨max C 0 + 4, by positivity, fun d lam hd hlam v η hη => ?_⟩
  set B : Set ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) :=
    {ξ | RetFrom η ξ v Set.univ ∧ ¬∃ e : Fin d × Bool, RetFrom η ξ v {nbr v e}} with hB
  have hI := isProbabilityMeasure_instrLaw d lam hd hlam
  set ν := marksLaw d lam 0 p with hν
  have : IsProbabilityMeasure ν := by
    rw [hν]
    unfold marksLaw
    infer_instance
  have hstack : IsProbabilityMeasure (stackLaw d lam p) := by
    unfold stackLaw
    infer_instance
  have hjumps : ∀ᵐ ξ ∂stackLaw d lam p, ∀ x, {i | ξ.1 x i ≠ none}.Infinite := by
    have h : ∀ᵐ s ∂ArwPoint.instrMeasure d lam, ∀ x, {j | s x j ≠ none}.Infinite :=
      ArwPoint.ae_infinite_jumps (Nat.succ_le_of_lt hd) hlam
    exact Measure.quasiMeasurePreserving_fst.ae h
  have hae : ∀ᵐ z ∂(stackLaw d lam p).prod ν, ∀ x, {i | z.1.1 x i ≠ none}.Infinite :=
    Measure.quasiMeasurePreserving_fst.ae hjumps
  set f := fun z : ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) × Marks d =>
    skel (walkMarks false (envFrom η v z.1) z.2) with hf
  set L := {z : ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) × Marks d |
    ∃ k, 2 * 2 ≤ gen k ∧ Alive false ⊤ (walkMarks false (envFrom η v z.1) z.2) k ∧
      pos (walkMarks false (envFrom η v z.1) z.2) k = 0} with hL
  have hsub : (B ×ˢ Set.univ : Set (_ × Marks d))
      ≤ᵐ[(stackLaw d lam p).prod ν] (L ∪ f ⁻¹' BadSteps d : Set _) := by
    filter_upwards [hae] with z hz hzB
    exact dichotomy seen via hd v η hη z.1 z.2 hz hzB.1.1 hzB.1.2
  have hbad : (stackLaw d lam p).prod ν (f ⁻¹' BadSteps d)
      ≤ 4 * (((2 * d : ℕ) : ℝ≥0∞)⁻¹) ^ 2 := by
    obtain ⟨hm, he⟩ := law d lam p hd hlam ⟨hp0.le, by linarith⟩ v η
    refine (Measure.le_map_apply hm _).trans ?_
    rw [he, Measure.map_apply measurable_skel measurableSet_badSteps]
    exact measure_badSteps lam 0 p hd
  have hq : (((2 * d : ℕ) : ℝ≥0∞)⁻¹) ^ 2 = ENNReal.ofReal (tauOf d ^ 2) := by
    have h2 : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by
      have : 0 < 2 * d := by omega
      exact_mod_cast this
    have h3 : tauOf d = (((2 * d : ℕ) : ℝ))⁻¹ := by
      unfold tauOf
      push_cast
      rw [one_div]
    rw [h3, ENNReal.ofReal_pow (inv_nonneg.2 h2.le), ENNReal.ofReal_inv_of_pos h2,
      ENNReal.ofReal_natCast]
  have h1 : stackLaw d lam p B = (stackLaw d lam p).prod ν (B ×ˢ Set.univ) := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  rw [h1]
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  have hL' : (stackLaw d lam p).prod ν L ≤ ENNReal.ofReal (max C 0 * tauOf d ^ 2) :=
    (hC d lam hd hlam v η).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  refine (add_le_add hL' hbad).trans (le_of_eq ?_)
  rw [hq, add_mul, ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (sq_nonneg _))
    (mul_nonneg (by norm_num) (sq_nonneg _)),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num), ENNReal.ofReal_ofNat]

end NonTwo

theorem NonTwoStmt_holds : NonTwoStmt := by
  intro _ fin _ _ fresh facts lam hlam p hp0 hp8
  obtain ⟨seen, via, law, long⟩ := facts
  obtain ⟨C, hC0, hC⟩ := NonTwo.core long seen via law p hp0 hp8
  obtain ⟨_, hfin⟩ := fin lam hlam p hp0 hp8 0
  have hs0 : 0 < sOf lam := by
    unfold sOf
    positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨C, min (sOf lam) (1 - sOf lam), 1, lt_min hs0 (by linarith),
    fun d hd r hr v j => ?_⟩
  replace hd : 0 < d := hd
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hr
    have := min_le_left (sOf lam) (1 - sOf lam)
    have := min_le_right (sOf lam) (1 - sOf lam)
    exact ⟨by linarith, by linarith⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have hbdd := (hfin d r hd hr01).1
  have hI := isProbabilityMeasure_instrLaw d lam hd hlam
  have := RunK.isProb_coin hr01
  have : IsProbabilityMeasure (lawK d lam r p) := RunK.isProb_lawKV hd hlam hr01
  have : IsProbabilityMeasure (stackLaw d lam p) := by
    unfold stackLaw
    infer_instance
  let _ : MeasurableSpace (Option ℕ) := ⊤
  set E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))) :=
    {z | RetFrom z.1 z.2 v Set.univ} ∩
      (⋃ e : Fin d × Bool, {z | RetFrom z.1 z.2 v {nbr v e}})ᶜ with hE
  have hEm : MeasurableSet E :=
    (RetReduce.measurableSet_retFrom v Set.univ).inter
      (MeasurableSet.iUnion fun e => RetReduce.measurableSet_retFrom v _).compl
  have hbad : (lawK d lam r p).real {κ | Held v (j + 1) κ ∧ ¬TwoRet v j κ}
      ≤ (lawK d lam r p).real
          {κ | Held v j κ ∧ (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hbdd] with κ hκ h
    obtain ⟨h0, hret⟩ := RetReduce.retFrom_of_held_succ hκ h.1
    refine ⟨h0, hret, fun hmem => ?_⟩
    obtain ⟨e, he⟩ := Set.mem_iUnion.1 hmem
    exact h.2 ⟨h0, e, (RetReduce.retAt_iff hκ v j _).2 he⟩
  refine hbad.trans (RetReduce.real_held_fresh_le fresh hd hlam hr01 hp hbdd v j E hEm _
    (mul_nonneg hC0 (sq_nonneg _)) fun η hη => ?_)
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (sq_nonneg _))
    (le_trans (measure_mono ?_) (hC d lam hd hlam v η hη))
  exact fun ξ hξ => ⟨hξ.1, fun ⟨e, he⟩ => hξ.2 (Set.mem_iUnion.2 ⟨e, he⟩)⟩

end ArwHighDim.Seeded
