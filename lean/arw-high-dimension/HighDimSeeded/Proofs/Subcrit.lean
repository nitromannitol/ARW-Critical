/-
With `p < 1/8` the tree of any depth is small. The tree of every depth lies in the tree of the
retention bits alone, so the mean size of a generation is at most `(2 p) ^ n`; and the mean of
`(3/2) ^ N * 2 ^ Z`, with `N` the number of retained vertices below the generation `n` and `Z` the
number in it, does not increase with `n`, which bounds every moment of the size.
-/
import HighDimSeeded.UpperPieces
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold Filter
open scoped ENNReal

namespace ArwHighDim.Seeded

open scoped Classical

private def bits {d : ℕ} (ω : Marks d) : ℕ → Bool := fun j => (ω j).2.2.2

/-- The vertex `k` is reached by the bits `b`. -/
private def Ret (b : ℕ → Bool) (k : ℕ) : Prop :=
  ∀ m : ℕ, parent^[m] k ≠ 0 → b (parent^[m] k) = true

private lemma ret_zero (b : ℕ → Bool) : Ret b 0 := fun m hm =>
  absurd (Function.iterate_fixed (show parent 0 = 0 from rfl) m) hm

private lemma ret_iff (b : ℕ → Bool) {k : ℕ} (hk : k ≠ 0) :
    Ret b k ↔ b k = true ∧ Ret b (parent k) := by
  constructor
  · intro h
    refine ⟨h 0 hk, fun m hm => ?_⟩
    have := h (m + 1)
    rw [Function.iterate_succ_apply] at this
    exact this hm
  · rintro ⟨h0, h⟩ m hm
    cases m with
    | zero => exact h0
    | succ m =>
      rw [Function.iterate_succ_apply] at hm ⊢
      exact h m hm

private lemma iterate_le (m k : ℕ) : parent^[m] k ≤ k := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (by unfold parent; omega) ih

private lemma ret_congr {b b' : ℕ → Bool} {k : ℕ} (h : ∀ j ≤ k, b j = b' j) :
    Ret b k ↔ Ret b' k :=
  forall_congr' fun m => by rw [h _ (iterate_le m k)]

private lemma alive_ret {d : ℕ} (h : ℕ∞) (ω : Marks d) (k : ℕ) :
    Alive false h ω k → Ret (bits ω) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ha
    rcases eq_or_ne k 0 with rfl | hk
    · exact ret_zero _
    · unfold Alive at ha
      rw [data] at ha
      simp only [dite_eq_right hk, Bool.and_eq_true] at ha
      exact (ret_iff _ hk).2 ⟨ha.1.2, ih _ (by unfold parent; omega) ha.1.1⟩

/-! ## The law of finitely many retention bits -/

private noncomputable def wt (p : ℝ) (β : Bool) : ℝ≥0∞ :=
  if β then ENNReal.ofReal p else ENNReal.ofReal (1 - p)

private def cyl (d : ℕ) (T A : Finset ℕ) : Set (Marks d) :=
  Set.pi ↑T fun j => {x | x.2.2.2 = decide (j ∈ A)}

private lemma meas_bit (d : ℕ) (β : Bool) : MeasurableSet {x : Mark d | x.2.2.2 = β} :=
  (measurable_snd.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton β)

private lemma meas_cyl (d : ℕ) (T A : Finset ℕ) : MeasurableSet (cyl d T A) :=
  MeasurableSet.pi T.countable_toSet fun _ _ => meas_bit d _

private lemma law_cyl (d : ℕ) (lam r : ℝ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (T A : Finset ℕ) :
    marksLaw d lam r p (cyl d T A) = ∏ j ∈ T, wt p (decide (j ∈ A)) := by
  unfold marksLaw cyl
  rw [Measure.infinitePi_pi _ fun j _ => meas_bit d _]
  refine Finset.prod_congr rfl fun j _ => ?_
  have e : ∀ β : Bool, {x : Mark d | x.2.2.2 = β}
      = Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ {β})) := by
    intro β
    ext x
    simp
  rw [e, markLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, one_mul]
  rw [coin01, min_eq_left h1, max_eq_right h0]
  cases decide (j ∈ A) <;> simp [coin, wt]

private noncomputable def fav (p : ℝ) (T : Finset ℕ) (F : (ℕ → Bool) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ A ∈ T.powerset, (∏ j ∈ T, wt p (decide (j ∈ A))) * F (fun j => decide (j ∈ A))

private lemma lint_eq_fav (d : ℕ) (lam r : ℝ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (F : (ℕ → Bool) → ℝ≥0∞) (T : Finset ℕ) (hF : ∀ b b', (∀ j ∈ T, b j = b' j) → F b = F b') :
    ∫⁻ ω, F (bits ω) ∂marksLaw d lam r p = fav p T F := by
  have e : ∀ ω : Marks d, F (bits ω) = ∑ A ∈ T.powerset,
      (cyl d T A).indicator (fun _ => F (fun j => decide (j ∈ A))) ω := by
    intro ω
    set A0 := T.filter (fun j => bits ω j = true) with hA0
    have hmem : A0 ∈ T.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    have key : ∀ A ∈ T.powerset, (ω ∈ cyl d T A ↔ A = A0) := by
      intro A hA
      rw [Finset.mem_powerset] at hA
      constructor
      · intro h
        ext j
        rw [hA0, Finset.mem_filter]
        constructor
        · intro hj
          have h2 : (ω j).2.2.2 = decide (j ∈ A) := h j (hA hj)
          exact ⟨hA hj, h2.trans (decide_eq_true hj)⟩
        · rintro ⟨hjT, hb⟩
          have h2 : (ω j).2.2.2 = decide (j ∈ A) := h j hjT
          exact of_decide_eq_true (h2.symm.trans hb)
      · intro h j hj
        have hj' : j ∈ T := hj
        show (ω j).2.2.2 = decide (j ∈ A)
        rw [h]
        cases hb : (ω j).2.2.2 with
        | false =>
          refine (decide_eq_false fun hm => ?_).symm
          rw [hA0, Finset.mem_filter] at hm
          exact Bool.false_ne_true (hb.symm.trans hm.2)
        | true => exact (decide_eq_true (Finset.mem_filter.2 ⟨hj', hb⟩)).symm
    rw [Finset.sum_eq_single A0]
    · rw [Set.indicator_of_mem ((key A0 hmem).2 rfl)]
      exact hF _ _ fun j hj => by simp [hA0, hj]
    · intro A hA hne
      exact Set.indicator_of_notMem (mt (key A hA).1 hne) _
    · exact fun h => absurd hmem h
  simp_rw [e]
  rw [lintegral_finsetSum _ fun A _ => measurable_const.indicator (meas_cyl d T A)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [lintegral_indicator_const (meas_cyl d T A), law_cyl d lam r h0 h1, mul_comm]

private lemma sum_wt (p : ℝ) (G : Finset ℕ) (g : ℕ → Bool → ℝ≥0∞) :
    ∑ B ∈ G.powerset, ∏ j ∈ G, (wt p (decide (j ∈ B)) * g j (decide (j ∈ B)))
      = ∏ j ∈ G, (wt p true * g j true + wt p false * g j false) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.mem_powerset] at hB
  rw [← Finset.prod_sdiff hB, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by simp [hj]
  · exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_sdiff.1 hj).2]

private lemma fav_union (p : ℝ) {T G : Finset ℕ} (hd : Disjoint T G) (F : (ℕ → Bool) → ℝ≥0∞) :
    fav p (T ∪ G) F = ∑ A ∈ T.powerset, (∏ j ∈ T, wt p (decide (j ∈ A))) *
      ∑ B ∈ G.powerset, (∏ j ∈ G, wt p (decide (j ∈ B))) * F (fun j => decide (j ∈ A ∪ B)) := by
  unfold fav
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hTG : ∀ j ∈ T, j ∉ G := fun j hj => Finset.disjoint_left.1 hd hj
  refine Finset.sum_nbij' (fun C => (C ∩ T, C ∩ G)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro C _
    simp [Finset.inter_subset_right]
  · intro q hq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
    exact Finset.mem_powerset.2 (Finset.union_subset_union hq.1 hq.2)
  · intro C hC
    rw [Finset.mem_powerset] at hC
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hC]
  · intro q hq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
    refine Prod.ext ?_ ?_
    · ext j
      have h1 := @hq.1 j
      have h2 := @hq.2 j
      have h3 := hTG j
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    · ext j
      have h1 := @hq.1 j
      have h2 := @hq.2 j
      have h3 := hTG j
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
  · intro C hC
    rw [Finset.mem_powerset] at hC
    have e : C ∩ T ∪ C ∩ G = C := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hC]
    simp only [e]
    rw [Finset.prod_union hd, mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by simp [hj]
    · congr 1
      exact Finset.prod_congr rfl fun j hj => by simp [hj]

/-! ## One generation -/

private lemma gen_of_mem {a x : ℕ} (hx : x ∈ genSet a) : gen x = a := by
  rw [genSet, Finset.mem_Ico] at hx
  have : 0 < 2 ^ a := Nat.two_pow_pos a
  exact (Nat.log2_eq_iff (Nat.succ_ne_zero x)).2 ⟨by omega, by omega⟩

private lemma parent_mem {n k : ℕ} (hk : k ∈ genSet (n + 1)) : parent k ∈ genSet n := by
  rw [genSet, Finset.mem_Ico] at hk ⊢
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
  have : 0 < 2 ^ n := Nat.two_pow_pos n
  unfold parent
  omega

private lemma card_genSet (n : ℕ) : (genSet n).card = 2 ^ n := by
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [genSet, Nat.card_Ico]
  omega

private lemma prod_children (f : ℕ → ℝ≥0∞) (n : ℕ) :
    ∏ j ∈ genSet (n + 1), f (parent j) = ∏ k ∈ genSet n, f k ^ 2 := by
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
  have : 0 < 2 ^ n := Nat.two_pow_pos n
  have e : genSet (n + 1) = (genSet n).image (fun k => 2 * k + 1)
      ∪ (genSet n).image (fun k => 2 * k + 2) := by
    ext j
    simp only [genSet, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
    constructor
    · intro hj
      rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
      · exact Or.inr ⟨m - 1, by omega, by omega⟩
      · exact Or.inl ⟨m, by omega, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have hd : Disjoint ((genSet n).image (fun k => 2 * k + 1))
      ((genSet n).image (fun k => 2 * k + 2)) := by
    rw [Finset.disjoint_left]
    intro j ha hb
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hb
    omega
  rw [e, Finset.prod_union hd, Finset.prod_image (fun a _ b _ h => by omega),
    Finset.prod_image (fun a _ b _ h => by omega), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show parent (2 * k + 1) = k by unfold parent; omega,
    show parent (2 * k + 2) = k by unfold parent; omega, sq]

private noncomputable def cnt (b : ℕ → Bool) (s : Finset ℕ) : ℕ :=
  ∑ k ∈ s, if Ret b k then 1 else 0

private noncomputable def Phi (n : ℕ) (b : ℕ → Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (3 / 2) ^ cnt b (Finset.range (2 ^ n - 1)) * 2 ^ cnt b (genSet n)

private lemma cnt_congr {b b' : ℕ → Bool} {s : Finset ℕ} {N : ℕ} (hs : ∀ k ∈ s, k < N)
    (h : ∀ j < N, b j = b' j) : cnt b s = cnt b' s := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have := hs k hk
  simp only [ret_congr (b := b) (b' := b') (k := k) fun j hj => h j (by omega)]

private lemma cnt_step (b : ℕ → Bool) (n : ℕ) :
    cnt b (Finset.range (2 ^ (n + 1) - 1))
      = cnt b (Finset.range (2 ^ n - 1)) + cnt b (genSet n) := by
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  exact (Finset.sum_range_add_sum_Ico _ (show 2 ^ n - 1 ≤ 2 ^ (n + 1) - 1 by omega)).symm

private lemma fav_step {p : ℝ} (h0 : 0 ≤ p) (h8 : p ≤ 1 / 8) (n : ℕ) :
    fav p (Finset.range (2 ^ (n + 1 + 1) - 1)) (Phi (n + 1))
      ≤ fav p (Finset.range (2 ^ (n + 1) - 1)) (Phi n) := by
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hsplit : Finset.range (2 ^ (n + 1 + 1) - 1)
      = Finset.range (2 ^ (n + 1) - 1) ∪ genSet (n + 1) := by
    rw [genSet, Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
  have hdis : Disjoint (Finset.range (2 ^ (n + 1) - 1)) (genSet (n + 1)) := by
    rw [genSet, Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [hsplit, fav_union p hdis]
  unfold fav
  refine Finset.sum_le_sum fun A hA => mul_le_mul' le_rfl ?_
  rw [Finset.mem_powerset] at hA
  set bA : ℕ → Bool := fun j => decide (j ∈ A) with hbA
  set P := ENNReal.ofReal p with hP
  set g : ℕ → Bool → ℝ≥0∞ := fun j β =>
    2 ^ (if β = true ∧ Ret bA (parent j) then 1 else 0) with hg
  have hPhi : ∀ B ∈ (genSet (n + 1)).powerset,
      Phi (n + 1) (fun j => decide (j ∈ A ∪ B))
        = ENNReal.ofReal (3 / 2) ^ cnt bA (Finset.range (2 ^ (n + 1) - 1))
          * ∏ j ∈ genSet (n + 1), g j (decide (j ∈ B)) := by
    intro B hB
    rw [Finset.mem_powerset] at hB
    have hold : ∀ j < 2 ^ (n + 1) - 1, decide (j ∈ A ∪ B) = bA j := by
      intro j hj
      have : j ∉ B := fun h => by
        have := hB h
        rw [genSet, Finset.mem_Ico] at this
        omega
      simp [hbA, this]
    unfold Phi
    rw [cnt_congr (b' := bA) (N := 2 ^ (n + 1) - 1) (fun k hk => Finset.mem_range.1 hk) hold]
    congr 1
    unfold cnt
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := hj
    rw [genSet, Finset.mem_Ico] at hj'
    have hjA : j ∉ A := fun h => by
      have := Finset.mem_range.1 (hA h)
      omega
    have hpar : parent j < 2 ^ (n + 1) - 1 := by unfold parent; omega
    have e : Ret (fun i => decide (i ∈ A ∪ B)) j
        ↔ decide (j ∈ B) = true ∧ Ret bA (parent j) := by
      rw [ret_iff _ (by omega : j ≠ 0),
        ret_congr (b' := bA) fun i hi => hold i (by omega)]
      simp [hjA]
    simp only [hg, e]
  rw [Finset.sum_congr rfl fun B hB => by rw [hPhi B hB, mul_left_comm,
    ← Finset.prod_mul_distrib], ← Finset.mul_sum, sum_wt]
  have hone : P + ENNReal.ofReal (1 - p) = 1 := by
    rw [hP, ← ENNReal.ofReal_add h0 (by linarith)]
    simp
  have hfac : ∀ j ∈ genSet (n + 1), wt p true * g j true + wt p false * g j false
      = (fun k => (1 + P) ^ (if Ret bA k then 1 else 0)) (parent j) := by
    intro j _
    by_cases h : Ret bA (parent j)
    · simp only [hg, wt, h, and_true, ite_true, pow_one, Bool.false_eq_true, ite_false, pow_zero,
        mul_one, ← hP]
      rw [mul_two, add_assoc, hone, add_comm]
    · simp only [hg, wt, h, and_false, ite_false, pow_zero, mul_one, ite_true,
        Bool.false_eq_true, ← hP]
      exact hone
  rw [Finset.prod_congr rfl hfac, prod_children (fun k => (1 + P) ^ (if Ret bA k then 1 else 0))]
  have hpow : ∏ k ∈ genSet n, ((1 + P) ^ (if Ret bA k then 1 else 0)) ^ 2
      = ((1 + P) ^ 2) ^ cnt bA (genSet n) := by
    unfold cnt
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun k _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hpow]
  unfold Phi
  rw [cnt_step, pow_add, mul_assoc, ← mul_pow]
  refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ _)
  rw [hP, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h0,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

private lemma fav_le_two {p : ℝ} (h0 : 0 ≤ p) (h8 : p ≤ 1 / 8) (n : ℕ) :
    fav p (Finset.range (2 ^ (n + 1) - 1)) (Phi n) ≤ 2 := by
  induction n with
  | zero =>
    have e : ∀ b, Phi 0 b = 2 := by
      intro b
      have : genSet 0 = {0} := rfl
      unfold Phi cnt
      rw [this, Finset.sum_singleton, ite_eq_left (ret_zero b)]
      simp
    have hw : wt p true + wt p false = 1 := by
      simp only [wt, ite_true, Bool.false_eq_true, ite_false]
      rw [← ENNReal.ofReal_add h0 (by linarith)]
      simp
    have hs := sum_wt p (Finset.range (2 ^ (0 + 1) - 1)) (fun _ _ => 1)
    simp only [mul_one] at hs
    unfold fav
    simp only [e]
    rw [← Finset.sum_mul, hs, hw, Finset.prod_const_one, one_mul]
  | succ n ih => exact (fav_step h0 h8 n).trans ih

theorem SubcritStmt_holds : SubcritStmt := by
  intro lam _ p hp hp8 m
  have h1 : p ≤ 1 := by linarith
  obtain ⟨C, hC⟩ := (tendsto_pow_const_div_const_pow_of_one_lt m
    (show (1 : ℝ) < 3 / 2 by norm_num)).bddAbove_range
  refine ⟨C * 2, fun d r h _ _ => ⟨fun n => ?_, ?_⟩⟩
  · set anc : ℕ → Finset ℕ := fun k => (Finset.range n).image (fun i => parent^[i] k) with hanc
    have hit : ∀ k ∈ genSet n, ∀ i ≤ n, parent^[i] k ∈ genSet (n - i) := by
      intro k hk i
      induction i with
      | zero => exact fun _ => hk
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply']
        refine parent_mem ?_
        rw [show n - (i + 1) + 1 = n - i by omega]
        exact ih (by omega)
    have hcard : ∀ k ∈ genSet n, (anc k).card = n := by
      intro k hk
      rw [hanc, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb e
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      have h1 := gen_of_mem (hit k hk a ha.le)
      have h2 := gen_of_mem (hit k hk b hb.le)
      simp only at e
      rw [e, h2] at h1
      omega
    have hle : ∀ ω : Marks d, (((genSet n).filter fun k => Alive false h ω k).card : ℝ≥0∞)
        ≤ ∑ k ∈ genSet n, (cyl d (anc k) (anc k)).indicator (fun _ => 1) ω := by
      intro ω
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      split_ifs with ha
      · have hω : ω ∈ cyl d (anc k) (anc k) := by
          intro j hj
          have hj' : j ∈ anc k := hj
          show (ω j).2.2.2 = decide (j ∈ anc k)
          rw [decide_eq_true hj']
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj'
          rw [Finset.mem_range] at hi
          refine alive_ret h ω k ha i fun e => ?_
          have h3 := gen_of_mem (hit k hk i hi.le)
          rw [e, show gen 0 = 0 from gen_of_mem (a := 0) (by simp [genSet])] at h3
          omega
        rw [Set.indicator_of_mem hω, Nat.cast_one]
      · simp
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_finsetSum _ fun k _ => measurable_const.indicator (meas_cyl d _ _)]
    have hterm : ∀ k ∈ genSet n,
        ∫⁻ ω, (cyl d (anc k) (anc k)).indicator (fun _ => 1) ω ∂marksLaw d lam r p
          = ENNReal.ofReal p ^ n := by
      intro k hk
      rw [lintegral_indicator_const (meas_cyl d _ _), law_cyl d lam r hp.le h1, one_mul,
        Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal p) fun j hj => by simp [wt, hj],
        Finset.prod_const, hcard k hk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_genSet, nsmul_eq_mul,
      ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      mul_pow, Nat.cast_pow, Nat.cast_ofNat]
  · have hmeas : ∀ k, MeasurableSet {ω : Marks d | Retained ω k} := by
      intro k
      have e : {ω : Marks d | Retained ω k}
          = ⋂ i, {ω : Marks d | parent^[i] k ≠ 0 → (ω (parent^[i] k)).2.2.2 = true} := by
        ext ω
        simp [Retained]
      rw [e]
      refine MeasurableSet.iInter fun i => ?_
      by_cases h0 : parent^[i] k = 0
      · simp [h0]
      · simp only [ne_eq, h0, not_false_eq_true, forall_const]
        exact (meas_bit d true).preimage
          (measurable_pi_apply (X := fun _ : ℕ => Mark d) (parent^[i] k))
    set N : ℕ → Marks d → ℝ≥0∞ := fun n ω =>
      ∑ k ∈ Finset.range (2 ^ n - 1), if Retained ω k then 1 else 0 with hN
    have htend : Tendsto (fun n : ℕ => 2 ^ n - 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by
        have := Nat.lt_two_pow_self (n := n)
        show n ≤ 2 ^ n - 1
        omega) tendsto_id
    have e : ∀ ω : Marks d, (∑' k, if Retained ω k then (1 : ℝ≥0∞) else 0) ^ m
        = ⨆ n, N n ω ^ m := by
      intro ω
      rw [ENNReal.tsum_eq_iSup_nat' htend, ENNReal.iSup_pow]
    have hNm : ∀ n, Measurable fun ω => N n ω ^ m := fun n =>
      (Finset.measurable_sum _ fun k _ =>
        Measurable.ite (hmeas k) measurable_const measurable_const).pow_const m
    have hmono : Monotone fun n ω => N n ω ^ m := by
      intro a b hab ω
      refine pow_le_pow_left' (Finset.sum_le_sum_of_subset (Finset.range_mono ?_)) m
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos hab) 1
    rw [lintegral_congr e, lintegral_iSup hNm hmono]
    refine iSup_le fun n => ?_
    have hbound : ∀ ω : Marks d, N n ω ^ m ≤ ENNReal.ofReal C * Phi n (bits ω) := by
      intro ω
      have hc : N n ω = (cnt (bits ω) (Finset.range (2 ^ n - 1)) : ℝ≥0∞) := by
        rw [cnt, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rfl
      set c := cnt (bits ω) (Finset.range (2 ^ n - 1)) with hcdef
      have hr : (c : ℝ) ^ m ≤ C * (3 / 2) ^ c := by
        have := hC ⟨c, rfl⟩
        rwa [div_le_iff₀ (by positivity)] at this
      have hC0 : 0 ≤ C := by
        have := hC ⟨1, rfl⟩
        exact le_trans (by positivity) this
      have h2 := ENNReal.ofReal_le_ofReal hr
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul hC0, ENNReal.ofReal_pow (by norm_num)] at h2
      rw [hc, Phi, ← hcdef]
      exact h2.trans (mul_le_mul' le_rfl (le_mul_of_one_le_right' (one_le_pow₀ one_le_two)))
    refine (lintegral_mono hbound).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lint_eq_fav d lam r hp.le h1 (Phi n) (Finset.range (2 ^ (n + 1) - 1)),
      ENNReal.ofReal_mul' zero_le_two, ENNReal.ofReal_ofNat]
    · exact mul_le_mul' le_rfl (fav_le_two hp.le hp8.le n)
    · intro b b' hb
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      have hb' : ∀ j < 2 ^ (n + 1) - 1, b j = b' j := fun j hj => hb j (Finset.mem_range.2 hj)
      unfold Phi
      rw [cnt_congr (fun k hk => ?_) hb', cnt_congr (fun k hk => ?_) hb']
      · rw [genSet, Finset.mem_Ico] at hk
        exact hk.2
      · rw [Finset.mem_range] at hk
        omega

end ArwHighDim.Seeded
