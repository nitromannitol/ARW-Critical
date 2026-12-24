/-
The driven chain has at most one stationary law. From every pattern the empty one is reached: a
particle added at an occupied site makes a pair, which moves along a ray until it leaves `V`. Half
of the chain plus half of the identity then has a positive column, so it contracts differences of
laws.
-/
import Thermodynamic.Sandpile.Root
import Thermodynamic.Sandpile.Chain

open MeasureTheory ArwMonotonicity ArwDensity Matrix
open scoped Topology ENNReal Classical

namespace ArwThermodynamic.Sandpile

variable {d : ℕ} [NeZero d] {V : Finset (Site d)}

/-! ### `ends` is a subprobability -/

lemma ends_nonneg (m : V → ℕ) (y : V → Bool) : 0 ≤ ends m y :=
  Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg

lemma ends_pos {m : V → ℕ} {y : V → Bool} (k : ℕ) (h : conf y ∈ (run k m).support) :
    0 < ends m y := by
  have h1 : 0 < (run k m (conf y)).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 h) (PMF.apply_ne_top _ _)
  refine lt_of_lt_of_le h1 (le_ciSup (f := fun n => (run n m (conf y)).toReal) ?_ k)
  refine ⟨1, fun r hr => ?_⟩
  obtain ⟨n, rfl⟩ := hr
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)

lemma sum_ends_le (m : V → ℕ) : ∑ y, ends m y ≤ 1 := by
  set U : (V → Bool) → Set (V → ℕ → Fin d × Bool) := fun y => ⋃ k, {e | fwd k m e = conf y}
    with hU
  have hm : ∀ y, MeasurableSet (U y) := fun y =>
    MeasurableSet.iUnion fun k => measurable_fwd k m (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro y y' hyy
    refine Set.disjoint_left.2 fun e he he' => hyy (conf_injective ?_)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 he
    obtain ⟨k', hk'⟩ := Set.mem_iUnion.1 he'
    have h1 : fwd (max k k') m e = conf y := monotone_stopped m y (le_max_left k k') hk
    have h2 : fwd (max k k') m e = conf y' := monotone_stopped m y' (le_max_right k k') hk'
    exact h1.symm.trans h2
  have h1 : ∑ y, stackLaw d V (U y) ≤ 1 := by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion hd hm]
    exact prob_le_one
  have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
  rw [ENNReal.toReal_sum fun y _ => measure_ne_top _ _, ENNReal.toReal_one] at h2
  simpa only [ends_eq] using h2

/-! ### A pair pushed out of `V` -/

/-- The pattern `x` with a pair on top at `j`: `j` is the only unstable site, and the pair can
leave `V`, which gives back `x`. -/
private lemma reach_of_pair (x : V → Bool) (M : ℤ) (hM : ∀ j : V, (j : Site d) 0 < M) :
    ∀ (n : ℕ) (j : V), (M - (j : Site d) 0).toNat ≤ n →
      ∃ k, conf x ∈ (run k (conf x + Pi.single j 2)).support := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have := hM j
    omega
  | succ n ih =>
    intro j hj
    set m : V → ℕ := conf x + Pi.single j 2 with hm
    have hex : ∃ i, 2 ≤ m i := ⟨j, by simp [hm]⟩
    have hch : hex.choose = j := by
      by_contra h
      have h1 := hex.choose_spec
      have h2 := conf_le_one x hex.choose
      have h3 : ∀ i, i ≠ j → m i = conf x i := fun i hi => by
        rw [hm, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
      have h4 := h3 _ h
      omega
    set a : Fin d × Bool := (0, true) with ha
    have hstep : topple j a a m ∈ (step m).support := by
      rw [step, dite_eq_left hex, PMF.mem_support_map_iff]
      exact ⟨(a, a), PMF.mem_support_uniformOfFintype _, by rw [hch]⟩
    have hgo : ∀ k, conf x ∈ (run k (topple j a a m)).support →
        conf x ∈ (run (k + 1) m).support := by
      intro k hk
      rw [run, PMF.mem_support_bind_iff]
      exact ⟨_, hstep, hk⟩
    have hbase : Function.update m j (m j - 2) = conf x := by
      funext i
      rcases eq_or_ne i j with rfl | hi
      · simp [hm]
      · simp [hm, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    have htop : ∀ i : V, topple j a a m i
        = conf x i + if (i : Site d) = nbr (j : Site d) a then 2 else 0 := by
      intro i
      rw [topple_apply, hbase]
      split_ifs <;> omega
    by_cases hin : nbr (j : Site d) a ∈ V
    · set j' : V := ⟨_, hin⟩ with hj'
      have e : topple j a a m = conf x + Pi.single j' 2 := by
        funext i
        rw [htop, Pi.add_apply, Pi.single_apply]
        congr 1
        exact if_congr (by rw [hj', Subtype.ext_iff]) rfl rfl
      have h0 : (j' : Site d) 0 = (j : Site d) 0 + 1 := by
        simp [hj', ha, nbr]
      obtain ⟨k, hk⟩ := ih j' (by have := hM j'; omega)
      exact ⟨k + 1, hgo k (e ▸ hk)⟩
    · have e : topple j a a m = conf x := by
        funext i
        rw [htop, ite_eq_right (fun h : (i : Site d) = nbr (j : Site d) a => hin (h ▸ i.2)),
          add_zero]
      refine ⟨1, hgo 0 ?_⟩
      rw [e]
      simp [run]

/-- A particle added at an occupied site can empty it and change nothing else. -/
private lemma ends_remove_pos (x : V → Bool) (i : V) (h : x i = true) :
    0 < ends (conf x + Pi.single i 1) (Function.update x i false) := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ j : V, (j : Site d) 0 < M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun j : V => (j : Site d) 0).bddAbove
    exact ⟨M + 1, fun j => Int.lt_add_one_iff.2 (hM ⟨j, rfl⟩)⟩
  have e : conf x + Pi.single i 1 = conf (Function.update x i false) + Pi.single i 2 := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [conf, h]
    · simp [conf, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  rw [e]
  obtain ⟨k, hk⟩ := reach_of_pair (Function.update x i false) M hM _ i le_rfl
  exact ends_pos k hk

/-! ### The chain and its contraction -/

/-- The matrix of the driven chain. -/
private noncomputable def kernel : Matrix (V → Bool) (V → Bool) ℝ :=
  fun x y => (∑ i : V, ends (conf x + Pi.single i 1) y) / (V.card : ℝ)

/-- Half of the chain and half of the identity. -/
private noncomputable def lazy : Matrix (V → Bool) (V → Bool) ℝ :=
  (2 : ℝ)⁻¹ • (1 + kernel)

private lemma driven_eq (p : (V → Bool) → ℝ) : driven p = p ᵥ* kernel := by
  funext y
  unfold driven vecMul dotProduct kernel
  rw [Finset.sum_comm]
  simp only [mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]

private lemma kernel_nonneg (x y : V → Bool) : 0 ≤ kernel x y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => ends_nonneg _ _) (Nat.cast_nonneg _)

private lemma sum_kernel_le (x : V → Bool) : ∑ y, kernel x y ≤ 1 := by
  unfold kernel
  rw [← Finset.sum_div, Finset.sum_comm]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun i _ => sum_ends_le _).trans (le_of_eq ?_)
  simp

private lemma lazy_apply (x y : V → Bool) :
    lazy x y = ((if x = y then 1 else 0) + kernel x y) / 2 := by
  simp [lazy, Matrix.one_apply, div_eq_inv_mul]

private lemma lazy_nonneg (x y : V → Bool) : 0 ≤ lazy x y := by
  rw [lazy_apply]
  have := kernel_nonneg x y
  split_ifs <;> positivity

private lemma sum_lazy_le (x : V → Bool) : ∑ y, lazy x y ≤ 1 := by
  simp only [lazy_apply, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have := sum_kernel_le x
  linarith

private lemma pow_nonneg_entry (n : ℕ) (x y : V → Bool) : 0 ≤ (lazy ^ n) x y := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (lazy_nonneg _ _) (ih _ _)

private lemma sum_pow_le (n : ℕ) (x : V → Bool) : ∑ y, (lazy ^ n) x y ≤ 1 := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) (sum_lazy_le x)
    exact mul_le_of_le_one_right (lazy_nonneg _ _) (ih z)

/-- After as many steps as there are particles the empty pattern has positive probability. -/
private lemma pow_pos_empty (n : ℕ) (x : V → Bool)
    (h : (Finset.univ.filter fun i => x i = true).card ≤ n) :
    0 < (lazy ^ n) x (fun _ => false) := by
  induction n generalizing x with
  | zero =>
    have : x = fun _ => false := by
      funext i
      have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 h)
      exact Bool.eq_false_of_not_eq_true (Finset.filter_eq_empty_iff.1 h0 (Finset.mem_univ i))
    rw [pow_zero, this, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ n ih =>
    have key : ∀ z : V → Bool, 0 < lazy x z →
        (Finset.univ.filter fun i => z i = true).card ≤ n →
        0 < (lazy ^ (n + 1)) x (fun _ => false) := by
      intro z hz hc
      rw [pow_succ', Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hz (ih z hc)) (Finset.single_le_sum
        (f := fun w => lazy x w * (lazy ^ n) w fun _ => false)
        (fun w _ => mul_nonneg (lazy_nonneg _ _) (pow_nonneg_entry _ _ _)) (Finset.mem_univ z))
    by_cases hx : ∃ i, x i = true
    · obtain ⟨i, hi⟩ := hx
      refine key (Function.update x i false) ?_ ?_
      · have hk : 0 < kernel x (Function.update x i false) :=
          div_pos (Finset.sum_pos' (fun _ _ => ends_nonneg _ _)
            ⟨i, Finset.mem_univ i, ends_remove_pos x i hi⟩)
            (Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, i.2⟩))
        rw [lazy_apply]
        split_ifs <;> positivity
      · have e : (Finset.univ.filter fun l => Function.update x i false l = true)
            = (Finset.univ.filter fun l => x l = true).erase i := by
          ext l
          rcases eq_or_ne l i with rfl | hl
          · simp
          · simp [hl]
        rw [e, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)]
        omega
    · refine key x ?_ ?_
      · rw [lazy_apply, ite_eq_left rfl]
        have := kernel_nonneg x x
        positivity
      · rw [Finset.filter_eq_empty_iff.2 fun i _ hi => hx ⟨i, hi⟩]
        exact Nat.zero_le _

/-- A matrix with rows of mass at most one and a positive column has no fixed vector of total
mass zero but zero. -/
private lemma eq_zero_of_column {α : Type*} [Fintype α] (M : Matrix α α ℝ)
    (h0 : ∀ x y, 0 ≤ M x y) (hr : ∀ x, ∑ y, M x y ≤ 1) (o : α) (ho : ∀ x, 0 < M x o)
    (f : α → ℝ) (hf : f ᵥ* M = f) (hs : ∑ x, f x = 0) : f = 0 := by
  have : Nonempty α := ⟨o⟩
  obtain ⟨x0, -, hx0⟩ := Finset.exists_min_image Finset.univ (fun x => M x o) Finset.univ_nonempty
  set ε : ℝ := M x0 o with hε
  have hfy : ∀ y, f y = ∑ x, f x * M x y := fun y => (congrFun hf y).symm
  have hfo : f o = ∑ x, f x * (M x o - ε) := by
    rw [hfy o]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, zero_mul, sub_zero]
  have hle : ∀ y, |f y| ≤ ∑ x, |f x| * (M x y - if y = o then ε else 0) := by
    intro y
    have key : ∀ g : α → ℝ, (∀ x, 0 ≤ g x) → f y = ∑ x, f x * g x → |f y| ≤ ∑ x, |f x| * g x := by
      intro g hg h
      rw [h]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hg x)]
    by_cases hy : y = o
    · simp only [hy, ite_true] at key ⊢
      exact key _ (fun x => sub_nonneg.2 (hx0 x (Finset.mem_univ x))) hfo
    · simp only [hy, ite_false, sub_zero]
      exact key _ (fun x => h0 x y) (hfy y)
  have hsum : ∑ y, |f y| ≤ (1 - ε) * ∑ x, |f x| := by
    refine (Finset.sum_le_sum fun y _ => hle y).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ o,
      ite_eq_left (Finset.mem_univ o), mul_comm (1 - ε)]
    exact mul_le_mul_of_nonneg_left (by have := hr x; linarith) (abs_nonneg _)
  have hz : ∑ x, |f x| = 0 := by
    have hpos : 0 < ε := ho x0
    have hnn : 0 ≤ ∑ x, |f x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  funext x
  exact abs_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 hz x (Finset.mem_univ x))

theorem stationaryUnique_holds : StationaryUnique := by
  intro d _ V p q hp hq
  have hfix : ∀ r : (V → Bool) → ℝ, IsStationary r → r ᵥ* lazy = r := by
    intro r hr
    have h : r ᵥ* kernel = r := by rw [← driven_eq]; exact hr.2.2
    rw [lazy, vecMul_smul, vecMul_add, vecMul_one, h]
    funext x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hpow : ∀ n, (p - q) ᵥ* (lazy ^ n) = p - q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, sub_vecMul, hfix p hp, hfix q hq]
  have h := eq_zero_of_column (lazy ^ V.card) (pow_nonneg_entry _) (sum_pow_le _)
    (fun _ => false) (fun x => pow_pos_empty _ x ?_) (p - q) (hpow _) ?_
  · exact sub_eq_zero.1 h
  · exact (Finset.card_le_univ _).trans (by simp)
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp.2.1, hq.2.1, sub_self]

end ArwThermodynamic.Sandpile
