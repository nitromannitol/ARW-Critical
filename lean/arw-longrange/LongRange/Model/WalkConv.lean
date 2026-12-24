/-
Bounds for the convolution powers of a step law which is a multiple of a power of a norm, on a
countable group. In a tuple of steps one step is singled out: the longest one is determined by the
others, and its weight is bounded in terms of them. The same lemma serves the lattice and the torus.
-/
import LongRange.Walk

open scoped ENNReal

namespace ArwLongrange
namespace WalkConv

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Countable G]

/-! ## Convolution powers in `ℝ≥0∞` -/

/-- The convolution powers with values in `ℝ≥0∞`. -/
noncomputable def E (p : G → ℝ≥0∞) : ℕ → G → ℝ≥0∞
  | 0 => fun x => if x = 0 then 1 else 0
  | l + 1 => fun x => ∑' y : G, p y * E p l (x - y)

omit [Countable G] in
lemma mass (p : G → ℝ≥0∞) (l : ℕ) : ∑' x, E p l x = (∑' x, p x) ^ l := by
  induction l with
  | zero => simp [E]
  | succ l ih =>
    simp only [E]
    rw [ENNReal.tsum_comm]
    have h : ∀ y : G, ∑' x, p y * E p l (x - y) = p y * ∑' x, E p l x := fun y => by
      rw [ENNReal.tsum_mul_left]
      exact congrArg _ ((Equiv.subRight y).tsum_eq (E p l))
    simp only [h]
    rw [ENNReal.tsum_mul_right, ih, pow_succ']

omit [Countable G] in
lemma tuples (p : G → ℝ≥0∞) (l : ℕ) (x : G) :
    E p l x = ∑' z : Fin l → G, if ∑ i, z i = x then ∏ i, p (z i) else 0 := by
  induction l generalizing x with
  | zero =>
    rw [tsum_eq_single (fun i : Fin 0 => (0 : G)) fun z hz => absurd (Subsingleton.elim z _) hz]
    simp [E, eq_comm]
  | succ l ih =>
    rw [← (Fin.consEquiv fun _ : Fin (l + 1) => G).tsum_eq, ENNReal.tsum_prod']
    simp only [E]
    refine tsum_congr fun a => ?_
    rw [ih, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    simp only [Fin.consEquiv_apply, Fin.sum_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h : a + ∑ i, w i = x ↔ ∑ i, w i = x - a := by
      rw [eq_sub_iff_add_eq']
    simp only [h, mul_ite, mul_zero]

omit [Countable G] in
lemma sum_prod (g : G → ℝ≥0∞) (m : ℕ) :
    ∑' w : Fin m → G, ∏ k, g (w k) = (∑' x, g x) ^ m := by
  rw [← mass g m]
  simp only [tuples g m]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  rw [tsum_eq_single (∑ i, w i) fun x hx => ite_eq_right (Ne.symm hx), ite_eq_left rfl]

omit [Countable G] in
/-- If in every tuple with sum `x` one step can be singled out whose removal gives the bound, then
the sum over the other steps is free. -/
lemma single_out (p g : G → ℝ≥0∞) (m : ℕ) (x : G) (c : ℝ≥0∞)
    (h : ∀ z : Fin (m + 1) → G, ∑ i, z i = x →
      ∃ j : Fin (m + 1), ∏ i, p (z i) ≤ c * ∏ k, g (z (j.succAbove k))) :
    E p (m + 1) x ≤ (m + 1 : ℕ) * (c * (∑' y, g y) ^ m) := by
  have h1 : E p (m + 1) x ≤ ∑' z : Fin (m + 1) → G, ∑ j : Fin (m + 1),
      if ∑ i, z i = x then c * ∏ k, g (z (j.succAbove k)) else 0 := by
    rw [tuples]
    refine ENNReal.tsum_le_tsum fun z => ?_
    split_ifs with hz
    · obtain ⟨j, hj⟩ := h z hz
      exact hj.trans (Finset.single_le_sum
        (f := fun j : Fin (m + 1) => c * ∏ k, g (z (j.succAbove k)))
        (fun _ _ => zero_le) (Finset.mem_univ j))
    · exact zero_le
  have h2 : ∀ j : Fin (m + 1), (∑' z : Fin (m + 1) → G,
      if ∑ i, z i = x then c * ∏ k, g (z (j.succAbove k)) else 0) = c * (∑' y, g y) ^ m := by
    intro j
    rw [← (Fin.insertNthEquiv (fun _ : Fin (m + 1) => G) j).tsum_eq, ENNReal.tsum_prod',
      ENNReal.tsum_comm, ← sum_prod, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    have e : ∀ a : G, ∑ i, (Fin.insertNthEquiv (fun _ : Fin (m + 1) => G) j) (a, w) i =
        a + ∑ k, w k := fun a => by
      rw [Fin.sum_univ_succAbove _ j]
      simp [Fin.insertNthEquiv]
    have e' : ∀ a : G, ∏ k, g ((Fin.insertNthEquiv (fun _ : Fin (m + 1) => G) j) (a, w)
        (j.succAbove k)) = ∏ k, g (w k) := fun a => by
      simp [Fin.insertNthEquiv]
    simp only [e, e']
    rw [tsum_eq_single (x - ∑ k, w k)]
    · rw [ite_eq_left (sub_add_cancel _ _)]
    · exact fun a ha => ite_eq_right fun h => ha (eq_sub_of_add_eq h)
  refine h1.trans (le_of_eq ?_)
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The real convolution powers of a sub-probability -/

section Real

variable (p : G → ℝ) (h0 : ∀ x, 0 ≤ p x) (hs : Summable p) (h1 : ∑' x, p x ≤ 1)

include h0 hs h1

omit [AddCommGroup G] [DecidableEq G] [Countable G] in
lemma mass_le : ∑' x, ENNReal.ofReal (p x) ≤ 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs]
  exact ENNReal.ofReal_le_one.2 h1

omit [Countable G] in
lemma E_le_one (l : ℕ) (x : G) : E (fun y => ENNReal.ofReal (p y)) l x ≤ 1 :=
  (ENNReal.le_tsum x).trans <| by
    rw [mass]
    exact pow_le_one' (mass_le p h0 hs h1) l

omit [Countable G] in
lemma conv_eq (l : ℕ) (x : G) :
    convPow p l x = (E (fun y => ENNReal.ofReal (p y)) l x).toReal := by
  induction l generalizing x with
  | zero => simp only [convPow, E]; split_ifs <;> simp
  | succ l ih =>
    simp only [convPow, E]
    rw [ENNReal.tsum_toReal_eq fun y => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (E_le_one p h0 hs h1 l (x - y)))]
    exact tsum_congr fun y => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 y), ih]

omit [Countable G] in
lemma conv_nonneg (l : ℕ) (x : G) : 0 ≤ convPow p l x := by
  rw [conv_eq p h0 hs h1]
  exact ENNReal.toReal_nonneg

omit [Countable G] in
lemma conv_le_one (l : ℕ) (x : G) : convPow p l x ≤ 1 := by
  rw [conv_eq p h0 hs h1]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using E_le_one p h0 hs h1 l x)

omit [Countable G] in
lemma conv_hasSum (l : ℕ) : HasSum (convPow p l) ((∑' x, p x) ^ l) := by
  have hm : ∑' x, E (fun y => ENNReal.ofReal (p y)) l x = ENNReal.ofReal ((∑' x, p x) ^ l) := by
    rw [mass, ← ENNReal.ofReal_tsum_of_nonneg h0 hs, ENNReal.ofReal_pow (tsum_nonneg h0)]
  have h := (ENNReal.summable_toReal (f := E (fun y => ENNReal.ofReal (p y)) l)
    (hm ▸ ENNReal.ofReal_ne_top)).hasSum
  rw [← ENNReal.tsum_toReal_eq fun x =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (E_le_one p h0 hs h1 l x), hm,
    ENNReal.toReal_ofReal (pow_nonneg (tsum_nonneg h0) l)] at h
  rwa [show convPow p l = fun x => (E (fun y => ENNReal.ofReal (p y)) l x).toReal from
    funext (conv_eq p h0 hs h1 l)]

omit [Countable G] in
lemma conv_summable (l : ℕ) (x : G) : Summable fun y => p y * convPow p l (x - y) :=
  hs.of_nonneg_of_le (fun y => mul_nonneg (h0 y) (conv_nonneg p h0 hs h1 l _))
    fun y => mul_le_of_le_one_right (h0 y) (conv_le_one p h0 hs h1 l _)

end Real

/-! ## The two bounds -/

omit [Countable G] in
/-- A norm on a countable group which is at least `1` off the origin, the weights `|x|^(-d-β)`
which belong to it, and a step law which is `K` times the weight of exponent `α`. -/
theorem bounds (d : ℕ) (nm : G → ℝ) (n0 : nm 0 = 0) (n1 : ∀ x, x ≠ 0 → 1 ≤ nm x)
    (ntri : ∀ a b, nm (a + b) ≤ nm a + nm b)
    (w : ℝ → G → ℝ) (w0 : ∀ β, w β 0 = 0) (wne : ∀ β x, x ≠ 0 → w β x = nm x ^ (-((d : ℝ) + β)))
    (p : G → ℝ) (K α : ℝ) (hK : 0 ≤ K) (hα : 0 < α) (hα4 : α ≤ 1 / 4)
    (hp : ∀ x, p x = K * w α x) (hs : Summable p) (hp1 : ∑' x, p x ≤ 1)
    (m : ℕ) (S : ℝ) (hS : 0 ≤ S)
    (hsum : 0 < m → ∑' x, ENNReal.ofReal (w ((d : ℝ) / m) x) ≤ ENNReal.ofReal S) :
    (∀ x, convPow p (m + 1) x ≤ (m + 1 : ℕ) * (K ^ (m + 1) * S ^ m)) ∧
      ∀ x, x ≠ 0 → convPow p (m + 1) x ≤
        (m + 1 : ℕ) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + 1 / 4) * p x := by
  have wnn : ∀ β x, 0 ≤ w β x := fun β x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [w0]
    · rw [wne β x hx]
      exact Real.rpow_nonneg (zero_le_one.trans (n1 x hx)) _
  have h0 : ∀ x, 0 ≤ p x := fun x => by rw [hp]; exact mul_nonneg hK (wnn _ _)
  have pz : p 0 = 0 := by rw [hp, w0, mul_zero]
  have longest : ∀ z : Fin (m + 1) → G, ∃ j, ∀ i, nm (z i) ≤ nm (z j) := fun z => by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => nm (z i))
      Finset.univ_nonempty
    exact ⟨j, fun i => hj i (Finset.mem_univ i)⟩
  constructor
  · intro x
    have key : E (fun y => ENNReal.ofReal (p y)) (m + 1) x ≤
        (m + 1 : ℕ) * (ENNReal.ofReal (K ^ (m + 1)) *
          (∑' y, ENNReal.ofReal (w ((d : ℝ) / m) y)) ^ m) := by
      refine single_out _ _ m x _ fun z _ => ?_
      obtain ⟨j, hj⟩ := longest z
      refine ⟨j, ?_⟩
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => h0 _,
        ← ENNReal.ofReal_prod_of_nonneg fun i _ => wnn _ _,
        ← ENNReal.ofReal_mul (pow_nonneg hK _)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hz : ∃ i, z i = 0
      · obtain ⟨i, hi⟩ := hz
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, pz])]
        exact mul_nonneg (pow_nonneg hK _) (Finset.prod_nonneg fun _ _ => wnn _ _)
      push Not at hz
      have hpos : ∀ i, 0 < nm (z i) := fun i => zero_lt_one.trans_le (n1 _ (hz i))
      simp only [hp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK _)
      rw [Fin.prod_univ_succAbove _ j]
      have hlong : w α (z j) ≤ ∏ k : Fin m, nm (z (j.succAbove k)) ^ (-((d : ℝ) / m)) := by
        rw [wne _ _ (hz j)]
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          simp only [Finset.univ_eq_empty, Finset.prod_empty]
          exact Real.rpow_le_one_of_one_le_of_nonpos (n1 _ (hz j))
            (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
        · calc nm (z j) ^ (-((d : ℝ) + α)) ≤ nm (z j) ^ (-(d : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (n1 _ (hz j)) (by linarith)
            _ = ∏ _k : Fin m, nm (z j) ^ (-((d : ℝ) / m)) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  ← Real.rpow_mul_natCast (hpos j).le]
                congr 1
                have : (m : ℝ) ≠ 0 := by positivity
                field_simp
            _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (hpos j).le _)
                fun k _ => Real.rpow_le_rpow_of_nonpos (hpos _) (hj _)
                  (neg_nonpos.2 (by positivity))
      refine (mul_le_mul_of_nonneg_right hlong (Finset.prod_nonneg fun _ _ => wnn _ _)).trans ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀
        (fun k _ => mul_nonneg (Real.rpow_nonneg (hpos _).le _) (wnn _ _)) fun k _ => ?_
      rw [wne _ _ (hz _), wne _ _ (hz _), ← Real.rpow_add (hpos _)]
      exact Real.rpow_le_rpow_of_exponent_le (n1 _ (hz _)) (by linarith)
    have hpow : (∑' y, ENNReal.ofReal (w ((d : ℝ) / m) y)) ^ m ≤ ENNReal.ofReal (S ^ m) := by
      rw [ENNReal.ofReal_pow hS]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      · exact pow_le_pow_left' (hsum hm) m
    rw [conv_eq p h0 hs hp1]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (key.trans ?_)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (pow_nonneg hK _)]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hpow)
  · intro x hx
    set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
    have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.succ_pos m
    have hNpos : 0 < N := zero_lt_one.trans_le hN1
    have key : E (fun y => ENNReal.ofReal (p y)) (m + 1) x ≤
        (m + 1 : ℕ) * (ENNReal.ofReal (N ^ ((d : ℝ) + 1 / 4) * p x) *
          (∑' y, ENNReal.ofReal (p y)) ^ m) := by
      refine single_out _ _ m x _ fun z hz => ?_
      obtain ⟨j, hj⟩ := longest z
      refine ⟨j, ?_⟩
      rw [Fin.prod_univ_succAbove _ j]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rcases eq_or_ne (z j) 0 with hzj | hzj
      · rw [hzj, pz]
        exact mul_nonneg (Real.rpow_nonneg hNpos.le _) (h0 _)
      have hxpos : 0 < nm x := zero_lt_one.trans_le (n1 _ hx)
      have hlen : nm x / N ≤ nm (z j) := by
        rw [div_le_iff₀' hNpos, ← hz]
        refine (Finset.le_sum_of_subadditive nm n0.le ntri _ _).trans ?_
        refine (Finset.sum_le_sum fun i _ => hj i).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have he : -((d : ℝ) + α) ≤ 0 := by
        have := Nat.cast_nonneg (α := ℝ) d
        linarith
      have h2 : nm (z j) ^ (-((d : ℝ) + α)) ≤
          N ^ ((d : ℝ) + 1 / 4) * nm x ^ (-((d : ℝ) + α)) := by
        refine (Real.rpow_le_rpow_of_nonpos (div_pos hxpos hNpos) hlen he).trans ?_
        rw [Real.div_rpow hxpos.le hNpos.le, Real.rpow_neg hNpos.le, div_inv_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (Real.rpow_nonneg hxpos.le _)
      rw [hp, hp, wne _ _ hzj, wne _ _ hx, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h2 hK
    rw [conv_eq p h0 hs hp1]
    refine ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg hNpos.le (Real.rpow_nonneg hNpos.le _)) (h0 _)) (key.trans ?_)
    rw [mul_assoc, ENNReal.ofReal_mul hNpos.le, hN, ENNReal.ofReal_natCast]
    exact mul_le_mul' le_rfl (mul_le_of_le_one_right' (pow_le_one' (mass_le p h0 hs hp1) m))

/-! ## The lattice -/

section Lattice

open ArwMonotonicity

variable {d : ℕ}

/-- The point of Euclidean space with the coordinates of a lattice site. -/
private noncomputable def toE (x : Site d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (x i : ℝ)

private lemma euclNorm_eq (x : Site d) : euclNorm x = ‖toE x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclNorm, toE]

lemma euclNorm_zero : euclNorm (0 : Site d) = 0 := by simp [euclNorm]

lemma euclNorm_add (a b : Site d) : euclNorm (a + b) ≤ euclNorm a + euclNorm b := by
  have h : toE (a + b) = toE a + toE b := by
    unfold toE
    rw [← WithLp.toLp_add]
    congr 1
    funext i
    simp
  rw [euclNorm_eq, euclNorm_eq, euclNorm_eq, h]
  exact norm_add_le _ _

lemma one_le_norm (x : Site d) (hx : x ≠ 0) : 1 ≤ euclNorm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : (1 : ℝ) ≤ (x i : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ x i ^ 2 := by
      have := sq_pos_of_ne_zero (show x i ≠ 0 from hi)
      omega
    exact_mod_cast this
  exact Real.le_sqrt_of_sq_le <| by
    rw [one_pow]
    exact h1.trans (Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma weight_zero (β : ℝ) : weight β (0 : Site d) = 0 := by simp [weight]

lemma weight_ne (β : ℝ) (x : Site d) (hx : x ≠ 0) :
    weight β x = euclNorm x ^ (-((d : ℝ) + β)) := by simp [weight, hx]

lemma weight_nn (β : ℝ) (x : Site d) : 0 ≤ weight β x := by
  unfold weight
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _

end Lattice

end WalkConv
end ArwLongrange
