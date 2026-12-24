/-
`th:unif`, second display (l.2019-2030, 2042): tails and variance of the number of particles in
every interval, with constants that do not depend on its place.

The first display is applied to the event of a large deviation, against the full interval of the same
length. The factor `m` is absorbed by a larger exponent, and the tails are summed for the variance.
-/
import PairedD1.Uniform.UnifTheorem

open MeasureTheory ArwStacks ArwPoint ArwHyper ArwThermodynamic.Sandpile
open scoped Classical

namespace ArwPaired

/-- The number of particles of a pattern. -/
noncomputable def EveryInterval_cnt {m : ℕ} (w : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i => w i = true).card

/-- The count in an interval inside `1, ..., n` is the count of its window. -/
lemma EveryInterval_count (n m : ℕ) (x : ℤ) (hx : 1 ≤ x) (hxm : x + m ≤ n + 1)
    (y : seg 1 n → Bool) :
    countIn (seg 1 n) (seg x m) y = EveryInterval_cnt (window n x m y) := by
  have hmem : ∀ i : Fin m, (fun _ => x + (i.1 : ℤ)) ∈ seg 1 n := fun i => by
    have := i.2
    exact Finset.mem_map.2 ⟨x + (i.1 : ℤ), Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩
  have hw : ∀ i : Fin m, window n x m y i = y ⟨_, hmem i⟩ := fun i => by
    unfold window
    rw [dite_eq_left (hmem i)]
  unfold countIn EveryInterval_cnt
  symm
  refine Finset.card_bij (fun i _ => (⟨_, hmem i⟩ : seg 1 n)) (fun i hi => ?_)
    (fun i _ j _ h => ?_) (fun v hv => ?_)
  · rw [Finset.mem_filter] at hi ⊢
    have := i.2
    refine ⟨Finset.mem_univ _, ?_, (hw i).symm.trans hi.2⟩
    exact Finset.mem_map.2 ⟨x + (i.1 : ℤ), Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩
  · have h0 := congrFun (congrArg Subtype.val h) 0
    dsimp only at h0
    exact Fin.ext (by omega)
  · rw [Finset.mem_filter] at hv
    obtain ⟨-, hv1, hv2⟩ := hv
    obtain ⟨z, hz, hzv⟩ := Finset.mem_map.1 hv1
    rw [Finset.mem_Ico] at hz
    have hlt : (z - x).toNat < m := by omega
    have e : (⟨_, hmem ⟨(z - x).toNat, hlt⟩⟩ : seg 1 n) = v := by
      refine Subtype.ext (Eq.trans (funext fun _ => ?_) hzv)
      show x + (((z - x).toNat : ℕ) : ℤ) = z
      omega
    refine ⟨⟨(z - x).toNat, hlt⟩, ?_, e⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hw, e]; exact hv2⟩

/-- A tail of the count in an interval as an event on its window. -/
lemma EveryInterval_tail (n m : ℕ) (x : ℤ) (hx : 1 ≤ x) (hxm : x + m ≤ n + 1)
    (p : (seg 1 n → Bool) → ℝ) (μ a : ℝ) :
    tailP n p (seg x m) μ a
      = probP n p x m {w | a < |(EveryInterval_cnt w : ℝ) - μ|} := by
  unfold tailP probP
  refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
  rw [EveryInterval_count n m x hx hxm y]
  rfl

/-- A stretched exponential beats the length. -/
lemma EveryInterval_absorb (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) * Real.exp (-(a * (m : ℝ) ^ δ)) ≤ K := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈1 / δ⌉₊ := ⟨_, rfl⟩
  have hk1 : 1 ≤ δ * k := by
    have h : 1 / δ ≤ k := hk ▸ Nat.le_ceil _
    rw [div_le_iff₀ hδ] at h
    linarith
  refine ⟨(Nat.factorial k : ℝ) / a ^ k, by positivity, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 : (m : ℝ) ≤ ((m : ℝ) ^ δ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    exact le_of_eq_of_le (Real.rpow_one _).symm (Real.rpow_le_rpow_of_exponent_le hm1 hk1)
  have h2 := Real.pow_div_factorial_le_exp (a * (m : ℝ) ^ δ) (by positivity) k
  rw [div_le_iff₀ (by positivity), mul_pow] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  calc (m : ℝ) * a ^ k ≤ ((m : ℝ) ^ δ) ^ k * a ^ k :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = a ^ k * ((m : ℝ) ^ δ) ^ k := mul_comm _ _
    _ ≤ Real.exp (a * (m : ℝ) ^ δ) * (Nat.factorial k : ℝ) := h2
    _ = (Nat.factorial k : ℝ) * Real.exp (a * (m : ℝ) ^ δ) := mul_comm _ _

/-- A square by the levels which it passes. -/
lemma EveryInterval_square (M : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ M + 1 →
    u ^ 2 ≤ 1 + ∑ k ∈ Finset.range M, (2 * (k : ℝ) + 3) * if (k : ℝ) + 1 < u then 1 else 0 := by
  have hsum : ∀ M : ℕ, ∑ k ∈ Finset.range M, (2 * (k : ℝ) + 3) = ((M : ℝ) + 1) ^ 2 - 1 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction M with
  | zero =>
    intro u h0 h1
    rw [Finset.sum_range_zero, add_zero]
    exact pow_le_one₀ h0 (by simpa using h1)
  | succ M ih =>
    intro u h0 h1
    by_cases h : u ≤ (M : ℝ) + 1
    · refine (ih u h0 h).trans ?_
      rw [Finset.sum_range_succ]
      have : (0 : ℝ) ≤ (2 * (M : ℝ) + 3) * if (M : ℝ) + 1 < u then 1 else 0 :=
        mul_nonneg (by positivity) (by split <;> norm_num)
      linarith
    · have e : ∀ k ∈ Finset.range (M + 1),
          ((2 * (k : ℝ) + 3) * if (k : ℝ) + 1 < u then 1 else 0) = 2 * (k : ℝ) + 3 := by
        intro k hk
        have : (k : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        rw [ite_eq_left (show (k : ℝ) + 1 < u by linarith [not_le.1 h]), mul_one]
      rw [Finset.sum_congr rfl e, hsum, add_sub_cancel]
      exact pow_le_pow_left₀ h0 h1 2

theorem EveryInterval_holds :
    PileChain → PileLaw → Comparison → FullTheorem → EveryInterval := by
  intro chain law comp full
  obtain ⟨α, C1, hα, hC1, unif⟩ := UnifTheorem_holds chain law comp full
  obtain ⟨β, c0, C0, hβ, hβ2, hc0, hC0, full⟩ := full
  set β' : ℝ := (β + 1 / 2) / 2 with hβ'
  set δ : ℝ := β' - β with hδ
  have hδ0 : 0 < δ := by rw [hδ, hβ']; linarith
  set a : ℝ := c0 * α / 2 with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨K, hK, habs⟩ := EveryInterval_absorb a δ ha0 hδ0
  set Ct : ℝ := C1 * C0 ^ α * K with hCt
  have hCt0 : 0 < Ct := by positivity
  set S : ℝ := ∑' k : ℕ, (k : ℝ) ^ 1 * Real.exp (-a * k) with hS
  have hsm : Summable fun k : ℕ => (k : ℝ) ^ 1 * Real.exp (-a * k) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 ha0
  have hS0 : 0 ≤ S := tsum_nonneg fun k => by positivity
  have htail : ∀ (n m : ℕ) (x : ℤ), 1 ≤ m → 1 ≤ x → x + m ≤ n + 1 →
      ∀ p : (seg 1 n → Bool) → ℝ, IsStationary p → ∀ t : ℝ, 1 ≤ t →
        tailP n p (seg x m) ((rhoCS 1 : ℝ) * m) (t * (m : ℝ) ^ β') ≤ Ct * Real.exp (-(a * t)) := by
    intro n m x hm hx hxm p hp t ht
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    obtain ⟨q, hq, -⟩ := chain m hm
    have hδ1 : (1 : ℝ) ≤ (m : ℝ) ^ δ := Real.one_le_rpow hm1 hδ0.le
    have htm : 1 ≤ t * (m : ℝ) ^ δ := one_le_mul_of_one_le_of_one_le ht hδ1
    have hfull := full m hm q hq (t * (m : ℝ) ^ δ) htm
    have esc : t * (m : ℝ) ^ δ * (m : ℝ) ^ β = t * (m : ℝ) ^ β' := by
      rw [mul_assoc, ← Real.rpow_add hm0, hδ, sub_add_cancel]
    rw [esc, EveryInterval_tail m m 1 le_rfl (by omega)] at hfull
    rw [EveryInterval_tail n m x hx hxm]
    set E : Set (Fin m → Bool) :=
      {w | t * (m : ℝ) ^ β' < |(EveryInterval_cnt w : ℝ) - (rhoCS 1 : ℝ) * m|} with hE
    have hq0 : 0 ≤ probP m q 1 m E := Finset.sum_nonneg fun y _ => hq.1 y
    have hpow : probP m q 1 m E ^ α
        ≤ C0 ^ α * Real.exp (-(c0 * α * (t * (m : ℝ) ^ δ))) := by
      refine (Real.rpow_le_rpow hq0 hfull hα.le).trans (le_of_eq ?_)
      rw [Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      ring
    have hsplit : Real.exp (-(c0 * α * (t * (m : ℝ) ^ δ)))
        ≤ Real.exp (-(a * t)) * Real.exp (-(a * (m : ℝ) ^ δ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h : t + (m : ℝ) ^ δ ≤ 2 * (t * (m : ℝ) ^ δ) := by
        nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hδ1)]
      have := mul_le_mul_of_nonneg_left h ha0.le
      have e : c0 * α = 2 * a := by rw [ha]; ring
      rw [e]
      linarith
    calc probP n p x m E ≤ C1 * m * probP m q 1 m E ^ α := unif n m x hm hx hxm p q hp hq E
      _ ≤ C1 * m * (C0 ^ α * (Real.exp (-(a * t)) * Real.exp (-(a * (m : ℝ) ^ δ)))) := by
          refine mul_le_mul_of_nonneg_left (hpow.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = C1 * C0 ^ α * ((m : ℝ) * Real.exp (-(a * (m : ℝ) ^ δ))) * Real.exp (-(a * t)) := by ring
      _ ≤ C1 * C0 ^ α * K * Real.exp (-(a * t)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (habs m hm) (by positivity)
  refine ⟨β', a, max Ct (1 + 3 * Ct * S), by rw [hβ']; linarith, by rw [hβ']; linarith, ha0,
    lt_of_lt_of_le hCt0 (le_max_left _ _), fun n m x hm hx hxm p hp => ⟨fun t ht => ?_, ?_⟩⟩
  · exact (htail n m x hm hx hxm p hp t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set s : ℝ := (m : ℝ) ^ β' with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hm0 _
  have es : (m : ℝ) ^ (2 * β') = s ^ 2 := by
    rw [mul_comm, Real.rpow_mul hm0.le, Real.rpow_two]
  set N : (seg 1 n → Bool) → ℝ := fun y => (countIn (seg 1 n) (seg x m) y : ℝ) with hN
  set μ : ℝ := (rhoCS 1 : ℝ) * m with hμ
  set u : (seg 1 n → Bool) → ℝ := fun y => |N y - μ| / s with hu
  have hu0 : ∀ y, 0 ≤ u y := fun y => div_nonneg (abs_nonneg _) hs0.le
  -- the variance is the least second moment
  have hvar : varP n p (seg x m) ≤ ∑ y, p y * (N y - μ) ^ 2 := by
    set v := meanP n p (seg x m) with hv
    have hmean : ∑ y, p y * N y = v := rfl
    have e : ∑ y, p y * (N y - μ) ^ 2 = (∑ y, p y * (N y - v) ^ 2) + (v - μ) ^ 2 := by
      have e1 : ∀ y, p y * (N y - μ) ^ 2 = p y * (N y - v) ^ 2
          + (2 * (v - μ)) * (p y * N y) + (μ ^ 2 - v ^ 2) * p y := fun y => by ring
      simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, hmean, hp.2.1]
      ring
    have h : varP n p (seg x m) = ∑ y, p y * (N y - v) ^ 2 := rfl
    rw [h, e]
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈∑ y, u y⌉₊ := ⟨_, rfl⟩
  have huM : ∀ y, u y ≤ (M : ℝ) + 1 := fun y => by
    have h1 : u y ≤ ∑ z, u z := Finset.single_le_sum (fun z _ => hu0 z) (Finset.mem_univ y)
    have h2 : ∑ z, u z ≤ (M : ℝ) := hM ▸ Nat.le_ceil _
    linarith
  have hlev : ∀ k : ℕ, ∑ y, p y * (if (k : ℝ) + 1 < u y then 1 else 0)
      ≤ Ct * Real.exp (-(a * ((k : ℝ) + 1))) := by
    intro k
    have h := htail n m x hm hx hxm p hp ((k : ℝ) + 1) (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith)
    refine le_trans (le_of_eq ?_) h
    unfold tailP
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_ite, mul_one, mul_zero]
    refine if_congr ?_ rfl rfl
    simp only [hu]
    rw [lt_div_iff₀ hs0]
  have hsecond : ∑ y, p y * u y ^ 2 ≤ 1 + 3 * Ct * S := by
    have h1 : ∑ y, p y * u y ^ 2 ≤ ∑ y, p y * (1 + ∑ k ∈ Finset.range M,
        (2 * (k : ℝ) + 3) * if (k : ℝ) + 1 < u y then 1 else 0) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (EveryInterval_square M (u y) (hu0 y) (huM y)) (hp.1 y)
    have h2 : ∑ y, p y * (1 + ∑ k ∈ Finset.range M,
          (2 * (k : ℝ) + 3) * if (k : ℝ) + 1 < u y then 1 else 0)
        = 1 + ∑ k ∈ Finset.range M, (2 * (k : ℝ) + 3)
          * ∑ y, p y * (if (k : ℝ) + 1 < u y then 1 else 0) := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, hp.2.1, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
    have h3 : ∑ k ∈ Finset.range M, (2 * (k : ℝ) + 3)
          * ∑ y, p y * (if (k : ℝ) + 1 < u y then 1 else 0)
        ≤ ∑ k ∈ Finset.range M, 3 * Ct
          * (((k + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-a * ((k + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      refine le_trans (mul_le_mul (show 2 * (k : ℝ) + 3 ≤ 3 * ((k : ℝ) + 1) by linarith) (hlev k)
        (Finset.sum_nonneg fun y _ => mul_nonneg (hp.1 y) (by split <;> norm_num))
        (by positivity)) (le_of_eq ?_)
      push_cast
      rw [neg_mul]
      ring
    have h4 : ∑ k ∈ Finset.range M,
        (((k + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-a * ((k + 1 : ℕ) : ℝ))) ≤ S := by
      have h := hsm.sum_le_tsum (Finset.range (M + 1)) (fun k _ => by positivity)
      rw [Finset.sum_range_succ'] at h
      rw [hS]
      simpa only [Nat.cast_zero, pow_one, zero_mul, add_zero] using h
    rw [← Finset.mul_sum] at h3
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    linarith
  have e : ∑ y, p y * (N y - μ) ^ 2 = s ^ 2 * ∑ y, p y * u y ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hu]
    rw [div_pow, sq_abs]
    have := hs0.ne'
    field_simp
  rw [es, mul_comm (max _ _)]
  refine hvar.trans (e.le.trans (mul_le_mul_of_nonneg_left (hsecond.trans (le_max_right _ _))
    (sq_nonneg s)))

end ArwPaired

#print axioms ArwPaired.EveryInterval_holds
