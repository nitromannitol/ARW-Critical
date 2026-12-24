import Threshold.Pieces

/-
The mean and the second moments of the edge weights at one site (l. 130-142). All sums are finite.
-/

namespace ArwThreshold

namespace WeightSite

variable {d : ℕ}

/-- The sum over two directions of a product of two sums, each of one function of each. -/
lemma sum_sum_mul {ι : Type*} [Fintype ι] (f g f' g' : ι → ℝ) :
    ∑ p, ∑ q, (f p + g q) * (f' p + g' q)
      = Fintype.card ι * ∑ p, f p * f' p + (∑ p, f p) * (∑ q, g' q)
        + (∑ p, f' p) * (∑ q, g q) + Fintype.card ι * ∑ q, g q * g' q := by
  have e : ∀ p q, (f p + g q) * (f' p + g' q)
      = f p * f' p + f p * g' q + f' p * g q + g q * g' q := fun p q => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_mul_sum]
  rw [← Finset.mul_sum]

lemma siteMean_eq (lam ρ : ℝ) (o : Bool) (f : ℕ → Fin d × Bool → Fin d × Bool → ℝ) :
    siteMean lam ρ o f
      = ∑ k ∈ Finset.range 3, kLaw lam ρ o k / (2 * d) ^ 2 * ∑ p, ∑ q, f k p q := by
  simp only [siteMean, Finset.mul_sum]

lemma card_dir : (Fintype.card (Fin d × Bool) : ℝ) = 2 * d := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  ring

/-- The indicator that at least `j` of `k` jumps are forced and the direction is `r`. -/
def ind (j k : ℕ) (r p : Fin d × Bool) : ℝ := if p = r then (if j ≤ k then 1 else 0) else 0

lemma sum_ind (j k : ℕ) (r : Fin d × Bool) :
    ∑ p, ind j k r p = if j ≤ k then 1 else 0 := by
  simp [ind]

lemma sum_ind_mul (j j' k : ℕ) (r r' : Fin d × Bool) :
    ∑ p, ind j k r p * ind j' k r' p
      = if r = r' then (if j ≤ k then 1 else 0) * (if j' ≤ k then 1 else 0) else 0 := by
  simp only [ind, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> simp

lemma siteWeight_eq (lam ρ : ℝ) (o : Bool) (k : ℕ) (p q r : Fin d × Bool) :
    siteWeight lam ρ o k p q r
      = (ind 1 k r p + ind 2 k r q) / ((if o then uOf lam else 1 + ρ - sOf lam) / (2 * d)) := by
  simp only [siteWeight, ind, ite_and]
  congr 2
  · split_ifs <;> rfl
  · split_ifs <;> rfl

/-- The sum over the two directions of the product of the numbers of forced jumps. -/
lemma sum_pair (k : ℕ) (r r' : Fin d × Bool) :
    ∑ p, ∑ q, (ind 1 k r p + ind 2 k r q) * (ind 1 k r' p + ind 2 k r' q)
      = (if r = r' then 2 * (d : ℝ) * ((if 1 ≤ k then (1 : ℝ) else 0) + (if 2 ≤ k then 1 else 0))
          else 0) + 2 * (if 2 ≤ k then (1 : ℝ) else 0) := by
  have h : (if 1 ≤ k then (1 : ℝ) else 0) * (if 2 ≤ k then 1 else 0)
      = if 2 ≤ k then 1 else 0 := by
    by_cases h2 : 2 ≤ k
    · rw [ite_eq_left h2, ite_eq_left (by omega : 1 ≤ k), mul_one]
    · rw [ite_eq_right h2, mul_zero]
  have hsq : ∀ j : ℕ, (if j ≤ k then (1 : ℝ) else 0) * (if j ≤ k then 1 else 0)
      = if j ≤ k then 1 else 0 := fun j => by split_ifs <;> simp
  rw [sum_sum_mul, card_dir]
  simp only [sum_ind, sum_ind_mul, hsq, h]
  split_ifs <;> ring

end WeightSite

open WeightSite

theorem WeightSitePiece_holds : WeightSitePiece := by
  intro d lam ρ hd hlam hρ o
  have hd' : (2 * d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hu : uOf lam = 1 / (1 + lam) := by
    have : (1 + lam) ≠ 0 := by positivity
    rw [uOf, sOf]
    field_simp
    ring
  have hupos : 0 < uOf lam := by rw [hu]; positivity
  have hsu : sOf lam = 1 - uOf lam := by rw [uOf]; ring
  have hm : 0 < 1 + ρ - sOf lam := by
    have := hρ.1
    rw [hsu]
    linarith
  set m : ℝ := if o then uOf lam else 1 + ρ - sOf lam with hmdef
  have hmpos : 0 < m := by
    rw [hmdef]
    split_ifs
    exacts [hupos, hm]
  have hprod : ∀ r r' : Fin d × Bool,
      siteMean lam ρ o (fun k p q => siteWeight lam ρ o k p q r * siteWeight lam ρ o k p q r')
        = ∑ k ∈ Finset.range 3, kLaw lam ρ o k / m ^ 2
            * ((if r = r' then 2 * (d : ℝ)
                    * ((if 1 ≤ k then (1 : ℝ) else 0) + (if 2 ≤ k then 1 else 0))
                else 0) + 2 * (if 2 ≤ k then (1 : ℝ) else 0)) := by
    intro r r'
    rw [siteMean_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∀ p q, siteWeight lam ρ o k p q r * siteWeight lam ρ o k p q r'
        = (ind 1 k r p + ind 2 k r q) * (ind 1 k r' p + ind 2 k r' q) * (2 * d / m) ^ 2 := by
      intro p q
      rw [siteWeight_eq, siteWeight_eq, ← hmdef]
      field_simp
    simp only [e, ← Finset.sum_mul, sum_pair]
    field_simp
  refine ⟨?_, fun r => ?_, fun r => ?_, fun r r' hr => ?_⟩
  · rw [siteMean_eq]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_dir]
    have e : ∀ k, kLaw lam ρ o k / (2 * d) ^ 2 * ((2 * d) * (2 * d)) = kLaw lam ρ o k := by
      intro k
      field_simp
    simp only [e, Finset.sum_range_succ, Finset.sum_range_zero]
    cases o <;> simp [kLaw, hsu]
    ring
  · rw [siteMean_eq]
    have e : ∀ k, ∑ p, ∑ q, siteWeight lam ρ o k p q r
        = 2 * (d : ℝ) * ((if 1 ≤ k then (1 : ℝ) else 0) + (if 2 ≤ k then 1 else 0))
          * (2 * d / m) := by
      intro k
      simp only [siteWeight_eq, ← hmdef, div_div_eq_mul_div, ← Finset.sum_div, ← Finset.sum_mul,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_dir,
        sum_ind, ← Finset.mul_sum]
      ring
    have e' : ∀ k, kLaw lam ρ o k / (2 * d) ^ 2
          * (2 * (d : ℝ) * ((if 1 ≤ k then (1 : ℝ) else 0) + (if 2 ≤ k then 1 else 0))
            * (2 * d / m))
        = kLaw lam ρ o k * ((if 1 ≤ k then (1 : ℝ) else 0) + (if 2 ≤ k then 1 else 0)) / m := by
      intro k
      field_simp
    simp only [e, e', Finset.sum_range_succ, Finset.sum_range_zero]
    rw [zero_add, ← add_div, ← add_div, div_eq_one_iff_eq hmpos.ne', hmdef]
    cases o <;> simp [kLaw, hsu]
    ring
  · have e : (fun k p q => siteWeight lam ρ o k p q r ^ 2)
        = fun k p q => siteWeight lam ρ o k p q r * siteWeight lam ρ o k p q r := by
      funext k p q
      rw [sq]
    rw [e, hprod]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ite_true]
    cases o
    · have hmv : m = ρ + uOf lam := by
        simp only [hmdef, hsu, Bool.false_eq_true, ite_false]
        ring
      have hmv' : 1 + ρ - sOf lam = m := by rw [hmdef]; rfl
      simp only [Bool.false_eq_true, ite_false, hmv']
      have key : (0 : ℝ) / m ^ 2 = 0 := zero_div _
      have h2 : 2 * ρ * uOf lam / m ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos hmpos 2), hmv]
        nlinarith [sq_nonneg ρ, sq_nonneg (uOf lam)]
      have e2 : kLaw lam ρ false 0 / m ^ 2 * (2 * d * (0 + 0) + 2 * 0)
          + kLaw lam ρ false 1 / m ^ 2 * (2 * d * (1 + 0) + 2 * 0)
          + kLaw lam ρ false 2 / m ^ 2 * (2 * d * (1 + 1) + 2 * 1)
          = 2 * d / m + 2 * ρ * uOf lam / m ^ 2 := by
        have hk : kLaw lam ρ false 1 + 2 * kLaw lam ρ false 2 = m := by
          rw [hmv]; simp [kLaw, hsu]; ring
        have hk2 : kLaw lam ρ false 2 = ρ * uOf lam := by simp [kLaw]
        have h2u : 2 * ρ * uOf lam = 2 * kLaw lam ρ false 2 := by rw [hk2]; ring
        have hne : kLaw lam ρ false 1 + 2 * kLaw lam ρ false 2 ≠ 0 := hk ▸ hmpos.ne'
        rw [h2u, ← hk]
        field_simp
        ring
      simp only [zero_add, Nat.not_ofNat_le_one, Nat.one_le_ofNat, le_refl,
        nonpos_iff_eq_zero, one_ne_zero, OfNat.ofNat_ne_zero, ite_true, ite_false]
      linarith
    · have hmv : m = uOf lam := by rw [hmdef]; rfl
      simp [kLaw, hmv]
      field_simp
      exact le_refl _
  · rw [hprod]
    simp only [ite_eq_right hr, zero_add, Finset.sum_range_succ, Finset.sum_range_zero]
    cases o
    · have hmv : m = ρ + uOf lam := by
        simp only [hmdef, hsu, Bool.false_eq_true, ite_false]
        ring
      simp [kLaw]
      rw [div_mul_eq_mul_div, div_le_one (pow_pos hmpos 2), hmv]
      nlinarith [sq_nonneg ρ, sq_nonneg (uOf lam)]
    · simp [kLaw]

end ArwThreshold
