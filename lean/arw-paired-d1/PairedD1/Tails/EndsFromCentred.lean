/-
l.702: all prefixes and suffixes at once. `eq:prod` costs the factor `j + 1` on a prefix or a
suffix of length `j`; then the count bound and the centring at the length `j`, and the union over
the `2 n` intervals.
-/
import PairedD1.Tails.Statements

open Filter ArwMonotonicity ArwDensity ArwHyper ArwPoint ArwThermodynamic.Sandpile
open scoped Topology Classical

namespace ArwPaired

namespace EndsProof

/-- A linear factor is absorbed by a stretched exponential. -/
lemma absorb {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ P : ℝ, 0 < P ∧ ∀ l : ℕ, 1 ≤ l → ∀ t : ℝ, 1 ≤ t →
      (l : ℝ) * Real.exp (-(c * (t * (l : ℝ) ^ δ)) / 2) ≤ P * Real.exp (-(c * t) / 4) := by
  set m : ℕ := ⌈1 / δ⌉₊ with hm
  have ha : 0 < c / 4 := by linarith
  refine ⟨(m.factorial : ℝ) / (c / 4) ^ m, by positivity, fun l hl t ht => ?_⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set L : ℝ := (l : ℝ) ^ δ with hL
  have hL1 : 1 ≤ L := Real.one_le_rpow hl1 hδ.le
  have hLm : (l : ℝ) ≤ L ^ m := by
    rw [hL, ← Real.rpow_mul_natCast (by positivity)]
    have h1 : 1 ≤ δ * (m : ℝ) := by
      have := Nat.le_ceil (1 / δ)
      rw [← hm, div_le_iff₀ hδ] at this
      linarith
    calc (l : ℝ) = (l : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (l : ℝ) ^ (δ * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hl1 h1
  have hexp := Real.pow_div_factorial_le_exp (c / 4 * L) (by positivity) m
  have h2 : (l : ℝ) ≤ (m.factorial : ℝ) / (c / 4) ^ m * Real.exp (c / 4 * L) := by
    have h3 : (c / 4) ^ m * (l : ℝ) ≤ (m.factorial : ℝ) * Real.exp (c / 4 * L) := by
      rw [div_le_iff₀ (by positivity), mul_pow] at hexp
      calc (c / 4) ^ m * (l : ℝ) ≤ (c / 4) ^ m * L ^ m :=
            mul_le_mul_of_nonneg_left hLm (by positivity)
        _ ≤ Real.exp (c / 4 * L) * (m.factorial : ℝ) := hexp
        _ = _ := mul_comm _ _
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact h3
  have h4 : c / 4 * L + -(c * (t * L)) / 2 ≤ -(c * t) / 4 := by
    have : 0 ≤ c / 4 * ((t - 1) * L + t * (L - 1)) :=
      mul_nonneg ha.le (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith)))
    nlinarith
  calc (l : ℝ) * Real.exp (-(c * (t * L)) / 2)
      ≤ (m.factorial : ℝ) / (c / 4) ^ m * Real.exp (c / 4 * L)
          * Real.exp (-(c * (t * L)) / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = (m.factorial : ℝ) / (c / 4) ^ m * Real.exp (c / 4 * L + -(c * (t * L)) / 2) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) (by positivity)

/-- `eq:prod` on a prefix or a suffix of length `j`. -/
lemma tail_piece (window : WindowProduct) (tw : TailWindow) (n j : ℕ) (x : ℤ) (hj : 1 ≤ j)
    (hx : 1 ≤ x) (hxn : x + j ≤ n + 1) (hend : x = 1 ∨ x + j = n + 1)
    (p : (seg 1 n → Bool) → ℝ) (hp : IsStationary p) (q : (seg 1 j → Bool) → ℝ)
    (hq : IsStationary q) (μ a : ℝ) :
    tailP n p (seg x j) μ a ≤ ((j : ℝ) + 1) * tailP j q (seg 1 j) μ a := by
  rw [tw n j x hx hxn p, tw j j 1 le_rfl (by omega) q]
  have h0 : 0 ≤ probP j q 1 j {w | a < |(cnt w : ℝ) - μ|} :=
    Finset.sum_nonneg fun y _ => hq.1 y
  refine (window n j x hj hx hxn p hp q hq _).trans (mul_le_mul_of_nonneg_right ?_ h0)
  rw [div_le_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hz : x * ((n : ℤ) - x - j + 2) ≤ (n : ℤ) + 1 := by
    rcases hend with h | h
    · rw [h]; omega
    · have e : (n : ℤ) - x - j + 2 = 1 := by omega
      rw [e]; omega
  exact_mod_cast hz

/-- The union bound for a weight on a finite set. -/
lemma sum_exists_le {Y : Type*} [Fintype Y] (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (s : Finset ℕ)
    (R : ℕ → Y → Prop) :
    ∑ y ∈ Finset.univ.filter (fun y => ∃ j ∈ s, R j y), p y
      ≤ ∑ j ∈ s, ∑ y ∈ Finset.univ.filter (fun y => R j y), p y := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  have h0 : ∀ j ∈ s, 0 ≤ (if R j y then p y else 0) := fun j _ => by
    split_ifs
    exacts [hp y, le_rfl]
  split_ifs with h
  · obtain ⟨j, hj, hR⟩ := h
    refine le_trans ?_ (Finset.single_le_sum h0 hj)
    rw [ite_eq_left hR]
  · exact Finset.sum_nonneg h0

end EndsProof

open EndsProof in
theorem EndsFromCentred_holds : EndsFromCentred := by
  intro chain window tw centred β hβ
  set b : ℝ := (1 / 2 + min β 1) / 2 with hbdef
  have hmin : 1 / 2 < min β 1 := lt_min hβ (by norm_num)
  have hb : 1 / 2 < b := by rw [hbdef]; linarith
  have hb1 : b < 1 := by rw [hbdef]; linarith [min_le_right β 1]
  have hbβ : b < β := by rw [hbdef]; linarith [min_le_left β 1]
  obtain ⟨c, C, hc, hC, k, hk, K, hK, hcent⟩ := centred b hb hb1
  set δ : ℝ := β - b with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨P, hP, hab⟩ := absorb (c := c / 2) (by linarith) hδ
  set A : ℝ := 2 ^ (δ / 2) / (δ / 2) with hAdef
  have hA : 0 < A := by rw [hAdef]; positivity
  set T : ℝ := 2 * K * A + 2 with hTdef
  have hT2 : 2 ≤ T := by
    rw [hTdef]
    have : 0 ≤ 2 * K * A := by positivity
    linarith
  set C' : ℝ := 4 * C * P ^ 2 + Real.exp (c / 4 * T) with hC'def
  refine ⟨c / 4, C', by linarith, by positivity, fun n hn p hp t ht => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hhalf : (1 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := Real.one_le_rpow hn1 (by linarith)
  have hexp0 := Real.exp_nonneg (-(c / 4 * t))
  by_cases hcase : t * (n : ℝ) ^ (δ / 2) < T
  · -- `t` is bounded
    have htT : t ≤ T := (le_mul_of_one_le_right (by linarith) hhalf).trans hcase.le
    refine le_trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun y _ _ => hp.1 y).trans hp.2.1.le) ?_
    have h1 : 1 ≤ Real.exp (c / 4 * T) * Real.exp (-(c / 4 * t)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left htT (by linarith : (0 : ℝ) ≤ c / 4)
      linarith
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hexp0)
    rw [hC'def]
    exact le_add_of_nonneg_left (by positivity)
  · have hcase' : T ≤ t * (n : ℝ) ^ (δ / 2) := not_lt.1 hcase
    set E : ℝ := Real.exp (-(c * (t * (n : ℝ) ^ δ)) / 2) with hEdef
    have hE0 : 0 ≤ E := Real.exp_nonneg _
    have hpow : (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    -- one prefix or suffix
    have one : ∀ (j : ℕ) (x : ℤ), 1 ≤ j → j ≤ n → 1 ≤ x → x + j ≤ n + 1 →
        (x = 1 ∨ x + j = n + 1) →
        tailP n p (seg x j) ((rhoCS 1 : ℝ) * j) (t * (n : ℝ) ^ β) ≤ 2 * n * (C * E) := by
      intro j x hj hjn hx hxn hend
      obtain ⟨q, hq, -⟩ := chain j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
      have hjb : (0 : ℝ) < (j : ℝ) ^ b := Real.rpow_pos_of_pos (by linarith) _
      have hjbn : (j : ℝ) ^ b ≤ (n : ℝ) ^ b :=
        Real.rpow_le_rpow (by positivity) hjn' (by linarith)
      set s : ℝ := t * (n : ℝ) ^ β / (2 * (j : ℝ) ^ b) with hsdef
      have hsb : s * (j : ℝ) ^ b = t * (n : ℝ) ^ β / 2 := by
        rw [hsdef]
        field_simp
      have hsδ : t * (n : ℝ) ^ δ / 2 ≤ s := by
        have e : (n : ℝ) ^ β = (n : ℝ) ^ δ * (n : ℝ) ^ b := by
          rw [← Real.rpow_add hn0, hδdef, sub_add_cancel]
        rw [hsdef, le_div_iff₀ (by positivity), e]
        have h0 : (0 : ℝ) ≤ t * (n : ℝ) ^ δ := mul_nonneg (by linarith) (by positivity)
        have := mul_le_mul_of_nonneg_left hjbn h0
        linarith
      have hs1 : 1 ≤ s := by
        have h1 := mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ t)
        linarith
      have hc1 : |k j - (rhoCS 1 : ℝ) * j| ≤ t * (n : ℝ) ^ β / 2 := by
        have hlog : Real.log (2 * j) ≤ A * (n : ℝ) ^ (δ / 2) := by
          refine (Real.log_le_log (by positivity) (by linarith : (2 : ℝ) * j ≤ 2 * n)).trans ?_
          refine (Real.log_le_rpow_div (by positivity) (by linarith : 0 < δ / 2)).trans_eq ?_
          rw [Real.mul_rpow (by norm_num) hn0.le, hAdef]
          ring
        have hlog0 : 0 ≤ Real.log (2 * j) := Real.log_nonneg (by linarith)
        have e : (n : ℝ) ^ β = (n : ℝ) ^ b * (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 1
          rw [hδdef]
          ring
        have hKA : K * A ≤ t * (n : ℝ) ^ (δ / 2) / 2 := by
          rw [hTdef] at hcase'
          linarith
        calc |k j - (rhoCS 1 : ℝ) * j| ≤ K * (j : ℝ) ^ b * Real.log (2 * j) := hcent j hj
          _ ≤ K * (n : ℝ) ^ b * (A * (n : ℝ) ^ (δ / 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hjbn hK.le) hlog hlog0 (by positivity)
          _ = K * A * ((n : ℝ) ^ b * (n : ℝ) ^ (δ / 2)) := by ring
          _ ≤ t * (n : ℝ) ^ (δ / 2) / 2 * ((n : ℝ) ^ b * (n : ℝ) ^ (δ / 2)) :=
              mul_le_mul_of_nonneg_right hKA (by positivity)
          _ = t * (n : ℝ) ^ β / 2 := by rw [e]; ring
      have h1 : tailP j q (seg 1 j) ((rhoCS 1 : ℝ) * j) (t * (n : ℝ) ^ β)
          ≤ tailP j q (seg 1 j) (k j) (s * (j : ℝ) ^ b) := by
        unfold tailP
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hq.1 y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have h2 := abs_sub_le (countIn (seg 1 j) (seg 1 j) y : ℝ) (k j) ((rhoCS 1 : ℝ) * j)
        rw [hsb]
        linarith
      have h2 : tailP j q (seg 1 j) (k j) (s * (j : ℝ) ^ b) ≤ C * E := by
        refine (hk j hj q hq s hs1).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
        rw [hEdef]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left hsδ hc.le
        linarith
      refine (tail_piece window tw n j x hj hx hxn hend p hp q hq _ _).trans ?_
      exact mul_le_mul (by linarith) (h1.trans h2)
        (Finset.sum_nonneg fun y _ => hq.1 y) (by positivity)
    -- the union over the `2 n` intervals
    have hsub : ∑ y ∈ Finset.univ.filter (fun y : seg 1 n → Bool => ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧
          (t * (n : ℝ) ^ β < |(countIn (seg 1 n) (seg 1 j) y : ℝ) - (rhoCS 1 : ℝ) * j| ∨
            t * (n : ℝ) ^ β
              < |(countIn (seg 1 n) (seg ((n : ℤ) - j + 1) j) y : ℝ) - (rhoCS 1 : ℝ) * j|)), p y
        ≤ ∑ j ∈ Finset.Icc 1 n,
            (tailP n p (seg 1 j) ((rhoCS 1 : ℝ) * j) (t * (n : ℝ) ^ β)
              + tailP n p (seg ((n : ℤ) - j + 1) j) ((rhoCS 1 : ℝ) * j) (t * (n : ℝ) ^ β)) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hp.1 y)
        ((sum_exists_le p hp.1 (Finset.Icc 1 n) fun j y =>
          t * (n : ℝ) ^ β < |(countIn (seg 1 n) (seg 1 j) y : ℝ) - (rhoCS 1 : ℝ) * j| ∨
            t * (n : ℝ) ^ β
              < |(countIn (seg 1 n) (seg ((n : ℤ) - j + 1) j) y : ℝ) - (rhoCS 1 : ℝ) * j|).trans
          (Finset.sum_le_sum fun j _ => ?_))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hy ⊢
        obtain ⟨j, h1, h2, h3⟩ := hy
        exact ⟨j, ⟨h1, h2⟩, h3⟩
      · unfold tailP
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        have := hp.1 y
        split_ifs <;> first | linarith | (exfalso; tauto)
    have hsum : ∑ j ∈ Finset.Icc 1 n,
          (tailP n p (seg 1 j) ((rhoCS 1 : ℝ) * j) (t * (n : ℝ) ^ β)
            + tailP n p (seg ((n : ℤ) - j + 1) j) ((rhoCS 1 : ℝ) * j) (t * (n : ℝ) ^ β))
        ≤ (n : ℝ) * (2 * n * (C * E) + 2 * n * (C * E)) := by
      refine (Finset.sum_le_card_nsmul _ _ (2 * (n : ℝ) * (C * E) + 2 * n * (C * E))
        fun j hj => ?_).trans_eq (by rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel])
      rw [Finset.mem_Icc] at hj
      exact add_le_add (one j 1 hj.1 hj.2 le_rfl (by omega) (Or.inl rfl))
        (one j ((n : ℤ) - j + 1) hj.1 hj.2 (by omega) (by omega) (Or.inr (by omega)))
    refine (hsub.trans hsum).trans ?_
    have h1 : (n : ℝ) * Real.exp (-(c * (t * (n : ℝ) ^ δ)) / 4) ≤ P * Real.exp (-(c * t) / 8) := by
      have h := hab n hn t ht
      rw [show -(c / 2 * (t * (n : ℝ) ^ δ)) / 2 = -(c * (t * (n : ℝ) ^ δ)) / 4 by ring,
        show -(c / 2 * t) / 4 = -(c * t) / 8 by ring] at h
      exact h
    have h2 : (n : ℝ) ^ 2 * E ≤ P ^ 2 * Real.exp (-(c / 4 * t)) := by
      have h := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at h
      rw [hEdef, show -(c * (t * (n : ℝ) ^ δ)) / 2
          = ((2 : ℕ) : ℝ) * (-(c * (t * (n : ℝ) ^ δ)) / 4) by push_cast; ring,
        show -(c / 4 * t) = ((2 : ℕ) : ℝ) * (-(c * t) / 8) by push_cast; ring]
      exact h
    calc (n : ℝ) * (2 * n * (C * E) + 2 * n * (C * E)) = 4 * C * ((n : ℝ) ^ 2 * E) := by ring
      _ ≤ 4 * C * (P ^ 2 * Real.exp (-(c / 4 * t))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * C * P ^ 2 * Real.exp (-(c / 4 * t)) := by ring
      _ ≤ C' * Real.exp (-(c / 4 * t)) := by
          refine mul_le_mul_of_nonneg_right ?_ hexp0
          rw [hC'def]
          exact le_add_of_nonneg_right (Real.exp_nonneg _)

end ArwPaired
