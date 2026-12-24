/-
`th:unif`, l.2034-2040: the first display, for the law of the terminal bits.

The nearer sink is the left one after a reflection. Far from it the window is compared with `T`
disjoint copies to its right (`TransAt`, `le:frequency`); near it `eq:prod` is used.
-/
import PairedD1.Uniform.Trans

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwStacks ArwDensity ArwPoint ArwHyper
open scoped Classical ENNReal

namespace ArwPaired

namespace ComparisonProof

open TransProof

/-- The stationary law of the chain gives a window the probability `pat`. -/
lemma probP_eq (hlaw : PileLaw) (n a m : ℕ) (hn : 1 ≤ n)
    (p : (seg 1 n → Bool) → ℝ) (hp : ArwThermodynamic.Sandpile.IsStationary p)
    (E : Set (Fin m → Bool)) : probP n p ((a : ℤ) + 1) m E = pat n a m E := by
  have key : ∀ y : seg 1 n → Bool,
      window n ((a : ℤ) + 1) m y = part a m (fun i => y (segSite n i)) := by
    intro y
    funext i
    have hmem : (fun _ => (a : ℤ) + 1 + (i.1 : ℤ)) ∈ seg 1 n ↔ a + i.1 < n := by
      rw [LineProof.mem_seg]
      omega
    unfold window part
    by_cases h : a + i.1 < n
    · rw [dite_eq_left (hmem.2 h), dite_eq_left h]
      refine congrArg y (Subtype.ext (funext fun k => ?_))
      rw [Subsingleton.elim k 0]
      change (a : ℤ) + 1 + (i.1 : ℤ) = 1 + ((a + i.1 : ℕ) : ℤ)
      push_cast
      ring
    · rw [dite_eq_right (fun h' => h (hmem.1 h')), dite_eq_right h]
  have h := hlaw n hn p hp {z | part a m z ∈ E}
  unfold probP pat
  refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) h
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, Set.mem_ofPred_eq]

/-- `eq:prod` for one window, in terms of the distance to a sink. -/
lemma prod_bound (hchain : PileChain) (hlaw : PileLaw) (hprod : WindowProduct) (n a m : ℕ)
    (hm : 1 ≤ m) (h : a + m ≤ n) (E : Set (Fin m → Bool)) :
    pat n a m E ≤ ((m : ℝ) + 1) * ((a : ℝ) + 1) * pat m 0 m E := by
  obtain ⟨p, hp, -⟩ := hchain n (by omega)
  obtain ⟨q, hq, -⟩ := hchain m hm
  have e1 := probP_eq hlaw n a m (by omega) p hp E
  have e2 := probP_eq hlaw m 0 m hm q hq E
  rw [Nat.cast_zero, zero_add] at e2
  have hb := hprod n m ((a : ℤ) + 1) hm (by omega) (by omega) p hp q hq E
  rw [e1, e2] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (pat_mem m 0 m E).1)
  have hR : (a : ℝ) + (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have : (n : ℝ) - ((a : ℝ) + 1) - m + 2 ≤ n + 1 := by linarith
  calc ((m : ℝ) + 1) * ((a : ℝ) + 1) * ((n : ℝ) - ((a : ℝ) + 1) - m + 2)
      ≤ ((m : ℝ) + 1) * ((a : ℝ) + 1) * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := rfl

/-- A window that moves `k` places to the right, all of them far from both sinks. -/
lemma shift_bound (n m a k D : ℕ) (C γ : ℝ)
    (ht : ∀ x : ℕ, D ≤ x → x + m + D ≤ n + 1 → ∀ E : Set (Fin m → Bool),
      |pat n x m E - pat n (x - 1) m E| ≤ C * (D : ℝ) ^ (-(γ / 3)))
    (hD : D ≤ a + 1) (hk : a + k + m + D ≤ n + 1) (E : Set (Fin m → Bool)) :
    |pat n (a + k) m E - pat n a m E| ≤ k * (C * (D : ℝ) ^ (-(γ / 3))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := ht (a + k + 1) (by omega) (by omega) E
    rw [Nat.add_sub_cancel] at h2
    have h3 := abs_sub_le (pat n (a + k + 1) m E) (pat n (a + k) m E) (pat n a m E)
    rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
    linarith

/-- The bound when the left sink is the nearer one, before `eq:prod` is used. -/
lemma far_bound {γ θ C Cf : ℝ} (_hγ : 0 < γ) (hθ : 0 < θ) (hθγ : θ ≤ γ / 6) (hθ2 : θ ≤ 1 / 2)
    (hC : 0 < C) (hCf : 0 < Cf)
    (ht : ∀ n m x D : ℕ, 1 ≤ D → 1 ≤ m → D ≤ x → x + m + D ≤ n + 1 →
      ∀ E : Set (Fin m → Bool),
        |pat n x m E - pat n (x - 1) m E| ≤ C * (D : ℝ) ^ (-(γ / 3)))
    (hf : ∀ n m T a R : ℕ, 1 ≤ m → 1 ≤ T → a + T * m ≤ R → R ≤ n →
      ∀ E : Set (Fin m → Bool),
        (∑ j ∈ Finset.range T, pat n (a + j * m) m E) / T
          ≤ Cf * m * Real.sqrt (pat m 0 m E) + Cf * Real.log (2 * R) / T)
    (n m a : ℕ) (hm : 1 ≤ m) (hleft : 2 * a + m ≤ n) (E : Set (Fin m → Bool)) :
    pat n a m E ≤ (Cf + Cf * (2 / θ) * 4 ^ (θ / 2) + 2 * C * 2 ^ (γ / 3) + 4) * m
      * (Real.sqrt (pat m 0 m E) + ((a + 1 : ℕ) : ℝ) ^ (-(θ / 2))) := by
  obtain ⟨D, hDa⟩ : ∃ D : ℕ, D = a + 1 := ⟨_, rfl⟩
  rw [← hDa]
  have hD : 1 ≤ D := by omega
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < (D : ℝ) := by linarith
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set s := Real.sqrt (pat m 0 m E) with hs
  set w := (D : ℝ) ^ (-(θ / 2)) with hw
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hw0 : 0 < w := Real.rpow_pos_of_pos hD0 _
  have h4 : (0 : ℝ) < 4 ^ (θ / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < 2 ^ (γ / 3) := Real.rpow_pos_of_pos two_pos _
  set K1 := Cf * (2 / θ) * 4 ^ (θ / 2) with hK1
  set K2 := 2 * C * 2 ^ (γ / 3) with hK2
  have hK10 : 0 < K1 := by positivity
  have hK20 : 0 < K2 := by positivity
  set T := ⌈(D : ℝ) ^ θ⌉₊ with hTdef
  have hDθ : 1 ≤ (D : ℝ) ^ θ := Real.one_le_rpow hDR hθ.le
  have hTge : (D : ℝ) ^ θ ≤ (T : ℝ) := Nat.le_ceil _
  have hTle : (T : ℝ) ≤ 2 * (D : ℝ) ^ θ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (D : ℝ) ^ θ by positivity)
    rw [← hTdef] at this
    linarith
  have hT : 1 ≤ T := by
    have : (1 : ℝ) ≤ (T : ℝ) := hDθ.trans hTge
    exact_mod_cast this
  have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have main : pat n a m E ≤ Cf * m * s + (K1 + K2 + 4) * m * w := by
    by_cases hcase : 2 * (T * m) ≤ D
    · obtain ⟨D', hD'⟩ : ∃ D' : ℕ, D' = (D + 1) / 2 := ⟨_, rfl⟩
      have hD'1 : 1 ≤ D' := by omega
      set δ := C * (D' : ℝ) ^ (-(γ / 3)) with hδ
      have hδ0 : 0 ≤ δ := by positivity
      have hmove : ∀ j ∈ Finset.range T,
          pat n a m E ≤ pat n (a + j * m) m E + ((T : ℝ) * m) * δ := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hjm : j * m + m ≤ T * m := by
          have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)
          rwa [Nat.succ_mul] at this
        have h := shift_bound n m a (j * m) D' C γ
          (fun x hx hxn F => ht n m x D' hD'1 hm hx hxn F) (by omega) (by omega) E
        have hle : ((j * m : ℕ) : ℝ) ≤ (T : ℝ) * m := by
          exact_mod_cast (show j * m ≤ T * m by omega)
        have := (abs_le.1 h).1
        have := mul_le_mul_of_nonneg_right hle hδ0
        linarith
      have hsum := Finset.sum_le_sum hmove
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have havg : pat n a m E
          ≤ (∑ j ∈ Finset.range T, pat n (a + j * m) m E) / T + ((T : ℝ) * m) * δ := by
        rw [div_add' _ _ _ hT0.ne', le_div_iff₀ hT0]
        linarith
      have hfr := hf n m T a (a + T * m) hm hT le_rfl (by omega) E
      rw [← hs] at hfr
      -- the translation term
      have hδle : δ ≤ C * 2 ^ (γ / 3) * (D : ℝ) ^ (-(γ / 3)) := by
        have hhalf : (D : ℝ) / 2 ≤ (D' : ℝ) := by
          have : (D : ℝ) ≤ 2 * (D' : ℝ) := by exact_mod_cast (show D ≤ 2 * D' by omega)
          linarith
        have h := Real.rpow_le_rpow_of_nonpos (z := -(γ / 3)) (by positivity) hhalf (by linarith)
        have e : ((D : ℝ) / 2) ^ (-(γ / 3)) = 2 ^ (γ / 3) * (D : ℝ) ^ (-(γ / 3)) := by
          rw [Real.div_rpow hD0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
            mul_comm]
        rw [e] at h
        rw [hδ, mul_assoc]
        exact mul_le_mul_of_nonneg_left h hC.le
      have htr : ((T : ℝ) * m) * δ ≤ K2 * m * w := by
        have hpow : (D : ℝ) ^ θ * (D : ℝ) ^ (-(γ / 3)) ≤ w := by
          rw [hw, ← Real.rpow_add hD0]
          exact Real.rpow_le_rpow_of_exponent_le hDR (by linarith)
        calc ((T : ℝ) * m) * δ
            ≤ (2 * (D : ℝ) ^ θ * m) * (C * 2 ^ (γ / 3) * (D : ℝ) ^ (-(γ / 3))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hTle (by positivity)) hδle hδ0
                (by positivity)
          _ = K2 * m * ((D : ℝ) ^ θ * (D : ℝ) ^ (-(γ / 3))) := by rw [hK2]; ring
          _ ≤ K2 * m * w := mul_le_mul_of_nonneg_left hpow (by positivity)
      -- the logarithmic term
      have hlog : Cf * Real.log (2 * ((a + T * m : ℕ) : ℝ)) / T ≤ K1 * w := by
        have hR1 : 1 ≤ a + T * m := by
          have := Nat.mul_le_mul hT hm
          omega
        have h2R : (2 : ℝ) * ((a + T * m : ℕ) : ℝ) ≤ 4 * (D : ℝ) := by
          exact_mod_cast (show 2 * (a + T * m) ≤ 4 * D by omega)
        have hpos : (0 : ℝ) < 2 * ((a + T * m : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((a + T * m : ℕ) : ℝ) := by exact_mod_cast hR1
          linarith
        have hl : Real.log (2 * ((a + T * m : ℕ) : ℝ))
            ≤ 4 ^ (θ / 2) * (D : ℝ) ^ (θ / 2) / (θ / 2) := by
          have h := Real.log_le_rpow_div (x := 4 * (D : ℝ)) (by positivity) (half_pos hθ)
          rw [Real.mul_rpow (by norm_num) hD0.le] at h
          exact (Real.log_le_log hpos h2R).trans h
        have hsplit : (D : ℝ) ^ (θ / 2) = w * (D : ℝ) ^ θ := by
          rw [hw, ← Real.rpow_add hD0]
          congr 1
          ring
        rw [div_le_iff₀ hT0]
        calc Cf * Real.log (2 * ((a + T * m : ℕ) : ℝ))
            ≤ Cf * (4 ^ (θ / 2) * (D : ℝ) ^ (θ / 2) / (θ / 2)) :=
              mul_le_mul_of_nonneg_left hl hCf.le
          _ = K1 * w * (D : ℝ) ^ θ := by
              rw [hsplit, hK1]
              field_simp
          _ ≤ K1 * w * (T : ℝ) := mul_le_mul_of_nonneg_left hTge (by positivity)
      have hK1w : K1 * w ≤ K1 * m * w :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK10.le hmR) hw0.le
      have h4w : 0 ≤ 4 * (m : ℝ) * w := by positivity
      linear_combination havg + hfr + htr + hlog + hK1w + h4w
    · have hDT : (D : ℝ) ≤ 4 * m * (D : ℝ) ^ θ := by
        have h1 : (D : ℝ) ≤ 2 * ((T : ℝ) * m) := by
          exact_mod_cast (show D ≤ 2 * (T * m) by omega)
        have h2' := mul_le_mul_of_nonneg_right hTle (show (0 : ℝ) ≤ m by positivity)
        linarith
      have hone : 1 ≤ 4 * m * w := by
        have hpow : (D : ℝ) ^ θ ≤ w * D := by
          have e : w * (D : ℝ) = (D : ℝ) ^ (-(θ / 2) + 1) := by
            rw [Real.rpow_add hD0, Real.rpow_one]
          rw [e]
          exact Real.rpow_le_rpow_of_exponent_le hDR (by linarith)
        have : 1 * (D : ℝ) ≤ 4 * m * w * D := by
          have := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 4 * m by positivity)
          linarith
        exact le_of_mul_le_mul_right this hD0
      have h1 := (pat_mem n a m E).2
      have hz : 0 ≤ Cf * m * s := by positivity
      have hz' : 0 ≤ (K1 + K2) * m * w := by positivity
      linear_combination h1 + hone + hz + hz'
  refine main.trans ?_
  have hx : 0 ≤ (K1 + K2 + 4) * (m : ℝ) * s := by positivity
  have hy : 0 ≤ Cf * (m : ℝ) * w := by positivity
  linear_combination hx + hy

end ComparisonProof

open TransProof ComparisonProof in
/-- L.2034-2040: the first display of `th:unif` for the law of the terminal bits. -/
theorem Comparison_holds : ∀ γ : ℝ, 0 < γ → TransAt γ → BlockFrequency → PileChain → PileLaw →
    WindowProduct → Comparison := by
  intro γ hγ ⟨C, hC, ht⟩ ⟨Cf, hCf, hf⟩ hchain hlaw hprod
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = min (γ / 6) (1 / 2) := ⟨_, rfl⟩
  have hθ : 0 < θ := hθdef ▸ lt_min (by linarith) (by norm_num)
  have hθγ : θ ≤ γ / 6 := hθdef ▸ min_le_left _ _
  have hθ2 : θ ≤ 1 / 2 := hθdef ▸ min_le_right _ _
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ,
      K = Cf + Cf * (2 / θ) * 4 ^ (θ / 2) + 2 * C * 2 ^ (γ / 3) + 4 := ⟨_, rfl⟩
  have h4 : (0 : ℝ) < 4 ^ (θ / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < 2 ^ (γ / 3) := Real.rpow_pos_of_pos two_pos _
  have hK4 : 4 ≤ K := by
    have : 0 ≤ Cf + Cf * (2 / θ) * 4 ^ (θ / 2) + 2 * C * 2 ^ (γ / 3) := by positivity
    linarith
  -- the left sink is the nearer one
  have left : ∀ n m a : ℕ, 1 ≤ m → 2 * a + m ≤ n → ∀ E : Set (Fin m → Bool),
      pat n a m E ≤ 2 * K * m * pat m 0 m E ^ (θ / 4) := by
    intro n m a hm hleft E
    have hfar := far_bound hγ hθ hθγ hθ2 hC hCf ht hf n m a hm hleft E
    rw [← hKdef] at hfar
    have hpr := prod_bound hchain hlaw hprod n a m hm (by omega) E
    have hp0 := (pat_mem m 0 m E).1
    have hp1 := (pat_mem m 0 m E).2
    set p := pat m 0 m E with hp
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hK0 : 0 ≤ K := by linarith
    have hpθ : 0 ≤ p ^ (θ / 4) := Real.rpow_nonneg hp0 _
    rcases hp0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero] at hpr
      exact hpr.trans (by positivity)
    have hhalf : p ^ (1 / 2 : ℝ) ≤ p ^ (θ / 4) :=
      Real.rpow_le_rpow_of_exponent_ge hpos hp1 (by linarith)
    have hD0 : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
    by_cases hD : ((a + 1 : ℕ) : ℝ) ≤ p ^ (-(1 / 2) : ℝ)
    · have e : p ^ (-(1 / 2) : ℝ) * p = p ^ (1 / 2 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one p]
        rw [← Real.rpow_add hpos]
        norm_num
      have h1 : ((a + 1 : ℕ) : ℝ) * p ≤ p ^ (θ / 4) := by
        refine le_trans ?_ hhalf
        rw [← e]
        exact mul_le_mul_of_nonneg_right hD hp0
      push_cast at h1
      calc pat n a m E ≤ ((m : ℝ) + 1) * (((a : ℝ) + 1) * p) := by rw [← mul_assoc]; exact hpr
        _ ≤ (2 * m) * p ^ (θ / 4) :=
            mul_le_mul (by linarith) h1 (by positivity) (by positivity)
        _ ≤ 2 * K * m * p ^ (θ / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ hpθ
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have h1 : ((a + 1 : ℕ) : ℝ) ^ (-(θ / 2)) ≤ p ^ (θ / 4) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -(θ / 2)) (Real.rpow_pos_of_pos hpos _)
          (not_le.1 hD).le (by linarith)
        rw [← Real.rpow_mul hp0] at h
        have e : -(1 / 2) * -(θ / 2) = θ / 4 := by ring
        rwa [e] at h
      have h3 : Real.sqrt p ≤ p ^ (θ / 4) := by rw [Real.sqrt_eq_rpow]; exact hhalf
      refine hfar.trans ?_
      have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h1)
        (show (0 : ℝ) ≤ K * m by positivity)
      linear_combination h5
  refine ⟨θ / 4, 2 * K, by positivity, by positivity, ?_⟩
  intro n m x hm hx hxn E
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases hc : 2 * a + m ≤ n
  · exact left n m a hm hc E
  have h := left n m (n - (a + m)) hm (by omega) ((fun z => z ∘ Fin.rev) ⁻¹' E)
  have e0 : pat m 0 m E = pat m 0 m ((fun z => z ∘ Fin.rev) ⁻¹' E) := by
    have h0 := pat_flip m 0 m (by omega) E
    rwa [show m - (0 + m) = 0 by omega] at h0
  rw [pat_flip n a m (by omega) E, e0]
  exact h

end ArwPaired
