import StoredChipsShape.Claims
import StoredChipsThreshold.KilledWalkGreenBounds
import ArwStacks.Restriction
import ArwPoint.DiscreteMax

/-! # `S_R` near the faces and at distance of order `R` from the origin (`KilledGreenRegularity`,
S l.373)

The bound from `KilledGreenBounds` away from the origin, and the maximum principle on the outer half
of the killing box, which gives the bound linear in the distance to a face. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (centred)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d J n : ℕ}

lemma killedGreen_mem {x : Site d} :
    x ∈ killBox d J n ↔ ∀ i, |x i| < (⌈(J : ℝ) * scale d n⌉₊ : ℤ) := by
  unfold killBox centred
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Ioo, abs_lt]
  simp only [Pi.zero_apply, zero_sub, zero_add]

lemma killedGreen_scale (d : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ scale d n := by
  unfold scale
  exact Real.one_le_rpow (by exact_mod_cast hn) (inv_nonneg.2 (Nat.cast_nonneg d))

private lemma killedGreen_side (d : ℕ) {J n : ℕ} (hJ : 1 ≤ J) (hn : 1 ≤ n) :
    1 ≤ ⌈(J : ℝ) * scale d n⌉₊ := by
  have hR : 0 < scale d n := lt_of_lt_of_le one_pos (killedGreen_scale d hn)
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  exact Nat.ceil_pos.2 (mul_pos hJ0 hR)

lemma killedGreen_nonneg [NeZero d] (hJ : 1 ≤ J) (hn : 1 ≤ n) (x : Site d) :
    0 ≤ greenS d J n x := by
  obtain ⟨C, -, h⟩ := (killedWalkGreenBounds_holds d).1
  have hM := killedGreen_side d hJ hn
  have hsub := (centred_eq_shift (0 : Site d) hM).le
  have h2 := (h _ (by omega) _ (killBox d J n) hsub).2 0 x
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) h2.1

lemma killedGreen_off {x : Site d} (hx : x ∉ killBox d J n) : greenS d J n x = 0 := by
  have h : greenAt d (killBox d J n) 0 x = 0 := dite_eq_right fun h => hx h.2
  unfold greenS
  rw [h, mul_zero]

private lemma killedGreen_green_harm [NeZero d] (V : Finset (Site d)) (h0 : (0 : Site d) ∈ V)
    (x : Site d)
    (hx : x ∈ V) (hx0 : x ≠ 0) : greenAt d V 0 x = nbrAvg (greenAt d V 0) x := by
  have hoff : ∀ y ∉ V, greenAt d V 0 y = 0 := fun y hy => dite_eq_right fun h => hy h.2
  have hpot : pot d V (Pi.single ⟨0, h0⟩ 1) = fun j : V => greenAt d V 0 j := by
    funext j
    unfold pot
    rw [Matrix.mulVec_single_one, greenAt_symm]
    change greenMat d V j ⟨0, h0⟩ = _
    unfold greenAt
    rw [dite_eq_left (show (j : Site d) ∈ V ∧ (0 : Site d) ∈ V from ⟨j.2, h0⟩)]
  have h := ArwStacks.Restrict.pot_eq V (Pi.single ⟨0, h0⟩ 1) ⟨x, hx⟩
  have hne : (⟨x, hx⟩ : V) ≠ ⟨0, h0⟩ := fun e => hx0 (congrArg Subtype.val e)
  rw [hpot, ArwStacks.Restrict.walk_mulVec V _ hoff, Pi.single_eq_of_ne hne] at h
  exact sub_eq_zero.1 h

lemma killedGreen_harm [NeZero d] (hJ : 1 ≤ J) (hn : 1 ≤ n) {x : Site d}
    (hx : x ∈ killBox d J n) (hx0 : x ≠ 0) : greenS d J n x = nbrAvg (greenS d J n) x := by
  have h0 : (0 : Site d) ∈ killBox d J n := killedGreen_mem.2 fun i => by
    have := killedGreen_side d hJ hn
    simp only [Pi.zero_apply, abs_zero]
    omega
  have h := killedGreen_green_harm _ h0 x hx hx0
  unfold greenS nbrAvg
  rw [← Finset.mul_sum, mul_div_assoc]
  exact congrArg _ h

/- `S_R` is bounded at the sites which are at distance of order `R` from the origin. -/
lemma killedGreen_far (h3a : KilledGreenBounds) (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 1 ≤ J) (c : ℝ)
    (hc : 0 < c) : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : Site d,
      c * scale d n ≤ 1 + (supNorm y : ℝ) → greenS d J n y ≤ B := by
  obtain ⟨C, hC, h, -⟩ := h3a d hd J hJ
  rcases hd.eq_or_lt with h2 | h2
  · refine ⟨C * (1 + max (Real.log c⁻¹) 0), by positivity, fun n hn y hy => ?_⟩
    have hR : 0 < scale d n := lt_of_lt_of_le one_pos (killedGreen_scale d hn)
    have hy0 : (0 : ℝ) < 1 + (supNorm y : ℝ) := by positivity
    have hle : scale d n / (1 + (supNorm y : ℝ)) ≤ c⁻¹ := by
      rw [div_le_iff₀ hy0, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact hy
    have hlog := Real.log_le_log (div_pos hR hy0) hle
    refine ((h n hn y).1 h2.symm).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact add_le_add le_rfl (max_le_max hlog le_rfl)
  · refine ⟨C * (c ^ (d - 2))⁻¹, mul_pos hC (inv_pos.2 (pow_pos hc _)), fun n hn y hy => ?_⟩
    have hR : 0 < scale d n := lt_of_lt_of_le one_pos (killedGreen_scale d hn)
    refine ((h n hn y).2 h2).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [show (2 : ℤ) - d = -((d - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos hc _)
      (pow_le_pow_left₀ hc.le ((le_div_iff₀ hR).2 hy) _)

private lemma killedGreen_sum_coord (y : Site d) (i : Fin d) :
    ∑ p : Fin d × Bool, ((nbr y p i : ℤ) : ℝ) = 2 * d * (y i : ℝ) := by
  have h : ∀ k : Fin d, ∑ b : Bool, ((nbr y (k, b) i : ℤ) : ℝ) = 2 * (y i : ℝ) := by
    intro k
    rw [Fintype.sum_bool]
    by_cases hk : i = k
    · subst hk
      simp only [nbr, Function.update_self, ite_true, Bool.false_eq_true, ite_false]
      push_cast
      ring
    · simp only [nbr, Function.update_of_ne hk]
      ring
  rw [Fintype.sum_prod_type]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma killedGreen_nbr_near (y : Site d) (p : Fin d × Bool) (i : Fin d) :
    |nbr y p i - y i| ≤ 1 := by
  by_cases hi : i = p.1
  · subst hi
    simp only [nbr, Function.update_self]
    split_ifs <;> simp
  · simp only [nbr, Function.update_of_ne hi, sub_self, abs_zero, zero_le_one]

/- The bound linear in the distance to a face, by the maximum principle on the outer half. -/
lemma killedGreen_face (h3a : KilledGreenBounds) (d : ℕ) [NeZero d] (hd : 2 ≤ d) (J : ℕ)
    (hJ : 1 ≤ J) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ killBox d J n, ∀ i : Fin d,
      (J : ℝ) * scale d n / 2 ≤ |(x i : ℝ)| →
        greenS d J n x ≤ A * ((⌈(J : ℝ) * scale d n⌉₊ : ℝ) - |(x i : ℝ)|) / scale d n := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  obtain ⟨B, hB, hfar⟩ := killedGreen_far h3a d hd J hJ (J / 2) (by positivity)
  refine ⟨2 * B / J, by positivity, fun n hn x hx i hxi => ?_⟩
  have hR : 0 < scale d n := lt_of_lt_of_le one_pos (killedGreen_scale d hn)
  set M : ℕ := ⌈(J : ℝ) * scale d n⌉₊ with hM
  have hJM : (J : ℝ) * scale d n ≤ M := Nat.le_ceil _
  have key : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → (J : ℝ) * scale d n / 2 ≤ (σ : ℝ) * (x i : ℝ) →
      greenS d J n x ≤ 2 * B / J * ((M : ℝ) - (σ : ℝ) * (x i : ℝ)) / scale d n := by
    intro σ hσ hx2
    set V : Finset (Site d) := (killBox d J n).filter
      fun y => (J : ℝ) * scale d n / 2 ≤ (σ : ℝ) * (y i : ℝ) with hV
    set w : Site d → ℝ := fun y =>
      greenS d J n y - 2 * B / J * ((M : ℝ) - (σ : ℝ) * (y i : ℝ)) / scale d n with hw
    have hsub : ∀ y ∈ V, w y ≤ nbrAvg w y := by
      intro y hy
      rw [hV, Finset.mem_filter] at hy
      have hy0 : y ≠ 0 := by
        intro e
        have h2 := hy.2
        rw [e, Pi.zero_apply, Int.cast_zero, mul_zero] at h2
        have : 0 < (J : ℝ) * scale d n := mul_pos hJ0 hR
        linarith
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
      have h : nbrAvg w y = nbrAvg (greenS d J n) y
          - 2 * B / J * ((M : ℝ) - (σ : ℝ) * (y i : ℝ)) / scale d n := by
        have e : ∑ p : Fin d × Bool, w (nbr y p)
            = (∑ p : Fin d × Bool, greenS d J n (nbr y p))
              - 2 * d * (2 * B / J * ((M : ℝ) - (σ : ℝ) * (y i : ℝ)) / scale d n) := by
          have e1 : ∀ p : Fin d × Bool, w (nbr y p)
              = greenS d J n (nbr y p) - (2 * B / J * M / scale d n
                - 2 * B / J * σ / scale d n * ((nbr y p i : ℤ) : ℝ)) := by
            intro p
            simp only [hw]
            ring
          simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, killedGreen_sum_coord,
            Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          push_cast
          ring
        unfold nbrAvg
        rw [e]
        field_simp
      rw [h, ← killedGreen_harm hJ hn hy.1 hy0]
    have hbd : ∀ y ∈ V, ∀ e, nbr y e ∉ V → w (nbr y e) ≤ 0 := by
      intro y hy e hz
      rw [hV, Finset.mem_filter] at hy
      have hyM := killedGreen_mem.1 hy.1 i
      rw [← hM, abs_lt] at hyM
      have hnear := abs_le.1 (killedGreen_nbr_near y e i)
      set z := nbr y e with hzdef
      have h1 : σ * z i ≤ (M : ℤ) := by rcases hσ with h | h <;> subst h <;> omega
      have h2 : σ * y i - 1 ≤ σ * z i := by rcases hσ with h | h <;> subst h <;> omega
      have h1' : (σ : ℝ) * (z i : ℝ) ≤ M := by exact_mod_cast h1
      have h2' : (σ : ℝ) * (y i : ℝ) - 1 ≤ (σ : ℝ) * (z i : ℝ) := by exact_mod_cast h2
      have hbar : 0 ≤ 2 * B / J * ((M : ℝ) - (σ : ℝ) * (z i : ℝ)) / scale d n :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) hR.le
      simp only [hw]
      by_cases hzV : z ∈ killBox d J n
      · have hlt : (σ : ℝ) * (z i : ℝ) < (J : ℝ) * scale d n / 2 := by
          by_contra hc
          exact hz (hV ▸ Finset.mem_filter.2 ⟨hzV, not_lt.1 hc⟩)
        have hsup : (((z i).natAbs : ℕ) : ℝ) ≤ (supNorm z : ℝ) := by
          exact_mod_cast Finset.le_sup (f := fun k => (z k).natAbs) (Finset.mem_univ i)
        have habs : (σ : ℝ) * (z i : ℝ) ≤ (((z i).natAbs : ℕ) : ℝ) := by
          have : σ * z i ≤ ((z i).natAbs : ℤ) := by
            rcases hσ with h | h <;> subst h <;> omega
          have h3 : ((σ * z i : ℤ) : ℝ) ≤ ((((z i).natAbs : ℕ) : ℤ) : ℝ) := Int.cast_le.2 this
          rw [Int.cast_mul, Int.cast_natCast] at h3
          exact h3
        have hS := hfar n hn z (by have := hy.2; linarith)
        have hB' : B ≤ 2 * B / J * ((M : ℝ) - (σ : ℝ) * (z i : ℝ)) / scale d n := by
          rw [le_div_iff₀ hR]
          have h3 : (J : ℝ) * scale d n / 2 ≤ (M : ℝ) - (σ : ℝ) * (z i : ℝ) := by linarith
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
          field_simp
        linarith
      · rw [killedGreen_off hzV]
        linarith
    have h := ArwPoint.DiscreteMax_holds d V w 0 hsub hbd x
      (hV ▸ Finset.mem_filter.2 ⟨hx, hx2⟩)
    simp only [hw] at h
    linarith
  rcases abs_cases (x i : ℝ) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at hxi ⊢
    have := key 1 (Or.inl rfl) (by simpa using hxi)
    simpa using this
  · rw [h] at hxi ⊢
    have := key (-1) (Or.inr rfl) (by simpa using hxi)
    simpa using this

end HeightStacks.Shape
