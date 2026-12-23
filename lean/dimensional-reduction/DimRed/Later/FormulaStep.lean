/-
The line formula satisfies one parallel round on the line: after `M²` (stable), and before, at
the sites `i ≤ ⌊√t⌋` (inner) and `i > ⌊√t⌋` (outer).
-/
module

public import DimRed.Later.Pieces

@[expose] public section

namespace DimRed.Later

lemma linP_succ (j i : ℤ) : linP j (i + 1) = linP j i + j - i := by
  have h : (i + 1) * (i + 1 - 1) = i * (i - 1) + i * 2 := by ring
  unfold linP
  rw [h, Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0), mul_add, mul_one]
  ring

lemma linP_pred (j i : ℤ) : linP j (i - 1) = linP j i - j + i - 1 := by
  have h := linP_succ j (i - 1)
  rw [sub_add_cancel] at h
  omega

lemma linP_zero (j : ℤ) : linP j 0 = 0 := by simp [linP]

/-- The first expression of `(line)`, with `t = j² + n`. -/
def innerVal (j n i : ℤ) : ℤ := linP j i + min i (max 0 ((n + i - j) / 2))

lemma lineFormula_stable {M t : ℕ} (ht : M ^ 2 ≤ t) (i : ℤ) : lineFormula M t i = linP M i := by
  unfold lineFormula
  rw [ite_eq_left ht]

/-- For `t < M²` the two expressions of `(line)` agree with the first one up to `⌊√t⌋ + 1`. -/
lemma lineFormula_inner {M t : ℕ} (ht : t < M ^ 2) {i : ℤ} (_hi0 : 0 ≤ i)
    (hi : i ≤ (Nat.sqrt t : ℤ) + 1) :
    lineFormula M t i
      = innerVal (Nat.sqrt t) ((t : ℤ) - (Nat.sqrt t : ℤ) ^ 2) i := by
  unfold lineFormula
  rw [ite_eq_right (by omega)]
  simp only []
  by_cases h : i ≤ (Nat.sqrt t : ℤ)
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    have hij : i = (Nat.sqrt t : ℤ) + 1 := by omega
    have h1 : (Nat.sqrt t : ℤ) ^ 2 ≤ (t : ℤ) := by exact_mod_cast Nat.sqrt_le' t
    have h2 : (t : ℤ) < ((Nat.sqrt t : ℤ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' t
    have h3 : (t : ℤ) = 0 ∨ 1 ≤ (Nat.sqrt t : ℤ) := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · exact Or.inl (by exact_mod_cast h0)
      · exact Or.inr (by exact_mod_cast (Nat.sqrt_pos.2 h0))
    have h4 : (t : ℤ) = 0 → (Nat.sqrt t : ℤ) = 0 := by
      intro h0
      have : t = 0 := by exact_mod_cast h0
      simp [this]
    unfold innerVal
    rw [hij, linP_succ]
    have hP : linP (Nat.sqrt t : ℤ) (Nat.sqrt t : ℤ) + (Nat.sqrt t : ℤ) - (Nat.sqrt t : ℤ)
        = linP (Nat.sqrt t : ℤ) (Nat.sqrt t : ℤ) := by ring
    rw [hP]
    obtain ⟨j, hj⟩ : ∃ j : ℤ, j = (Nat.sqrt t : ℤ) := ⟨_, rfl⟩
    rw [← hj] at h1 h2 h3 h4 ⊢
    have hj0 : 0 ≤ j := by rw [hj]; positivity
    have htri : linP j j * 2 = j ^ 2 + j := by
      have hd : (2 : ℤ) ∣ j * (j - 1) := (Int.even_mul_pred_self j).two_dvd
      have := Int.ediv_mul_cancel hd
      unfold linP
      linear_combination (-1 : ℤ) * this
    obtain ⟨p, hp⟩ : ∃ p : ℤ, p = linP j j := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (t : ℤ) - j ^ 2 := ⟨_, rfl⟩
    have hn2 : n ≤ 2 * j := by
      have : ((j + 1) ^ 2 : ℤ) = j ^ 2 + 2 * j + 1 := by ring
      omega
    have ht2 : (t : ℤ) = 2 * p - j + n := by omega
    have hsq : j ≤ j ^ 2 := Int.le_self_sq j
    rw [← hp, ← hn]
    omega

/-- The second expression of `(line)`, valid from `⌊√t⌋` outwards. -/
lemma lineFormula_outer {M t : ℕ} (ht : t < M ^ 2) {i : ℤ} (hi : (Nat.sqrt t : ℤ) ≤ i) :
    lineFormula M t i = min (t : ℤ) (((t : ℤ) + i) / 2) := by
  have hj0 : (0 : ℤ) ≤ (Nat.sqrt t : ℤ) := by positivity
  rcases lt_or_eq_of_le hi with h | h
  · unfold lineFormula
    rw [ite_eq_right (by omega)]
    simp only []
    rw [ite_eq_right (by omega)]
  · rw [lineFormula_inner ht (by omega) (by omega), ← h]
    have h1 : (Nat.sqrt t : ℤ) ^ 2 ≤ (t : ℤ) := by exact_mod_cast Nat.sqrt_le' t
    have h2 : (t : ℤ) < ((Nat.sqrt t : ℤ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' t
    obtain ⟨j, hj⟩ : ∃ j : ℤ, j = (Nat.sqrt t : ℤ) := ⟨_, rfl⟩
    rw [← hj] at h1 h2 hj0 ⊢
    have htri : linP j j * 2 = j ^ 2 + j := by
      have hd : (2 : ℤ) ∣ j * (j - 1) := (Int.even_mul_pred_self j).two_dvd
      have := Int.ediv_mul_cancel hd
      unfold linP
      linear_combination (-1 : ℤ) * this
    have hsq : j ≤ j ^ 2 := Int.le_self_sq j
    unfold innerVal
    obtain ⟨p, hp⟩ : ∃ p : ℤ, p = linP j j := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (t : ℤ) - j ^ 2 := ⟨_, rfl⟩
    have hn2 : n ≤ 2 * j := by
      have : ((j + 1) ^ 2 : ℤ) = j ^ 2 + 2 * j + 1 := by ring
      omega
    have ht2 : (t : ℤ) = 2 * p - j + n := by omega
    rw [← hp, ← hn]
    omega

theorem formulaStepStable_holds : FormulaStepStable := by
  intro N t i ht hi1 hiM
  unfold LineStepAt farValue
  rw [lineFormula_stable ht, lineFormula_stable (by omega : (sideHalf N) ^ 2 ≤ t + 1)]
  simp only [lineFormula_stable ht]
  rw [ite_eq_right, add_zero]
  rw [linP_pred]
  by_cases h : i = (sideHalf N : ℤ)
  · rw [ite_eq_left h, ← h]
    by_cases hN : Even N
    · rw [ite_eq_left hN]; omega
    · rw [ite_eq_right hN, linP_pred]; omega
  · rw [ite_eq_right h, linP_succ]; omega

theorem formulaStepInner_holds : FormulaStepInner := by
  intro N t i ht hi1 hiM hij
  have h1 : (Nat.sqrt t : ℤ) ^ 2 ≤ (t : ℤ) := by exact_mod_cast Nat.sqrt_le' t
  have h2 : (t : ℤ) < ((Nat.sqrt t : ℤ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' t
  have hjM : Nat.sqrt t < sideHalf N := by
    rw [Nat.sqrt_lt']
    exact ht
  have hiM' : i ≠ (sideHalf N : ℤ) := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = (Nat.sqrt t : ℤ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (t : ℤ) - j ^ 2 := ⟨_, rfl⟩
  have hn2 : n ≤ 2 * j := by
    have : ((j + 1) ^ 2 : ℤ) = j ^ 2 + 2 * j + 1 := by ring
    rw [← hj] at h2
    omega
  have hn0 : 0 ≤ n := by rw [← hj] at h1; omega
  have hcur : ∀ a : ℤ, 0 ≤ a → a ≤ j + 1 → lineFormula (sideHalf N) t a = innerVal j n a := by
    intro a ha0 ha
    rw [hn, hj]
    exact lineFormula_inner ht ha0 (hj ▸ ha)
  have hnext : lineFormula (sideHalf N) (t + 1) i = innerVal j (n + 1) i := by
    by_cases hlt : n < 2 * j
    · have hs : Nat.sqrt (t + 1) = Nat.sqrt t := by
        symm
        rw [Nat.eq_sqrt']
        refine ⟨le_trans (Nat.sqrt_le' t) (Nat.le_succ t), ?_⟩
        have : (t : ℤ) + 1 < (j + 1) ^ 2 := by
          have e : ((j + 1) ^ 2 : ℤ) = j ^ 2 + 2 * j + 1 := by ring
          omega
        rw [hj] at this
        exact_mod_cast this
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt ht) with h | h
      · rw [lineFormula_inner h (by omega) (by rw [hs]; omega), hs, ← hj]
        congr 1
        push_cast
        omega
      · -- `t + 1 = M²` forces `n = 2 j`
        exfalso
        have h' : t + 1 = (sideHalf N) ^ 2 := h
        have : Nat.sqrt (t + 1) = sideHalf N := by rw [h', Nat.sqrt_eq']
        omega
    · have hn' : n = 2 * j := by omega
      have ht1 : t + 1 = (Nat.sqrt t + 1) ^ 2 := by
        have : (t : ℤ) + 1 = (j + 1) ^ 2 := by
          have e : ((j + 1) ^ 2 : ℤ) = j ^ 2 + 2 * j + 1 := by ring
          omega
        rw [hj] at this
        exact_mod_cast this
      have hrhs : innerVal j (n + 1) i = linP (j + 1) i := by
        have e : linP (j + 1) i = linP j i + i := by unfold linP; ring
        unfold innerVal
        rw [e]
        congr 1
        omega
      rw [hrhs]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt ht) with h | h
      · have hs : Nat.sqrt (t + 1) = Nat.sqrt t + 1 := by rw [ht1, Nat.sqrt_eq']
        rw [lineFormula_inner h (by omega) (by rw [hs]; push_cast; omega), hs]
        have e0 : ((t + 1 : ℕ) : ℤ) - ((Nat.sqrt t + 1 : ℕ) : ℤ) ^ 2 = 0 := by
          rw [sub_eq_zero]
          exact_mod_cast ht1
        rw [e0]
        push_cast
        rw [← hj]
        have e1 : min i (max 0 ((0 + i - (j + 1)) / 2)) = 0 := by omega
        unfold innerVal
        rw [e1, add_zero]
      · have h' : t + 1 = (sideHalf N) ^ 2 := h
        have hM : sideHalf N = Nat.sqrt t + 1 := by
          have : (sideHalf N) ^ 2 = (Nat.sqrt t + 1) ^ 2 := by rw [← h', ← ht1]
          exact Nat.pow_left_injective (by norm_num) this
        rw [lineFormula_stable (le_of_eq h'.symm), hM]
        push_cast
        rw [← hj]
  unfold LineStepAt
  simp only [ite_eq_right hiM']
  rw [hnext, hcur i (by omega) (by omega), hcur (i - 1) (by omega) (by omega),
    hcur (i + 1) (by omega) (by omega)]
  unfold innerVal
  rw [linP_pred, linP_succ]
  rw [← hj] at hij
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = linP j i := ⟨_, rfl⟩
  rw [← hp]
  split_ifs <;> omega

theorem formulaStepOuter_holds : FormulaStepOuter := by
  intro N t i ht hi1 hiM hij
  have hj0 : (0 : ℤ) ≤ (Nat.sqrt t : ℤ) := by positivity
  have hcur : ∀ a : ℤ, (Nat.sqrt t : ℤ) ≤ a →
      lineFormula (sideHalf N) t a = min (t : ℤ) (((t : ℤ) + a) / 2) :=
    fun a ha => lineFormula_outer ht ha
  have hnext : lineFormula (sideHalf N) (t + 1) i
      = min ((t : ℤ) + 1) (((t : ℤ) + 1 + i) / 2) := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt ht) with h | h
    · have hs : (Nat.sqrt (t + 1) : ℤ) ≤ i := by
        have := Nat.sqrt_succ_le_succ_sqrt t
        have : Nat.sqrt (t + 1) ≤ Nat.sqrt t + 1 := this
        omega
      have h' : t + 1 < (sideHalf N) ^ 2 := h
      rw [lineFormula_outer h' hs]
      push_cast
      rfl
    · have h' : t + 1 = (sideHalf N) ^ 2 := h
      have hjM : Nat.sqrt t < sideHalf N := by
        rw [Nat.sqrt_lt']
        exact ht
      have hM : sideHalf N = Nat.sqrt t + 1 := by
        have h1 : Nat.sqrt (t + 1) = sideHalf N := by rw [h', Nat.sqrt_eq']
        have h2 : Nat.sqrt (t + 1) ≤ Nat.sqrt t + 1 := Nat.sqrt_succ_le_succ_sqrt t
        omega
      have hiM2 : i = (sideHalf N : ℤ) := by omega
      rw [lineFormula_stable (le_of_eq h'.symm), hiM2]
      have htri : linP (sideHalf N) (sideHalf N) * 2
          = (sideHalf N : ℤ) ^ 2 + (sideHalf N : ℤ) := by
        have hd : (2 : ℤ) ∣ (sideHalf N : ℤ) * ((sideHalf N : ℤ) - 1) :=
          (Int.even_mul_pred_self _).two_dvd
        have := Int.ediv_mul_cancel hd
        unfold linP
        linear_combination (-1 : ℤ) * this
      have ht' : (t : ℤ) + 1 = (sideHalf N : ℤ) ^ 2 := by exact_mod_cast h'
      have hle : (sideHalf N : ℤ) ≤ (sideHalf N : ℤ) ^ 2 := Int.le_self_sq _
      omega
  unfold LineStepAt farValue
  rw [hnext, hcur i (by omega), hcur (i - 1) (by omega)]
  by_cases h : i = (sideHalf N : ℤ)
  · rw [ite_eq_left h]
    by_cases hN : Even N
    · rw [ite_eq_left hN, ← h, hcur i (by omega)]
      split_ifs <;> omega
    · rw [ite_eq_right hN, ← h, hcur (i - 1) (by omega)]
      split_ifs <;> omega
  · rw [ite_eq_right h, hcur (i + 1) (by omega)]
    split_ifs <;> omega

end DimRed.Later
