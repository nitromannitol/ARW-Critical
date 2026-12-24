/-
One more pending jump costs at most `p μ` for each delivery that its line still has (lines 183-211).
The extra jump is followed as a line which keeps each bit and emits one kept jump; at depth `D + 1`
it is never delivered, and the end value only grows with it.
-/
import LongRange.StepOne.ValStable
import LongRange.StepOne.ValMono

open ArwMonotonicity

namespace ArwLongrange.StepOne

universe u

section

variable {V : Type u} [Fintype V] [DecidableEq V]

lemma fuel_append (D : ℕ) (l₁ l₂ : List (V × ℕ)) :
    fuel D (l₁ ++ l₂) = fuel D l₁ + fuel D l₂ := by
  have _ := ‹Fintype V›
  have _ := ‹DecidableEq V›
  simp [fuel]

/-- A delivery takes its entry out of the fuel. -/
lemma fuel_erase (D : ℕ) (q : List (V × ℕ)) (e : V × ℕ)
    (h : q.find? (fun e => decide (e.2 ≤ D)) = some e) :
    fuel D q = fuel D (q.eraseP (fun e => decide (e.2 ≤ D))) + (2 ^ (D + 1 - e.2) - 1) := by
  have _ := ‹Fintype V›
  have _ := ‹DecidableEq V›
  induction q with
  | nil => simp at h
  | cons d q ih =>
    by_cases hd : d.2 ≤ D
    · rw [List.find?_cons_of_pos (by simpa using hd)] at h
      cases h
      rw [List.eraseP_cons_of_pos (by simpa using hd)]
      simp only [fuel, List.map_cons, List.sum_cons]
      omega
    · rw [List.find?_cons_of_neg (by simpa using hd)] at h
      rw [List.eraseP_cons_of_neg (by simpa using hd)]
      have := ih h
      simp only [fuel, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- The same delivery from two lists which differ by one later entry. -/
private lemma val_same {P : V → V → ℝ} {s p : ℝ} {D : ℕ} {j : V}
    {g : (V → Bool) → List (V × ℕ) → ℝ} (h : Hyp P s p j g) {c : ℝ} {n : ℕ} {a : V → Bool}
    (ha : a j = false) {q q' r₁ r₂ : List (V × ℕ)} {e d : V × ℕ}
    (hf : q.find? (fun e => decide (e.2 ≤ D)) = some d)
    (hf' : q'.find? (fun e => decide (e.2 ≤ D)) = some d)
    (he : q.eraseP (fun e => decide (e.2 ≤ D)) = r₁ ++ r₂)
    (he' : q'.eraseP (fun e => decide (e.2 ≤ D)) = r₁ ++ e :: r₂)
    (hfuel : fuel D q' ≤ n + 1)
    (ih : ∀ a : V → Bool, a j = false → ∀ r : List (V × ℕ), fuel D (r₁ ++ e :: r) ≤ n →
      c * val P s p D (wZero j) g n a (r₁ ++ r) ≤ val P s p D (wZero j) g n a (r₁ ++ e :: r)) :
    c * val P s p D (wZero j) g (n + 1) a q ≤ val P s p D (wZero j) g (n + 1) a q' := by
  obtain ⟨x, m⟩ := d
  have hmD : m ≤ D := by simpa using List.find?_some hf
  have hfe := fuel_erase D q' _ hf'
  rw [he'] at hfe
  simp only [val, hf, hf', he, he', Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun i hi => ?_
  by_cases hb : y = j ∧ b = true
  · have h0 : wZero j y b = 0 := by simp [wZero, hb.1, hb.2]
    simp [h0]
  have ha' : Function.update a y b j = false := by
    by_cases hy : j = y
    · subst hy
      rw [Function.update_self]
      simpa using hb
    · rwa [Function.update_of_ne hy]
  have hfuel' : fuel D (r₁ ++ e :: (r₂ ++ List.replicate i (y, m + 1))) ≤ n := by
    have hrep : fuel D (List.replicate i (y, m + 1)) = i * (2 ^ (D - m) - 1) := by
      simp [fuel, Nat.add_sub_add_right]
    have hsplit : r₁ ++ e :: (r₂ ++ List.replicate i (y, m + 1))
        = (r₁ ++ e :: r₂) ++ List.replicate i (y, m + 1) := by simp
    have h2 : 2 ^ (D + 1 - m) = 2 * 2 ^ (D - m) := by
      rw [show D + 1 - m = (D - m) + 1 by omega, pow_succ, mul_comm]
    have hi2 : i * (2 ^ (D - m) - 1) ≤ 2 * (2 ^ (D - m) - 1) :=
      Nat.mul_le_mul_right _ (by have := Finset.mem_range.1 hi; omega)
    have := Nat.one_le_two_pow (n := D - m)
    rw [hsplit, fuel_append, hrep]
    change fuel D q' = fuel D (r₁ ++ e :: r₂) + (2 ^ (D + 1 - m) - 1) at hfe
    omega
  have key := ih _ ha' _ hfuel'
  rw [← List.append_assoc] at key
  have hK : 0 ≤ P x y * (if b then s else 1 - s) * wZero j y b *
      (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
      (1 - p) ^ (1 + (a y).toNat - b.toNat - i) := by
    have h1 : 0 ≤ (if b then s else 1 - s) := by
      split <;> linarith [h.s_pos, h.s_lt]
    have h2 : 0 ≤ wZero j y b := by
      unfold wZero
      split_ifs <;> norm_num
    have h3 : 0 ≤ 1 - p := by linarith [h.p_le]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.nonneg x y) h1) h2)
      (Nat.cast_nonneg _)) (pow_nonneg h.p_pos.le _)) (pow_nonneg h3 _)
  have happ : r₁ ++ e :: r₂ ++ List.replicate i (y, m + 1)
      = r₁ ++ e :: (r₂ ++ List.replicate i (y, m + 1)) := by simp
  rw [happ, mul_left_comm]
  exact mul_le_mul_of_nonneg_left key hK

theorem ValMore_holds : ValMore.{u} := by
  have hS : ValStable.{u} := ValStable_holds
  have hM : ValMono.{u} := ValMono_holds
  intro V _ _ P s p D j g h a ha q₁ q₂ x m hm n hn
  have hμ : 0 ≤ muOf s := le_min h.s_pos.le (by linarith [h.s_lt])
  have hc : 0 ≤ p * muOf s := mul_nonneg h.p_pos.le hμ
  have hval : ∀ (n : ℕ) (a : V → Bool) (q : List (V × ℕ)), 0 ≤ val P s p D (wZero j) g n a q := by
    intro n a q
    refine (hM V P s p D h.nonneg h.s_pos.le h.s_lt.le h.p_pos.le h.p_le (wZero j) (wZero j) g g
      (fun y b => ⟨?_, le_rfl⟩) (fun a q => ⟨h.g_nonneg a q, le_rfl⟩) n a q).1
    unfold wZero
    split_ifs <;> norm_num
  induction n generalizing a q₁ q₂ x m with
  | zero =>
    have hm1 : m = D + 1 := by
      by_contra hne
      have : 1 < 2 ^ (D + 1 - m) := Nat.one_lt_two_pow (by omega)
      have : 2 ^ (D + 1 - m) - 1 ≤ fuel D (q₁ ++ (x, m) :: q₂) := by
        simp only [fuel, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      omega
    subst hm1
    simpa [val] using h.g_more a q₁ (x, D + 1) q₂
  | succ n ih =>
    rcases h1 : q₁.find? (fun e => decide (e.2 ≤ D)) with _ | d
    swap
    · -- the next delivery is in `q₁`
      have hany := List.mem_of_find?_eq_some h1
      have hpd : decide (d.2 ≤ D) = true := List.find?_some (p := fun e : V × ℕ => decide (e.2 ≤ D)) h1
      refine val_same h ha (r₁ := q₁.eraseP (fun e => decide (e.2 ≤ D))) (r₂ := q₂)
        (e := (x, m)) (d := d) (by simp [List.find?_append, h1])
        (by simp [List.find?_append, h1]) (List.eraseP_append_left (p := fun e : V × ℕ => decide (e.2 ≤ D)) hpd _ hany)
        (List.eraseP_append_left (p := fun e : V × ℕ => decide (e.2 ≤ D)) hpd _ hany) hn fun a ha r hr => ih a ha _ r x m hm hr
    have hnone : ∀ b ∈ q₁, ¬ decide (b.2 ≤ D) = true := List.find?_eq_none.1 h1
    by_cases hmD : m ≤ D
    swap
    · have hm1 : m = D + 1 := by omega
      have hx : ¬ decide (m ≤ D) = true := by simpa using hmD
      rcases h2 : q₂.find? (fun e => decide (e.2 ≤ D)) with _ | d
      · have e1 : (q₁ ++ q₂).find? (fun e => decide (e.2 ≤ D)) = none := by
          rw [List.find?_append, h1, h2]
          rfl
        have e2 : (q₁ ++ (x, m) :: q₂).find? (fun e => decide (e.2 ≤ D)) = none := by
          rw [List.find?_append, h1, List.find?_cons_of_neg (by exact hx), h2]
          rfl
        rw [show D + 1 - m = 0 by omega, pow_zero, one_mul]
        simp only [val, e1, e2]
        exact h.g_more a q₁ (x, m) q₂
      · refine val_same h ha (r₁ := q₁) (r₂ := q₂.eraseP (fun e => decide (e.2 ≤ D)))
          (e := (x, m)) (d := d) (by rw [List.find?_append, h1, h2]; rfl)
          (by rw [List.find?_append, h1, List.find?_cons_of_neg (by exact hx), h2]; rfl)
          (List.eraseP_append_right _ hnone) ?_ hn fun a ha r hr => ih a ha _ r x m hm hr
        rw [List.eraseP_append_right _ hnone, List.eraseP_cons_of_neg (by exact hx)]
    · -- the next delivery is the extra jump: follow one line
      have hx : decide (m ≤ D) = true := by simpa using hmD
      have hfind : (q₁ ++ (x, m) :: q₂).find? (fun e => decide (e.2 ≤ D)) = some (x, m) := by
        rw [List.find?_append, h1, List.find?_cons_of_pos (by exact hx)]
        rfl
      have herase : (q₁ ++ (x, m) :: q₂).eraseP (fun e => decide (e.2 ≤ D)) = q₁ ++ q₂ := by
        rw [List.eraseP_append_right _ hnone, List.eraseP_cons_of_pos (by exact hx)]
      have hfe := fuel_erase D _ _ hfind
      rw [herase] at hfe
      change fuel D (q₁ ++ (x, m) :: q₂) = fuel D (q₁ ++ q₂) + (2 ^ (D + 1 - m) - 1) at hfe
      have h2 : 2 ^ (D + 1 - m) = 2 * 2 ^ (D - m) := by
        rw [show D + 1 - m = (D - m) + 1 by omega, pow_succ, mul_comm]
      have h1le := Nat.one_le_two_pow (n := D - m)
      have hsmall : val P s p D (wZero j) g (n + 1) a (q₁ ++ q₂)
          = val P s p D (wZero j) g n a (q₁ ++ q₂) := by
        rw [hS V P s p D (wZero j) g (n + 1) a (q₁ ++ q₂) (by omega),
          hS V P s p D (wZero j) g n a (q₁ ++ q₂) (by omega)]
      have line : ∀ y, P x y * (p * muOf s) * val P s p D (wZero j) g n a (q₁ ++ q₂ ++ [(y, m + 1)])
          ≤ ∑ b : Bool, ∑ i ∈ Finset.range 3,
            P x y * (if b then s else 1 - s) * wZero j y b *
              (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
              (1 - p) ^ (1 + (a y).toNat - b.toNat - i) *
              val P s p D (wZero j) g n (Function.update a y b)
                (q₁ ++ q₂ ++ List.replicate i (y, m + 1)) := by
        intro y
        have h0 : ∀ (b : Bool) (i : ℕ), 0 ≤ P x y * (if b then s else 1 - s) * wZero j y b *
              (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
              (1 - p) ^ (1 + (a y).toNat - b.toNat - i) *
              val P s p D (wZero j) g n (Function.update a y b)
                (q₁ ++ q₂ ++ List.replicate i (y, m + 1)) := by
          intro b i
          have h1 : 0 ≤ (if b then s else 1 - s) := by
            split <;> linarith [h.s_pos, h.s_lt]
          have h2 : 0 ≤ wZero j y b := by
            unfold wZero
            split_ifs <;> norm_num
          have h3 : 0 ≤ 1 - p := by linarith [h.p_le]
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (h.nonneg x y) h1) h2) (Nat.cast_nonneg _)) (pow_nonneg h.p_pos.le _))
            (pow_nonneg h3 _)) (hval _ _ _)
        refine le_trans ?_ (Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun i _ => h0 b i)
          (Finset.mem_univ (a y)))
        refine le_trans ?_ (Finset.single_le_sum (fun i _ => h0 (a y) i)
          (Finset.mem_range.2 (by norm_num : 1 < 3)))
        have hw : wZero j y (a y) = 1 := by
          unfold wZero
          split
          · rename_i hy
            rw [hy, ha]
            rfl
          · rfl
        have hμle : muOf s ≤ (if a y then s else 1 - s) := by
          unfold muOf
          split
          · exact min_le_left _ _
          · exact min_le_right _ _
        rw [hw, Function.update_eq_self, Nat.add_sub_cancel, Nat.choose_self, Nat.sub_self,
          List.replicate_one, Nat.cast_one, pow_one, pow_zero, mul_one, mul_one, mul_one]
        refine mul_le_mul_of_nonneg_right ?_ (hval _ _ _)
        rw [mul_assoc (P x y)]
        refine mul_le_mul_of_nonneg_left ?_ (h.nonneg x y)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hμle h.p_pos.le
      have hpow : (p * muOf s) ^ (D + 1 - m) = (p * muOf s) * (p * muOf s) ^ (D - m) := by
        rw [show D + 1 - m = (D - m) + 1 by omega, pow_succ, mul_comm]
      have hbig : ∑ y, P x y * (p * muOf s)
            * val P s p D (wZero j) g n a (q₁ ++ q₂ ++ [(y, m + 1)])
          ≤ val P s p D (wZero j) g (n + 1) a (q₁ ++ (x, m) :: q₂) := by
        simp only [val, hfind, herase]
        exact Finset.sum_le_sum fun y _ => line y
      refine le_trans ?_ hbig
      calc (p * muOf s) ^ (D + 1 - m) * val P s p D (wZero j) g (n + 1) a (q₁ ++ q₂)
          = ∑ y, P x y * (p * muOf s)
              * ((p * muOf s) ^ (D - m) * val P s p D (wZero j) g n a (q₁ ++ q₂)) := by
            rw [hsmall, hpow, ← Finset.sum_mul, ← Finset.sum_mul, h.sum_one, one_mul, mul_assoc]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h.nonneg x y) hc)
            have hr : fuel D (q₁ ++ q₂ ++ (y, m + 1) :: []) ≤ n := by
              have : fuel D [(y, m + 1)] = 2 ^ (D - m) - 1 := by
                simp [fuel, Nat.add_sub_add_right]
              rw [fuel_append, this]
              omega
            have := ih a ha (q₁ ++ q₂) [] y (m + 1) (by omega) hr
            rwa [List.append_nil, show D + 1 - (m + 1) = D - m by omega] at this

end

end ArwLongrange.StepOne
