/-
`localization.tex` l.611-613: the simple walk visits a given site at distance at most `L`
within `2 d L^2 + 1` steps with a probability which is at least a power of `1 / L`.

As in the text, the steps are split between the coordinates: `K i` steps in coordinate `i`, then
`d` walks in one dimension. Any power of `L` suffices, so elementary bounds replace Stirling's
formula, and `K i` is `2 L^2` or `2 L^2 - 1` with the parity of the displacement.
-/
import Localization.Pieces

open ArwMonotonicity ArwDensity
open scoped NNReal ENNReal Classical Nat

namespace ArwLocalization

variable {d : ℕ}

/-! ### The walk which does not stop -/

/-- Probability that the simple walk from `x` is at `j` after `n` steps. -/
private noncomputable def atP (j : Site d) : ℕ → Site d → ℝ
  | 0, x => if x = j then 1 else 0
  | n + 1, x => (∑ e : Fin d × Bool, atP j n (nbr x e)) / (2 * d)

private lemma atP_nonneg (j : Site d) (n : ℕ) (x : Site d) : 0 ≤ atP j n x := by
  induction n generalizing x with
  | zero => unfold atP; split_ifs <;> norm_num
  | succ n ih =>
    unfold atP
    exact div_nonneg (Finset.sum_nonneg fun e _ => ih _) (by positivity)

private lemma atP_le_one (j : Site d) (n : ℕ) (x : Site d) : atP j n x ≤ 1 := by
  induction n generalizing x with
  | zero => unfold atP; split_ifs <;> norm_num
  | succ n ih =>
    unfold atP
    refine div_le_one_of_le₀ ?_ (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun e _ => ih _).trans_eq ?_
    simp [mul_comm]

private lemma hitP_nonneg (j : Site d) (n : ℕ) (x : Site d) : 0 ≤ hitP d j n x := by
  induction n generalizing x with
  | zero => unfold hitP; split_ifs <;> norm_num
  | succ n ih =>
    unfold hitP
    split_ifs
    · norm_num
    · exact div_nonneg (Finset.sum_nonneg fun e _ => ih _) (by positivity)

private lemma atP_le_hitP (j : Site d) (h n : ℕ) (x : Site d) (hn : h ≤ n) :
    atP j h x ≤ hitP d j n x := by
  induction h generalizing n x with
  | zero =>
    cases n with
    | zero => exact le_of_eq (by simp [atP, hitP])
    | succ n =>
      by_cases hx : x = j
      · simp [atP, hitP, hx]
      · simp only [atP, ite_eq_right hx]
        exact hitP_nonneg _ _ _
  | succ h ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    by_cases hx : x = j
    · refine (atP_le_one _ _ _).trans_eq ?_
      simp [hitP, hx]
    · simp only [atP, hitP, ite_eq_right hx]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun e _ => ih m _ (by omega)) (by positivity)

/-! ### The walk in one dimension -/

/-- Probability that the walk on `ℤ` makes the displacement `a` in `k` steps. -/
private noncomputable def line : ℕ → ℤ → ℝ
  | 0, a => if a = 0 then 1 else 0
  | k + 1, a => (line k (a - 1) + line k (a + 1)) / 2

private lemma line_nonneg (k : ℕ) (a : ℤ) : 0 ≤ line k a := by
  induction k generalizing a with
  | zero => unfold line; split_ifs <;> norm_num
  | succ k ih =>
    unfold line
    have := ih (a - 1)
    have := ih (a + 1)
    positivity

private lemma line_neg (k : ℕ) (a : ℤ) : line k (-a) = line k a := by
  induction k generalizing a with
  | zero => simp [line]
  | succ k ih =>
    simp only [line]
    rw [show -a - 1 = -(a + 1) by ring, show -a + 1 = -(a - 1) by ring, ih, ih, add_comm]

private lemma line_far (k : ℕ) (a : ℤ) (h : a < -k) : line k a = 0 := by
  induction k generalizing a with
  | zero => simp only [line]; exact ite_eq_right (by omega)
  | succ k ih =>
    simp only [line]
    rw [ih _ (by omega), ih _ (by omega)]
    norm_num

private lemma line_choose (k h : ℕ) : line k (2 * h - k) = (k.choose h : ℝ) / 2 ^ k := by
  induction k generalizing h with
  | zero =>
    cases h with
    | zero => simp [line]
    | succ h =>
      simp only [line]
      rw [ite_eq_right (by omega)]
      simp
  | succ k ih =>
    simp only [line]
    cases h with
    | zero =>
      rw [line_far k _ (by omega),
        show (2 * ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - k by
          push_cast; ring, ih 0]
      simp [pow_succ]
      ring
    | succ h =>
      rw [show (2 * ((h + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) - 1) = 2 * (h : ℤ) - k by
          push_cast; ring,
        show (2 * ((h + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) = 2 * ((h + 1 : ℕ) : ℤ) - k by
          push_cast; ring,
        ih, ih, Nat.choose_succ_succ', pow_succ]
      push_cast
      ring

/-- After about `2 L^2` steps every displacement of the right parity and of size at most `L` has
probability at least `1 / (9 L^2)`. -/
private lemma line_lower (L k : ℕ) (hL : 1 ≤ L) (hk : 2 * L ^ 2 ≤ k + 1) (hk' : k ≤ 2 * L ^ 2)
    (a : ℕ) (ha : a ≤ L) (hpar : a % 2 = k % 2) : 1 / (9 * (L : ℝ) ^ 2) ≤ line k a := by
  have hL2 : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
  have hak : a ≤ k := by
    by_contra h
    have : L = 1 := by
      by_contra h1
      have : 2 * L ≤ L ^ 2 := by nlinarith [show 2 ≤ L by omega]
      omega
    subst this
    omega
  set h0 := (k + 1) / 2 with hh0
  set h := (k + a) / 2 with hh
  have e : (a : ℤ) = 2 * (h : ℤ) - k := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have step : ∀ t, h0 + t ≤ h →
      (k.choose h0 : ℝ) * Real.exp (-(2 / L)) ^ t ≤ k.choose (h0 + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      set m := h0 + t with hm
      have h1 : (k.choose (m + 1) : ℝ) * (m + 1) = k.choose m * ((k : ℝ) - m) := by
        have := Nat.choose_succ_right_eq k m
        have hmk : m ≤ k := by omega
        rw [← Nat.cast_sub hmk]
        exact_mod_cast this
      have h2 : (L : ℝ) ^ 2 ≤ 2 * ((k : ℝ) - m) := by
        have : L ^ 2 + 2 * m ≤ 2 * k := by
          have : L ^ 2 + L ≤ k + 2 := by
            rcases Nat.lt_or_ge L 2 with h | h
            · have : L = 1 := by omega
              subst this; omega
            · have : 2 * L ≤ L ^ 2 := by nlinarith
              omega
          omega
        have := (Nat.cast_le (α := ℝ)).2 this
        push_cast at this
        linarith
      have h3 : (2 * m + 1 : ℝ) - k ≤ L := by
        have : 2 * m + 1 ≤ k + L := by omega
        have := (Nat.cast_le (α := ℝ)).2 this
        push_cast at this
        linarith
      have hkm : (0 : ℝ) < (k : ℝ) - m := by
        have : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
        linarith
      have h4 : (m : ℝ) + 1 ≤ ((k : ℝ) - m) * Real.exp (2 / L) := by
        have h5 : (2 * m + 1 : ℝ) - k ≤ ((k : ℝ) - m) * (2 / L) := by
          refine h3.trans ?_
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          nlinarith
        have h6 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 / (L : ℝ))) hkm.le
        linarith
      have h7 : (k.choose m : ℝ) * Real.exp (-(2 / L)) ≤ k.choose (m + 1) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have hm1 : (0 : ℝ) < m + 1 := by positivity
        refine le_of_mul_le_mul_right ?_ hkm
        rw [← h1]
        refine (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans_eq (by ring)
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_nonneg _)).trans h7
  have h1 := step (h - h0) (by omega)
  rw [show h0 + (h - h0) = h by omega] at h1
  have hmid : k.choose h0 = k.choose (k / 2) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hsum : (2 : ℝ) ^ k ≤ (k + 1) * k.choose h0 := by
    have h2 : ∑ i ∈ Finset.range (k + 1), k.choose i ≤ (k + 1) * k.choose (k / 2) :=
      (Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.choose_le_middle i k).trans (by simp)
    rw [Nat.sum_range_choose, ← hmid] at h2
    exact_mod_cast h2
  have h3 : Real.exp (-1) ≤ Real.exp (-(2 / L)) ^ (h - h0) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff, ← mul_div_assoc,
      div_le_one (by positivity)]
    have : (h - h0) * 2 ≤ L := by omega
    exact_mod_cast this
  have h4 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) Real.exp_one_lt_three.le
  have h5 : (k : ℝ) + 1 ≤ 3 * L ^ 2 := by
    have : k + 1 ≤ 3 * L ^ 2 := by omega
    exact_mod_cast this
  rw [e, line_choose, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h6 : (k.choose h0 : ℝ) * (1 / 3) ≤ k.choose h :=
    (mul_le_mul_of_nonneg_left (h4.trans h3) (Nat.cast_nonneg _)).trans h1
  calc (2 : ℝ) ^ k ≤ (k + 1) * k.choose h0 := hsum
    _ ≤ (3 * L ^ 2) * (3 * k.choose h) :=
        mul_le_mul h5 (by linarith) (Nat.cast_nonneg _) (by positivity)
    _ = (k.choose h : ℝ) * (9 * L ^ 2) := by ring

/-! ### The steps of each coordinate -/

/-- Probability that `K i` of the steps are in coordinate `i`, for every `i`. -/
private noncomputable def wt (K : Fin d → ℕ) : ℝ :=
  (∑ i, K i)! / ((∏ i, ((K i)! : ℝ)) * d ^ (∑ i, K i))

/-- `m! m^k ≤ k! m^m`: the factorial lies above its tangent at `m`. -/
private lemma factorial_tangent (m k : ℕ) : m ! * m ^ k ≤ k ! * m ^ m := by
  rcases le_or_gt m k with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : m ! * m ^ t ≤ (m + t)! :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) t)).trans
        Nat.factorial_mul_pow_le_factorial
    calc m ! * m ^ (m + t) = (m ! * m ^ t) * m ^ m := by rw [pow_add]; ring
      _ ≤ (m + t)! * m ^ m := Nat.mul_le_mul_right _ h1
  · have h1 : m ! ≤ k ! * m ^ (m - k) := by
      have h2 := Nat.factorial_mul_descFactorial (Nat.sub_le m k)
      rw [Nat.sub_sub_self h.le] at h2
      rw [← h2]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    refine (Nat.mul_le_mul_right _ h1).trans_eq ?_
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h.le]

private lemma wt_lower (hd : 1 ≤ d) (m : ℕ) (hm : 1 ≤ m) (K : Fin d → ℕ)
    (hK : ∀ i, K i = m ∨ K i + 1 = m) : ((((∑ i, K i) + 1 : ℕ) : ℝ) ^ d)⁻¹ ≤ wt K := by
  set n := ∑ i, K i with hn
  have h1 : ∀ i, (K i)! * m ^ m = m ! * m ^ K i := by
    intro i
    rcases hK i with h | h
    · rw [h]
    · have e1 : m ! = m * (K i)! := by
        conv_lhs => rw [← h]
        rw [Nat.factorial_succ, h]
      have e2 : m ^ m = m ^ K i * m := by
        rw [← pow_succ, h]
      rw [e1, e2]
      ring
  have hmin : ∀ K' : Fin d → ℕ, ∑ i, K' i = n → ∏ i, (K i)! ≤ ∏ i, (K' i)! := by
    intro K' hK'
    have h2 : ∏ i, ((K i)! * m ^ m) ≤ ∏ i, ((K' i)! * m ^ m) := by
      rw [Finset.prod_congr rfl fun i _ => h1 i]
      refine le_of_eq_of_le ?_ (Finset.prod_le_prod fun i _ => factorial_tangent m (K' i))
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, hK']
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h2
    exact Nat.le_of_mul_le_mul_right h2 (Finset.prod_pos fun _ _ => pow_pos (by omega) _)
  have hmul : ∀ K' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) n,
      Nat.multinomial Finset.univ K' ≤ Nat.multinomial Finset.univ K := by
    intro K' hK'
    have h2 := (Finset.mem_piAntidiag.1 hK').1
    refine Nat.le_of_mul_le_mul_left ?_ (Finset.prod_pos fun i (_ : i ∈ Finset.univ) =>
      Nat.factorial_pos (K i))
    rw [Nat.multinomial_spec, ← hn, ← h2, ← Nat.multinomial_spec Finset.univ K']
    exact Nat.mul_le_mul_right _ (hmin K' h2)
  have hcard : (Finset.piAntidiag (Finset.univ : Finset (Fin d)) n).card ≤ (n + 1) ^ d := by
    refine (Finset.card_le_card
      (t := Fintype.piFinset fun _ : Fin d => Finset.range (n + 1)) fun K' hK' => ?_).trans
      (by simp)
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    rw [← (Finset.mem_piAntidiag.1 hK').1]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have htot : d ^ n ≤ (n + 1) ^ d * Nat.multinomial Finset.univ K := by
    have h2 := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℕ)) n
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      one_pow, Finset.prod_const_one, Nat.cast_id] at h2
    rw [h2]
    exact (Finset.sum_le_card_nsmul _ _ _ hmul).trans (Nat.mul_le_mul_right _ hcard)
  have hwt : wt K = (Nat.multinomial Finset.univ K : ℝ) / d ^ n := by
    have h2 := Nat.multinomial_spec Finset.univ K
    have hP : (∏ i, ((K i)! : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    unfold wt
    rw [← hn, show ((n ! : ℕ) : ℝ)
        = (∏ i, ((K i)! : ℝ)) * Nat.multinomial Finset.univ K by
      rw [hn, ← h2]; push_cast; rfl, mul_div_mul_left _ _ hP]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [hwt, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast htot

/-- The sum over the first step of the weights. -/
private lemma wt_step (hd : 1 ≤ d) (n : ℕ) (K : Fin d → ℕ) (hK : ∑ i, K i = n + 1) :
    ∑ i, (if 1 ≤ K i then wt (Function.update K i (K i - 1)) else 0) = d * wt K := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hP : (∏ i, ((K i)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h1 : ∀ i, (if 1 ≤ K i then wt (Function.update K i (K i - 1)) else 0)
      = (K i : ℝ) * (n ! / ((∏ l, ((K l)! : ℝ)) * d ^ n)) := by
    intro i
    split_ifs with h
    swap
    · rw [show K i = 0 by omega]
      simp
    set K' := Function.update K i (K i - 1) with hK'
    have hs : ∑ l, K' l = n := by
      have h2 := Finset.sum_update_of_mem (Finset.mem_univ i) K (K i - 1)
      have h3 := Finset.add_sum_erase Finset.univ K (Finset.mem_univ i)
      rw [Finset.sdiff_singleton_eq_erase] at h2
      rw [hK', h2]
      omega
    have hp : (∏ l, ((K' l)! : ℝ)) * K i = ∏ l, ((K l)! : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l => ((K' l)! : ℝ)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun l => ((K l)! : ℝ)) (Finset.mem_univ i),
        Finset.prod_congr rfl (g := fun l => ((K l)! : ℝ)) fun l hl => by
          rw [hK', Function.update_of_ne (Finset.ne_of_mem_erase hl)]]
      have h4 : (K i)! = K i * (K' i)! := by
        rw [hK', Function.update_self, Nat.mul_factorial_pred (by omega)]
      rw [h4]
      push_cast
      ring
    have hP' : (∏ l, ((K' l)! : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hKi : (K i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    unfold wt
    rw [hs, ← hp]
    field_simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, ← Nat.cast_sum, hK]
  unfold wt
  rw [hK, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

private lemma atP_lower (hd : 1 ≤ d) (j : Site d) (n : ℕ) (K : Fin d → ℕ) (hK : ∑ i, K i = n)
    (x : Site d) : wt K * ∏ i, line (K i) (j i - x i) ≤ atP j n x := by
  induction n generalizing K x with
  | zero =>
    have h0 : ∀ i, K i = 0 := fun i =>
      Finset.sum_eq_zero_iff.1 hK i (Finset.mem_univ _)
    have hw : wt K = 1 := by simp [wt, h0]
    rw [hw, one_mul]
    by_cases hx : x = j
    · simp [atP, hx, h0, line]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      · exact atP_nonneg _ _ _
      · rw [h0 i]
        exact ite_eq_right (sub_ne_zero.2 (Ne.symm hi))
  | succ n ih =>
    set B := ∏ i, line (K i) (j i - x i) with hB
    have key : ∀ i, 2 * ((if 1 ≤ K i then wt (Function.update K i (K i - 1)) else 0) * B)
        ≤ ∑ s : Bool, atP j n (nbr x (i, s)) := by
      intro i
      split_ifs with h
      swap
      · rw [zero_mul, mul_zero]
        exact Finset.sum_nonneg fun _ _ => atP_nonneg _ _ _
      set K' := Function.update K i (K i - 1) with hK'
      have hs : ∑ l, K' l = n := by
        have h2 := Finset.sum_update_of_mem (Finset.mem_univ i) K (K i - 1)
        have h3 := Finset.add_sum_erase Finset.univ K (Finset.mem_univ i)
        rw [Finset.sdiff_singleton_eq_erase] at h2
        rw [hK', h2]
        omega
      set R := ∏ l ∈ Finset.univ.erase i, line (K l) (j l - x l) with hR
      have hprod : ∀ s : Bool, ∏ l, line (K' l) (j l - nbr x (i, s) l)
          = line (K i - 1) (j i - x i - if s then 1 else -1) * R := by
        intro s
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · rw [hK', Function.update_self,
            show nbr x (i, s) i = x i + if s then 1 else -1 by simp [ArwMonotonicity.nbr],
            sub_add_eq_sub_sub]
        · refine Finset.prod_congr rfl fun l hl => ?_
          have hl' := Finset.ne_of_mem_erase hl
          rw [hK', Function.update_of_ne hl',
            show nbr x (i, s) l = x l by simp [ArwMonotonicity.nbr, Function.update_of_ne hl']]
      have hBR : B = line (K i) (j i - x i) * R :=
        (Finset.mul_prod_erase Finset.univ (fun l => line (K l) (j l - x l))
          (Finset.mem_univ i)).symm
      have hline : line (K i) (j i - x i)
          = (line (K i - 1) (j i - x i - 1) + line (K i - 1) (j i - x i + 1)) / 2 := by
        conv_lhs => rw [show K i = K i - 1 + 1 by omega]
        rfl
      rw [Fintype.sum_bool]
      refine le_trans (le_of_eq ?_) (add_le_add (ih K' hs (nbr x (i, true)))
        (ih K' hs (nbr x (i, false))))
      rw [hprod, hprod, hBR, hline]
      simp only [ite_true, Bool.false_eq_true, ite_false, sub_neg_eq_add]
      ring
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
    rw [← Finset.mul_sum, ← Finset.sum_mul, wt_step hd n K hK, ← Fintype.sum_prod_type'
      (f := fun i s => atP j n (nbr x (i, s)))] at hsum
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    unfold atP
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hsum
    ring

theorem Hit_holds : Hit := by
  intro d hd
  refine ⟨(((9 * (2 * d + 1)) ^ d : ℕ) : ℝ)⁻¹, ((4 * d : ℕ) : ℝ),
    inv_pos.2 (Nat.cast_pos.2 (by positivity)), fun L hL x j hj => ?_⟩
  have hja : ∀ i, (j i - x i).natAbs ≤ L := by
    intro i
    simp only [ballAt, ArwDensity.shift, ArwDensity.box, Finset.mem_map_equiv,
      Fintype.mem_piFinset, Finset.mem_Icc] at hj
    have h := hj i
    have e : (Equiv.addRight x).symm j i = j i - x i := by simp [sub_eq_add_neg]
    rw [e] at h
    omega
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  set K : Fin d → ℕ := fun i => 2 * L ^ 2 - (j i - x i).natAbs % 2 with hK
  have hKm : ∀ i, K i = 2 * L ^ 2 ∨ K i + 1 = 2 * L ^ 2 := fun i => by
    simp only [hK]
    omega
  set n := ∑ i, K i with hn
  have hnle : n ≤ d * (2 * L ^ 2) :=
    (Finset.sum_le_card_nsmul _ _ (2 * L ^ 2) fun i _ => by
      have := hKm i; omega).trans (by simp)
  have hline : ∀ i, 1 / (9 * (L : ℝ) ^ 2) ≤ line (K i) (j i - x i) := by
    intro i
    have h := line_lower L (K i) hL (by have := hKm i; omega) (by have := hKm i; omega)
      (j i - x i).natAbs (hja i) (by simp only [hK]; omega)
    rcases Int.natAbs_eq (j i - x i) with e | e
    · rwa [← e] at h
    · rw [e, line_neg]
      exact h
  have hwt := wt_lower (by omega : 1 ≤ d) (2 * L ^ 2) (by omega) K hKm
  rw [← hn] at hwt
  have h1 := atP_lower (by omega : 1 ≤ d) j n K hn.symm x
  refine le_trans ?_ (h1.trans (atP_le_hitP j n _ x (by nlinarith)))
  have h2 : ((((2 * d + 1) * L ^ 2 : ℕ) : ℝ) ^ d)⁻¹ ≤ wt K := by
    refine le_trans (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 ?_) d)) hwt
    nlinarith
  have h3 : (1 / (9 * (L : ℝ) ^ 2)) ^ d ≤ ∏ i, line (K i) (j i - x i) := by
    refine le_trans (le_of_eq ?_)
      (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hline i)
    simp
  refine le_trans (le_of_eq ?_) (mul_le_mul h2 h3 (by positivity)
    (le_trans (by positivity) h2))
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, one_div, inv_pow, ← mul_inv,
    ← mul_inv]
  congr 1
  push_cast
  rw [show 4 * d = 2 * d + 2 * d by ring, pow_add, pow_mul, mul_pow, mul_pow, mul_pow]
  ring

end ArwLocalization
