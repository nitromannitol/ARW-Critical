/-
The trace series of `-log det (1 - W)`, its tail uniformly in the dimension, and the
coefficients of `log det (1 - pW)` (`eq:loop`, l.307-314).
-/
import HighDim.Pieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

namespace LoopAux

/-! ### Words of steps -/

/-- The sign of a bit. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

/-- The step along one axis. -/
def stp {d : ℕ} (t : Fin d × Bool) : Site d := Pi.single t.1 (sg t.2)

/-- The number of words of `n` steps which lead from `u` to `v`. -/
noncomputable def cnt (d n : ℕ) (u v : Site d) : ℝ :=
  ∑ s : Fin n → Fin d × Bool, if u + ∑ j, stp (s j) = v then 1 else 0

lemma cnt_nonneg (d n : ℕ) (u v : Site d) : 0 ≤ cnt d n u v :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

lemma cnt_succ (d n : ℕ) (u v : Site d) :
    cnt d (n + 1) u v = ∑ t : Fin d × Bool, cnt d n (u + stp t) v := by
  unfold cnt
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin d × Bool).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  have h : ∑ j : Fin (n + 1), stp ((Fin.cons t s : Fin (n + 1) → Fin d × Bool) j)
      = stp t + ∑ j, stp (s j) := by
    simp [Fin.sum_univ_succ]
  simp only [Fin.consEquiv_apply, h, add_assoc]

lemma cnt_diag (d n : ℕ) (u : Site d) : cnt d n u u = cnt d n 0 0 := by
  unfold cnt
  simp only [add_eq_left, zero_add]

lemma adj_step {d : ℕ} {u w : Site d} (h : Adj u w) : ∃ t : Fin d × Bool, u + stp t = w := by
  unfold Adj at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have hsum := Finset.sum_erase_add Finset.univ (fun i => (u i - w i).natAbs) (Finset.mem_univ k)
  rw [h] at hsum
  have h0 : ∑ i ∈ Finset.univ.erase k, (u i - w i).natAbs = 0 := by omega
  have h1 : (u k - w k).natAbs = 1 := by omega
  refine ⟨(k, decide (w k - u k = 1)), ?_⟩
  funext i
  by_cases hi : i = k
  · subst hi
    have : sg (decide (w i - u i = 1)) = w i - u i := by
      unfold sg
      by_cases h2 : w i - u i = 1
      · simp [h2]
      · rw [decide_eq_false h2]
        simp only [Bool.false_eq_true, ite_false]
        omega
    simp [stp, this]
  · have := Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
    have : u i = w i := by omega
    simp [stp, hi, this]

/-! ### Powers of the walk matrix -/

section Walk
variable (d : ℕ) (V : Finset (Site d))

lemma walk_apply (i j : V) :
    walkM d V i j = if Adj (i : Site d) (j : Site d) then 1 / (2 * (d : ℝ)) else 0 := rfl

lemma walk_nonneg (i j : V) : 0 ≤ walkM d V i j := by
  rw [walk_apply]; split <;> positivity

lemma pow_nonneg' (n : ℕ) : ∀ u v : V, 0 ≤ (walkM d V ^ n) u v := by
  induction n with
  | zero =>
    intro u v
    rw [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    intro u v
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (walk_nonneg d V _ _) (ih _ _)

lemma sum_adj_le (n : ℕ) (u v : Site d) :
    (∑ w : V, if Adj u (w : Site d) then cnt d n (w : Site d) v else 0)
      ≤ cnt d (n + 1) u v := by
  calc (∑ w : V, if Adj u (w : Site d) then cnt d n (w : Site d) v else 0)
      ≤ ∑ w : V, ∑ t : Fin d × Bool,
          if u + stp t = (w : Site d) then cnt d n (u + stp t) v else 0 := by
        refine Finset.sum_le_sum fun w _ => ?_
        have h0 : ∀ t ∈ Finset.univ, (0 : ℝ) ≤
            if u + stp t = (w : Site d) then cnt d n (u + stp t) v else 0 := fun t _ => by
          split
          · exact cnt_nonneg _ _ _ _
          · exact le_rfl
        split_ifs with h
        · obtain ⟨t, ht⟩ := adj_step h
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 (Finset.mem_univ t))
          rw [ite_eq_left ht, ht]
        · exact Finset.sum_nonneg h0
    _ = ∑ t : Fin d × Bool, ∑ w : V,
          if u + stp t = (w : Site d) then cnt d n (u + stp t) v else 0 := Finset.sum_comm
    _ ≤ ∑ t : Fin d × Bool, cnt d n (u + stp t) v := by
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases h : u + stp t ∈ V
        · rw [Finset.sum_eq_single (⟨_, h⟩ : V)]
          · rw [ite_eq_left rfl]
          · intro w _ hw
            exact ite_eq_right fun e => hw (Subtype.ext e.symm)
          · simp
        · rw [Finset.sum_eq_zero fun w _ => ite_eq_right fun e => h (by rw [e]; exact w.2)]
          exact cnt_nonneg _ _ _ _
    _ = cnt d (n + 1) u v := (cnt_succ d n u v).symm

lemma pow_le (n : ℕ) : ∀ u v : V,
    (walkM d V ^ n) u v ≤ cnt d n (u : Site d) (v : Site d) / (2 * (d : ℝ)) ^ n := by
  induction n with
  | zero =>
    intro u v
    have h0 : cnt d 0 (u : Site d) v = if (u : Site d) = v then 1 else 0 := by
      unfold cnt
      rw [Fintype.sum_unique, Fin.sum_univ_zero, add_zero]
    rw [pow_zero, pow_zero, div_one, h0]
    by_cases h : u = v
    · subst h
      rw [Matrix.one_apply_eq, ite_eq_left rfl]
    · rw [Matrix.one_apply_ne h, ite_eq_right fun e => h (Subtype.ext e)]
  | succ n ih =>
    intro u v
    rw [pow_succ', Matrix.mul_apply]
    calc ∑ w, walkM d V u w * (walkM d V ^ n) w v
        ≤ ∑ w : V, (if Adj (u : Site d) (w : Site d) then cnt d n (w : Site d) v else 0)
            / (2 * (d : ℝ)) ^ (n + 1) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [walk_apply]
          split_ifs
          · refine le_trans (mul_le_mul_of_nonneg_left (ih w v) (by positivity))
              (le_of_eq ?_)
            rw [pow_succ]; ring
          · simp
      _ ≤ cnt d (n + 1) u v / (2 * (d : ℝ)) ^ (n + 1) := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right (sum_adj_le d V n u v) (by positivity)

lemma trace_nonneg' (n : ℕ) : 0 ≤ (walkM d V ^ n).trace :=
  Finset.sum_nonneg fun u _ => pow_nonneg' d V n u u

lemma trace_le (n : ℕ) :
    (walkM d V ^ n).trace ≤ V.card * (cnt d n 0 0 / (2 * (d : ℝ)) ^ n) := by
  calc (walkM d V ^ n).trace ≤ ∑ _u : V, cnt d n 0 0 / (2 * (d : ℝ)) ^ n := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← cnt_diag d n (u : Site d)]
        exact pow_le d V n u u
    _ = _ := by simp

end Walk

/-! ### Counting closed words -/

/-- Axis words of length `m` which use every axis an even number of times. -/
def evenW (d m : ℕ) : Finset (Fin m → Fin d) :=
  Finset.univ.filter fun a => ∀ i, Even (Finset.univ.filter fun j => a j = i).card

/-- Sign words of length `m` with sum zero. -/
def balW (m : ℕ) : Finset (Fin m → Bool) := Finset.univ.filter fun σ => ∑ j, sg (σ j) = 0

lemma cnt_le (d m : ℕ) : cnt d m 0 0 ≤ (evenW d m).card * ((balW m).card : ℝ) := by
  have key : ∀ (a : Fin m → Fin d) (σ : Fin m → Bool),
      (∑ j, stp (a j, σ j)) = 0 → a ∈ evenW d m ∧ σ ∈ balW m := by
    intro a σ h
    have hi : ∀ i, (∑ j, if a j = i then sg (σ j) else 0) = 0 := by
      intro i
      have := congrFun h i
      rw [Finset.sum_apply] at this
      simpa [stp, Pi.single_apply, eq_comm] using this
    constructor
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩
      rw [← ZMod.natCast_eq_zero_iff_even, ← Finset.sum_boole]
      have h2 := congrArg (fun z : ℤ => (z : ZMod 2)) (hi i)
      simp only [Int.cast_sum, Int.cast_zero] at h2
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h2
      split
      · cases σ j <;> decide
      · simp
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have : ∑ j, sg (σ j) = ∑ i, ∑ j, if a j = i then sg (σ j) else 0 := by
        rw [Finset.sum_comm]
        simp
      rw [this]
      exact Finset.sum_eq_zero fun i _ => hi i
  unfold cnt
  rw [← (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin d) fun _ => Bool).symm.sum_comp,
    Fintype.sum_prod_type]
  calc _ ≤ ∑ a : Fin m → Fin d, ∑ σ : Fin m → Bool,
        (if a ∈ evenW d m then (1 : ℝ) else 0) * (if σ ∈ balW m then 1 else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun σ _ => ?_
        split_ifs with h h1 h2 <;> try norm_num
        all_goals
          rw [zero_add] at h
          have := key a σ h
          tauto
    _ = _ := by
        rw [← Fintype.sum_mul_sum]
        simp

lemma card_bal_even (k : ℕ) : (balW (2 * k)).card ≤ k.centralBinom := by
  have hsum : ∀ σ ∈ balW (2 * k), (Finset.univ.filter fun j => σ j = true).card = k := by
    intro σ hσ
    have h := (Finset.mem_filter.1 hσ).2
    have e : ∀ j, sg (σ j) = 2 * (if σ j = true then 1 else 0) - 1 := fun j => by
      cases σ j <;> simp [sg]
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at h
    simp at h
    omega
  have hc := Finset.card_powersetCard k (Finset.univ : Finset (Fin (2 * k)))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rw [Nat.centralBinom_eq_two_mul_choose, ← hc]
  refine Finset.card_le_card_of_injOn (fun σ => Finset.univ.filter fun j => σ j = true)
    (fun σ hσ => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hsum σ hσ⟩)
    (fun σ _ τ _ h => ?_)
  funext j
  have := Finset.ext_iff.1 h j
  simpa using this

lemma bal_odd {m : ℕ} (hm : Odd m) : balW m = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun σ hσ => ?_
  have h := (Finset.mem_filter.1 hσ).2
  have e : ∀ j, sg (σ j) = 2 * (if σ j = true then 1 else 0) - 1 := fun j => by
    cases σ j <;> simp [sg]
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at h
  simp at h
  obtain ⟨r, hr⟩ := hm
  omega

/-- The share of the axis words with all counts even, as a mean over the signs of the axes. -/
lemma even_formula (d m : ℕ) :
    (2 : ℝ) ^ d * (evenW d m).card = ∑ e : Fin d → Bool, (∑ i, (sg (e i) : ℝ)) ^ m := by
  have h1 : ∀ e : Fin d → Bool, (∑ i, (sg (e i) : ℝ)) ^ m
      = ∑ a : Fin m → Fin d, ∏ i, (sg (e i) : ℝ) ^ (Finset.univ.filter fun j => a j = i).card := by
    intro e
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.prod_fiberwise' Finset.univ a fun i => (sg (e i) : ℝ)]
    simp
  have h2 : ∀ a : Fin m → Fin d,
      (∑ e : Fin d → Bool, ∏ i, (sg (e i) : ℝ) ^ (Finset.univ.filter fun j => a j = i).card)
        = if a ∈ evenW d m then (2 : ℝ) ^ d else 0 := by
    intro a
    rw [← Fintype.prod_sum fun (i : Fin d) (b : Bool) =>
      (sg b : ℝ) ^ (Finset.univ.filter fun j => a j = i).card]
    split_ifs with h
    · have : ∀ i : Fin d, ∑ b : Bool, (sg b : ℝ) ^ (Finset.univ.filter fun j => a j = i).card
          = 2 := fun i => by
        have := (Finset.mem_filter.1 h).2 i
        simp [sg, this.neg_one_pow]
      rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · obtain ⟨i, hi⟩ : ∃ i, ¬ Even (Finset.univ.filter fun j => a j = i).card := by
        by_contra hc
        push Not at hc
        exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Nat.not_even_iff_odd] at hi
      simp [sg, hi.neg_one_pow]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [h2]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp [mul_comm]

lemma share_anti {d k l : ℕ} (hd : 1 ≤ d) (h : k ≤ l) :
    ((evenW d (2 * l)).card : ℝ) / (d : ℝ) ^ (2 * l)
      ≤ (evenW d (2 * k)).card / (d : ℝ) ^ (2 * k) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ n, ((evenW d (2 * n)).card : ℝ) / (d : ℝ) ^ (2 * n)
      = (∑ e : Fin d → Bool, (((∑ i, (sg (e i) : ℝ)) / d) ^ 2) ^ n) / 2 ^ d := by
    intro n
    simp only [← pow_mul, div_pow, ← Finset.sum_div, ← even_formula]
    field_simp
  rw [key, key]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => ?_) (by positivity)
  refine pow_le_pow_of_le_one (sq_nonneg _) ?_ h
  rw [sq_le_one_iff_abs_le_one, abs_div, Nat.abs_cast, div_le_one hd0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  have : ∀ i, |(sg (e i) : ℝ)| = 1 := fun i => by cases e i <;> simp [sg]
  simp [this]

lemma card_even_le {d : ℕ} (k : ℕ) (hd : 1 ≤ d) :
    (evenW d (2 * k)).card ≤ d ^ k * k ^ (2 * k) := by
  have hsub : evenW d (2 * k) ⊆ Finset.univ.image
      fun p : (Fin k → Fin d) × (Fin (2 * k) → Fin k) => p.1 ∘ p.2 := by
    intro a ha
    have hev := (Finset.mem_filter.1 ha).2
    set I := Finset.univ.image a with hI
    have h2 : ∀ i ∈ I, 2 ≤ (Finset.univ.filter fun j => a j = i).card := by
      intro i hi
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hi
      have hpos : 0 < (Finset.univ.filter fun j => a j = i).card :=
        Finset.card_pos.2 ⟨j, by simp [hj]⟩
      obtain ⟨r, hr⟩ := hev i
      omega
    have hcard : I.card ≤ k := by
      have h3 := Finset.card_eq_sum_card_image a Finset.univ
      rw [← hI, Finset.card_univ, Fintype.card_fin] at h3
      have h4 := Finset.card_nsmul_le_sum I _ 2 h2
      rw [smul_eq_mul, ← h3] at h4
      omega
    let f : Fin k → Fin d := fun j =>
      if h : (j : ℕ) < I.card then (I.equivFin.symm ⟨j, h⟩ : Fin d) else ⟨0, hd⟩
    have hmem : ∀ j, a j ∈ I := fun j => Finset.mem_image_of_mem a (Finset.mem_univ j)
    let b : Fin (2 * k) → Fin k := fun j =>
      ⟨I.equivFin ⟨a j, hmem j⟩, lt_of_lt_of_le (I.equivFin _).2 hcard⟩
    refine Finset.mem_image.2 ⟨(f, b), Finset.mem_univ _, ?_⟩
    funext j
    have hlt : ((b j : Fin k) : ℕ) < I.card := (I.equivFin ⟨a j, hmem j⟩).2
    simp only [Function.comp_apply, f, dite_eq_left hlt]
    simp [b]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  simp

/-! ### The central binomial -/

/-- The probability that `2k` signs have sum zero. -/
noncomputable def ub (k : ℕ) : ℝ := k.centralBinom / 4 ^ k

lemma ub_nonneg (k : ℕ) : 0 ≤ ub k := by unfold ub; positivity

lemma ub_succ (k : ℕ) : ub (k + 1) * (2 * k + 2) = ub k * (2 * k + 1) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.succ_mul_centralBinom_succ k)
  push_cast at h
  unfold ub
  rw [pow_succ]
  field_simp
  linear_combination 2 * h

/-- The weights of the series: the return probability over the length, at even lengths. -/
noncomputable def wt (n : ℕ) : ℝ := if Even (n + 1) then ub ((n + 1) / 2) / (n + 1) else 0

lemma wt_nonneg (n : ℕ) : 0 ≤ wt n := by
  unfold wt
  split
  · exact div_nonneg (ub_nonneg _) (by positivity)
  · exact le_rfl

lemma wt_two (M : ℕ) : ∑ n ∈ Finset.range (2 * M), wt n ≤ 1 - ub M := by
  induction M with
  | zero => simp [ub]
  | succ M ih =>
    have h0 : wt (2 * M) = 0 := ite_eq_right (Nat.not_even_two_mul_add_one M)
    have h1 : wt (2 * M + 1) = ub (M + 1) / (2 * M + 2) := by
      unfold wt
      rw [ite_eq_left ⟨M + 1, by omega⟩, show (2 * M + 1 + 1) / 2 = M + 1 by omega]
      push_cast
      ring
    have h2 : ub (M + 1) / (2 * M + 2) ≤ ub M - ub (M + 1) := by
      rw [div_le_iff₀ (by positivity)]
      have := ub_succ M
      have : ub (M + 1) ≤ ub M := by
        have h3 := ub_nonneg M
        have h4 := ub_nonneg (M + 1)
        nlinarith
      nlinarith
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, h0, h1]
    linarith

lemma wt_sum (N : ℕ) : ∑ n ∈ Finset.range N, wt n ≤ 1 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (show N ≤ 2 * N by omega)) (fun n _ _ => wt_nonneg n)
  have := wt_two N
  have := ub_nonneg N
  linarith

/-! ### The traces -/

section Tail
variable (d : ℕ) (V : Finset (Site d))

lemma trace_even (k : ℕ) : (walkM d V ^ (2 * k)).trace
    ≤ V.card * (((evenW d (2 * k)).card / (d : ℝ) ^ (2 * k)) * ub k) := by
  refine (trace_le d V _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h : cnt d (2 * k) 0 0 ≤ (evenW d (2 * k)).card * (k.centralBinom : ℝ) :=
    (cnt_le d _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_bal_even k)
      (Nat.cast_nonneg _))
  refine (div_le_div_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  have e : (2 * (d : ℝ)) ^ (2 * k) = (d : ℝ) ^ (2 * k) * 4 ^ k := by
    rw [mul_pow, pow_mul, mul_comm]
    norm_num
  rw [e, ub, div_mul_div_comm]

lemma trace_odd {m : ℕ} (hm : Odd m) : (walkM d V ^ m).trace = 0 := by
  refine le_antisymm ?_ (trace_nonneg' d V m)
  have h : cnt d m 0 0 ≤ 0 := (cnt_le d m).trans (by simp [bal_odd hm])
  have h0 : cnt d m 0 0 = 0 := le_antisymm h (cnt_nonneg _ _ _ _)
  simpa [h0] using trace_le d V m

/-- The term of degree `n + 1`. -/
noncomputable def term (n : ℕ) : ℝ := (walkM d V ^ (n + 1)).trace / (n + 1)

lemma term_nonneg (n : ℕ) : 0 ≤ term d V n :=
  div_nonneg (trace_nonneg' d V _) (by positivity)

lemma tail_partial (hd : 1 ≤ d) (ℓ N : ℕ) :
    ∑ n ∈ Finset.range N, (if ℓ ≤ n then term d V n else 0)
      ≤ V.card * ((evenW d (2 * ((ℓ + 2) / 2))).card / (d : ℝ) ^ (2 * ((ℓ + 2) / 2))) := by
  set k₀ := (ℓ + 2) / 2 with hk0
  set q : ℝ := (evenW d (2 * k₀)).card / (d : ℝ) ^ (2 * k₀) with hq
  have hq0 : 0 ≤ q := by positivity
  have h : ∀ n, (if ℓ ≤ n then term d V n else 0) ≤ V.card * q * wt n := by
    intro n
    have hr : 0 ≤ V.card * q * wt n :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq0) (wt_nonneg n)
    split_ifs with hn
    swap
    · exact hr
    by_cases he : Even (n + 1)
    swap
    · rw [term, trace_odd d V (Nat.not_even_iff_odd.1 he), zero_div]
      exact hr
    obtain ⟨k, hk⟩ := he
    have hk2 : n + 1 = 2 * k := by omega
    have hkk : k₀ ≤ k := by omega
    have hw : wt n = ub k / (n + 1) := by
      rw [wt, ite_eq_left ⟨k, hk⟩, show (n + 1) / 2 = k by omega]
    rw [hw, term, ← mul_div_assoc, mul_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [hk2]
    refine (trace_even d V k).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right (share_anti hd hkk) (ub_nonneg _)
  refine (Finset.sum_le_sum fun n _ => h n).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hq0) (wt_sum N)

lemma summable_term (hd : 1 ≤ d) : Summable (term d V) := by
  refine summable_of_sum_range_le (term_nonneg d V) (c := V.card *
    ((evenW d (2 * ((0 + 2) / 2))).card / (d : ℝ) ^ (2 * ((0 + 2) / 2)))) fun N => ?_
  simpa using tail_partial d V hd 0 N

lemma tail_le (hd : 1 ≤ d) (ℓ : ℕ) :
    (∑' n : ℕ, if ℓ ≤ n then term d V n else 0)
      ≤ (2 * (((ℓ + 2) / 2 : ℕ) : ℝ) ^ 2) ^ ((ℓ + 2) / 2) * V.card
        / (2 * (d : ℝ)) ^ ((ℓ + 2) / 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine Real.tsum_le_of_sum_range_le (fun n => ?_) fun N => ?_
  · split
    · exact term_nonneg d V n
    · exact le_rfl
  refine (tail_partial d V hd ℓ N).trans ?_
  set k := (ℓ + 2) / 2 with hk
  have h : ((evenW d (2 * k)).card : ℝ) ≤ (d : ℝ) ^ k * (k : ℝ) ^ (2 * k) := by
    exact_mod_cast card_even_le k hd
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity))
    (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, ← pow_mul, two_mul k, pow_add (d : ℝ)]
  field_simp

end Tail

/-! ### Eigenvalues -/

section Spec
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma conj_trace (U : Matrix.unitaryGroup V ℝ) (M : Matrix V V ℝ) :
    (Unitary.conjStarAlgAut ℝ _ U M).trace = M.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

lemma conj_det (U : Matrix.unitaryGroup V ℝ) (M : Matrix V V ℝ) :
    (Unitary.conjStarAlgAut ℝ _ U M).det = M.det := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, Unitary.mul_star_self_of_mem U.2, Matrix.det_one, one_mul]

variable {A : Matrix V V ℝ} (hA : A.IsHermitian)

include hA in
lemma trace_pow_eig (n : ℕ) : (A ^ n).trace = ∑ i, hA.eigenvalues i ^ n := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow, conj_trace, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp

include hA in
lemma det_eig (p : ℝ) : (1 - p • A).det = ∏ i, (1 - p * hA.eigenvalues i) := by
  have h : 1 - p • A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (Matrix.diagonal fun i => 1 - p * hA.eigenvalues i) := by
    have e : (Matrix.diagonal fun i => 1 - p * hA.eigenvalues i)
        = 1 - p • Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [e, map_sub, map_one, map_smul, ← hA.spectral_theorem]
  rw [h, conj_det, Matrix.det_diagonal]

end Spec

/-- The `n`-th derivative of `∑ log (1 - lam_i p)` at `0`. -/
lemma log_sum_deriv {ι : Type*} [Fintype ι] (lam : ι → ℝ) (m : ℕ) :
    iteratedDeriv (m + 1) (fun p => ∑ i, Real.log (1 - lam i * p)) 0
      = -(m.factorial * ∑ i, lam i ^ (m + 1)) := by
  have hne : ∀ᶠ p in 𝓝 (0 : ℝ), ∀ i, 1 - lam i * p ≠ 0 := by
    refine eventually_all.2 fun i => ?_
    have : ContinuousAt (fun p : ℝ => 1 - lam i * p) 0 := by fun_prop
    exact this.eventually_ne (by simp)
  have hder : deriv (fun p => ∑ i, Real.log (1 - lam i * p))
      =ᶠ[𝓝 0] fun p => ∑ i, lam i * (lam i * p - 1)⁻¹ := by
    filter_upwards [hne] with p hp
    have h : ∀ i, HasDerivAt (fun p => Real.log (1 - lam i * p)) (lam i * (lam i * p - 1)⁻¹) p := by
      intro i
      have h1 : HasDerivAt (fun p => 1 - lam i * p) (-lam i) p := by
        simpa using ((hasDerivAt_id p).const_mul (lam i)).const_sub 1
      have h2 : lam i * (lam i * p - 1)⁻¹ = -lam i / (1 - lam i * p) := by
        rw [neg_div, ← div_neg, neg_sub, div_eq_mul_inv]
      rw [h2]
      exact h1.log (hp i)
    exact (HasDerivAt.fun_sum fun i _ => h i).deriv
  rw [iteratedDeriv_succ', hder.iteratedDeriv_eq m, iteratedDeriv_fun_sum]
  swap
  · intro i _
    exact contDiffAt_const.mul
      (((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).inv (by simp))
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iter_deriv_inv_linear_sub]
  have h1 : ((-1 : ℝ)) ^ (-1 - (m : ℤ)) = (-1) ^ (m + 1) := by
    rw [show (-1 - (m : ℤ)) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← inv_pow, inv_neg_one]
  have h2 : ((-1 : ℝ)) ^ m * (-1) ^ (m + 1) = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨m, by ring⟩
  simp only [mul_zero, zero_sub, h1]
  rw [pow_succ' (lam i)]
  linear_combination (lam i * m.factorial * lam i ^ m) * h2

end LoopAux

open LoopAux

/-- The piece `A2`. -/
theorem LoopBound_holds : LoopBound := by
  intro ℓ
  refine ⟨(2 * (((ℓ + 2) / 2 : ℕ) : ℝ) ^ 2) ^ ((ℓ + 2) / 2), fun d hd V => ?_⟩
  have hH : (walkM d V).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    have : Adj (j : Site d) (i : Site d) ↔ Adj (i : Site d) (j : Site d) := by
      unfold Adj
      rw [Finset.sum_congr rfl fun k _ => show ((j : Site d) k - (i : Site d) k).natAbs
        = ((i : Site d) k - (j : Site d) k).natAbs by omega]
    simp only [star_trivial, walk_apply, this]
  set lam := hH.eigenvalues with hlam
  have hsum := summable_term d V hd
  have hlt : ∀ i, |lam i| < 1 := by
    intro i
    by_contra hc
    push Not at hc
    have hsq : 1 ≤ lam i ^ 2 := by
      rw [← sq_abs]; exact one_le_pow₀ hc
    have hge : ∀ k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ≤ 2 * term d V (2 * k + 1) := by
      intro k
      have h1 : 1 ≤ (walkM d V ^ (2 * k + 1 + 1)).trace := by
        rw [trace_pow_eig hH, show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
        simp only [pow_mul]
        exact (one_le_pow₀ hsq).trans (Finset.single_le_sum
          (f := fun j => (lam j ^ 2) ^ (k + 1)) (fun j _ => pow_nonneg (sq_nonneg _) _)
          (Finset.mem_univ i))
      have e : 2 * term d V (2 * k + 1)
          = (walkM d V ^ (2 * k + 1 + 1)).trace / ((k + 1 : ℕ) : ℝ) := by
        unfold term
        push_cast
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hs : Summable fun k : ℕ => 2 * term d V (2 * k + 1) :=
      (hsum.comp_injective (i := fun k => 2 * k + 1) fun a b h => by simpa using h).mul_left 2
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1
      (Summable.of_nonneg_of_le (fun k => by positivity) hge hs))
  have hpos : ∀ i, 0 < 1 - lam i := fun i => by
    have := (abs_lt.1 (hlt i)).2; linarith
  have hdet : (1 - walkM d V).det = ∏ i, (1 - lam i) := by
    simpa using det_eig hH 1
  refine ⟨?_, hsum, ?_, tail_le d V hd ℓ, fun n hn => ?_⟩
  · rw [hdet]
    exact Finset.prod_pos fun i _ => hpos i
  · have h := hasSum_sum (s := Finset.univ) fun i _ =>
      Real.hasSum_pow_div_log_of_abs_lt_one (hlt i)
    have e : (fun n : ℕ => (walkM d V ^ (n + 1)).trace / (n + 1))
        = fun n : ℕ => ∑ i, lam i ^ (n + 1) / (n + 1) := by
      funext n
      rw [trace_pow_eig hH, Finset.sum_div]
    rw [e, h.tsum_eq, hdet, Real.log_prod fun i _ => (hpos i).ne', Finset.sum_neg_distrib,
      neg_neg]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hev : (fun p : ℝ => Real.log (1 - p • walkM d V).det)
        =ᶠ[𝓝 0] fun p => ∑ i, Real.log (1 - lam i * p) := by
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with p hp
      have hp1 : |p| < 1 := abs_lt.2 hp
      rw [det_eig hH, Real.log_prod]
      · simp only [mul_comm p]
        rfl
      intro i _
      have : |p * lam i| < 1 := by
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left (hlt i).le (abs_nonneg p)
        linarith
      have := (abs_lt.1 this).2
      exact (by linarith : (0 : ℝ) < 1 - p * lam i).ne'
    have hF : ContDiffAt ℝ (m + 1 : ℕ) (fun p => ∑ i, Real.log (1 - lam i * p)) 0 :=
      ContDiffAt.sum fun i _ =>
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).log (by simp)
    unfold coef
    rw [(hev.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq hev.self_of_nhds,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hF Set.self_mem_Ici,
      log_sum_deriv, trace_pow_eig hH, Nat.factorial_succ]
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    rfl

end ArwHighDim
