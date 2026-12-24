/-
The free tree of the marks (lines 294 of the text): the root, and for each vertex as many children
as it has retained jumps. It contains the tree of every lookback. Its size `S` satisfies
`E 2 ^ S ≤ 7 / 2` and `E S ≤ 4 / 3` for `p ≤ 1 / 8`.
-/
import LongRange.Ident.Law

namespace ArwLongrange.Ident

open ArwLongrange ArwLongrange.TreeVisits

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- The marks as a tree: every vertex has all the children which its retention bits allow. -/
def freeT (ω : ℕ → TMark G) : ℕ → TCell G := fun u => ⟨(ω u).step, false, false, kept (ω u) 2⟩

/-- The number of vertices of the free tree among the numbers below `n`. -/
def freeSize (n : ℕ) (ω : ℕ → TMark G) : ℕ :=
  ∑ i ∈ Finset.Ico 1 n, if Present (freeT ω) i then 1 else 0

/-- The number of vertices of the free tree from `n` to `2 n`: the children not yet looked at. -/
def freeFront (n : ℕ) (ω : ℕ → TMark G) : ℕ :=
  ∑ i ∈ Finset.Ico n (2 * n), if Present (freeT ω) i then 1 else 0

omit [AddCommGroup G] [DecidableEq G] in
lemma present_free_congr {ω ω' : ℕ → TMark G} {i : ℕ} (e : ∀ u ≤ i / 2, ω u = ω' u) :
    Present (freeT ω) i ↔ Present (freeT ω') i :=
  present_congr fun u hu => by simp only [freeT, e u hu]

omit [AddCommGroup G] [DecidableEq G] in
lemma freeSize_succ {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → TMark G) :
    freeSize (n + 1) ω = freeSize n ω + if Present (freeT ω) n then 1 else 0 :=
  Finset.sum_Ico_succ_top hn _

omit [AddCommGroup G] [DecidableEq G] in
lemma freeFront_succ {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → TMark G) :
    freeFront (n + 1) ω + (if Present (freeT ω) n then 1 else 0)
      = freeFront n ω + if Present (freeT ω) n then (kept (ω n) 2).val else 0 := by
  have two : ((if Present (freeT ω) (2 * n) then 1 else 0)
      + if Present (freeT ω) (2 * n + 1) then 1 else 0)
        = if Present (freeT ω) n then (kept (ω n) 2).val else 0 := by
    have h0 : Present (freeT ω) (2 * n) ↔ Present (freeT ω) n ∧ 0 < (kept (ω n) 2).val :=
      present_child (freeT ω) hn (by omega : 0 < 2)
    have h1 : Present (freeT ω) (2 * n + 1) ↔ Present (freeT ω) n ∧ 1 < (kept (ω n) 2).val :=
      present_child (freeT ω) hn (by omega : 1 < 2)
    have := (kept (ω n) 2).isLt
    simp only [h0, h1]
    by_cases h : Present (freeT ω) n
    · simp only [h, true_and, ite_true]
      split_ifs <;> omega
    · simp [h]
  unfold freeFront
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
    Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega : n < 2 * n),
    ← two]
  ring

omit [AddCommGroup G] [DecidableEq G] in
lemma freeSize_le (n : ℕ) (ω : ℕ → TMark G) : freeSize n ω ≤ n := by
  refine (Finset.sum_le_sum (g := fun _ => 1) fun i _ => by split_ifs <;> omega).trans ?_
  simp

omit [AddCommGroup G] [DecidableEq G] in
lemma freeFront_le (n : ℕ) (ω : ℕ → TMark G) : freeFront n ω ≤ n := by
  refine (Finset.sum_le_sum (g := fun _ => 1) fun i _ => by split_ifs <;> omega).trans ?_
  simp
  omega

omit [AddCommGroup G] [DecidableEq G] in
/-- A function of the two counts of the free tree is bounded. -/
lemma isBdd_free (F : ℕ → ℕ → ℝ) (n : ℕ) :
    IsBdd fun ω : ℕ → TMark G => F (freeSize n ω) (freeFront n ω) := by
  refine ⟨∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ‖F a b‖, fun ω => ?_⟩
  have ha : freeSize n ω ∈ Finset.range (n + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (freeSize_le n ω))
  have hb : freeFront n ω ∈ Finset.range (n + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (freeFront_le n ω))
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _)
    ha)
  exact Finset.single_le_sum (f := fun b => ‖F (freeSize n ω) b‖) (fun b _ => norm_nonneg _) hb

variable {P : G → ℝ} {s r p : ℝ}

omit [AddCommGroup G] [DecidableEq G] in
/-- The number of children has the binomial law. -/
lemma mean_kept (hP : IsLaw P) (hW : IsLaw (markWt P s r p)) (f : Fin 3 → ℝ) :
    ∑' μ, markWt P s r p μ * f (kept μ 2) = ∑ k : Fin 3, binw p 2 k * f k := by
  have hs : Summable fun μ => markWt P s r p μ * f (kept μ 2) := by
    refine Summable.of_norm_bounded (hW.2.summable.mul_right (∑ k, ‖f k‖)) fun μ => ?_
    rw [norm_mul, Real.norm_of_nonneg (hW.1 μ)]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => ‖f k‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ _)) (hW.1 μ)
  have bits : ∀ x : G, (∑ o : Bool, ∑ n : Bool, ∑ k₁ : Bool, ∑ k₂ : Bool,
      bern r o * bern s n * bern p k₁ * bern p k₂ * f (kept ⟨x, o, n, k₁, k₂⟩ 2))
        = ∑ k : Fin 3, binw p 2 k * f k := by
    intro x
    have inner : ∀ o n : Bool, (∑ k₁ : Bool, ∑ k₂ : Bool,
        bern r o * bern s n * bern p k₁ * bern p k₂ * f (kept ⟨x, o, n, k₁, k₂⟩ 2))
          = bern r o * bern s n * ∑ k : Fin 3, binw p 2 k * f k := by
      intro o n
      rw [← sum_kept x o n le_rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k₂ _ => by ring
    simp only [inner, ← Finset.sum_mul, ← Finset.mul_sum]
    simp [bern]
  rw [tsum_mark hs]
  simp only [bits, tsum_mul_right, hP.2.tsum_eq, one_mul]

omit [DecidableEq G] in
/-- **A potential which does not increase.** `a` counts the vertices looked at and `b` the
children not yet looked at. -/
lemma pmean_free_le (hP : IsLaw P) (hW : IsLaw (markWt P s r p)) (F : ℕ → ℕ → ℝ)
    (hF : ∀ a b : ℕ, ∑ k : Fin 3, binw p 2 k * F (a + 1) (b + k.val) ≤ F a (b + 1))
    {K n : ℕ} (hn : 1 ≤ n) (hK : n ≤ K) :
    pmean (markWt P s r p) blankMark K (fun ω => F (freeSize n ω) (freeFront n ω)) ≤ F 0 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have e : ∀ ω : ℕ → TMark G, F (freeSize 1 ω) (freeFront 1 ω) = F 0 1 := by
      intro ω
      have h1 : freeFront 1 ω = 1 := by
        change (∑ i ∈ Finset.Ico 1 2, if Present (freeT ω) i then 1 else 0) = 1
        rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty,
          ite_eq_left (present_one _)]
      rw [h1]
      rfl
    simp only [e, pmean_const hW, le_refl]
  | succ n hn ih =>
    refine le_trans ?_ (ih (by omega))
    have hb := isBdd_free (G := G) F (n + 1)
    rw [pmean_split hW (by omega : n < K) hb]
    obtain ⟨B, hB⟩ := hb
    have hsum : ∀ (ω : ℕ → TMark G), Summable fun μ => markWt P s r p μ
        * F (freeSize (n + 1) (Function.update ω n μ))
            (freeFront (n + 1) (Function.update ω n μ)) := by
      intro ω
      refine Summable.of_norm_bounded (hW.2.summable.mul_right B) fun μ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hW.1 μ)]
      exact mul_le_mul_of_nonneg_left (hB _) (hW.1 μ)
    refine pmean_mono hW ?_ (isBdd_free F n) fun ω => ?_
    · refine ⟨B, fun ω => (tsum_of_norm_bounded (hW.2.mul_right B) fun μ => ?_).trans_eq
        (one_mul B)⟩
      rw [norm_mul, Real.norm_of_nonneg (hW.1 μ)]
      exact mul_le_mul_of_nonneg_left (hB _) (hW.1 μ)
    have old : ∀ (μ : TMark G) (i : ℕ), i / 2 < n →
        (Present (freeT (Function.update ω n μ)) i ↔ Present (freeT ω) i) := fun μ i hi =>
      present_free_congr fun u hu => Function.update_of_ne (by omega) _ _
    have size : ∀ μ, freeSize (n + 1) (Function.update ω n μ)
        = freeSize n ω + if Present (freeT ω) n then 1 else 0 := by
      intro μ
      rw [freeSize_succ hn]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        simp only [old μ i (by omega)]
      · simp only [old μ n (by omega)]
    have front : ∀ μ, freeFront (n + 1) (Function.update ω n μ)
          + (if Present (freeT ω) n then 1 else 0)
        = freeFront n ω + if Present (freeT ω) n then (kept μ 2).val else 0 := by
      intro μ
      have h := freeFront_succ hn (Function.update ω n μ)
      have e : freeFront n (Function.update ω n μ) = freeFront n ω := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        simp only [old μ i (by omega)]
      simp only [old μ n (by omega), Function.update_self, e] at h
      exact h
    by_cases hf : Present (freeT ω) n
    · have pos : 1 ≤ freeFront n ω := by
        refine le_trans ?_ (Finset.single_le_sum (fun i _ => Nat.zero_le _)
          (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩ : n ∈ Finset.Ico n (2 * n)))
        rw [ite_eq_left hf]
      obtain ⟨b, hb⟩ : ∃ b, freeFront n ω = b + 1 := ⟨freeFront n ω - 1, by omega⟩
      have e : ∀ μ, F (freeSize (n + 1) (Function.update ω n μ))
          (freeFront (n + 1) (Function.update ω n μ))
            = F (freeSize n ω + 1) (b + (kept μ 2).val) := by
        intro μ
        have h := front μ
        simp only [ite_eq_left hf] at h
        rw [size, ite_eq_left hf,
          show freeFront (n + 1) (Function.update ω n μ) = b + (kept μ 2).val by omega]
      simp only [e]
      rw [mean_kept hP hW (fun k => F (freeSize n ω + 1) (b + k.val)), hb]
      exact hF _ _
    · have e : ∀ μ, F (freeSize (n + 1) (Function.update ω n μ))
          (freeFront (n + 1) (Function.update ω n μ)) = F (freeSize n ω) (freeFront n ω) := by
        intro μ
        have h := front μ
        simp only [ite_eq_right hf, add_zero] at h
        rw [size, ite_eq_right hf, add_zero, h]
      simp only [e, tsum_mul_right, hW.2.tsum_eq, one_mul, le_refl]

private lemma sum_binw (f : Fin 3 → ℝ) :
    ∑ k : Fin 3, binw p 2 k * f k
      = (1 - p) ^ 2 * f 0 + 2 * p * (1 - p) * f 1 + p ^ 2 * f 2 := by
  simp [binw, Fin.sum_univ_three]

omit [DecidableEq G] in
lemma pmean_free_exp (hP : IsLaw P) (hW : IsLaw (markWt P s r p))
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) {K : ℕ} (hK : 1 ≤ K) :
    pmean (markWt P s r p) blankMark K (fun ω => (2 : ℝ) ^ freeSize K ω) ≤ 7 / 2 := by
  have h := pmean_free_le hP hW (fun a b => (2 : ℝ) ^ a * (7 / 2) ^ b) (fun a b => by
    have e : (∑ k : Fin 3, binw p 2 k * ((2 : ℝ) ^ (a + 1) * (7 / 2) ^ (b + k.val)))
        = 2 ^ a * (7 / 2) ^ b * (2 * (1 + 5 * p / 2) ^ 2) := by
      rw [sum_binw]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_add]
      ring
    have le : 2 * (1 + 5 * p / 2) ^ 2 ≤ (7 / 2 : ℝ) := by
      nlinarith [hp.1, hp.2]
    change _ ≤ (2 : ℝ) ^ a * (7 / 2) ^ (b + 1)
    rw [e, pow_succ (7 / 2 : ℝ) b, ← mul_assoc ((2 : ℝ) ^ a)]
    exact mul_le_mul_of_nonneg_left le
      (mul_nonneg (pow_nonneg zero_le_two a) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 2) b))) hK le_rfl
  refine le_trans (pmean_mono hW (isBdd_free (fun a _ => (2 : ℝ) ^ a) K)
    (isBdd_free (fun a b => (2 : ℝ) ^ a * (7 / 2) ^ b) K) fun ω => ?_) (h.trans_eq (by norm_num))
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

omit [DecidableEq G] in
lemma pmean_free_size (hP : IsLaw P) (hW : IsLaw (markWt P s r p))
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) {K : ℕ} (hK : 1 ≤ K) :
    pmean (markWt P s r p) blankMark K (fun ω => (freeSize K ω : ℝ)) ≤ 4 / 3 := by
  have h := pmean_free_le hP hW (fun a b => (a : ℝ) + 4 / 3 * b) (fun a b => by
    rw [sum_binw]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast
    nlinarith [hp.1, hp.2]) hK le_rfl
  refine le_trans (pmean_mono hW (isBdd_free (fun a _ => (a : ℝ)) K)
    (isBdd_free (fun a b => (a : ℝ) + 4 / 3 * b) K) fun ω => ?_) (h.trans_eq (by norm_num))
  exact le_add_of_nonneg_right (by positivity)

end ArwLongrange.Ident
