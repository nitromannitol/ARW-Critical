import HighDimSeeded.Lower.Cuts.Rules

/-!
The releases used by the free deletions and by the conversion through inclusion-exclusion act
inside the set which was held, and their total size depends only on the number of its sites.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- A release which acts inside `S`. -/
private def Inside (S : Finset (Torus d n)) (x : Rel d n) : Prop :=
  x.1 ⊆ S ∧ x.2.1 ⊆ x.1 ∧ x.2.2 ∈ x.1 ∧ x.2.2 ∉ x.2.1

private lemma Inside.mono {S T : Finset (Torus d n)} {x : Rel d n} (h : Inside S x)
    (hST : S ⊆ T) : Inside T x :=
  ⟨h.1.trans hST, h.2⟩

private lemma pathC_eq (S E : Finset (Torus d n)) (x : Rel d n) :
    pathC S E x = (∑ j ∈ (S \ E).attach,
      ((if x = (S, E, j.val) then (1 : ℝ) else 0) + pathC (S.erase j.val) E x)) /
        (S \ E).card := by
  rw [pathC]

private lemma convC_eq (F : Finset (Torus d n)) (x : Rel d n) :
    convC F x = -∑ E ∈ (F.ssubsets.filter fun E => E.Nonempty).attach,
      (-1 : ℝ) ^ (F.card - E.val.card) * (convC E.val x - pathC F E.val x) := by
  rw [convC]

private lemma pathC_inside (E S : Finset (Torus d n)) (x : Rel d n) (hE : E ⊆ S)
    (h : pathC S E x ≠ 0) : Inside S x := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [pathC_eq] at h
    obtain ⟨⟨j, hj⟩, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul h)
    obtain ⟨hjS, hjE⟩ := Finset.mem_sdiff.1 hj
    have hE' : E ⊆ S.erase j := fun i hi =>
      Finset.mem_erase.2 ⟨fun e => hjE (e ▸ hi), hE hi⟩
    by_cases hx : x = (S, E, j)
    · subst hx
      exact ⟨subset_rfl, hE, hjS, hjE⟩
    · rw [ite_eq_right hx, zero_add] at hterm
      exact (ih _ (Finset.erase_ssubset hjS) hE' hterm).mono (Finset.erase_subset _ _)

private lemma sum_abs_pathC (E S : Finset (Torus d n)) :
    ∑ x : Rel d n, |pathC S E x| ≤ (S \ E).card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    set c := (S \ E).card with hc
    have one : ∀ j ∈ (S \ E).attach, ∑ x : Rel d n,
        |(if x = (S, E, j.val) then (1 : ℝ) else 0) + pathC (S.erase j.val) E x| ≤ c := by
      rintro ⟨j, hj⟩ -
      have hjS := (Finset.mem_sdiff.1 hj).1
      have h1 := ih _ (Finset.erase_ssubset hjS)
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hj, ← hc] at h1
      have hc1 : 1 ≤ c := Finset.card_pos.2 ⟨j, hj⟩
      rw [Nat.cast_sub hc1, Nat.cast_one] at h1
      refine (Finset.sum_le_sum fun x _ => abs_add_le _ _).trans ?_
      have h2 : ∑ x : Rel d n, |if x = (S, E, j) then (1 : ℝ) else 0| = 1 := by
        simp [apply_ite abs]
      rw [Finset.sum_add_distrib, h2]
      linarith
    have all : ∑ x : Rel d n, |∑ j ∈ (S \ E).attach,
        ((if x = (S, E, j.val) then (1 : ℝ) else 0) + pathC (S.erase j.val) E x)| ≤ c * c := by
      refine (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum one).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    have e : ∑ x : Rel d n, |pathC S E x| = (∑ x : Rel d n, |∑ j ∈ (S \ E).attach,
        ((if x = (S, E, j.val) then (1 : ℝ) else 0) + pathC (S.erase j.val) E x)|) / c := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pathC_eq, abs_div, Nat.abs_cast]
    rw [e]
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) all

private lemma convC_inside (F : Finset (Torus d n)) (x : Rel d n) (h : convC F x ≠ 0) :
    Inside F x := by
  induction F using Finset.strongInduction with
  | H F ih =>
    rw [convC_eq, neg_ne_zero] at h
    obtain ⟨⟨E, hE⟩, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hEF : E ⊂ F := Finset.mem_ssubsets.1 (Finset.mem_filter.1 hE).1
    have h2 := right_ne_zero_of_mul hterm
    by_cases h1 : convC E x = 0
    · rw [h1, zero_sub, neg_ne_zero] at h2
      exact pathC_inside E F x hEF.subset h2
    · exact (ih E hEF h1).mono hEF.subset

/-- The bound for the conversion releases of a set of at most `m` sites. -/
private def convK : ℕ → ℝ
  | 0 => 0
  | m + 1 => 2 ^ (m + 1) * (convK m + (m + 1))

private lemma convK_nonneg (m : ℕ) : 0 ≤ convK m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    unfold convK
    positivity

private lemma sum_abs_convC (m : ℕ) (F : Finset (Torus d n)) (hF : F.card ≤ m) :
    ∑ x : Rel d n, |convC F x| ≤ convK m := by
  induction m generalizing F with
  | zero =>
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hF)]
    refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
    by_contra h
    have h' := convC_inside ∅ x fun e => h (by rw [e, abs_zero])
    exact absurd (h'.1 h'.2.2.1) (Finset.notMem_empty _)
  | succ m ih =>
    set T := F.ssubsets.filter fun E => E.Nonempty with hT
    have hcard : (T.card : ℝ) ≤ 2 ^ (m + 1) := by
      have h : T ⊆ F.powerset := fun E hE =>
        Finset.mem_powerset.2 (Finset.mem_ssubsets.1 (Finset.mem_filter.1 hE).1).subset
      have := (Finset.card_le_card h).trans_eq (Finset.card_powerset F)
      exact_mod_cast this.trans (Nat.pow_le_pow_right two_pos hF)
    have one : ∀ E ∈ T.attach,
        ∑ x : Rel d n, |convC E.val x - pathC F E.val x| ≤ convK m + (m + 1) := by
      rintro ⟨E, hE⟩ -
      have hEF : E ⊂ F := Finset.mem_ssubsets.1 (Finset.mem_filter.1 hE).1
      have h1 := ih E (by have := Finset.card_lt_card hEF; omega)
      have h2 : ∑ x : Rel d n, |pathC F E x| ≤ (m + 1 : ℝ) := by
        refine (sum_abs_pathC E F).trans ?_
        exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hF
      refine (Finset.sum_le_sum fun x _ => abs_sub _ _).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add h1 h2
    have le : ∀ x : Rel d n, |convC F x| ≤ ∑ E ∈ T.attach, |convC E.val x - pathC F E.val x| := by
      intro x
      rw [convC_eq, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E _ => ?_)
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (Finset.sum_le_sum fun x _ => le x).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum one).trans ?_
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (add_nonneg (convK_nonneg m) (by positivity))

/-- **The free releases act inside `S`, and their total size depends on `|S|` only.** -/
theorem FreeStmt_holds : FreeStmt := by
  intro m
  refine ⟨convK m + m, add_nonneg (convK_nonneg m) (Nat.cast_nonneg _),
    fun d n S F hF hS => ⟨fun x hx => ?_, ?_⟩⟩
  · unfold freeC at hx
    by_cases h1 : convC F x = 0
    · rw [h1, zero_sub, neg_ne_zero] at hx
      exact pathC_inside F S x hF hx
    · exact (convC_inside F x h1).mono hF
  · unfold freeC
    refine (Finset.sum_le_sum fun x _ => abs_sub _ _).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add (sum_abs_convC m F ((Finset.card_le_card hF).trans hS)) ?_
    refine (sum_abs_pathC F S).trans ?_
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hS

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.FreeStmt_holds
