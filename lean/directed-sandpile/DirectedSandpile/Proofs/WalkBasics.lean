/-
Proves walk_basic, walk_add.
-/
import DirectedSandpile.Defs

open LatticeProb (Site unit)

variable {d : ℕ}

namespace DirectedSandpile

/-- One step of the walk, written out with the neighbour sum. -/
private lemma walk_succ_apply (t : ℕ) (x : Site d) :
    walk d (t + 1) x =
      (walk d t x + ∑ i : Fin d, (walk d t (x + unit i) + walk d t (x - unit i))) /
        (2 * (d : ℝ) + 1) := by
  simp only [walk, nbr]

/-- The walk after `t` steps vanishes outside a finite set: the support after one more step
lies in the support before it together with its translates by the unit vectors. -/
private lemma walk_support_finite (t : ℕ) : (Function.support (walk d t)).Finite := by
  induction t with
  | zero =>
    refine (Set.finite_singleton (0 : Site d)).subset ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra h
    rw [Set.mem_singleton_iff] at h
    exact hx (by simp [walk, h])
  | succ t ih =>
    refine (ih.union (Set.finite_iUnion fun i : Fin d =>
      (ih.preimage (f := fun x => x + unit i) (fun a _ b _ h => add_right_cancel h)).union
        (ih.preimage (f := fun x => x - unit i) (fun a _ b _ h => sub_left_inj.mp h)))).subset ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra h
    apply hx
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Function.mem_support] at h
    push Not at h
    obtain ⟨h0, h1⟩ := h
    rw [walk_succ_apply]
    simp [h0, h1]

/-- The walk is nonnegative. -/
private lemma walk_nonneg (t : ℕ) (x : Site d) : 0 ≤ walk d t x := by
  induction t generalizing x with
  | zero => simp only [walk]; split_ifs <;> norm_num
  | succ t ih =>
    rw [walk_succ_apply]
    exact div_nonneg (add_nonneg (ih x) (Finset.sum_nonneg fun i _ => add_nonneg (ih _) (ih _)))
      (by positivity)

private lemma walk_summable (t : ℕ) : Summable (walk d t) :=
  summable_of_hasFiniteSupport (walk_support_finite t)

/-- The total mass of the two translates of the walk by `a` and by `-a`. -/
private lemma walk_tsum_pair (t : ℕ) (a : Site d) :
    ∑' x, (walk d t (x + a) + walk d t (x - a)) = 2 * ∑' x, walk d t x := by
  have h1 : Summable fun x => walk d t (x + a) :=
    (Equiv.addRight a).summable_iff.mpr (walk_summable t)
  have h2 : Summable fun x => walk d t (x - a) :=
    (Equiv.subRight a).summable_iff.mpr (walk_summable t)
  have e1 : ∑' x, walk d t (x + a) = ∑' x, walk d t x := (Equiv.addRight a).tsum_eq (walk d t)
  have e2 : ∑' x, walk d t (x - a) = ∑' x, walk d t x := (Equiv.subRight a).tsum_eq (walk d t)
  rw [h1.tsum_add h2, e1, e2]
  ring

/-- The walk has total mass one. -/
private lemma walk_tsum (t : ℕ) : ∑' x : Site d, walk d t x = 1 := by
  induction t with
  | zero =>
    rw [tsum_eq_single 0]
    · simp [walk]
    · intro b hb
      simp [walk, hb]
  | succ t ih =>
    have hp : ∀ i : Fin d, Summable fun x => walk d t (x + unit i) + walk d t (x - unit i) :=
      fun i => ((Equiv.addRight (unit i)).summable_iff.mpr (walk_summable t)).add
        ((Equiv.subRight (unit i)).summable_iff.mpr (walk_summable t))
    rw [tsum_congr (walk_succ_apply t), tsum_div_const,
      (walk_summable t).tsum_add (summable_sum (s := Finset.univ) fun i _ => hp i),
      Summable.tsum_finsetSum (s := Finset.univ) (fun i _ => hp i)]
    simp only [walk_tsum_pair, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [div_eq_one_iff_eq (by positivity)]
    ring

/-- A series against the walk after `j` steps is a finite sum over its support. -/
private lemma tsum_walk_mul (j : ℕ) (g : Site d → ℝ) :
    ∑' w, walk d j w * g w = ∑ w ∈ (walk_support_finite (d := d) j).toFinset, walk d j w * g w :=
  tsum_eq_sum' (by
    rw [Set.Finite.coe_toFinset]
    exact Function.support_mul_subset_left _ _)

/-- The walk after `k` steps is a probability on `ℤ^d` with finite support. -/
theorem walk_basic (k : ℕ) :
    (∀ x : Site d, 0 ≤ walk d k x) ∧ (Function.support (walk d k)).Finite ∧
      ∑' x : Site d, walk d k x = 1 :=
  ⟨walk_nonneg k, walk_support_finite k, walk_tsum k⟩

/-- The semigroup property: the law after `j` steps convolved with the law after `k` steps
is the law after `j + k` steps. The proof is an induction on `k`. -/
theorem walk_add (j k : ℕ) (x : Site d) :
    ∑' w : Site d, walk d j w * walk d k (x - w) = walk d (j + k) x := by
  induction k generalizing x with
  | zero =>
    rw [tsum_eq_single x]
    · simp [walk]
    · intro b hb
      simp [walk, sub_eq_zero, Ne.symm hb]
  | succ k ih =>
    rw [tsum_walk_mul, ← add_assoc, walk_succ_apply (j + k) x]
    simp only [← ih, tsum_walk_mul]
    calc ∑ w ∈ (walk_support_finite (d := d) j).toFinset, walk d j w * walk d (k + 1) (x - w)
        = ∑ w ∈ (walk_support_finite (d := d) j).toFinset,
            (walk d j w * walk d k (x - w) + ∑ i : Fin d,
              (walk d j w * walk d k (x + unit i - w) +
                walk d j w * walk d k (x - unit i - w))) / (2 * (d : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [walk_succ_apply, mul_div_assoc', mul_add, Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_add, sub_add_eq_add_sub, sub_right_comm x w]
      _ = _ := by
          rw [← Finset.sum_div]
          congr 1
          simp only [Finset.sum_add_distrib]
          congr 2 <;> exact Finset.sum_comm

end DirectedSandpile
