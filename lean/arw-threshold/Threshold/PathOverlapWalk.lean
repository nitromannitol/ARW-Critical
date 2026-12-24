/-
The walks of one segment: averaged over all walks, the factors of the followed steps are at most
what a power of the operator of the segment gives.
-/
import Threshold.PathOverlapProduct
import Threshold.SegmentExpand

open ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace Overlap

open Segment

variable {b k ℓ : ℕ}

lemma overlapValue_nonneg {c Z : ℝ} (hb : 1 ≤ b) (hc : 0 ≤ c) (hZ : 0 ≤ Z)
    (l : List (Seg b k ℓ × Fin k)) (e : Fin k → ℤ) (r : Site b) : 0 ≤ overlapValue c Z l e r := by
  induction l generalizing e r with
  | nil => simp [overlapValue]
  | cons z l ih =>
    obtain ⟨s, t⟩ := z
    have ha : 0 ≤ c / (2 * b) := by positivity
    rw [overlapValue]
    split_ifs
    · refine div_nonneg (Finset.sum_nonneg fun n _ => ?_) (by positivity)
      refine iterate_segOp_nonneg ha _ (fun z => mul_nonneg ?_ (ih _ _)) n r
      split_ifs <;> linarith
    · refine div_nonneg (Finset.sum_nonneg fun n _ =>
        div_nonneg (Finset.sum_nonneg fun w _ => ?_) (by positivity)) (by positivity)
      split_ifs
      · exact ih _ _
      · exact le_rfl

/-- One step: the factor of a followed edge is at most what `segOp` gives. -/
lemma step_le {q : ℕ} {c : ℝ} (hb : 1 ≤ b) (hc : 0 ≤ c) (w : Fin q → Fin b × Bool)
    (h : Site b → ℝ) (hh : ∀ z, 0 ≤ h z) (y : Site b) :
    ∑ p, fac c (edgesFrom 0 (List.ofFn w)) (y, p) * h (nbr y p)
      ≤ 2 * b * segOp (c / (2 * b)) w h y := by
  classical
  set E := edgesFrom 0 (List.ofFn w) with hE
  have hb0 : (b : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    positivity
  have hfol : ∀ p, (y, p) ∈ E → ∃ i : Fin q, w i = p ∧ pos w i = y := by
    intro p hp
    rw [hE, ← edgesOf_eq, edgesOf, List.mem_filterMap] at hp
    obtain ⟨i, hi, h1⟩ := hp
    rw [List.mem_range, List.length_ofFn] at hi
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [List.getElem?_eq_getElem (by simpa using hi), Option.map_some, Option.some.injEq,
      Prod.mk.injEq, List.getElem_ofFn] at h1
    exact ⟨h1.2, h1.1⟩
  choose I hI using hfol
  have hnext : ∀ i : Fin q, pos w (i + 1) = nbr (pos w i) (w i) := by
    intro i
    unfold pos
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp), List.foldl_append,
      List.getElem_ofFn]
    rfl
  have hsum : ∑ p, (if (y, p) ∈ E then h (nbr y p) else 0)
      ≤ ∑ i ∈ Finset.range q, if y = pos w i then h (pos w (i + 1)) else 0 := by
    rw [Finset.sum_range (fun i => if y = pos w i then h (pos w (i + 1)) else 0),
      ← Finset.sum_filter]
    set P := Finset.univ.filter fun p => (y, p) ∈ E with hP
    have hm : ∀ p ∈ P, (y, p) ∈ E := fun p hp => (Finset.mem_filter.1 hp).2
    set J : P → Fin q := fun p => I p.1 (hm p.1 p.2) with hJ
    have hJinj : Function.Injective J := by
      intro p p' h1
      apply Subtype.ext
      rw [← (hI p.1 (hm p.1 p.2)).1, ← (hI p'.1 (hm p'.1 p'.2)).1]
      exact congrArg w h1
    have e1 : ∑ p ∈ P, h (nbr y p)
        = ∑ i ∈ Finset.univ.image J, if y = pos w i then h (pos w (i + 1)) else 0 := by
      rw [Finset.sum_image hJinj.injOn, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 := hI p.1 (hm p.1 p.2)
      have h2 : y = pos w (J p) := h1.2.symm
      rw [ite_eq_left h2, hnext, ← h2, h1.1]
    rw [e1]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => ?_
    split_ifs
    · exact hh _
    · exact le_rfl
  have e2 : ∑ p, fac c E (y, p) * h (nbr y p)
      = ∑ p, h (nbr y p) + c * ∑ p, (if (y, p) ∈ E then h (nbr y p) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [fac_eq c (Iff.rfl : (y, p) ∈ E ↔ (y, p) ∈ E)]
    split_ifs <;> ring
  have e3 : 2 * b * segOp (c / (2 * b)) w h y
      = ∑ p, h (nbr y p)
        + c * ∑ i ∈ Finset.range q, (if y = pos w i then h (pos w (i + 1)) else 0) := by
    unfold segOp
    field_simp
  rw [e2, e3]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hc)

/-- The factors averaged over all walks of length `n`. -/
lemma walk_le {q : ℕ} {c : ℝ} (hb : 1 ≤ b) (hc : 0 ≤ c) (w : Fin q → Fin b × Bool)
    (g : Site b → ℝ) (hg : ∀ z, 0 ≤ g z) (n : ℕ) (y : Site b) :
    ∑ v : Fin n → Fin b × Bool,
        ((edgesFrom y (List.ofFn v)).map (fac c (edgesFrom 0 (List.ofFn w)))).prod
          * g ((List.ofFn v).foldl nbr y)
      ≤ (2 * b) ^ n * (segOp (c / (2 * b)) w)^[n] g y := by
  have ha : 0 ≤ c / (2 * b) := by positivity
  induction n generalizing y with
  | zero => simp [edgesFrom]
  | succ n ih =>
    set E := edgesFrom 0 (List.ofFn w) with hE
    set T := segOp (c / (2 * b)) w with hT
    have hfac : ∀ e, 0 ≤ fac c E e := by
      intro e
      unfold fac
      split_ifs <;> linarith
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin b × Bool).sum_comp,
      Fintype.sum_prod_type]
    have h1 : ∀ p : Fin b × Bool, ∑ v : Fin n → Fin b × Bool,
        ((edgesFrom y (List.ofFn (Fin.cons p v : Fin (n + 1) → Fin b × Bool))).map (fac c E)).prod
          * g ((List.ofFn (Fin.cons p v : Fin (n + 1) → Fin b × Bool)).foldl nbr y)
        ≤ fac c E (y, p) * ((2 * b) ^ n * T^[n] g (nbr y p)) := by
      intro p
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ih (nbr y p)) (hfac (y, p)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [List.ofFn_cons, edgesFrom, List.map_cons, List.prod_cons, List.foldl_cons, mul_assoc]
    refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
    have h2 := step_le hb hc w (T^[n] g) (iterate_segOp_nonneg ha w hg n) y
    rw [← hE, ← hT] at h2
    have e : ∑ p, fac c E (y, p) * ((2 * b) ^ n * T^[n] g (nbr y p))
        = (2 * b) ^ n * ∑ p, fac c E (y, p) * T^[n] g (nbr y p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e, Function.iterate_succ_apply', pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

end Overlap

end ArwThreshold
