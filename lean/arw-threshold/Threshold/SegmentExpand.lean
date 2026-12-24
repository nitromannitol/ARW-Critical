/-
The operators of one segment, first part: the walk `Pop`, the followed steps `Fop` of a path, and
the expansions of `segOp = Pop + a Fop` by the first and the last followed step.
-/
import Threshold.Pieces

open ArwMonotonicity

namespace ArwThreshold.Segment

variable {b q : ℕ}

/-! ### The walk -/

private lemma foldl_nbr_add (z z' : Site b) (l : List (Fin b × Bool)) :
    l.foldl nbr (z + z') = z + l.foldl nbr z' := by
  induction l generalizing z' with
  | nil => rfl
  | cons p l ih =>
    have h : nbr (z + z') p = z + nbr z' p := by
      funext i
      by_cases hi : i = p.1
      · subst hi; simp [nbr, add_assoc]
      · simp [nbr, hi]
    rw [List.foldl_cons, List.foldl_cons, h, ih]

private lemma add_pos_cons (x : Site b) (p : Fin b × Bool) {r : ℕ} (w : Fin r → Fin b × Bool) :
    x + pos (Fin.cons p w : Fin (r + 1) → Fin b × Bool) (r + 1) = nbr x p + pos w r := by
  unfold pos
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp), List.ofFn_cons,
    List.foldl_cons, ← foldl_nbr_add, ← foldl_nbr_add, add_zero]
  congr 1
  funext i
  by_cases hi : i = p.1
  · subst hi; simp [nbr]
  · simp [nbr, hi]

lemma iterate_Pop_hit (S : Finset (Site b)) (r : ℕ) (y : Site b) :
    (open Classical in Pop^[r] (fun z => if z ∈ S then (1 : ℝ) else 0) y) = hit y S r := by
  classical
  induction r generalizing y with
  | zero => by_cases h : y ∈ S <;> simp [hit, pos, h]
  | succ r ih =>
    have hc : (Finset.univ.filter fun w : Fin (r + 1) → Fin b × Bool =>
          y + pos w (r + 1) ∈ S).card
        = ∑ p : Fin b × Bool, (Finset.univ.filter fun w : Fin r → Fin b × Bool =>
          nbr y p + pos w r ∈ S).card := by
      simp only [Finset.card_filter]
      rw [← (Fin.consEquiv fun _ : Fin (r + 1) => Fin b × Bool).sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ => ?_
      change (if y + pos (Fin.cons p w : Fin (r + 1) → Fin b × Bool) (r + 1) ∈ S then 1 else 0)
        = _
      rw [add_pos_cons]
    rw [Function.iterate_succ_apply']
    change (∑ p : Fin b × Bool, Pop^[r] (fun z => if z ∈ S then (1 : ℝ) else 0) (nbr y p))
      / (2 * (b : ℝ)) = hit y S (r + 1)
    rw [Finset.sum_congr rfl fun p _ => ih (nbr y p)]
    unfold hit
    rw [hc, Nat.cast_sum, pow_succ, ← Finset.sum_div, div_div]

/-! ### The two parts of `segOp` as linear maps -/

noncomputable def popL : (Site b → ℝ) →ₗ[ℝ] (Site b → ℝ) where
  toFun := Pop
  map_add' f g := by
    funext y
    simp [Pop, Finset.sum_add_distrib, add_div]
  map_smul' c g := by
    funext y
    simp [Pop, ← Finset.mul_sum, mul_div_assoc]

noncomputable def fopL (w : Fin q → Fin b × Bool) :
    (Site b → ℝ) →ₗ[ℝ] (Site b → ℝ) where
  toFun := Fop w
  map_add' f g := by
    classical
    funext y
    simp only [Fop, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  map_smul' c g := by
    classical
    funext y
    simp only [Fop, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp

noncomputable def segL (a : ℝ) (w : Fin q → Fin b × Bool) :
    (Site b → ℝ) →ₗ[ℝ] (Site b → ℝ) :=
  popL + a • fopL w

lemma coe_segL (a : ℝ) (w : Fin q → Fin b × Bool) : ⇑(segL a w) = segOp a w := rfl

lemma coe_popL : ⇑(popL : (Site b → ℝ) →ₗ[ℝ] (Site b → ℝ)) = Pop := rfl

private lemma Pop_mono {f g : Site b → ℝ} (h : ∀ y, f y ≤ g y) (y : Site b) :
    Pop f y ≤ Pop g y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (by positivity)

lemma iterate_Pop_mono {f g : Site b → ℝ} (h : ∀ y, f y ≤ g y) (n : ℕ) (y : Site b) :
    Pop^[n] f y ≤ Pop^[n] g y := by
  induction n generalizing y with
  | zero => exact h y
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Pop_mono ih y

lemma Fop_mono (w : Fin q → Fin b × Bool) {f g : Site b → ℝ} (h : ∀ y, f y ≤ g y)
    (y : Site b) : Fop w f y ≤ Fop w g y := by
  classical
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact h _
  · exact le_rfl

lemma segOp_mono {a : ℝ} (ha : 0 ≤ a) (w : Fin q → Fin b × Bool) {f g : Site b → ℝ}
    (h : ∀ y, f y ≤ g y) (y : Site b) : segOp a w f y ≤ segOp a w g y :=
  add_le_add (Pop_mono h y) (mul_le_mul_of_nonneg_left (Fop_mono w h y) ha)

lemma iterate_segOp_nonneg {a : ℝ} (ha : 0 ≤ a) (w : Fin q → Fin b × Bool)
    {g : Site b → ℝ} (hg : ∀ y, 0 ≤ g y) (n : ℕ) (y : Site b) : 0 ≤ (segOp a w)^[n] g y := by
  induction n generalizing y with
  | zero => exact hg y
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h0 : segOp a w 0 y = 0 := congrFun (map_zero (segL a w)) y
    exact h0 ▸ segOp_mono ha w ih y

/-! ### The expansions -/

private lemma duhamel {M : Type*} [AddCommGroup M] [Module ℝ M] (T U : M →ₗ[ℝ] M) (g : M)
    (n : ℕ) :
    (T ^ n) g = (U ^ n) g + ∑ m ∈ Finset.range n, (U ^ m) ((T - U) ((T ^ (n - 1 - m)) g)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (T ^ (n + 1)) g = U ((T ^ n) g) + (T - U) ((T ^ n) g) := by
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply]
      abel
    have h2 : U ((T ^ n) g) = (U ^ (n + 1)) g
        + ∑ m ∈ Finset.range n, (U ^ (m + 1)) ((T - U) ((T ^ (n - 1 - m)) g)) := by
      conv_lhs => rw [ih]
      rw [map_add, map_sum, pow_succ', Module.End.mul_apply]
      simp only [pow_succ', Module.End.mul_apply]
    have h3 : ∑ m ∈ Finset.range n, (U ^ (m + 1)) ((T - U) ((T ^ (n + 1 - 1 - (m + 1))) g))
        = ∑ m ∈ Finset.range n, (U ^ (m + 1)) ((T - U) ((T ^ (n - 1 - m)) g)) :=
      Finset.sum_congr rfl fun m _ => by rw [show n + 1 - 1 - (m + 1) = n - 1 - m by omega]
    rw [h1, h2, Finset.sum_range_succ', h3]
    simp only [pow_zero, Module.End.one_apply, add_tsub_cancel_right, tsub_zero]
    abel

lemma first_step (a : ℝ) (w : Fin q → Fin b × Bool) (g : Site b → ℝ) (n : ℕ)
    (y : Site b) :
    (segOp a w)^[n] g y
      = Pop^[n] g y
        + ∑ m ∈ Finset.range n, Pop^[m] (fun z => a * Fop w ((segOp a w)^[n - 1 - m] g) z) y := by
  have h := congrFun (duhamel (segL a w) popL g n) y
  simp only [Pi.add_apply, Finset.sum_apply, Module.End.pow_apply, coe_segL, coe_popL] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ∀ x : Site b → ℝ, (segL a w - popL : (Site b → ℝ) →ₗ[ℝ] (Site b → ℝ)) x
      = fun z => a * Fop w x z := by
    intro x
    funext z
    simp [segL, popL, fopL]
  rw [e]

lemma last_step (a : ℝ) (w : Fin q → Fin b × Bool) (g : Site b → ℝ) (n : ℕ)
    (y : Site b) :
    (segOp a w)^[n] g y
      = Pop^[n] g y
        + ∑ m ∈ Finset.range n, (segOp a w)^[m] (fun z => a * Fop w (Pop^[n - 1 - m] g) z) y := by
  have h := congrFun (duhamel popL (segL a w) g n) y
  simp only [Pi.add_apply, Finset.sum_apply, Module.End.pow_apply, coe_segL, coe_popL] at h
  rw [h, add_assoc, ← Finset.sum_add_distrib]
  refine (add_eq_left.2 (Finset.sum_eq_zero fun m _ => ?_)).symm
  have e : (popL - segL a w : (Site b → ℝ) →ₗ[ℝ] (Site b → ℝ)) (Pop^[n - 1 - m] g)
      = -(fun z => a * Fop w (Pop^[n - 1 - m] g) z) := by
    funext z
    simp [segL, popL, fopL]
  rw [e, ← coe_segL, ← Module.End.pow_apply, ← Module.End.pow_apply, map_neg, Pi.neg_apply,
    neg_add_cancel]

end ArwThreshold.Segment
