/-
The operators of one segment: iteration of monotone linear operators, the sum of the first
hitting probabilities, and the passage from a bound at the path vertices to a bound everywhere.
-/
import Threshold.Pieces

open ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace SegStep

variable {b q : ℕ}

/-- The indicator of a finite set of sites. -/
noncomputable def ind (S : Finset (Site b)) : Site b → ℝ :=
  open Classical in fun z => if z ∈ S then 1 else 0

lemma ind_nonneg (S : Finset (Site b)) (z : Site b) : 0 ≤ ind S z := by
  unfold ind
  split_ifs <;> norm_num

section Operator

variable {α : Type*} {T : (α → ℝ) → α → ℝ}

lemma iter_lin (hlin : ∀ (c : ℝ) (f g : α → ℝ), T (f + c • g) = T f + c • T g)
    (c : ℝ) (f g : α → ℝ) (n : ℕ) : T^[n] (f + c • g) = T^[n] f + c • T^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, hlin]

lemma iter_zero (hlin : ∀ (c : ℝ) (f g : α → ℝ), T (f + c • g) = T f + c • T g) (n : ℕ) :
    T^[n] 0 = 0 := by
  have h := iter_lin hlin (-1) 0 0 n
  rw [smul_zero, add_zero] at h
  rw [h, neg_one_smul, add_neg_cancel]

lemma iter_mono (hmono : ∀ f g : α → ℝ, (∀ y, f y ≤ g y) → ∀ y, T f y ≤ T g y)
    {f g : α → ℝ} (hfg : ∀ y, f y ≤ g y) (n : ℕ) : ∀ y, T^[n] f y ≤ T^[n] g y := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro y
    simp only [Function.iterate_succ_apply']
    exact hmono _ _ ih y

end Operator

lemma hit_nonneg (x : Site b) (S : Finset (Site b)) (j : ℕ) : 0 ≤ hit x S j := by
  unfold hit
  positivity

lemma hit_mono {S S' : Finset (Site b)} (h : S ⊆ S') (x : Site b) (j : ℕ) :
    hit x S j ≤ hit x S' j := by
  classical
  unfold hit
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card ?_)) (by positivity)
  intro w hw
  rw [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, h hw.2⟩

lemma geom {a h : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 - 1 / (4 * h)) (hh : 0 < h) (i n : ℕ) :
    ∑ j ∈ Finset.Icc i n, a ^ (j - i) ≤ 4 * h := by
  have h4 : 0 < 1 / (4 * h) := by positivity
  have ha1 : a < 1 := by linarith
  have e : ∑ j ∈ Finset.Icc i n, a ^ (j - i) = ∑ k ∈ Finset.Ico 0 (n + 1 - i), a ^ k := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, ← Finset.range_eq_Ico]
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel_left]
  rw [e]
  refine (geom_sum_Ico_le_of_lt_one ha0 ha1).trans ?_
  rw [pow_zero, div_le_iff₀ (by linarith)]
  have e1 : 4 * h * (1 / (4 * h)) = 1 := by field_simp
  have := mul_le_mul_of_nonneg_left (show 1 / (4 * h) ≤ 1 - a by linarith)
    (show 0 ≤ 4 * h by positivity)
  linarith

/-- The walk from `x` is in `S` for few of the first `n` times. -/
lemma sum_hit {S S' : Finset (Site b)} {ℓ n : ℕ} {C0 : ℝ} (hn : n ≤ 2 * ℓ + 1) (x : Site b)
    (h0 : hit x S 0 = ind S x) (hS : S ⊆ S') (hC : 0 ≤ C0)
    (hb : S' = ∅ ∨ ShortBounds C0 ℓ S') :
    ∑ r ∈ Finset.range n, hit x S r ≤ ind S x + C0 / b := by
  have h1 : ∑ j ∈ Finset.Icc 1 (2 * ℓ), hit x S j ≤ C0 / b := by
    refine (Finset.sum_le_sum fun j _ => hit_mono hS x j).trans ?_
    rcases hb with rfl | hb
    · have e : ∀ j, hit x (∅ : Finset (Site b)) j = 0 := by
        intro j
        simp [hit]
      simp only [e, Finset.sum_const_zero]
      positivity
    · exact hb.1 x
  have h2 : Finset.range n ⊆ insert 0 (Finset.Icc 1 (2 * ℓ)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_insert, Finset.mem_Icc]
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun r _ _ => hit_nonneg x S r).trans ?_
  rw [Finset.sum_insert (by simp), h0]
  exact add_le_add le_rfl h1

/-- A bound at the path vertices gives a bound everywhere. -/
lemma seg_le (hops : SegmentOpsPiece) (w : Fin q → Fin b × Bool) {ℓ : ℕ} {C0 h a : ℝ}
    (hg : GoodSeg w) (hS : ShortBounds C0 ℓ (vset w)) (hC : 0 ≤ C0) (hq : q < 2 * ℓ)
    (hh : 1 ≤ h) (hhb : 8 * h * C0 ≤ b) (ha0 : 0 ≤ a) (ha : a ≤ 1 - 1 / (4 * h))
    (f : Site b → ℝ) (hf : ∀ y, 0 ≤ f y) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i ≤ q, ∑ j ∈ Finset.Icc i q,
      a ^ (j - i) * ∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] f (pos w j) ≤ B) (y : Site b) :
    segSum a w ℓ f y ≤ (∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] f y)
      + 2 * B * (ind (vset w) y + C0 / b) := by
  classical
  obtain ⟨hP, -, -, -, -, hF, hdu, hM⟩ := hops b q w
  have hmono0 := (hops b q w).2.1 0 le_rfl
  have hlin0 := (hops b q w).2.2.1 0
  have e0 : segOp (0 : ℝ) w = Pop := by
    funext g z
    simp [segOp, Pop]
  rw [e0] at hmono0 hlin0
  have hind : ∀ (S : Finset (Site b)) (r : ℕ) (z : Site b), Pop^[r] (ind S) z = hit z S r := by
    intro S r z
    rw [← hP S r z]
    rfl
  have ha1 : a ≤ 1 := by
    have : 0 < 1 / (4 * h) := by positivity
    linarith
  have hpath : ∀ z, a * Fop w (segSum a w ℓ f) z
      ≤ (0 : Site b → ℝ) z + (2 * B) * ind (vset w) z := by
    intro z
    rw [Pi.zero_apply, zero_add]
    by_cases hz : ∃ i < q, z = pos w i
    · obtain ⟨i, hi, rfl⟩ := hz
      have hmem : pos w i ∈ vset w :=
        Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
      have e : ind (vset w) (pos w i) = 1 := by
        unfold ind
        exact ite_eq_left hmem
      have h1 := hM ℓ C0 h a f hg hS hq hh hhb ha0 ha hf B hB (i + 1) (by omega)
      rw [(hF hg _).1 i hi, e, mul_one]
      exact (mul_le_mul_of_nonneg_left h1 ha0).trans (mul_le_of_le_one_left (by linarith) ha1)
    · rw [(hF hg _).2 z (fun i hi h => hz ⟨i, hi, h⟩), mul_zero]
      exact mul_nonneg (by linarith) (ind_nonneg _ _)
  have hsum : ∑ m ∈ Finset.range (2 * ℓ), Pop^[m] (fun z => a * Fop w (segSum a w ℓ f) z) y
      ≤ 2 * B * (ind (vset w) y + C0 / b) := by
    have h0 : hit y (vset w) 0 = ind (vset w) y := (hind _ 0 y).symm
    have h1 := sum_hit (show 2 * ℓ ≤ 2 * ℓ + 1 by omega) y h0 (Finset.Subset.refl _) hC
      (Or.inr hS)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * B by linarith))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    refine (iter_mono hmono0 (g := 0 + (2 * B) • ind (vset w)) hpath m y).trans_eq ?_
    rw [iter_lin hlin0, iter_zero hlin0, zero_add, Pi.smul_apply, hind, smul_eq_mul]
  exact (hdu a ha0 f hf ℓ y).trans (add_le_add le_rfl hsum)

end SegStep

end ArwThreshold
