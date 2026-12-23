import FinalRotors.M1
import FinalRotors.M1Tile

/-!
# The second bound of the average of the reference costs

`upperPiece`: tile by period squares, freeze the exponential weights on each of them and sum the
mass of a cost per period against them.
-/

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace M1Upper

/-- The product of the two weights of a pair of references. -/
noncomputable def wpair (ζ : ℂ) (ab : Ref × Ref) : ℝ :=
  wtailRef (1 / 32) ζ ab.1 * wtailRef (1 / 32) ζ ab.2

lemma wpair_pos (ζ : ℂ) (ab : Ref × Ref) : 0 < wpair ζ ab :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

lemma wtail_move {ζ ζ' t : ℂ} (h : ‖ζ' - ζ‖ ≤ 4) :
    Wtail (1 / 32) ζ' t ≤ Real.exp (1 / 4) * Wtail (1 / 32) ζ t := by
  have h1 : |ζ'.re - ζ.re| ≤ 4 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h
  have h2 : |ζ'.im - ζ.im| ≤ 4 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans h
  have h3 := abs_sub_le t.re ζ'.re ζ.re
  have h4 := abs_sub_le t.im ζ'.im ζ.im
  unfold Wtail
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

lemma wpair_move {ζ ζ' : ℂ} (h : ‖ζ' - ζ‖ ≤ 4) (ab : Ref × Ref) :
    wpair ζ' ab ≤ Real.exp (1 / 2) * wpair ζ ab := by
  have e : Real.exp (1 / 2) = Real.exp (1 / 4) * Real.exp (1 / 4) := by
    rw [← Real.exp_add]
    norm_num
  unfold wpair wtailRef
  rw [e, mul_mul_mul_comm]
  exact mul_le_mul (wtail_move h) (wtail_move h) (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-- Over two periods the phase moves by at most `4`. -/
lemma zeta_move {q m : Z2} (hq : q ≠ 0) (T : TorusFields q m) (lam θ : ℂ) (heps : epsOf lam q m ≤ 2)
    (x y : Z2) (h : ‖toC y - toC x‖ ≤ 2 * ‖toC q‖) : ‖zetaAt T lam θ y - zetaAt T lam θ x‖ ≤ 4 := by
  have hn : 0 < ‖toC q‖ := zero_lt_one.trans_le (M1Tile.one_le_norm hq)
  have e : zetaAt T lam θ y - zetaAt T lam θ x
      = mu lam q m * (starRingEnd ℂ) ((toC y - toC x) / toC q) := by
    unfold zetaAt Mmap
    rw [sub_div, map_sub]
    ring
  rw [e, norm_mul, Complex.norm_conj, norm_div]
  have h2 : ‖toC y - toC x‖ / ‖toC q‖ ≤ 2 := by
    rw [div_le_iff₀ hn]
    exact h
  have := mul_le_mul heps h2 (div_nonneg (norm_nonneg _) hn.le) (by norm_num : (0 : ℝ) ≤ 2)
  unfold epsOf at this
  linarith

/-- The bound for one family of periodic nonnegative costs of masses `M_ab`. -/
lemma bound (hT : tileAverage) (hW : wtailSum) :
    ∃ K : ℝ, ∀ (q m : Z2), q ≠ 0 → ∀ (T : TorusFields q m) (lam θ : ℂ), epsOf lam q m ≤ 2 →
      ∀ (cost : Ref × Ref → Z2 → ℝ), (∀ a x, 0 ≤ cost a x) → (∀ a x z, cost a (x + mulG q z) = cost a x) →
        (∀ a : Ref × Ref, ∑ᶠ x ∈ fund q, cost a x = mixMass a.1.1 a.2.1) → ∀ (c : ℂ) (L : ℝ), ‖toC q‖ ≤ L →
          (∑' x : boxAt c L, ∑' ab : Ref × Ref,
              ENNReal.ofReal (wpair (zetaAt T lam θ x.1) ab * cost ab x.1))
            ≤ ENNReal.ofReal (K * (boxAt c L).ncard / NN q) := by
  obtain ⟨C, hT⟩ := hT
  obtain ⟨S, hW⟩ := hW
  have hS0 : 0 ≤ S := by
    refine le_trans (tsum_nonneg fun ab => ?_) (hW 0).2
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (abs_nonneg _)
  set A := Real.exp (1 / 2) with hA
  have hA1 : 1 ≤ A := Real.one_le_exp (by norm_num)
  refine ⟨S + |C| * A * S * (A + 2), ?_⟩
  intro q m hq T lam θ heps cost hc hper hsum c L hL
  have hn : 1 ≤ ‖toC q‖ := M1Tile.one_le_norm hq
  have hL0 : 0 < L := by linarith
  have hN : 0 < NN q := by
    rw [G1a0.NN_eq]
    exact_mod_cast G1a0.nq_pos hq
  set g : Ref × Ref → Z2 → ℝ := fun ab x => wpair (zetaAt T lam θ x) ab with hg
  set M : Ref × Ref → ℝ := fun ab => mixMass ab.1.1 ab.2.1 with hM
  have hM0 : ∀ a, 0 ≤ M a := fun a => by
    simp only [hM]
    rw [← hsum a]
    exact finsum_nonneg fun x => finsum_nonneg fun _ => hc a x
  have habs : ∀ a, |mixMass a.1.1 a.2.1| = M a := fun a => abs_of_nonneg (hM0 a)
  have hGM : ∀ x, Summable (fun a => g a x * M a) ∧ ∑' a, g a x * M a ≤ S := by
    intro x
    have h := hW (zetaAt T lam θ x)
    simp only [habs] at h
    exact h
  have h := hT (Ref × Ref) q hq cost g g M A (A + 1) S hc hper hsum
    (fun a x => (abs_of_pos (wpair_pos _ a)).le) hA1 (by linarith) (by
      intro a x y hxy
      have hm : g a y ≤ A * g a x := wpair_move (zeta_move hq T lam θ heps x y hxy) a
      refine ⟨hm, ?_⟩
      have h1 : 0 < g a x := wpair_pos _ a
      have h2 : 0 < g a y := wpair_pos _ a
      rw [abs_le]
      constructor <;> nlinarith) hGM c L hL
  obtain ⟨hs, hdiff⟩ := h
  set B := M1Tile.boxF c L with hB
  have eB : (boxAt c L).ncard = B.card := by rw [← M1Tile.coe_boxF, Set.ncard_coe_finset]
  rw [← M1Tile.coe_boxF, finsum_mem_coe_finset, finsum_mem_coe_finset, M1Tile.coe_boxF, eB] at hdiff
  have hrow : ∀ x, ∑' a, M a * g a x ≤ S := fun x => by
    have e : ∑' a, M a * g a x = ∑' a, g a x * M a := tsum_congr fun a => mul_comm _ _
    rw [e]
    exact (hGM x).2
  have hMg : ∑ x ∈ B, ∑' a, M a * g a x ≤ B.card * S := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x _ => hrow x
  have h0 : ∀ x, 0 ≤ ∑' a, g a x * cost a x := fun x =>
    tsum_nonneg fun a => mul_nonneg (wpair_pos _ a).le (hc a x)
  have hsc : ∀ x, Summable (fun a => g a x * cost a x) := fun x =>
    (hs x).1.congr fun a => mul_comm _ _
  have eL : (∑' x : boxAt c L, ∑' ab : Ref × Ref,
        ENNReal.ofReal (wpair (zetaAt T lam θ x.1) ab * cost ab x.1))
      = ENNReal.ofReal (∑ x ∈ B, ∑' a, g a x * cost a x) := by
    rw [← M1Tile.coe_boxF, Finset.tsum_subtype' B (fun x => ∑' ab : Ref × Ref,
      ENNReal.ofReal (wpair (zetaAt T lam θ x) ab * cost ab x)), ENNReal.ofReal_sum_of_nonneg fun x _ => h0 x]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (wpair_pos _ a).le (hc a x)) (hsc x)).symm
  rw [eL, eB]
  refine ENNReal.ofReal_le_ofReal ?_
  have ecomm : ∑ x ∈ B, ∑' a, g a x * cost a x = ∑ x ∈ B, ∑' a, cost a x * g a x :=
    Finset.sum_congr rfl fun x _ => tsum_congr fun a => mul_comm _ _
  rw [ecomm]
  have hr : ‖toC q‖ / L ≤ 1 := by
    rw [div_le_one hL0]
    exact hL
  have hr0 : 0 ≤ ‖toC q‖ / L := div_nonneg (norm_nonneg _) hL0.le
  have hBN : 0 ≤ (B.card : ℝ) / NN q := div_nonneg (Nat.cast_nonneg _) hN.le
  have herr : C * A * S * (A + 1 + ‖toC q‖ / L) * B.card / NN q
      ≤ |C| * A * S * (A + 2) * (B.card / NN q) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hBN
    have hA0 : 0 ≤ A := by linarith
    refine mul_le_mul ?_ (by linarith) (by linarith) (mul_nonneg (mul_nonneg (abs_nonneg _) hA0) hS0)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hA0) hS0
  have hmain : (∑ x ∈ B, ∑' a, M a * g a x) / NN q ≤ S * (B.card / NN q) := by
    rw [← mul_div_assoc, mul_comm S]
    exact div_le_div_of_nonneg_right hMg hN.le
  have h1 := (abs_le.1 hdiff).2
  have e : (S + |C| * A * S * (A + 2)) * (B.card : ℝ) / NN q
      = S * (B.card / NN q) + |C| * A * S * (A + 2) * (B.card / NN q) := by ring
  rw [e]
  linarith

end M1Upper

open M1Upper in
theorem upperPiece_holds : upperPiece := by
  intro hT hW hC hS hP hR
  obtain ⟨K, hK⟩ := bound hT hW
  refine ⟨K, fun q m hq T R lam θ heps c L hL => ?_⟩
  have hn : 0 < ‖toC q‖ := zero_lt_one.trans_le (M1Tile.one_le_norm hq)
  have phase : ∀ (ζ : ℂ) (x k l k' l' : Z2), pairF T ζ x k l k' l' = pairF T 0 x k l k' l' ∧
      pairS T R ζ x k l k' l' = pairS T R 0 x k l k' l' := by
    intro ζ x k l k' l'
    have h := hP q m T R ζ 0 x 0 k l k' l'
    rwa [G1a0.mulG_zero, add_zero] at h
  constructor
  · have h := hK q m hq T lam θ heps
      (fun ab x => pairF T 0 x ab.1.1.1 ab.1.1.2 ab.2.1.1 ab.2.1.2)
      (fun a x => by
        obtain ⟨n, hn⟩ := (hR q m hq T R 0 x _ _ _ _ a.1.2 a.2.2).1
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      (fun a x z => (hP q m T R 0 0 x z _ _ _ _).1)
      (fun a => hC q m T hn 0 _ _ _ _ a.1.2 a.2.2) c L hL
    refine le_of_eq_of_le ?_ h
    refine tsum_congr fun x => tsum_congr fun ab => ?_
    rw [(phase (zetaAt T lam θ x.1) x.1 _ _ _ _).1]
    rfl
  · have h := hK q m hq T lam θ heps
      (fun ab x => pairS T R 0 x ab.1.1.1 ab.1.1.2 ab.2.1.1 ab.2.1.2)
      (fun a x => by
        obtain ⟨n, hn⟩ := (hR q m hq T R 0 x _ _ _ _ a.1.2 a.2.2).2
        rw [hn]
        exact Nat.cast_nonneg n)
      (fun a x z => (hP q m T R 0 0 x z _ _ _ _).2)
      (fun a => hS q m T R hn 0 _ _ _ _ a.1.2 a.2.2) c L hL
    refine le_of_eq_of_le ?_ h
    refine tsum_congr fun x => tsum_congr fun ab => ?_
    rw [(phase (zetaAt T lam θ x.1) x.1 _ _ _ _).2]
    rfl

end FinalRotors

#print axioms FinalRotors.upperPiece_holds
