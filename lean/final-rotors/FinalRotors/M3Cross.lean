/-
The first cost estimate: the first and second crossed bounds. A difference between the system and the weighted
mean of the references, times a tail sum of the other field, is paid by the broad loss and by the
ordinary loss between references.
-/
import FinalRotors.M3Both
import FinalRotors.M0
import FinalRotors.E1Sync
import FinalRotors.R0

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace M3Cross

open M3Both

/-- The difference from a weighted mean is at most the weighted mean of the differences. -/
theorem ofReal_abs_sub_mean_le {α : Type*} {w F : α → ℝ} (hw : ∀ a, 0 ≤ w a) (h1 : HasSum w 1)
    (hF : Summable fun a => w a * F a) (G : ℝ) :
    ENNReal.ofReal |G - ∑' a, w a * F a| ≤ ∑' a, ENNReal.ofReal (w a * |G - F a|) := by
  have hsum : Summable fun a => w a * (G - F a) := by
    simpa only [mul_sub] using (h1.summable.mul_right G).sub hF
  have e : ∑' a, w a * (G - F a) = G - ∑' a, w a * F a := by
    simp only [mul_sub]
    rw [(h1.summable.mul_right G).tsum_sub hF, tsum_mul_right, h1.tsum_eq, one_mul]
  have habs : ∀ a, |w a * (G - F a)| = w a * |G - F a| := fun a => by
    rw [abs_mul, abs_of_nonneg (hw a)]
  have hsum' : Summable fun a => w a * |G - F a| := hsum.abs.congr habs
  rw [← e, ← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (hw a) (abs_nonneg _)) hsum']
  apply ENNReal.ofReal_le_ofReal
  have := norm_tsum_le_tsum_norm (f := fun a => w a * (G - F a)) (by simpa only [Real.norm_eq_abs] using hsum.abs)
  simpa only [Real.norm_eq_abs, habs] using this

/-- A field that grows linearly in the label has a finite weighted mean. -/
theorem summable_wt_lin (Cst σ : ℝ) (hσ : 0 < σ) (s : Scale) (one : Bool) (ζ : ℂ)
    (hw : ∀ k ℓ, 0 ≤ wt_a Cst σ s one ζ k ℓ) (F : Z2 × Z2 → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ a : Z2 × Z2, Compatible a.1 a.2 → |F a| ≤ L * (1 + M0.nl a.1)) :
    Summable fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * F a := by
  obtain ⟨c, C, hc, hC, hd⟩ := M0.wt_decay Cst σ hσ s one ζ
  obtain ⟨g, g0, gs, M, hM, hb⟩ := M0.pair_bound hc hC hd fun k ℓ => M0.wt_eq_zero Cst σ s one ζ
  refine Summable.of_norm_bounded ((gs.mul_of_nonneg gs g0 g0).mul_left (L * M)) fun a => ?_
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hk : Compatible a.1 a.2
  swap
  · rw [M0.wt_eq_zero Cst σ s one ζ hk, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hL hM) (mul_nonneg (g0 _) (g0 _))
  have h1 : |F a| ≤ L * (1 + M0.nl a.1) ^ 2 := by
    refine (hF a hk).trans (mul_le_mul_of_nonneg_left ?_ hL)
    have := M0.nl_nonneg a.1
    nlinarith
  refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans ?_
  have := mul_le_mul_of_nonneg_left (hb a.1 a.2) hL
  linarith

/-- The same with the references as the index set: what is not compatible has no weight. -/
theorem tsum_le_tsum_ref (f : Z2 × Z2 → ℝ≥0∞) (hf : ∀ a, ¬ Compatible a.1 a.2 → f a = 0)
    (g : Ref → ℝ≥0∞) (h : ∀ b : Ref, f b.1 ≤ g b) : ∑' a, f a ≤ ∑' b : Ref, g b := by
  have e : ∑' b : Ref, f b.1 = ∑' a, f a := by
    refine tsum_subtype_eq_of_support_subset (f := f) (s := {a : Z2 × Z2 | Compatible a.1 a.2}) ?_
    intro a ha
    by_contra hn
    exact ha (hf a hn)
  rw [← e]
  exact ENNReal.tsum_le_tsum h

/-- One of the two halves, with the field and the references abstract. `i` labels the unit step of the
other field, `r 0 i` and `r 1 i` are the references at the two ends, `δ i` is the step, `W i` its tail
weight, `G i` the value of this field common to both ends, `f` the ordinary loss and `F` the values
averaged. -/
theorem half_le {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (x : Z2) (r : Fin 2 → Z2 → Ref)
    (hinj : ∀ s, Function.Injective (r s)) (W δ G : Z2 → ℝ) (V κ c Cu e : ℝ) (hc : 0 < c)
    (hCu : 0 ≤ Cu) (he : 0 ≤ e) (hκ : 0 ≤ κ) (w w32 f : Z2 × Z2 → ℝ) (F : Z2 × Z2 → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hw1 : HasSum w 1) (hwc : ∀ a : Z2 × Z2, ¬ Compatible a.1 a.2 → w a = 0)
    (hwu : ∀ a : Z2 × Z2, w a ≤ Cu * Wtail (1 / 32) ζ (toC a.1))
    (hF : Summable fun a => w a * F a)
    (h32 : ∀ a, 0 ≤ w32 a) (h321 : HasSum w32 1) (hf : ∀ a : Ref, 0 ≤ f a.1)
    (hlow : ∀ a : Ref, c * Wtail (1 / 32) ζ (toC a.1.1) ≤ w32 a.1)
    (hW0 : ∀ i, 0 ≤ W i) (hW : ∀ i s, W i ≤ e * Wtail (1 / 32) ζ (toC (r s i).1.1))
    (hδ : ∀ i, |δ i| ≤ 1)
    (hpay1 : ∀ i, δ i ≠ 0 → |V - G i| ≤ 2 * (f (r 0 i).1 + f (r 1 i).1) + κ)
    (hpay2 : ∀ i, δ i ≠ 0 → ∀ b : Ref, G i ≠ F b.1 →
      ∃ s, |G i - F b.1| ≤ 2 * pairF T ζ x (r s i).1.1 (r s i).1.2 b.1.1 b.1.2)
    (hP : ∀ a b : Ref, 0 ≤ pairF T ζ x a.1.1 a.1.2 b.1.1 b.1.2) :
    ∑' i, ENNReal.ofReal (W i * |δ i|) * ENNReal.ofReal |V - ∑' a, w a * F a|
      ≤ ENNReal.ofReal (4 * e / c) * (∑' a, ENNReal.ofReal (w32 a * f a))
        + ENNReal.ofReal (e / c) * ENNReal.ofReal κ
        + ENNReal.ofReal (4 * Cu * e) * (∑' ab : Ref × Ref, refCost T ζ x ab) := by
  set D := ∑' a, ENNReal.ofReal (w32 a * f a) with hD
  set Gs := ∑' ab : Ref × Ref, refCost T ζ x ab with hGs
  have hec : 0 ≤ e / c := div_nonneg he hc.le
  -- the weight of a step against the broad weight of a reference at either end
  have hWw : ∀ i s, W i ≤ e / c * w32 (r s i).1 := by
    intro i s
    refine (hW i s).trans ?_
    have h := (le_div_iff₀' hc).2 (hlow (r s i))
    calc e * Wtail (1 / 32) ζ (toC (r s i).1.1) ≤ e * (w32 (r s i).1 / c) :=
          mul_le_mul_of_nonneg_left h he
      _ = e / c * w32 (r s i).1 := by ring
  have key : ∀ i, ENNReal.ofReal (W i * |δ i|) * ENNReal.ofReal |V - ∑' a, w a * F a|
      ≤ ENNReal.ofReal (2 * e / c) * (∑ s : Fin 2, ENNReal.ofReal (w32 (r s i).1 * f (r s i).1))
        + ENNReal.ofReal (e / c) * ENNReal.ofReal κ * ENNReal.ofReal (w32 (r 0 i).1)
        + ENNReal.ofReal (2 * Cu * e) * ∑ s : Fin 2, ∑' b : Ref, refCost T ζ x (r s i, b) := by
    intro i
    by_cases h0 : δ i = 0
    · simp [h0]
    have hWd : W i * |δ i| ≤ W i := mul_le_of_le_one_right (hW0 i) (hδ i)
    refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hWd) le_rfl) ?_
    have tri : ENNReal.ofReal |V - ∑' a, w a * F a|
        ≤ ENNReal.ofReal (2 * (f (r 0 i).1 + f (r 1 i).1) + κ)
          + ∑' a, ENNReal.ofReal (w a * |G i - F a|) := by
      have t := abs_sub_le V (G i) (∑' a, w a * F a)
      refine (ENNReal.ofReal_le_ofReal t).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact add_le_add (ENNReal.ofReal_le_ofReal (hpay1 i h0))
        (ofReal_abs_sub_mean_le hw hw1 hF (G i))
    refine le_trans (mul_le_mul_right tri _) ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · -- the system against the references at the two ends
      have hf0 := hf (r 0 i)
      have hf1 := hf (r 1 i)
      rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (mul_nonneg (h32 _) hf0) (mul_nonneg (h32 _) hf1),
        ← ENNReal.ofReal_mul (show 0 ≤ 2 * e / c from div_nonneg (by linarith) hc.le),
        ← ENNReal.ofReal_mul hec, ← ENNReal.ofReal_mul (mul_nonneg hec hκ),
        ← ENNReal.ofReal_add (mul_nonneg (div_nonneg (by linarith) hc.le)
          (add_nonneg (mul_nonneg (h32 _) hf0) (mul_nonneg (h32 _) hf1)))
          (mul_nonneg (mul_nonneg hec hκ) (h32 _)),
        ← ENNReal.ofReal_mul (hW0 i)]
      apply ENNReal.ofReal_le_ofReal
      have a0 := mul_le_mul_of_nonneg_right (hWw i 0) (mul_nonneg zero_le_two hf0)
      have a1 := mul_le_mul_of_nonneg_right (hWw i 1) (mul_nonneg zero_le_two hf1)
      have a2 := mul_le_mul_of_nonneg_right (hWw i 0) hκ
      have e1 : W i * (2 * (f (r 0 i).1 + f (r 1 i).1) + κ)
          = W i * (2 * f (r 0 i).1) + W i * (2 * f (r 1 i).1) + W i * κ := by ring
      have e2 : 2 * e / c * (w32 (r 0 i).1 * f (r 0 i).1 + w32 (r 1 i).1 * f (r 1 i).1)
            + e / c * κ * w32 (r 0 i).1
          = e / c * w32 (r 0 i).1 * (2 * f (r 0 i).1) + e / c * w32 (r 1 i).1 * (2 * f (r 1 i).1)
            + e / c * w32 (r 0 i).1 * κ := by ring
      rw [e1, e2]
      linarith
    · -- the references at the ends against the references in the mean
      rw [← ENNReal.tsum_mul_left, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
        ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum_ref _ (fun a ha => by rw [hwc a ha, zero_mul, ENNReal.ofReal_zero, mul_zero]) _
        fun b => ?_
      by_cases hG : G i = F b.1
      · simp [hG]
      obtain ⟨s, hs⟩ := hpay2 i h0 b hG
      refine le_trans ?_ (mul_le_mul_right (Finset.single_le_sum
        (f := fun s => refCost T ζ x (r s i, b)) (fun _ _ => zero_le) (Finset.mem_univ s)) _)
      unfold refCost
      rw [← ENNReal.ofReal_mul (hW0 i),
        ← ENNReal.ofReal_mul (show 0 ≤ 2 * Cu * e from mul_nonneg (mul_nonneg zero_le_two hCu) he)]
      apply ENNReal.ofReal_le_ofReal
      have hWt : ∀ t, 0 ≤ Wtail (1 / 32) ζ t := fun _ => (Real.exp_pos _).le
      have p := hP (r s i) b
      calc W i * (w b.1 * |G i - F b.1|)
          ≤ (e * Wtail (1 / 32) ζ (toC (r s i).1.1))
              * ((Cu * Wtail (1 / 32) ζ (toC b.1.1))
                * (2 * pairF T ζ x (r s i).1.1 (r s i).1.2 b.1.1 b.1.2)) :=
            mul_le_mul (hW i s) (mul_le_mul (hwu b.1) hs (abs_nonneg _) (mul_nonneg hCu (hWt _)))
              (mul_nonneg (hw _) (abs_nonneg _)) (mul_nonneg he (hWt _))
        _ = 2 * Cu * e * (Wtail (1 / 32) ζ (toC (r s i).1.1) * Wtail (1 / 32) ζ (toC b.1.1)
              * pairF T ζ x (r s i).1.1 (r s i).1.2 b.1.1 b.1.2) := by ring
  -- sum over the steps
  have hD' : ∀ s : Fin 2, ∑' i, ENNReal.ofReal (w32 (r s i).1 * f (r s i).1) ≤ D := fun s =>
    ENNReal.tsum_comp_le_tsum_of_injective (f := fun i => (r s i).1)
      (Subtype.val_injective.comp (hinj s)) fun a => ENNReal.ofReal (w32 a * f a)
  have h1' : ∑' i, ENNReal.ofReal (w32 (r 0 i).1) ≤ 1 := by
    refine le_trans (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i => (r 0 i).1)
      (Subtype.val_injective.comp (hinj 0)) fun a => ENNReal.ofReal (w32 a)) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg h32 h321.summable, h321.tsum_eq, ENNReal.ofReal_one]
  have hG' : ∀ s : Fin 2, ∑' i, ∑' b : Ref, refCost T ζ x (r s i, b) ≤ Gs := by
    intro s
    rw [← ENNReal.tsum_prod' (f := fun p : Z2 × Ref => refCost T ζ x (r s p.1, p.2))]
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := Prod.map (r s) id)
      (Function.Injective.prodMap (hinj s) Function.injective_id) (refCost T ζ x)
  refine le_trans (ENNReal.tsum_le_tsum key) ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
    Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun s _ => hD' s) _) (le_of_eq ?_)
    rw [Fin.sum_univ_two, ← two_mul, ← mul_assoc]
    congr 1
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (div_nonneg (by linarith) hc.le)]
    congr 1
    ring
  · exact mul_le_of_le_one_right' h1'
  · refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun s _ => hG' s) _) (le_of_eq ?_)
    rw [Fin.sum_univ_two, ← two_mul, ← mul_assoc]
    congr 1
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hCu) he)]
    congr 1
    ring

/-- A sum over unit steps, split by direction. -/
theorem tsum_steps (f : Z2 × Fin 2 → ℝ≥0∞) : ∑' kj, f kj = ∑ j : Fin 2, ∑' k, f (k, j) := by
  rw [ENNReal.tsum_prod', ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact tsum_congr fun k => tsum_fintype _

/-- The product of a difference and a tail sum, from the bound in each direction. -/
theorem product_le {P : ℝ} {t : Z2 × Fin 2 → ℝ} (ht : ∀ kj, 0 ≤ t kj) {B : ℝ≥0∞}
    (h : ∀ j : Fin 2, ∑' i, ENNReal.ofReal (t (i, j)) * ENNReal.ofReal P ≤ B) (hP : 0 ≤ P) :
    ENNReal.ofReal (P * ∑' kj, t kj) ≤ 2 * B := by
  rw [ENNReal.ofReal_mul hP]
  refine le_trans (mul_le_mul_right (ofReal_tsum_le ht) _) ?_
  rw [← ENNReal.tsum_mul_left, tsum_steps, two_mul]
  simp only [mul_comm (ENNReal.ofReal P), Fin.sum_univ_two]
  exact add_le_add (h 0) (h 1)

/-- The two bounds of the first crossed bound and the second crossed bound at one half-edge. -/
theorem edge_le (he : edgeFacts) (hr : refInt) {q m : Z2} (hq : q ≠ 0) (T : TorusFields q m)
    (B : Set Z2) (lam θ : ℂ) (X : Sys) (hX : IsSystem B lam θ X) (x : Z2) (hxB : x ∈ B)
    (hnB : ∀ d, x + step d ∈ B) (d : Fin 4) (Cst σ : ℝ) (hσ : 0 < σ) (s : Scale) (one : Bool)
    (c Cu : ℝ) (hc : 0 < c) (hCu : 0 < Cu)
    (hU : ∀ (s : Scale) (k ℓ : Z2), 0 ≤ wt_a Cst σ s one (zetaAt T lam θ x) k ℓ ∧
      wt_a Cst σ s one (zetaAt T lam θ x) k ℓ ≤ Cu * Wtail (1 / 32) (zetaAt T lam θ x) (toC k))
    (hS : ∀ s : Scale, HasSum (fun a : Z2 × Z2 => wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2) 1)
    (hL : ∀ k ℓ, Compatible k ℓ →
      c * Wtail (1 / 32) (zetaAt T lam θ x) (toC k) ≤ wt_a Cst σ .thirtytwo one (zetaAt T lam θ x) k ℓ)
    (D : ℝ≥0∞)
    (hD : D = ∑' a : Z2 × Z2, ENNReal.ofReal (wt_a Cst σ .thirtytwo one (zetaAt T lam θ x) a.1 a.2
      * lossF T X lam (zetaAt T lam θ x) x a.1 a.2)) :
    let ζ := zetaAt T lam θ x
    let R := ENNReal.ofReal (4 * Real.exp (1 / 32) / c) * D
        + ENNReal.ofReal (Real.exp (1 / 32) / c) * ENNReal.ofReal (epsOf lam q m / NN q)
        + ENNReal.ofReal (4 * Cu * Real.exp (1 / 32)) * (∑' ab : Ref × Ref, refCost T ζ x ab)
    ENNReal.ofReal (|stepVal X.E x d - Etil T Cst σ s one ζ x d| * sumBP T ζ x d) ≤ 2 * R ∧
    ENNReal.ofReal (|alphaHalf X x d - altil T Cst σ s one ζ x d| * sumBE T ζ x d) ≤ 2 * R := by
  intro ζ R
  have hW : ∀ γ ζ t, 0 ≤ Wtail γ ζ t := fun _ _ _ => (Real.exp_pos _).le
  have hwc : ∀ (s : Scale) (a : Z2 × Z2), ¬ Compatible a.1 a.2 → wt_a Cst σ s one ζ a.1 a.2 = 0 :=
    fun s a h => M0.wt_eq_zero Cst σ s one ζ h
  have hedge : ∀ a : Ref, ∀ d', 0 ≤ edgeLoss T X lam ζ x a.1.1 a.1.2 d' := by
    intro a d'
    obtain ⟨n, hn⟩ := (he q m hq T B lam θ X hX x d' hxB (hnB d') a.1.1 a.1.2 a.2).1
    have hn' : edgeLoss T X lam ζ x a.1.1 a.1.2 d' = n := hn
    rw [hn']
    exact Nat.cast_nonneg _
  have hlossF : ∀ k ℓ, lossF T X lam ζ x k ℓ = (∑ d', edgeLoss T X lam ζ x k ℓ d') / 2 := by
    intro k ℓ
    unfold lossF edgeLoss
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hf : ∀ a : Ref, 0 ≤ lossF T X lam ζ x a.1.1 a.1.2 := by
    intro a
    rw [hlossF]
    exact div_nonneg (Finset.sum_nonneg fun d' _ => hedge a d') zero_le_two
  have hef : ∀ a : Ref, edgeLoss T X lam ζ x a.1.1 a.1.2 d ≤ 2 * lossF T X lam ζ x a.1.1 a.1.2 := by
    intro a
    rw [hlossF]
    have := Finset.single_le_sum (f := fun d' => edgeLoss T X lam ζ x a.1.1 a.1.2 d')
      (fun d' _ => hedge a d') (Finset.mem_univ d)
    linarith
  have hκ : 0 ≤ epsOf lam q m / NN q := div_nonneg (norm_nonneg _) (Complex.normSq_nonneg _)
  have hcorr : |corr lam q m d| ≤ epsOf lam q m / NN q := E1Sync.abs_corr lam hq d
  have hPn : ∀ a b : Ref, 0 ≤ pairF T ζ x a.1.1 a.1.2 b.1.1 b.1.2 :=
    fun a b => pairF_nonneg T ζ x hr hq a.2 b.2
  have hsummE : Summable fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * stepVal (T.E ζ a.1) x d := by
    obtain ⟨L, hL0, hLb⟩ := M0.lin_E T ζ x d
    exact summable_wt_lin Cst σ hσ s one ζ (fun k ℓ => (hU s k ℓ).1) _ L hL0 fun a _ => hLb a.1
  have hsumma : Summable fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * stepVal (T.al ζ a.2) x d := by
    obtain ⟨L, hL0, hLb⟩ := M0.lin_al T ζ x d
    refine summable_wt_lin Cst σ hσ s one ζ (fun k ℓ => (hU s k ℓ).1) _ (L * 3)
      (mul_nonneg hL0 (by norm_num)) fun a ha => (hLb a.2).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    have h1 := M0.nl_le_of_compatible ha
    have h2 := M0.nl_nonneg a.1
    linarith
  -- an integer difference is paid once the other field differs too
  have pay : ∀ a b : ℤ, |a + b| ≤ 1 → a ≠ 0 → b ≠ 0 → |(a : ℝ)| ≤ -((a : ℝ) * b) ∧ |(b : ℝ)| ≤ -((a : ℝ) * b) := by
    intro a b hab ha hb
    have hab' := abs_le.1 hab
    have h : |a| ≤ -(a * b) ∧ |b| ≤ -(a * b) := by
      rcases lt_or_gt_of_ne ha with h1 | h1
      · have h2 : 1 ≤ b := by omega
        rw [abs_of_neg h1, abs_of_pos (by omega : 0 < b)]
        constructor <;> nlinarith
      · have h2 : b ≤ -1 := by omega
        rw [abs_of_pos h1, abs_of_neg (by omega : b < 0)]
        constructor <;> nlinarith
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  constructor
  · refine product_le (P := |stepVal X.E x d - Etil T Cst σ s one ζ x d|) (t := termBP T ζ x d)
      (fun _ => mul_nonneg (hW _ _ _) (abs_nonneg _)) (fun j => ?_) (abs_nonneg _)
    refine half_le T ζ x (refB j) (refB_inj j) (fun ℓ => Wtail (1 / 32) ζ (toC ℓ + hhalf))
      (fun ℓ => stepVal (T.al ζ (ℓ + unitStep j)) x d - stepVal (T.al ζ ℓ) x d)
      (fun ℓ => stepVal (T.E ζ (ℓ + unitStep j)) x d) (stepVal X.E x d) (epsOf lam q m / NN q) c Cu
      (Real.exp (1 / 32)) hc hCu.le (Real.exp_pos _).le hκ
      (fun a => wt_a Cst σ s one ζ a.1 a.2) (fun a => wt_a Cst σ .thirtytwo one ζ a.1 a.2)
      (fun a => lossF T X lam ζ x a.1 a.2) (fun a => stepVal (T.E ζ a.1) x d)
      (fun a => (hU s _ _).1) (hS s) (hwc s) (fun a => (hU s _ _).2) hsummE
      (fun a => (hU _ _ _).1) (hS _) hf (fun a => hL _ _ a.2) (fun _ => hW _ _ _)
      (fun ℓ t => Wtail_B ζ j t ℓ) (fun ℓ => step_al_le hr hq T ζ x d ℓ j) ?_ ?_ hPn |>.trans_eq ?_
    · intro ℓ h0
      have hne : stepVal (T.al ζ ℓ) x d ≠ stepVal (T.al ζ (ℓ + unitStep j)) x d :=
        fun h => h0 (by rw [h, sub_self])
      have p := (he q m hq T B lam θ X hX x d hxB (hnB d) (ℓ + unitStep j) ℓ (comp_up ℓ j)).2.1
        (ℓ + unitStep j) (comp_self _) hne
      have h0' := hef ⟨(ℓ + unitStep j, ℓ), comp_up ℓ j⟩
      have h1' := hef ⟨(ℓ + unitStep j, ℓ + unitStep j), comp_self _⟩
      have e0 : (refB j 0 ℓ).1 = (ℓ + unitStep j, ℓ) := rfl
      have e1 : (refB j 1 ℓ).1 = (ℓ + unitStep j, ℓ + unitStep j) := rfl
      simp only [e0, e1]
      unfold Eref at p
      have t := abs_sub_le (stepVal X.E x d) (stepVal (T.E ζ (ℓ + unitStep j)) x d + corr lam q m d)
        (stepVal (T.E ζ (ℓ + unitStep j)) x d)
      rw [add_sub_cancel_left] at t
      linarith
    · intro ℓ h0 b hG
      obtain ⟨t, ht⟩ : ∃ t : Fin 2, stepVal (T.al ζ (refB j t ℓ).1.2) x d ≠ stepVal (T.al ζ b.1.2) x d := by
        by_contra h
        push Not at h
        have e0 : stepVal (T.al ζ ℓ) x d = stepVal (T.al ζ b.1.2) x d := h 0
        have e1 : stepVal (T.al ζ (ℓ + unitStep j)) x d = stepVal (T.al ζ b.1.2) x d := h 1
        exact h0 (by rw [e0, e1, sub_self])
      refine ⟨t, ?_⟩
      have hfst : (refB j t ℓ).1.1 = ℓ + unitStep j := refB_fst j t ℓ
      have edge := pairF_ge_edge T ζ x hr hq (refB j t ℓ).2 b.2 d
      obtain ⟨a, m', ha, hm, ham⟩ := hr q _ hq T ζ x d _ _ _ _ (refB j t ℓ).2 b.2
      rw [ha, hm] at edge
      rw [hfst] at ha edge ⊢
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hG (sub_eq_zero.1 (by simpa using ha))
      have hm0 : m' ≠ 0 := by
        rintro rfl
        exact ht (sub_eq_zero.1 (by simpa using hm))
      rw [ha]
      have := (pay a m' ham ha0 hm0).1
      linarith
    · subst hD
      rfl
  · refine product_le (P := |alphaHalf X x d - altil T Cst σ s one ζ x d|) (t := termBE T ζ x d)
      (fun _ => mul_nonneg (hW _ _ _) (abs_nonneg _)) (fun j => ?_) (abs_nonneg _)
    refine half_le T ζ x (refA j) (refA_inj j) (fun k => Wtail (1 / 32) ζ (toC k))
      (fun k => stepVal (T.E ζ (k + unitStep j)) x d - stepVal (T.E ζ k) x d)
      (fun k => stepVal (T.al ζ k) x d) (alphaHalf X x d) (epsOf lam q m / NN q) c Cu
      (Real.exp (1 / 32)) hc hCu.le (Real.exp_pos _).le hκ
      (fun a => wt_a Cst σ s one ζ a.1 a.2) (fun a => wt_a Cst σ .thirtytwo one ζ a.1 a.2)
      (fun a => lossF T X lam ζ x a.1 a.2) (fun a => stepVal (T.al ζ a.2) x d)
      (fun a => (hU s _ _).1) (hS s) (hwc s) (fun a => (hU s _ _).2) hsumma
      (fun a => (hU _ _ _).1) (hS _) hf (fun a => hL _ _ a.2) (fun _ => hW _ _ _)
      (fun k t => Wtail_A ζ j t k) (fun k => step_E_le hr hq T ζ x d k j) ?_ ?_ hPn |>.trans_eq ?_
    · intro k h0
      have hne : stepVal (T.E ζ k) x d ≠ stepVal (T.E ζ (k + unitStep j)) x d :=
        fun h => h0 (by rw [h, sub_self])
      have p := (he q m hq T B lam θ X hX x d hxB (hnB d) k k (comp_self k)).2.2.1
        (k + unitStep j) (comp_up k j) hne
      have h0' := hef ⟨(k, k), comp_self k⟩
      have h1' := hef ⟨(k + unitStep j, k), comp_up k j⟩
      have e0 : (refA j 0 k).1 = (k, k) := rfl
      have e1 : (refA j 1 k).1 = (k + unitStep j, k) := rfl
      simp only [e0, e1]
      unfold alphaHalf
      have t := abs_sub_le (stepVal X.η x d - stepVal X.E x d) (stepVal (T.al ζ k) x d - corr lam q m d)
        (stepVal (T.al ζ k) x d)
      rw [sub_sub_cancel_left, abs_neg] at t
      linarith
    · intro k h0 b hG
      obtain ⟨t, ht⟩ : ∃ t : Fin 2, stepVal (T.E ζ (refA j t k).1.1) x d ≠ stepVal (T.E ζ b.1.1) x d := by
        by_contra h
        push Not at h
        have e0 : stepVal (T.E ζ k) x d = stepVal (T.E ζ b.1.1) x d := h 0
        have e1 : stepVal (T.E ζ (k + unitStep j)) x d = stepVal (T.E ζ b.1.1) x d := h 1
        exact h0 (by rw [e0, e1, sub_self])
      refine ⟨t, ?_⟩
      have hsnd : (refA j t k).1.2 = k := refA_snd j t k
      have edge := pairF_ge_edge T ζ x hr hq (refA j t k).2 b.2 d
      obtain ⟨a, m', ha, hm, ham⟩ := hr q _ hq T ζ x d _ _ _ _ (refA j t k).2 b.2
      rw [ha, hm] at edge
      rw [hsnd] at hm edge ⊢
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact ht (sub_eq_zero.1 (by simpa using ha))
      have hm0 : m' ≠ 0 := by
        rintro rfl
        exact hG (sub_eq_zero.1 (by simpa using hm))
      rw [hm]
      have := (pay a m' ham ha0 hm0).2
      linarith
    · subst hD
      rfl

end M3Cross

open M3Both M3Cross in
theorem m3_cross_holds : m3_cross := by
  intro hA hu hl he hr c0 Cu Cst hc0 hCst
  obtain ⟨K, σ₀, hσ₀, h⟩ := hA c0 Cu Cst hc0 hCst
  obtain ⟨CU, hCU, hu⟩ := hu
  obtain ⟨c, hc, hl⟩ := hl
  set e : ℝ := Real.exp (1 / 32) with he'
  have hepos : 0 < e := Real.exp_pos _
  set K' : ℝ := 32 * e / c + 16 * e / c + 32 * CU * e * max K 0 with hK'
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have h32 : 0 ≤ 32 * e / c := div_nonneg (by linarith) hc.le
  have h16 : 0 ≤ 16 * e / c := div_nonneg (by linarith) hc.le
  have h33 : 0 ≤ 32 * CU * e * max K 0 := by positivity
  set σ₁ : ℝ := min σ₀ (min 1 (1 / (2 * (Cst + 1)))) with hσ₁
  have hσ₁pos : 0 < σ₁ := lt_min hσ₀ (lt_min one_pos (by positivity))
  refine ⟨K', σ₁, hσ₁pos, fun σ hσ hσ' => ?_⟩
  have hσ1 : σ ≤ 1 := hσ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσC : σ ≤ 1 / (2 * (Cst + 1)) := hσ'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCs : Cst * σ ^ 2 ≤ 1 / 2 := by
    have h1 : σ * (2 * (Cst + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hσC
    have h2 : σ ^ 2 ≤ σ := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hCst
    nlinarith
  obtain ⟨Q₀, hQ⟩ := h σ hσ (hσ'.trans (min_le_left _ _))
  refine ⟨max Q₀ 1, fun one lam q m hAp hQq T R hUn θ c' L hL X hX Ω hΩ s => ?_⟩
  have hq1 : 1 ≤ ‖toC q‖ := le_trans (le_max_right _ _) hQq
  have hq : q ≠ 0 := by
    rintro rfl
    have h0 : toC (0 : Z2) = 0 := by
      apply Complex.ext <;> simp [toC]
    rw [h0, norm_zero] at hq1
    linarith
  have hsecond := (hQ one lam q m hAp (le_trans (le_max_left _ _) hQq) T R hUn θ c' L hL).2.1
  have heps : epsOf lam q m ≤ 2 := by
    have h1 := hAp.2.2.2.1
    have h2 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le hσ1
    linarith
  have heps0 : 0 ≤ epsOf lam q m := norm_nonneg _
  have hN : 0 ≤ NN q := Complex.normSq_nonneg _
  set n : ℝ := ((boxAt c' L).ncard : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hΩn : (Ω.card : ℝ) ≤ n := by
    have := Set.ncard_le_ncard hΩ (boxAt_finite c' L)
    rw [Set.ncard_coe_finset] at this
    rw [hn]
    exact_mod_cast this
  -- the sites of `Ω` and their neighbours
  have hxB : ∀ x ∈ Ω, x ∈ boxAt c' (L + 2) ∧ ∀ d, x + step d ∈ boxAt c' (L + 2) := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hΩ hx
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun d => ?_⟩
    have b : ∀ i : Fin 2, -1 ≤ ((step d i : ℤ) : ℝ) ∧ ((step d i : ℤ) : ℝ) ≤ 1 := by
      intro i
      have : -1 ≤ step d i ∧ step d i ≤ 1 := by
        revert i
        revert d
        decide
      exact_mod_cast this
    have b0 := b 0
    have b1 := b 1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Int.cast_add]
    · linarith [b0.1]
    · linarith [b0.2]
    · linarith [b1.1]
    · linarith [b1.2]
  set ζ : Z2 → ℂ := fun x => zetaAt T lam θ x with hζ
  set f : Z2 → Z2 × Z2 → ℝ := fun x a =>
    wt_a Cst σ .thirtytwo one (ζ x) a.1 a.2 * lossF T X lam (ζ x) x a.1 a.2 with hf
  set D : Z2 → ℝ≥0∞ := fun x => ∑' a, ENNReal.ofReal (f x a) with hD
  set G : Z2 → ℝ≥0∞ := fun x => ∑' ab : Ref × Ref, refCost T (ζ x) x ab with hG
  have hbox : ∑ x ∈ Ω, G x ≤ ENNReal.ofReal (max K 0 * n / NN q) := by
    rw [← Finset.tsum_subtype Ω G]
    refine le_trans (ENNReal.tsum_mono_subtype G hΩ) (le_trans hsecond ?_)
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0) hN
  -- the broad loss at a site is a convergent sum of nonnegative terms
  have hdens : ∀ x ∈ Ω, 0 ≤ dens32 T X Cst σ one lam (ζ x) x ∧
      D x = ENNReal.ofReal (dens32 T X Cst σ one lam (ζ x) x) := by
    intro x hx
    have hnn : ∀ a, 0 ≤ f x a := by
      intro a
      by_cases hk : Compatible a.1 a.2
      swap
      · simp only [hf, M0.wt_eq_zero Cst σ .thirtytwo one (ζ x) hk, zero_mul, le_refl]
      refine mul_nonneg ((hu Cst σ hCst hσ hσ1 hCs .thirtytwo one (ζ x)).1 _ _).1 ?_
      have e : lossF T X lam (ζ x) x a.1 a.2 = (∑ d, edgeLoss T X lam (ζ x) x a.1 a.2 d) / 2 := by
        unfold lossF edgeLoss
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      refine div_nonneg (Finset.sum_nonneg fun d _ => ?_) zero_le_two
      obtain ⟨k, hk'⟩ := (he q m hq T _ lam θ X hX x d (hxB x hx).1 ((hxB x hx).2 d) a.1 a.2 hk).1
      have hk'' : edgeLoss T X lam (ζ x) x a.1 a.2 d = k := hk'
      rw [hk'']
      exact Nat.cast_nonneg _
    have hfin := (sumsFinite_holds Cu q m (by linarith) T R hUn X Cst σ hσ hCst hCs .thirtytwo one lam θ
      {x} (Set.finite_singleton x)).1
    have hD1 : D x = DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) {x} := by
      unfold DsumOf
      rw [tsum_singleton x (fun y => ∑' a : Z2 × Z2, ENNReal.ofReal
        (wt_a Cst σ .thirtytwo one (zetaAt T lam θ y) a.1 a.2 * lossF T X lam (zetaAt T lam θ y) y a.1 a.2))]
    rw [← hD1] at hfin
    have hs : Summable (f x) := by
      refine (ENNReal.summable_toReal hfin).congr fun a => ?_
      exact ENNReal.toReal_ofReal (hnn a)
    refine ⟨tsum_nonneg hnn, ?_⟩
    exact (ENNReal.ofReal_tsum_of_nonneg hnn hs).symm
  have hsumdens : 0 ≤ ∑ x ∈ Ω, dens32 T X Cst σ one lam (ζ x) x :=
    Finset.sum_nonneg fun x hx => (hdens x hx).1
  have hκ : 0 ≤ epsOf lam q m / NN q := div_nonneg heps0 hN
  -- the common bound
  have main : ∀ g : Z2 → Fin 4 → ℝ, (∀ x d, 0 ≤ g x d) →
      (∀ x ∈ Ω, ∀ d, ENNReal.ofReal (g x d) ≤ 2 * (ENNReal.ofReal (4 * e / c) * D x
        + ENNReal.ofReal (e / c) * ENNReal.ofReal (epsOf lam q m / NN q)
        + ENNReal.ofReal (4 * CU * e) * G x)) →
      ∑ x ∈ Ω, ∑ d : Fin 4, g x d
        ≤ K' * ((∑ x ∈ Ω, dens32 T X Cst σ one lam (ζ x) x) + n / NN q) := by
    intro g hg0 hg
    have hrhs : 0 ≤ K' * ((∑ x ∈ Ω, dens32 T X Cst σ one lam (ζ x) x) + n / NN q) :=
      mul_nonneg (add_nonneg (add_nonneg h32 h16) h33) (add_nonneg hsumdens (div_nonneg hn0 hN))
    apply (ENNReal.ofReal_le_ofReal_iff hrhs).1
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun d _ => hg0 x d]
    have hx : ∀ x ∈ Ω, ENNReal.ofReal (∑ d : Fin 4, g x d)
        ≤ ENNReal.ofReal (32 * e / c) * ENNReal.ofReal (dens32 T X Cst σ one lam (ζ x) x)
          + ENNReal.ofReal (8 * e / c * (epsOf lam q m / NN q))
          + ENNReal.ofReal (32 * CU * e) * G x := by
      intro x hx
      rw [ENNReal.ofReal_sum_of_nonneg fun d _ => hg0 x d, ← (hdens x hx).2]
      refine le_trans (Finset.sum_le_sum fun d _ => hg x hx d) (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have c1 : ENNReal.ofReal (32 * e / c) = 8 * ENNReal.ofReal (4 * e / c) := by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
      have c2 : ENNReal.ofReal (8 * e / c * (epsOf lam q m / NN q))
          = 8 * (ENNReal.ofReal (e / c) * ENNReal.ofReal (epsOf lam q m / NN q)) := by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
          ← ENNReal.ofReal_mul (div_nonneg hepos.le hc.le), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
      have c3 : ENNReal.ofReal (32 * CU * e) = 8 * ENNReal.ofReal (4 * CU * e) := by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
      rw [c1, c2, c3]
      push_cast
      ring
    refine le_trans (Finset.sum_le_sum hx) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← ENNReal.ofReal_sum_of_nonneg fun x hx => (hdens x hx).1, Finset.sum_const, nsmul_eq_mul]
    refine le_trans (add_le_add_right (mul_le_mul_right hbox _) _) ?_
    have hcard : (Ω.card : ℝ≥0∞) = ENNReal.ofReal (Ω.card : ℝ) := (ENNReal.ofReal_natCast _).symm
    have hκ8 : 0 ≤ 8 * e / c * (epsOf lam q m / NN q) := mul_nonneg (div_nonneg (by linarith) hc.le) hκ
    have h32e : 0 ≤ 32 * CU * e := by positivity
    have hKn : 0 ≤ max K 0 * n / NN q := div_nonneg (mul_nonneg hK0 hn0) hN
    rw [hcard, ← ENNReal.ofReal_mul h32, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul h32e,
      ← ENNReal.ofReal_add (mul_nonneg h32 hsumdens) (mul_nonneg (Nat.cast_nonneg _) hκ8),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h32 hsumdens) (mul_nonneg (Nat.cast_nonneg _) hκ8))
        (mul_nonneg h32e hKn)]
    apply ENNReal.ofReal_le_ofReal
    set Sd := ∑ x ∈ Ω, dens32 T X Cst σ one lam (ζ x) x
    have hnN : 0 ≤ n / NN q := div_nonneg hn0 hN
    have t2 : (Ω.card : ℝ) * (8 * e / c * (epsOf lam q m / NN q)) ≤ 16 * e / c * (n / NN q) := by
      have h1 : epsOf lam q m / NN q ≤ 2 / NN q := div_le_div_of_nonneg_right heps hN
      have h2 : 0 ≤ 8 * e / c := div_nonneg (by linarith) hc.le
      refine (mul_le_mul hΩn (mul_le_mul_of_nonneg_left h1 h2) hκ8 hn0).trans (le_of_eq ?_)
      ring
    have t3 : 32 * CU * e * (max K 0 * n / NN q) = 32 * CU * e * max K 0 * (n / NN q) := by ring
    have expand : K' * (Sd + n / NN q) = 32 * e / c * Sd + 16 * e / c * (n / NN q)
        + 32 * CU * e * max K 0 * (n / NN q)
        + (32 * e / c * (n / NN q) + (16 * e / c + 32 * CU * e * max K 0) * Sd) := by
      rw [hK']
      ring
    rw [expand, t3]
    have r1 := mul_nonneg h32 hnN
    have r2 := mul_nonneg (add_nonneg h16 h33) hsumdens
    linarith
  -- at each site
  have site : ∀ x ∈ Ω, ∀ d : Fin 4,
      ENNReal.ofReal (|stepVal X.E x d - Etil T Cst σ s one (ζ x) x d| * sumBP T (ζ x) x d)
        ≤ 2 * (ENNReal.ofReal (4 * e / c) * D x
          + ENNReal.ofReal (e / c) * ENNReal.ofReal (epsOf lam q m / NN q)
          + ENNReal.ofReal (4 * CU * e) * G x) ∧
      ENNReal.ofReal (|alphaHalf X x d - altil T Cst σ s one (ζ x) x d| * sumBE T (ζ x) x d)
        ≤ 2 * (ENNReal.ofReal (4 * e / c) * D x
          + ENNReal.ofReal (e / c) * ENNReal.ofReal (epsOf lam q m / NN q)
          + ENNReal.ofReal (4 * CU * e) * G x) := by
    intro x hx d
    have hU1 : ∀ (s : Scale) (k ℓ : Z2), 0 ≤ wt_a Cst σ s one (ζ x) k ℓ ∧
        wt_a Cst σ s one (ζ x) k ℓ ≤ CU * Wtail (1 / 32) (ζ x) (toC k) := by
      intro s' k ℓ
      have h1 := hu Cst σ hCst hσ hσ1 hCs s' one (ζ x)
      refine ⟨(h1.1 k ℓ).1, le_trans (le_add_of_nonneg_right (mul_nonneg ?_ (norm_nonneg _)))
        ((h1.2.2.2.2.2 (1 / 32) (Or.inl rfl)).1 k ℓ)⟩
      cases s' <;> simp only [sval] <;> first | exact hσ.le | norm_num
    exact M3Cross.edge_le he hr hq T _ lam θ X hX x (hxB x hx).1 (hxB x hx).2 d Cst σ hσ s one c CU hc hCU
      hU1 (fun s' => (hu Cst σ hCst hσ hσ1 hCs s' one (ζ x)).2.1)
      (fun k ℓ hk => (hl Cst σ hCst hσ hσ1 hCs one (ζ x) k ℓ hk).1) (D x) rfl
  have hnonnegBP : ∀ x d, 0 ≤ sumBP T (ζ x) x d :=
    fun x d => tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hnonnegBE : ∀ x d, 0 ≤ sumBE T (ζ x) x d :=
    fun x d => tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have en : K' * ((∑ x ∈ Ω, dens32 T X Cst σ one lam (ζ x) x) + n / NN q)
      = K' * ((∑ x ∈ Ω, dens32 T X Cst σ one lam (ζ x) x) + ((boxAt c' L).ncard : ℝ) / NN q) := rfl
  exact ⟨main _ (fun x d => mul_nonneg (abs_nonneg _) (hnonnegBP x d)) (fun x hx d => (site x hx d).1),
    main _ (fun x d => mul_nonneg (abs_nonneg _) (hnonnegBE x d)) (fun x hx d => (site x hx d).2)⟩

#print axioms FinalRotors.m3_cross_holds

end FinalRotors
