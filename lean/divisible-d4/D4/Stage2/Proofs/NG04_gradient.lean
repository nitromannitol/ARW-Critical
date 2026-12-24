/-
NG04 (l.1592-1611): the gradient of the tested odometer.  A subgradient at every point is
the occupation of the walk stopped where the recursion `u_{t+1} = (ζ + P u_t)_+` vanishes.
-/
import D4.Stage2.NonGauss
import Sandpile.External.HeatKernelBoundsProved
import Sandpile.Support.ContCell

open MeasureTheory
open LatticeProb (Site unit nbrSum walkOp)

namespace D4

/-- The mass excess `σ = 1 + 8ζ`. -/
private def NG04_gradient_mass (ζ : Z4 → ℝ) : Z4 → ℝ := fun z => 1 + 8 * ζ z

private noncomputable abbrev NG04_gradient_u (ζ : Z4 → ℝ) (t : ℕ) : Z4 → ℝ :=
  Sandpile.odometer (NG04_gradient_mass ζ) t

private lemma NG04_gradient_u_succ (ζ : Z4 → ℝ) (t : ℕ) (x : Z4) :
    NG04_gradient_u ζ (t + 1) x = max 0 (ζ x + nbrSum (NG04_gradient_u ζ t) x / 8) := by
  show max 0 ((NG04_gradient_mass ζ x - 1 + nbrSum (NG04_gradient_u ζ t) x) /
    (2 * ((4 : ℕ) : ℝ))) = _
  unfold NG04_gradient_mass
  congr 1
  push_cast
  ring

/-- The occupation of `y` by the walk from `x`, stopped where the odometer vanishes. -/
private noncomputable def NG04_gradient_G (ζ : Z4 → ℝ) : ℕ → Z4 → Z4 → ℝ
  | 0, _, _ => 0
  | t + 1, x, y =>
    if 0 < ζ x + nbrSum (NG04_gradient_u ζ t) x / 8 then
      (if x = y then 1 else 0) + nbrSum (fun x' => NG04_gradient_G ζ t x' y) x / 8
    else 0

private lemma NG04_gradient_nbr_le {f h : Z4 → ℝ} (H : ∀ z, f z ≤ h z) (x : Z4) :
    nbrSum f x ≤ nbrSum h x :=
  Finset.sum_le_sum fun _ _ => add_le_add (H _) (H _)

private lemma NG04_gradient_nbr_nonneg {f : Z4 → ℝ} (H : ∀ z, 0 ≤ f z) (x : Z4) :
    0 ≤ nbrSum f x :=
  Finset.sum_nonneg fun _ _ => add_nonneg (H _) (H _)

private lemma NG04_gradient_nbr_add (f h : Z4 → ℝ) (x : Z4) :
    nbrSum (fun z => f z + h z) x = nbrSum f x + nbrSum h x := by
  unfold LatticeProb.nbrSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma NG04_gradient_nbr_sum {ι : Type*} (s : Finset ι) (f : ι → Z4 → ℝ) (x : Z4) :
    nbrSum (fun z => ∑ a ∈ s, f a z) x = ∑ a ∈ s, nbrSum (f a) x := by
  unfold LatticeProb.nbrSum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib.symm

private lemma NG04_gradient_nbr_const (c : ℝ) (x : Z4) : nbrSum (fun _ => c) x = 8 * c := by
  unfold LatticeProb.nbrSum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma NG04_gradient_G_nonneg (ζ : Z4 → ℝ) (t : ℕ) (x y : Z4) :
    0 ≤ NG04_gradient_G ζ t x y := by
  induction t generalizing x with
  | zero => simp [NG04_gradient_G]
  | succ t ih =>
    simp only [NG04_gradient_G]
    split_ifs
    all_goals
      have := NG04_gradient_nbr_nonneg (f := fun x' => NG04_gradient_G ζ t x' y) ih x
      positivity

/-- The step of the walk in the end variable: `(I - P) G ≤ δ`. -/
private lemma NG04_gradient_resolvent (ζ : Z4 → ℝ) (t : ℕ) (x y : Z4) :
    NG04_gradient_G ζ t x y ≤
      (if x = y then 1 else 0) + nbrSum (NG04_gradient_G ζ t x) y / 8 := by
  induction t generalizing x y with
  | zero =>
    have := NG04_gradient_nbr_nonneg (NG04_gradient_G_nonneg ζ 0 x) y
    simp only [NG04_gradient_G] at this ⊢
    split_ifs <;> positivity
  | succ t ih =>
    by_cases h : 0 < ζ x + nbrSum (NG04_gradient_u ζ t) x / 8
    swap
    · have h0 := NG04_gradient_nbr_nonneg (NG04_gradient_G_nonneg ζ (t + 1) x) y
      have h1 : NG04_gradient_G ζ (t + 1) x y = 0 := by
        simp only [NG04_gradient_G, ite_eq_right h]
      rw [h1]
      split_ifs <;> positivity
    have hG : ∀ w, NG04_gradient_G ζ (t + 1) x w =
        (if x = w then 1 else 0) + nbrSum (fun x' => NG04_gradient_G ζ t x' w) x / 8 := by
      intro w
      simp only [NG04_gradient_G, ite_eq_left h]
    have h1 : nbrSum (fun x' => NG04_gradient_G ζ t x' y) x ≤
        nbrSum (fun x' => (if x' = y then (1 : ℝ) else 0) +
          nbrSum (NG04_gradient_G ζ t x') y / 8) x :=
      NG04_gradient_nbr_le (fun x' => ih x' y) x
    have h2 : nbrSum (fun x' => (if x' = y then (1 : ℝ) else 0)) x =
        nbrSum (fun w => (if x = w then (1 : ℝ) else 0)) y := by
      unfold LatticeProb.nbrSum
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : (x + unit i = y) = (x = y - unit i) := propext eq_sub_iff_add_eq.symm
      have e2 : (x - unit i = y) = (x = y + unit i) := propext sub_eq_iff_eq_add
      simp only [e1, e2]
      ring
    have h3 : nbrSum (fun x' => nbrSum (NG04_gradient_G ζ t x') y) x =
        nbrSum (fun w => nbrSum (fun x' => NG04_gradient_G ζ t x' w) x) y := by
      unfold LatticeProb.nbrSum
      simp only [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e4 : ∀ (f : Z4 → ℝ) (z : Z4), nbrSum (fun w => f w / 8) z = nbrSum f z / 8 := by
      intro f z
      unfold LatticeProb.nbrSum
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [funext hG, NG04_gradient_nbr_add, e4, ← h2, ← h3]
    beta_reduce
    rw [NG04_gradient_nbr_add, e4] at h1
    linarith

private lemma NG04_gradient_G_le_heat (ζ : Z4 → ℝ) (t : ℕ) (x y : Z4) :
    NG04_gradient_G ζ t x y ≤ ∑ i ∈ Finset.range t, Sandpile.heatKernel 4 i x y := by
  induction t generalizing x with
  | zero => simp [NG04_gradient_G]
  | succ t ih =>
    have hp : ∀ i, Sandpile.heatKernel 4 (i + 1) x y =
        nbrSum (fun x' => Sandpile.heatKernel 4 i x' y) x / 8 := by
      intro i
      show (∑ k : Fin 4, (Sandpile.heatKernel 4 i (x + unit k) y +
        Sandpile.heatKernel 4 i (x - unit k) y)) / (2 * ((4 : ℕ) : ℝ)) = _
      unfold LatticeProb.nbrSum
      norm_num
    have h0 : Sandpile.heatKernel 4 0 x y = if x = y then 1 else 0 := rfl
    rw [Finset.sum_range_succ', h0]
    simp only [hp]
    rw [← Finset.sum_div, ← NG04_gradient_nbr_sum]
    have h1 := NG04_gradient_nbr_le (f := fun x' => NG04_gradient_G ζ t x' y)
      (h := fun x' => ∑ i ∈ Finset.range t, Sandpile.heatKernel 4 i x' y) ih x
    have h2 := NG04_gradient_nbr_nonneg (f := fun x' =>
      ∑ i ∈ Finset.range t, Sandpile.heatKernel 4 i x' y)
      (fun z => Finset.sum_nonneg fun i _ => Sandpile.heatKernel_nonneg i z y) x
    simp only [NG04_gradient_G]
    split_ifs <;> linarith

private lemma NG04_gradient_G_zero (ζ : Z4 → ℝ) (t : ℕ) (x y : Z4)
    (hy : y ∉ Sandpile.boxFinset x t) : NG04_gradient_G ζ t x y = 0 := by
  refine le_antisymm ((NG04_gradient_G_le_heat ζ t x y).trans_eq ?_)
    (NG04_gradient_G_nonneg ζ t x y)
  refine Finset.sum_eq_zero fun i hi => ?_
  by_contra h
  have h1 := Sandpile.heatKernel_support i x h
  exact hy (Sandpile.mem_boxFinset (le_trans h1 (Finset.mem_range.1 hi).le))

private lemma NG04_gradient_row (ζ : Z4 → ℝ) (t : ℕ) (x : Z4) (F : Finset Z4) :
    ∑ y ∈ F, NG04_gradient_G ζ t x y ≤ t := by
  induction t generalizing x with
  | zero => simp [NG04_gradient_G]
  | succ t ih =>
    by_cases h : 0 < ζ x + nbrSum (NG04_gradient_u ζ t) x / 8
    swap
    · simp only [NG04_gradient_G, ite_eq_right h, Finset.sum_const_zero]
      positivity
    simp only [NG04_gradient_G, ite_eq_left h]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← NG04_gradient_nbr_sum]
    have h1 : ∑ y ∈ F, (if x = y then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq]
      split_ifs <;> norm_num
    have h2 := NG04_gradient_nbr_le
      (f := fun x' => ∑ y ∈ F, NG04_gradient_G ζ t x' y) (h := fun _ => (t : ℝ)) ih x
    rw [NG04_gradient_nbr_const] at h2
    push_cast
    linarith

private lemma NG04_gradient_column (ζ : Z4 → ℝ) (t : ℕ) (y : Z4) (F : Finset Z4) :
    ∑ x ∈ F, NG04_gradient_G ζ t x y ≤ t := by
  induction t generalizing F with
  | zero => simp [NG04_gradient_G]
  | succ t ih =>
    have h1 : ∀ x, NG04_gradient_G ζ (t + 1) x y ≤
        (if x = y then 1 else 0) + nbrSum (fun x' => NG04_gradient_G ζ t x' y) x / 8 := by
      intro x
      have := NG04_gradient_nbr_nonneg (f := fun x' => NG04_gradient_G ζ t x' y)
        (fun z => NG04_gradient_G_nonneg ζ t z y) x
      simp only [NG04_gradient_G]
      split_ifs <;> linarith
    have h2 : ∀ v : Z4, ∑ x ∈ F, NG04_gradient_G ζ t (x + v) y ≤ t := by
      intro v
      have := ih (F.map (addRightEmbedding v))
      rwa [Finset.sum_map] at this
    have h3 : ∑ x ∈ F, nbrSum (fun x' => NG04_gradient_G ζ t x' y) x ≤ 8 * t := by
      unfold LatticeProb.nbrSum
      rw [Finset.sum_comm]
      have h4 : ∀ i : Fin 4, ∑ x ∈ F, (NG04_gradient_G ζ t (x + unit i) y +
          NG04_gradient_G ζ t (x - unit i) y) ≤ 2 * t := by
        intro i
        rw [Finset.sum_add_distrib]
        have a := h2 (unit i)
        have b := h2 (-unit i)
        simp only [← sub_eq_add_neg] at b
        linarith
      refine (Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    have h5 : ∑ x ∈ F, (if x = y then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    push_cast
    linarith

private lemma NG04_gradient_summable (ζ : Z4 → ℝ) (t : ℕ) (x : Z4) (f : Z4 → ℝ) :
    Summable fun y => NG04_gradient_G ζ t x y * f y :=
  summable_of_ne_finset_zero (s := Sandpile.boxFinset x t) fun y hy => by
    rw [NG04_gradient_G_zero ζ t x y hy, zero_mul]

/-- `G` is a subgradient of the odometer. -/
private lemma NG04_gradient_sub (ζ ζ' : Z4 → ℝ) (t : ℕ) (x : Z4) :
    NG04_gradient_u ζ t x + ∑' y, NG04_gradient_G ζ t x y * (ζ' y - ζ y) ≤
      NG04_gradient_u ζ' t x := by
  induction t generalizing x with
  | zero =>
    simp only [NG04_gradient_G, zero_mul, tsum_zero, add_zero]
    exact le_rfl
  | succ t ih =>
    by_cases h : 0 < ζ x + nbrSum (NG04_gradient_u ζ t) x / 8
    swap
    · simp only [NG04_gradient_G, ite_eq_right h, zero_mul, tsum_zero, add_zero]
      rw [NG04_gradient_u_succ, NG04_gradient_u_succ, max_eq_left (not_lt.1 h)]
      exact le_max_left _ _
    set D : Z4 → ℝ := fun y => ζ' y - ζ y with hD
    set S : Z4 → ℝ := fun x' => ∑' y, NG04_gradient_G ζ t x' y * D y with hS
    have hs : ∀ x', Summable fun y => NG04_gradient_G ζ t x' y * D y := fun x' =>
      NG04_gradient_summable ζ t x' D
    have h1 : ∑' y, NG04_gradient_G ζ (t + 1) x y * D y = D x + nbrSum S x / 8 := by
      have e : ∀ y, NG04_gradient_G ζ (t + 1) x y * D y =
          (if y = x then D x else 0) +
            (∑ i : Fin 4, (NG04_gradient_G ζ t (x + unit i) y * D y +
              NG04_gradient_G ζ t (x - unit i) y * D y)) / 8 := by
        intro y
        simp only [NG04_gradient_G, ite_eq_left h]
        unfold LatticeProb.nbrSum
        rw [add_mul, div_mul_eq_mul_div, Finset.sum_mul]
        congr 1
        · by_cases hxy : x = y
          · subst hxy
            simp
          · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), zero_mul]
        · exact congrArg (· / 8) (Finset.sum_congr rfl fun _ _ => by ring)
      have hsi : ∀ i ∈ (Finset.univ : Finset (Fin 4)), Summable fun y =>
          NG04_gradient_G ζ t (x + unit i) y * D y +
            NG04_gradient_G ζ t (x - unit i) y * D y := fun i _ => (hs _).add (hs _)
      rw [tsum_congr e, Summable.tsum_add (hasSum_ite_eq x (D x)).summable
        ((summable_sum hsi).div_const 8), tsum_ite_eq, tsum_div_const,
        Summable.tsum_finsetSum hsi]
      congr 2
      exact Finset.sum_congr rfl fun i _ => Summable.tsum_add (hs _) (hs _)
    rw [h1, NG04_gradient_u_succ, NG04_gradient_u_succ, max_eq_right h.le]
    refine le_trans ?_ (le_max_right _ _)
    have h2 := NG04_gradient_nbr_le
      (f := fun x' => NG04_gradient_u ζ t x' + S x') (h := NG04_gradient_u ζ' t) ih x
    rw [NG04_gradient_nbr_add] at h2
    simp only [hD]
    linarith

/-- The occupation of far sites, by the walk displacement bound. -/
private lemma NG04_gradient_tail : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ζ : Z4 → ℝ) (t : ℕ) (x : Z4) (F : Finset Z4) (r τ : ℝ), 1 ≤ r → (t : ℝ) ≤ τ →
      (∀ y ∈ F, r ≤ Sandpile.External.latticeDist y x) →
      ∑ y ∈ F, NG04_gradient_G ζ t x y ≤ τ * (C * Real.exp (-c * r ^ 2 / τ)) := by
  obtain ⟨-, -, C, c, hC, hc, H⟩ := Sandpile.External.heatKernelBounds 4 (by norm_num)
  refine ⟨C, c, hC, hc, fun ζ t x F r τ hr htτ hF => ?_⟩
  have hτ : 0 ≤ τ := le_trans (Nat.cast_nonneg t) htτ
  have hB : 0 ≤ C * Real.exp (-c * r ^ 2 / τ) := by positivity
  have hker : ∀ i < t, ∑ y ∈ F, Sandpile.heatKernel 4 i x y ≤
      C * Real.exp (-c * r ^ 2 / τ) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun y hy => ?_) hB
      have h0 : Sandpile.heatKernel 4 0 x y = if x = y then 1 else 0 := rfl
      rw [h0, ite_eq_right]
      rintro rfl
      have := hF x hy
      simp [Sandpile.External.latticeDist] at this
      linarith
    set f : Z4 → ℝ := Set.indicator (F : Set Z4) 1 with hf
    have hfb : ∀ z, ‖f z‖ ≤ 1 := fun z => by
      simp only [hf, Set.indicator_apply]
      split <;> simp
    have h1 : ∀ (n : ℕ) (w : Z4), walkOp^[n] f w = ∑ y ∈ F, Sandpile.heatKernel 4 n w y := by
      intro n
      induction n with
      | zero =>
        intro w
        have h0 : ∀ y, Sandpile.heatKernel 4 0 w y = if w = y then 1 else 0 := fun _ => rfl
        simp [h0, hf, Set.indicator_apply]
      | succ n ih =>
        intro w
        rw [Function.iterate_succ_apply', funext ih]
        unfold LatticeProb.walkOp
        rw [NG04_gradient_nbr_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        rfl
    have hm : MeasurableSet {X : ℕ → Z4 | X i ∈ (F : Set Z4)} :=
      measurable_pi_apply i F.measurableSet
    have h2 : ∫ X, f (X i) ∂(Sandpile.walkLaw 4 x) = walkOp^[i] f x :=
      LatticeProb.integral_apply_eq_walkOp_iterate 4 i f hfb x
    have h3 : ∫ X, f (X i) ∂(Sandpile.walkLaw 4 x) =
        (Sandpile.walkLaw 4 x).real {X : ℕ → Z4 | X i ∈ (F : Set Z4)} := by
      rw [← integral_indicator_one hm]
      rfl
    rw [← h1, ← h2, h3]
    refine ENNReal.toReal_le_of_le_ofReal hB ?_
    have hsub : {X : ℕ → Z4 | X i ∈ (F : Set Z4)} ⊆
        {X : ℕ → Z4 | ∃ k ≤ i, r ≤ Sandpile.External.latticeDist (X k) x} :=
      fun X hX => ⟨i, le_rfl, hF _ hX⟩
    refine (measure_mono hsub).trans ((H i r hi0 hr x).trans (ENNReal.ofReal_le_ofReal ?_))
    have hi' : (i : ℝ) ≤ τ := le_trans (by exact_mod_cast hi.le) htτ
    have hipos : (0 : ℝ) < i := by exact_mod_cast hi0
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    rw [neg_mul, neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) hipos hi')
  calc ∑ y ∈ F, NG04_gradient_G ζ t x y
      ≤ ∑ y ∈ F, ∑ i ∈ Finset.range t, Sandpile.heatKernel 4 i x y :=
        Finset.sum_le_sum fun y _ => NG04_gradient_G_le_heat ζ t x y
    _ = ∑ i ∈ Finset.range t, ∑ y ∈ F, Sandpile.heatKernel 4 i x y := Finset.sum_comm
    _ ≤ ∑ _i ∈ Finset.range t, C * Real.exp (-c * r ^ 2 / τ) :=
        Finset.sum_le_sum fun i hi => hker i (Finset.mem_range.1 hi)
    _ = (t : ℝ) * (C * Real.exp (-c * r ^ 2 / τ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ τ * (C * Real.exp (-c * r ^ 2 / τ)) := mul_le_mul_of_nonneg_right htτ hB

/-- Summation by parts on the lattice. -/
private lemma NG04_gradient_parts (g : Z4 → ℝ) (Q : Finset Z4) (hQ : ∀ y ∉ Q, g y = 0) :
    ∑' y, ∑ i : Fin 4, (g (y + Pi.single i 1) - g y) ^ 2 =
      8 * ∑' y, g y * (g y - nbrSum g y / 8) := by
  have hg : ∀ f : Z4 → ℝ, Summable fun y => g y * f y := fun f =>
    summable_of_ne_finset_zero (s := Q) fun y hy => by rw [hQ y hy, zero_mul]
  have hg2 : Summable fun y => g y * g y := hg g
  have hshift : ∀ (v : Z4), Summable fun y => g (y + v) * g (y + v) := fun v =>
    hg2.comp_injective (add_left_injective v)
  have hT : ∀ v : Z4, ∑' y, g (y + v) * g (y + v) = ∑' y, g y * g y := fun v =>
    (Equiv.addRight v).tsum_eq fun y => g y * g y
  have hsw : ∀ v : Z4, ∑' y, g y * g (y - v) = ∑' y, g y * g (y + v) := by
    intro v
    rw [← (Equiv.addRight v).tsum_eq fun y => g y * g (y - v)]
    refine tsum_congr fun y => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    ring
  have hsq : ∀ i : Fin 4, Summable fun y => (g (y + unit i) - g y) ^ 2 := by
    intro i
    refine (((hshift (unit i)).sub ((hg fun y => g (y + unit i)).mul_left 2)).add hg2).congr
      fun y => ?_
    ring
  have h1 : ∀ i : Fin 4, ∑' y, (g (y + unit i) - g y) ^ 2 =
      2 * (∑' y, g y * g y) - 2 * ∑' y, g y * g (y + unit i) := by
    intro i
    have e : ∀ y, (g (y + unit i) - g y) ^ 2 =
        g (y + unit i) * g (y + unit i) - 2 * (g y * g (y + unit i)) + g y * g y :=
      fun y => by ring
    rw [tsum_congr e, Summable.tsum_add
      ((hshift (unit i)).sub ((hg fun y => g (y + unit i)).mul_left 2)) hg2,
      Summable.tsum_sub (hshift (unit i)) ((hg fun y => g (y + unit i)).mul_left 2),
      tsum_mul_left, hT]
    ring
  have h2 : ∑' y, g y * (g y - nbrSum g y / 8) =
      (∑' y, g y * g y) - (∑ i : Fin 4, 2 * ∑' y, g y * g (y + unit i)) / 8 := by
    have e : ∀ y, g y * (g y - nbrSum g y / 8) = g y * g y -
        (∑ i : Fin 4, (g y * g (y + unit i) + g y * g (y - unit i))) / 8 := by
      intro y
      unfold LatticeProb.nbrSum
      rw [mul_sub, ← mul_div_assoc, Finset.mul_sum]
      simp only [mul_add]
    have hsi : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        Summable fun y => g y * g (y + unit i) + g y * g (y - unit i) :=
      fun i _ => (hg fun y => g (y + unit i)).add (hg fun y => g (y - unit i))
    rw [tsum_congr e, Summable.tsum_sub hg2 ((summable_sum hsi).div_const 8), tsum_div_const,
      Summable.tsum_finsetSum hsi]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_add (hg fun y => g (y + unit i)) (hg fun y => g (y - unit i)), hsw]
    ring
  have hu : ∀ i : Fin 4, (Pi.single i 1 : Z4) = unit i := fun _ => rfl
  simp only [hu]
  rw [Summable.tsum_finsetSum fun i _ => hsq i, h2]
  simp only [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- A cell of positive mass lies within `N (L + 2)` of the origin. -/
private lemma NG04_gradient_near (φ : E4 → ℝ) (N L : ℝ) (hN : 1 ≤ N)
    (hL : ∀ z, φ z ≠ 0 → ‖z‖ ≤ L) (x : Z4) (hx : Sandpile.Support.cellMass N φ x ≠ 0) :
    ‖toE x‖ ≤ N * (L + 2) := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Sandpile.Support.cell 4 N x, φ z ≠ 0 := by
    by_contra h
    refine hx (setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_)
    by_contra h0
    exact h ⟨z, hz, h0⟩
  have h1 : ‖toE x - N • z‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    have h2 : ∀ i : Fin 4, ‖(toE x - N • z) i‖ ^ 2 ≤ 1 := by
      intro i
      have e : (toE x - N • z) i = (x i : ℝ) - N * z i := by simp [toE]
      have f1 := Int.floor_le (N * z i)
      have f2 := Int.lt_floor_add_one (N * z i)
      rw [hz i] at f1 f2
      rw [e, Real.norm_eq_abs, sq_abs]
      nlinarith
    refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
    norm_num
  have h3 : ‖N • z‖ ≤ N * L := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (hL z hz0) (by linarith)
  have h4 := norm_le_norm_add_norm_sub' (toE x) (N • z)
  nlinarith

theorem NG04_gradient_holds : NG04_gradient := by
  intro φ hφ hφ0 T hT
  obtain ⟨M, L, hM, hL, hbound, hsupp, hint⟩ := Sandpile.Support.exists_bound_of_isTestFn hφ
  obtain ⟨C1, c1, hC1, hc1, htail⟩ := NG04_gradient_tail
  set I : ℝ := ∫ z, φ z with hIdef
  have hI : 0 ≤ I := integral_nonneg hφ0
  set R0 : ℝ := 2 * (L + 2) with hR0
  set c : ℝ := c1 / (4 * T) with hc
  have hc0 : 0 < c := by positivity
  set K : ℝ := Real.exp (c * R0 ^ 2) with hK
  have hK0 : 0 < K := Real.exp_pos _
  set C : ℝ := 8 * (M * T * I) + M * T + T * I * (C1 + K) + 1 with hC
  have hMT : 0 ≤ M * T := mul_nonneg hM hT.le
  have hMTI : 0 ≤ M * T * I := mul_nonneg hMT hI
  have hTI : 0 ≤ T * I := mul_nonneg hT.le hI
  have hTIC : 0 ≤ T * I * (C1 + K) := mul_nonneg hTI (by linarith)
  refine ⟨C, c, by linarith, hc0, fun N hN => ?_⟩
  intro Lf
  have hN0 : 0 < N := by linarith
  set j : ℕ := ⌊T * N ^ 2⌋₊ with hj
  have hjle : (j : ℝ) ≤ T * N ^ 2 := Nat.floor_le (by positivity)
  set S : Finset Z4 := Sandpile.boxFinset (0 : Z4) (⌈|N| * L⌉₊ + 1) with hSdef
  have hS : ∀ z : E4, φ z ≠ 0 → (fun i => ⌊N * z i⌋) ∈ S := fun z hz =>
    Sandpile.Support.floor_mem_boxFinset N z (hsupp z hz)
  set α : Z4 → ℝ := fun x => Sandpile.Support.cellMass N φ x with hα
  have hα0 : ∀ x, 0 ≤ α x := fun x => integral_nonneg hφ0
  have hαM : ∀ x, α x ≤ M * N⁻¹ ^ 4 := fun x =>
    (le_abs_self _).trans (Sandpile.Support.abs_cellMass_le hN0 φ M hbound x)
  have hpair : ∀ f : Z4 → ℝ,
      Sandpile.Continuum.latticePairing N f φ = ∑ x ∈ S, f x * α x := fun f =>
    Sandpile.Support.latticePairing_eq_sum N f φ hint S hS
  have hαI : ∑ x ∈ S, α x = I := by
    have h := hpair fun _ => 1
    simp only [one_mul] at h
    rw [← h, hIdef]
    unfold Sandpile.Continuum.latticePairing Sandpile.Continuum.embed
    simp only [one_mul]
  have hL' : ∀ ζ, Lf ζ = ∑ x ∈ S, NG04_gradient_u ζ j x * α x := fun ζ =>
    hpair (NG04_gradient_u ζ j)
  set Q : Finset Z4 := S.biUnion fun x => Sandpile.boxFinset x j with hQdef
  set g : (Z4 → ℝ) → Z4 → ℝ := fun ζ y => ∑ x ∈ S, α x * NG04_gradient_G ζ j x y with hg
  have hGQ : ∀ ζ, ∀ x ∈ S, ∀ y ∉ Q, NG04_gradient_G ζ j x y = 0 := by
    intro ζ x hx y hy
    exact NG04_gradient_G_zero ζ j x y fun h => hy (Finset.mem_biUnion.2 ⟨x, hx, h⟩)
  have hgQ : ∀ ζ, ∀ y ∉ Q, g ζ y = 0 := by
    intro ζ y hy
    exact Finset.sum_eq_zero fun x hx => by rw [hGQ ζ x hx y hy, mul_zero]
  have hsum : ∀ ζ (F : Finset Z4),
      ∑ y ∈ F, g ζ y = ∑ x ∈ S, α x * ∑ y ∈ F, NG04_gradient_G ζ j x y := by
    intro ζ F
    simp only [hg, Finset.mul_sum]
    exact Finset.sum_comm
  have hsub : ∀ ζ ζ', Lf ζ + ∑ y ∈ Q, g ζ y * (ζ' y - ζ y) ≤ Lf ζ' := by
    intro ζ ζ'
    have h1 : ∑ y ∈ Q, g ζ y * (ζ' y - ζ y) =
        ∑ x ∈ S, (∑' y, NG04_gradient_G ζ j x y * (ζ' y - ζ y)) * α x := by
      simp only [hg, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [tsum_eq_sum (s := Q) fun y hy => by rw [hGQ ζ x hx y hy, zero_mul],
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hL', hL', h1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (NG04_gradient_sub ζ ζ' j x) (hα0 x)
  refine ⟨Q, fun ζ ζ' h => ?_, fun ζ => ⟨g ζ, ?_, hgQ ζ, hsub ζ⟩⟩
  · have key : ∀ a b : Z4 → ℝ, (∀ y ∈ Q, a y = b y) → Lf a ≤ Lf b := by
      intro a b hab
      have h0 : ∑ y ∈ Q, g a y * (b y - a y) = 0 :=
        Finset.sum_eq_zero fun y hy => by rw [hab y hy, sub_self, mul_zero]
      have := hsub a b
      rwa [h0, add_zero] at this
    exact le_antisymm (key ζ ζ' h) (key ζ' ζ fun y hy => (h y hy).symm)
  have hg0 : ∀ y, 0 ≤ g ζ y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hα0 x) (NG04_gradient_G_nonneg ζ j x y)
  have hMN : 0 ≤ M * N⁻¹ ^ 4 := by positivity
  have hsup : ∀ y, g ζ y ≤ M * T / N ^ 2 := by
    intro y
    calc g ζ y ≤ ∑ x ∈ S, (M * N⁻¹ ^ 4) * NG04_gradient_G ζ j x y :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_right (hαM x) (NG04_gradient_G_nonneg ζ j x y)
      _ = (M * N⁻¹ ^ 4) * ∑ x ∈ S, NG04_gradient_G ζ j x y := by rw [Finset.mul_sum]
      _ ≤ (M * N⁻¹ ^ 4) * (T * N ^ 2) :=
          mul_le_mul_of_nonneg_left ((NG04_gradient_column ζ j y S).trans hjle) hMN
      _ = M * T / N ^ 2 := by field_simp
  have hgs : ∀ f : Z4 → ℝ, (∀ y, g ζ y = 0 → f y = 0) → Summable f := fun f hf =>
    summable_of_ne_finset_zero (s := Q) fun y hy => hf y (hgQ ζ y hy)
  have hmassF : ∀ F : Finset Z4, ∑ y ∈ F, g ζ y ≤ I * (T * N ^ 2) := by
    intro F
    rw [hsum, ← hαI, Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ((NG04_gradient_row ζ j x F).trans hjle) (hα0 x)
  have hN2 : (0 : ℝ) < N ^ 2 := by positivity
  refine ⟨hg0, fun y => ?_, hgs _ fun _ h => h, ?_, ?_, fun R hR => ?_⟩
  · refine (hsup y).trans (div_le_div_of_nonneg_right ?_ hN2.le)
    linarith
  · rw [tsum_eq_sum (s := Q) (hgQ ζ)]
    refine (hmassF Q).trans ?_
    have : T * I ≤ C := by
      have h1 : T * I ≤ T * I * (C1 + K) + 1 := by
        have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
        nlinarith
      linarith
    calc I * (T * N ^ 2) = (T * I) * N ^ 2 := by ring
      _ ≤ C * N ^ 2 := mul_le_mul_of_nonneg_right this hN2.le
  · rw [NG04_gradient_parts (g ζ) Q (hgQ ζ)]
    have h1 : ∀ y, g ζ y * (g ζ y - nbrSum (g ζ) y / 8) ≤
        g ζ y * (if y ∈ S then α y else 0) := by
      intro y
      refine mul_le_mul_of_nonneg_left ?_ (hg0 y)
      have h2 : g ζ y ≤ ∑ x ∈ S, α x * ((if x = y then 1 else 0) +
          nbrSum (NG04_gradient_G ζ j x) y / 8) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (NG04_gradient_resolvent ζ j x y) (hα0 x)
      have h3 : ∑ x ∈ S, α x * ((if x = y then 1 else 0) +
          nbrSum (NG04_gradient_G ζ j x) y / 8) =
          (if y ∈ S then α y else 0) + nbrSum (g ζ) y / 8 := by
        have e : nbrSum (g ζ) y = ∑ x ∈ S, α x * nbrSum (NG04_gradient_G ζ j x) y := by
          simp only [hg]
          rw [NG04_gradient_nbr_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          unfold LatticeProb.nbrSum
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e, Finset.sum_div]
        simp only [mul_add, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [mul_div_assoc]
      rw [h3] at h2
      linarith
    have h4 : ∑' y, g ζ y * (g ζ y - nbrSum (g ζ) y / 8) ≤
        ∑ y ∈ S, (M * T / N ^ 2) * α y := by
      have h5 : ∑' y, g ζ y * (if y ∈ S then α y else 0) = ∑ y ∈ S, g ζ y * α y := by
        rw [tsum_eq_sum (s := S) fun y hy => by rw [ite_eq_right hy, mul_zero]]
        exact Finset.sum_congr rfl fun y hy => by rw [ite_eq_left hy]
      refine (Summable.tsum_le_tsum h1 (hgs _ fun y h => by rw [h, zero_mul])
        (hgs _ fun y h => by rw [h, zero_mul])).trans ?_
      rw [h5]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hsup y) (hα0 y)
    rw [← Finset.mul_sum, hαI] at h4
    refine (mul_le_mul_of_nonneg_left h4 (by norm_num)).trans ?_
    have h6 : 8 * (M * T / N ^ 2 * I) = 8 * (M * T * I) / N ^ 2 := by ring
    rw [h6]
    refine div_le_div_of_nonneg_right ?_ hN2.le
    linarith
  · have h1 : ∑' y, (if R * N < ‖toE y‖ then g ζ y else 0) =
        ∑ y ∈ Q.filter (fun y => R * N < ‖toE y‖), g ζ y := by
      rw [Finset.sum_filter]
      exact tsum_eq_sum fun y hy => by rw [hgQ ζ y hy, ite_self]
    rw [h1]
    set F : Finset Z4 := Q.filter (fun y => R * N < ‖toE y‖) with hF
    have hE : 0 < Real.exp (-(c * R ^ 2)) := Real.exp_pos _
    by_cases hR1 : R < R0
    · refine (hmassF F).trans ?_
      have h2 : 1 ≤ K * Real.exp (-(c * R ^ 2)) := by
        rw [hK, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have : R ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ hR hR1.le 2
        nlinarith
      have h3 : T * I * K ≤ C := by
        have : T * I * K ≤ T * I * (C1 + K) := mul_le_mul_of_nonneg_left (by linarith) hTI
        linarith
      calc I * (T * N ^ 2) = (T * I * N ^ 2) * 1 := by ring
        _ ≤ (T * I * N ^ 2) * (K * Real.exp (-(c * R ^ 2))) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hTI hN2.le)
        _ = (T * I * K) * N ^ 2 * Real.exp (-(c * R ^ 2)) := by ring
        _ ≤ C * N ^ 2 * Real.exp (-(c * R ^ 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hN2.le) hE.le
    have hR2 : R0 ≤ R := not_lt.1 hR1
    have h2 : ∀ x ∈ S, α x * ∑ y ∈ F, NG04_gradient_G ζ j x y ≤
        α x * ((T * N ^ 2) * (C1 * Real.exp (-(c * R ^ 2)))) := by
      intro x _
      by_cases hx : α x = 0
      · rw [hx, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hα0 x)
      have hnear := NG04_gradient_near φ N L hN hsupp x hx
      have hr : 1 ≤ R * N / 2 := by
        have h4 : 4 ≤ R := le_trans (by linarith) hR2
        have : 4 * 1 ≤ R * N := mul_le_mul h4 hN zero_le_one (by linarith)
        linarith
      refine (htail ζ j x F (R * N / 2) (T * N ^ 2) hr hjle fun y hy => ?_).trans_eq ?_
      · have hy' : R * N < ‖toE y‖ := (Finset.mem_filter.1 hy).2
        have e : Sandpile.External.latticeDist y x = ‖toE y - toE x‖ := by
          unfold Sandpile.External.latticeDist
          rw [EuclideanSpace.norm_eq]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
          simp [toE]
        rw [e]
        have h5 := norm_sub_norm_le (toE y) (toE x)
        have h6 : N * R0 ≤ N * R := mul_le_mul_of_nonneg_left hR2 hN0.le
        rw [hR0] at h6
        linarith
      · have e : -c1 * (R * N / 2) ^ 2 / (T * N ^ 2) = -(c * R ^ 2) := by
          rw [hc]
          field_simp
          ring
        rw [e]
    rw [hsum]
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.sum_mul, hαI]
    have h3 : T * I * C1 ≤ C := by
      have : T * I * C1 ≤ T * I * (C1 + K) := mul_le_mul_of_nonneg_left (by linarith) hTI
      linarith
    calc I * ((T * N ^ 2) * (C1 * Real.exp (-(c * R ^ 2))))
        = (T * I * C1) * N ^ 2 * Real.exp (-(c * R ^ 2)) := by ring
      _ ≤ C * N ^ 2 * Real.exp (-(c * R ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hN2.le) hE.le

end D4

#print axioms D4.NG04_gradient_holds
