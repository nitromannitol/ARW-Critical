import D4.Pieces.Evolution
import LatticeProb.Walk.SimpleRandomWalkKernels.Markov
import Sandpile.Support.Iterate

/-!
# The stopping value as a sum of walk averages of the sources

The stopping value of a bounded nonnegative payoff satisfies the recursion
`S_{n+1} H = max H (P (S_n H))`.  The identity of Duhamel type for the sources follows by induction.
-/

open MeasureTheory Filter
open LatticeProb

namespace D4

private theorem E01_integrand_meas (H : Z4 → ℝ) {τ : (ℕ → Z4) → ℕ} (hτ : Sandpile.IsWalkStopping τ)
    {n : ℕ} (hn : ∀ X, τ X ≤ n) : Measurable fun X : ℕ → Z4 => H (X (τ X)) := by
  have hτm : Measurable τ := measurable_isWalkStopping (d := 4) hτ hn
  have h2 : Measurable fun p : ℕ × (ℕ → Z4) => H (p.2 p.1) :=
    measurable_from_prod_countable_right fun k =>
      (measurable_of_countable H).comp (measurable_pi_apply k)
  exact h2.comp (hτm.prodMk measurable_id)

private noncomputable def E01_val (H : Z4 → ℝ) (x : Z4) (τ : (ℕ → Z4) → ℕ) : ℝ :=
  ∫ X, H (X (τ X)) ∂(siteWalkLaw 4 x)

private def E01_set (H : Z4 → ℝ) (n : ℕ) (x : Z4) : Set ℝ :=
  {a | ∃ τ : (ℕ → Z4) → ℕ, Sandpile.IsWalkStopping τ ∧ (∀ X, τ X ≤ n) ∧ a = E01_val H x τ}

private theorem E01_Sval_eq (H : Z4 → ℝ) (n : ℕ) (x : Z4) : Sval H n x = sSup (E01_set H n x) := rfl

private theorem E01_start (x : Z4) : ∀ᵐ X ∂(siteWalkLaw 4 x), X 0 = x := by
  rw [siteWalkLaw, ae_map_iff (measurable_sitePath x).aemeasurable]
  · exact Eventually.of_forall fun ξ => sitePath_zero x ξ
  · exact measurableSet_eq_fun (measurable_pi_apply 0) measurable_const

private theorem E01_integrable {H : Z4 → ℝ} {C : ℝ} (hH : ∀ y, 0 ≤ H y ∧ H y ≤ C) (x : Z4)
    {τ : (ℕ → Z4) → ℕ} (hτ : Sandpile.IsWalkStopping τ) {n : ℕ} (hn : ∀ X, τ X ≤ n) :
    Integrable (fun X => H (X (τ X))) (siteWalkLaw 4 x) :=
  Integrable.of_bound (E01_integrand_meas H hτ hn).aestronglyMeasurable C
    (Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (hH _).1]
      exact (hH _).2)

private theorem E01_val_le {H : Z4 → ℝ} {C : ℝ} (hH : ∀ y, 0 ≤ H y ∧ H y ≤ C) (x : Z4)
    {τ : (ℕ → Z4) → ℕ} (hτ : Sandpile.IsWalkStopping τ) {n : ℕ} (hn : ∀ X, τ X ≤ n) :
    E01_val H x τ ≤ C := by
  have h := integral_mono (E01_integrable hH x hτ hn) (integrable_const C) fun X => (hH _).2
  simpa [E01_val] using h

private theorem E01_bdd {H : Z4 → ℝ} {C : ℝ} (hH : ∀ y, 0 ≤ H y ∧ H y ≤ C) (n : ℕ) (x : Z4) :
    BddAbove (E01_set H n x) := by
  refine ⟨C, fun a ha => ?_⟩
  obtain ⟨τ, hτ, hn, rfl⟩ := ha
  exact E01_val_le hH x hτ hn

private theorem E01_stop_now (H : Z4 → ℝ) (n : ℕ) (x : Z4) : H x ∈ E01_set H n x := by
  refine ⟨fun _ => 0, fun _ _ _ _ h => h, fun _ => Nat.zero_le _, ?_⟩
  have h : E01_val H x (fun _ => 0) = ∫ _ : ℕ → Z4, H x ∂(siteWalkLaw 4 x) :=
    integral_congr_ae ((E01_start x).mono fun X hX => by simp only [hX])
  rw [h]
  simp

private theorem E01_le_Sval {H : Z4 → ℝ} {C : ℝ} (hH : ∀ y, 0 ≤ H y ∧ H y ≤ C) (n : ℕ) (x : Z4) :
    H x ≤ Sval H n x :=
  le_csSup (E01_bdd hH n x) (E01_stop_now H n x)

private theorem E01_Sval_le {H : Z4 → ℝ} {C : ℝ} (hH : ∀ y, 0 ≤ H y ∧ H y ≤ C) (n : ℕ) (x : Z4) :
    Sval H n x ≤ C := by
  rw [E01_Sval_eq]
  refine csSup_le ⟨_, E01_stop_now H n x⟩ fun a ha => ?_
  obtain ⟨τ, hτ, hn, rfl⟩ := ha
  exact E01_val_le hH x hτ hn

private theorem E01_Sval_zero {H : Z4 → ℝ} {C : ℝ} (hH : ∀ y, 0 ≤ H y ∧ H y ≤ C) (x : Z4) :
    Sval H 0 x = H x := by
  refine le_antisymm ?_ (E01_le_Sval hH 0 x)
  rw [E01_Sval_eq]
  refine csSup_le ⟨_, E01_stop_now H 0 x⟩ fun a ha => ?_
  obtain ⟨τ, -, hn, rfl⟩ := ha
  have h : E01_val H x τ = ∫ _ : ℕ → Z4, H x ∂(siteWalkLaw 4 x) :=
    integral_congr_ae ((E01_start x).mono fun X hX => by
      simp only [Nat.le_zero.mp (hn X), hX])
  rw [h]
  simp

/-- The path obtained by putting `x` before the path `Y`. -/
private def E01_cons (x : Z4) (Y : ℕ → Z4) : ℕ → Z4
  | 0 => x
  | k + 1 => Y k

private theorem E01_cons_shift {x : Z4} {X : ℕ → Z4} (hX : X 0 = x) :
    E01_cons x (shiftPath 1 X) = X := by
  funext k
  cases k with
  | zero => exact hX.symm
  | succ k =>
    show X (1 + k) = X (k + 1)
    rw [add_comm]

/-- One step of the walk: the expectation of a function of the shifted path. -/
private theorem E01_step (x : Z4) (F : (ℕ → Z4) → ℝ) (hF : Measurable F) {C : ℝ}
    (hFb : ∀ X, ‖F X‖ ≤ C) :
    ∫ X, F (shiftPath 1 X) ∂(siteWalkLaw 4 x) = walkOp (pathExpect 4 F) x := by
  have hmk := markov_fixed 4 1 x F hF hFb (fun _ : ℕ → Z4 => (1 : ℝ))
    (CH := 1) (fun _ => le_of_eq (by simp)) (fun _ _ _ => rfl)
  simp only [mul_one] at hmk
  have hb : ∀ y, ‖pathExpect 4 F y‖ ≤ C := by
    intro y
    have h := norm_integral_le_of_norm_le_const (μ := siteWalkLaw 4 y)
      (Eventually.of_forall hFb)
    simpa [pathExpect] using h
  rw [hmk, integral_apply_eq_walkOp_iterate 4 1 (pathExpect 4 F) hb x, Function.iterate_one]

private theorem E01_walkOp_mono {f g : Z4 → ℝ} (h : ∀ y, f y ≤ g y) (x : Z4) :
    walkOp f x ≤ walkOp g x := by
  unfold walkOp nbrSum
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => add_le_add (h _) (h _)) ?_
  positivity

/-- The recursion, upper bound. -/
private theorem E01_rec_le {H : Z4 → ℝ} {C : ℝ} (hH : ∀ y, 0 ≤ H y ∧ H y ≤ C) (n : ℕ) (x : Z4) :
    Sval H (n + 1) x ≤ max (H x) (walkOp (Sval H n) x) := by
  rw [E01_Sval_eq]
  refine csSup_le ⟨_, E01_stop_now H (n + 1) x⟩ fun a ha => ?_
  obtain ⟨τ, hτ, hn, rfl⟩ := ha
  by_cases h0 : ∃ Y : ℕ → Z4, Y 0 = x ∧ τ Y = 0
  · obtain ⟨Y, hY, hτY⟩ := h0
    have h : E01_val H x τ = ∫ _ : ℕ → Z4, H x ∂(siteWalkLaw 4 x) := by
      refine integral_congr_ae ((E01_start x).mono fun X hX => ?_)
      have hτX : τ X = 0 := by
        refine hτ 0 Y X (fun j hj => ?_) hτY
        rw [Nat.le_zero.mp hj, hY, hX]
      simp only [hτX, hX]
    rw [h]
    simp
  · have hpos : ∀ Y : ℕ → Z4, 1 ≤ τ (E01_cons x Y) := fun Y =>
      Nat.one_le_iff_ne_zero.mpr fun h => h0 ⟨E01_cons x Y, rfl, h⟩
    set τ' : (ℕ → Z4) → ℕ := fun Y => τ (E01_cons x Y) - 1 with hτ'
    have hstop : Sandpile.IsWalkStopping τ' := by
      intro k Y Z hYZ hk
      have h1 := hpos Y
      have h2 : τ (E01_cons x Y) = k + 1 := by
        simp only [hτ'] at hk
        omega
      have h3 : τ (E01_cons x Z) = k + 1 := by
        refine hτ (k + 1) _ _ (fun j hj => ?_) h2
        cases j with
        | zero => rfl
        | succ j => exact hYZ j (by omega)
      simp only [hτ']
      omega
    have hn' : ∀ Y, τ' Y ≤ n := fun Y => by
      have := hn (E01_cons x Y)
      simp only [hτ']
      omega
    have hrw : E01_val H x τ
        = ∫ X, (fun Y : ℕ → Z4 => H (Y (τ' Y))) (shiftPath 1 X) ∂(siteWalkLaw 4 x) := by
      refine integral_congr_ae ((E01_start x).mono fun X hX => ?_)
      have h1 := hpos (shiftPath 1 X)
      have hc := E01_cons_shift (x := x) hX
      have hs : τ' (shiftPath 1 X) + 1 = τ X := by
        rw [hc] at h1
        simp only [hτ', hc]
        omega
      show H (X (τ X)) = H (X (1 + τ' (shiftPath 1 X)))
      rw [add_comm, hs]
    rw [hrw, E01_step x _ (E01_integrand_meas H hstop hn') (C := C) fun Y => by
      rw [Real.norm_of_nonneg (hH _).1]
      exact (hH _).2]
    refine le_trans (E01_walkOp_mono (fun y => ?_) x) (le_max_right _ _)
    exact le_csSup (E01_bdd hH n y) ⟨τ', hstop, hn', rfl⟩

/-- The recursion, lower bound. -/
private theorem E01_le_rec {H : Z4 → ℝ} {C : ℝ} (hH : ∀ y, 0 ≤ H y ∧ H y ≤ C) (n : ℕ) (x : Z4) :
    walkOp (Sval H n) x ≤ Sval H (n + 1) x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hch : ∀ y : Z4, ∃ τ : (ℕ → Z4) → ℕ, Sandpile.IsWalkStopping τ ∧ (∀ X, τ X ≤ n) ∧
      Sval H n y - ε ≤ E01_val H y τ := by
    intro y
    obtain ⟨a, ⟨τ, hτ, hn, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
      (s := E01_set H n y) ⟨_, E01_stop_now H n y⟩ (show Sval H n y - ε < sSup (E01_set H n y) by
        rw [← E01_Sval_eq]
        linarith)
    exact ⟨τ, hτ, hn, hlt.le⟩
  choose σ hσ hσn hσv using hch
  set τ : (ℕ → Z4) → ℕ := fun X => σ (X 1) (shiftPath 1 X) + 1 with hτdef
  have hstop : Sandpile.IsWalkStopping τ := by
    intro k X Y hXY hk
    simp only [hτdef] at hk ⊢
    have h1 : X 1 = Y 1 := hXY 1 (by omega)
    rw [← h1]
    have h2 := hσ (X 1) (σ (X 1) (shiftPath 1 X)) (shiftPath 1 X) (shiftPath 1 Y)
      (fun j hj => hXY (1 + j) (by omega)) rfl
    omega
  have hn : ∀ X, τ X ≤ n + 1 := fun X => Nat.add_le_add_right (hσn _ _) 1
  set F : (ℕ → Z4) → ℝ := fun Y => H (Y (σ (Y 0) Y)) with hFdef
  have hFm : Measurable F := by
    have h2 : Measurable fun p : Z4 × (ℕ → Z4) => H (p.2 (σ p.1 p.2)) :=
      measurable_from_prod_countable_right fun y => E01_integrand_meas H (hσ y) (hσn y)
    exact h2.comp (f := fun Y : ℕ → Z4 => (Y 0, Y)) ((measurable_pi_apply 0).prodMk measurable_id)
  have hFb : ∀ Y, ‖F Y‖ ≤ C := fun Y => by
    rw [Real.norm_of_nonneg (hH _).1]
    exact (hH _).2
  have hval : E01_val H x τ = walkOp (pathExpect 4 F) x := by
    rw [← E01_step x F hFm hFb]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    show H (X (σ (X 1) (shiftPath 1 X) + 1)) = H (X (1 + σ (X (1 + 0)) (shiftPath 1 X)))
    rw [add_zero, add_comm]
  have hE : ∀ y, Sval H n y - ε ≤ pathExpect 4 F y := by
    intro y
    have h : pathExpect 4 F y = E01_val H y (σ y) :=
      integral_congr_ae ((E01_start y).mono fun X hX => by simp only [hFdef, hX])
    rw [h]
    exact hσv y
  have h1 : walkOp (fun y => Sval H n y - ε) x ≤ E01_val H x τ :=
    hval ▸ E01_walkOp_mono hE x
  have h2 : walkOp (fun y => Sval H n y - ε) x = walkOp (Sval H n) x - ε := by
    unfold walkOp nbrSum
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h3 : E01_val H x τ ≤ Sval H (n + 1) x :=
    le_csSup (E01_bdd hH (n + 1) x) ⟨τ, hstop, hn, rfl⟩
  linarith

private theorem E01_rec {H : Z4 → ℝ} {C : ℝ} (hH : ∀ y, 0 ≤ H y ∧ H y ≤ C) (n : ℕ) (x : Z4) :
    Sval H (n + 1) x = max (H x) (walkOp (Sval H n) x) :=
  le_antisymm (E01_rec_le hH n x) (max_le (E01_le_Sval hH _ x) (E01_le_rec hH n x))

private theorem E01_walkPow (i : ℕ) (f : Z4 → ℝ) : walkPow i f = (Sandpile.avg^[i]) f := by
  funext x
  exact (Sandpile.avg_iterate i f x).symm

private theorem E01_walkPow_one (f : Z4 → ℝ) (x : Z4) : walkPow 1 f x = walkOp f x := by
  rw [E01_walkPow]
  rfl

private theorem E01_walkOp_sum (s : Finset ℕ) (f : ℕ → Z4 → ℝ) (x : Z4) :
    walkOp (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, walkOp (f i) x := by
  unfold walkOp nbrSum
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib.symm

theorem E01_duhamel_holds : E01_duhamel := by
  intro H C hH
  have hmono : ∀ j x, Sval H j x ≤ Sval H (j + 1) x := by
    intro j
    induction j with
    | zero => intro x; rw [E01_Sval_zero hH]; exact E01_le_Sval hH 1 x
    | succ j ih =>
      intro x
      rw [E01_rec hH j, E01_rec hH (j + 1)]
      exact max_le_max le_rfl (E01_walkOp_mono ih x)
  have hrho : ∀ j x, 0 ≤ rho H j x := by
    intro j x
    cases j with
    | zero => exact (hH x).1
    | succ j => exact le_max_right _ _
  have hdec : ∀ j x, rho H (j + 1) x ≤ rho H j x := by
    intro j x
    cases j with
    | zero =>
      refine max_le ?_ (hH x).1
      have h0 : 0 ≤ walkPow 1 (Sval H 0) x := by
        rw [E01_walkPow_one]
        have h := E01_walkOp_mono (f := fun _ => 0) (g := Sval H 0)
          (fun y => le_trans (hH y).1 (E01_le_Sval hH 0 y)) x
        simpa [walkOp, nbrSum] using h
      show H x - walkPow 1 (Sval H 0) x ≤ H x
      linarith
    | succ j =>
      refine max_le_max (sub_le_sub_left ?_ _) le_rfl
      rw [E01_walkPow_one, E01_walkPow_one]
      exact E01_walkOp_mono (hmono j) x
  have hsplit : ∀ j x, Sval H (j + 1) x = rho H (j + 1) x + walkOp (Sval H j) x := by
    intro j x
    show _ = max (H x - walkPow 1 (Sval H j) x) 0 + walkOp (Sval H j) x
    rw [E01_walkPow_one, E01_rec hH, ← max_add_add_right, sub_add_cancel, zero_add]
  have hduh : ∀ j x, Sval H j x = ∑ i ∈ Finset.range (j + 1), walkPow i (rho H (j - i)) x := by
    intro j
    induction j with
    | zero =>
      intro x
      rw [Finset.sum_range_one, E01_walkPow, E01_Sval_zero hH]
      rfl
    | succ j ih =>
      intro x
      rw [hsplit, Finset.sum_range_succ' _ (j + 1), add_comm]
      congr 1
      · rw [funext ih, E01_walkOp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [E01_walkPow, E01_walkPow, Function.iterate_succ_apply', Nat.succ_sub_succ]
        rfl
      · rw [E01_walkPow]
        rfl
  refine ⟨fun x => monotone_nat_of_le_succ fun j => hmono j x, fun j x => ⟨hrho j x, hdec j x⟩,
    hduh, fun j x => ⟨E01_le_Sval hH j x, E01_Sval_le hH j x, ?_⟩⟩
  cases j with
  | zero => rw [E01_Sval_zero hH, sub_self, mul_zero]
  | succ j =>
    by_cases h : H x ≤ walkOp (Sval H j) x
    · have h0 : rho H (j + 1) x = 0 := by
        show max (H x - walkPow 1 (Sval H j) x) 0 = 0
        rw [E01_walkPow_one]
        exact max_eq_right (sub_nonpos.mpr h)
      rw [h0, zero_mul]
    · rw [E01_rec hH, max_eq_left (not_le.mp h).le, sub_self, mul_zero]

end D4
