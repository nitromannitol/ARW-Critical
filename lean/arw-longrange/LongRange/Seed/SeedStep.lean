/-
`eq:seed`: the monotone iteration stays above a small multiple of `V_*`, so `v = ℓ_* q₀` is
positive; the projected equation then gives `s u v = (γ - 1) (1 + o(1))`, and `ν₀ q₀` is near
`v ν₀ W`.

Text: lines 154-157.
-/
import LongRange.Seed.SeedBelow
import LongRange.Seed.LaplaceRoot

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

theorem SeedStep_holds : SeedStep := by
  intro op ord _ proj nuw h hh lam hlam C₀ η hC₀ hη
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    exact (div_lt_one (by positivity)).2 (by linarith)
  set s := sOf lam with hsdef
  set u := uOf lam with hudef
  have hu : u = 1 - s := rfl
  have hu0 : 0 < u := by linarith
  have hsu : 0 < s * u := mul_pos hs0 hu0
  obtain ⟨Cop, hCop, hop⟩ := op h hh
  set e : ℝ := η * (s * u) / 8 with he
  have he0 : 0 < e := by positivity
  set η₁ := min (s * u / 2) (e * s) with hη₁
  have hη₁0 : 0 < η₁ := lt_min (half_pos hsu) (mul_pos he0 hs0)
  obtain ⟨δP, ρP, z₀, C, hδP, hρP, hz₀, hC, hproj⟩ := proj h hh lam hlam C₀ η₁ hC₀ hη₁0
  obtain ⟨δN, ρN, hδN, hρN, hnuw⟩ := nuw h hh lam hlam e he0
  set BV : ℝ := 2 ^ h * 2 + 1 with hBV
  have hBV1 : 1 ≤ BV := by
    have : (0 : ℝ) ≤ 2 ^ h * 2 := by positivity
    linarith
  set M : ℝ := 4320 ^ (2 ^ h) with hM
  have hM0 : 0 < M := by positivity
  set δ₀ := min (min δP δN) (min (1 / (2 * C₀)) (e / (Cop * C₀))) with hδ₀
  set ρ := min (min ρP ρN) (min s u) with hρ
  set g₀ := e / (Cop * C) * (s * u) / 2 with hg₀
  have hρ0 : 0 < ρ := lt_min (lt_min hρP hρN) (lt_min hs0 hu0)
  refine ⟨δ₀, ρ, g₀, lt_min (lt_min hδP hδN) (lt_min (by positivity) (by positivity)), hρ0,
    by positivity, fun G _ _ P δ hP hδ r p hr hp γ V l spec hg hgs => ?_⟩
  set g := γ - 1 with hgdef
  have hρs : ρ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hρu : ρ ≤ u := (min_le_right _ _).trans (min_le_right _ _)
  have hr' := abs_le.1 (hr.trans hρs)
  have hr'' := abs_le.1 (hr.trans hρu)
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpI : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have hδC : C₀ * δ ≤ 1 / 2 := by
    have := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hVW : ∀ t : TState G h, |V t - Wfun t| ≤ C₀ * δ := spec.V_near
  have hWB : ∀ t : TState G h, (Wfun t : ℝ) ≤ 2 ^ h * 2 := fun t => by
    unfold Wfun
    exact_mod_cast frontier_le_two_pow t
  have hW0 : ∀ t : TState G h, (0 : ℝ) ≤ Wfun t := fun t => Nat.cast_nonneg _
  have hVB : ∀ t, V t ≤ BV := fun t => by
    have := (abs_le.1 (hVW t)).2
    linarith [hWB t]
  have hVlow : ∀ t : TState G h, frontier t ≠ 0 → 1 / 2 ≤ V t := fun t ht => by
    have h1 : (1 : ℝ) ≤ Wfun t := by
      unfold Wfun
      exact_mod_cast Nat.one_le_iff_ne_zero.2 ht
    have := (abs_le.1 (hVW t)).1
    linarith
  -- the operators over the complex numbers
  have hr2 : ‖(r : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hrI.1]
    linarith [hrI.2]
  have hp2 : ‖(p : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hpI.1]
    linarith [hpI.2]
  have hop' := (hop G P δ hP s hsI r p hr2 hp2).2.2
  have hbdd : ∀ (f : TState G h → ℝ) (B : ℝ), (∀ t, 0 ≤ f t) → (∀ t, f t ≤ B) →
      Bdd B fun t => (f t : ℂ) := fun f B h0 h1 t => by
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 t)]
    exact h1 t
  set c := min (g / (2 * M * BV ^ 2)) (1 / BV) with hcdef
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hlin : ∀ t, meanOp P s r p (fun x => c * V x) t = c * (γ * V t) := by
    intro t
    have hb := hbdd V BV spec.V_nonneg hVB
    have := ((hop' _ _ BV hb hb).2.2.2.2 ((c : ℂ) - 1)).1 t
    have e1 : (fun x => ((c : ℂ) - 1) * (V x : ℂ) + (V x : ℂ))
        = fun x => ((c * V x : ℝ) : ℂ) := by
      funext x
      push_cast
      ring
    rw [e1, meanOp_cast, meanOp_cast] at this
    dsimp only at this
    have h2 : meanOp P s r p (fun x => c * V x) t = c * meanOp P s r p V t := by
      apply Complex.ofReal_injective
      rw [this]
      push_cast
      ring
    rw [h2, spec.right t]
  have hbelow := seed_below ord hh hP hsI hrI hpI spec.V_nonneg hVB spec.V_zero hVlow hlin hc0.le
    ((le_div_iff₀ (by positivity)).1 (min_le_right _ _)) hg.le (by
      have h1 := min_le_left (g / (2 * M * BV ^ 2)) (1 / BV)
      rw [← hcdef, le_div_iff₀ (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
      rw [← hM, ← hgdef]
      linear_combination h2 / 2)
  set q := qz P s r p 0 with hq
  set v := rowSum l q with hv
  have hq0 : ∀ t, 0 ≤ q t := fun t => (mul_nonneg hc0.le (spec.V_nonneg t)).trans (hbelow t).1
  have hcv : c ≤ v := by
    have h1 : rowSum l (fun t => c * V t) = c := by
      simp only [rowSum, mul_left_comm _ c, tsum_mul_left]
      rw [← rowSum, spec.unit, mul_one]
    rw [← h1]
    exact Summable.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hbelow t).1 (spec.l_nonneg t))
      (rowSum_summable (B := c * BV) spec.l_summable spec.l_nonneg
        (fun t => mul_nonneg hc0.le (spec.V_nonneg t))
        fun t => mul_le_mul_of_nonneg_left (hVB t) hc0.le)
      (rowSum_summable spec.l_summable spec.l_nonneg hq0 fun t => (hbelow t).2)
  have hv0 : 0 < v := hc0.trans_le hcv
  have hpr := hproj G P δ hP (hδ.trans ((min_le_left _ _).trans (min_le_left _ _))) r p
    (hr.trans ((min_le_left _ _).trans (min_le_left _ _)))
    ⟨le_trans (by linarith [(min_le_left _ _ : ρ ≤ min ρP ρN).trans (min_le_left _ _)]) hp.1, hp.2⟩
    γ V l spec 0 ⟨le_rfl, hz₀.le⟩
  rw [← hsdef, ← hudef, ← hq, ← hv, ← hgdef] at hpr
  obtain ⟨-, hnear, -, heq⟩ := hpr
  have hsuv : |s * u * v - g| ≤ η₁ * v := by
    rw [sub_zero, zero_add, show s * u * v ^ 2 - g * v = (s * u * v - g) * v by ring, abs_mul,
      abs_of_pos hv0, sq, ← mul_assoc] at heq
    exact le_of_mul_le_mul_right heq hv0
  have hvg : v * (s * u) ≤ 2 * g := by
    have h1 := (abs_le.1 hsuv).2
    have h2 := mul_le_mul_of_nonneg_right (min_le_left _ _ : η₁ ≤ s * u / 2) hv0.le
    linear_combination 2 * h1 + 2 * h2
  have hvC : Cop * (C * v) ≤ e := by
    have h1 : v ≤ e / (Cop * C) := by
      refine le_of_mul_le_mul_right ?_ hsu
      rw [hg₀] at hgs
      linear_combination hvg + 2 * hgs
    rw [le_div_iff₀ (by positivity)] at h1
    linear_combination h1
  have hδe : Cop * (C₀ * δ) ≤ e := by
    have := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linear_combination this
  -- `ν₀ q₀` against `v ν₀ W`
  set B := C * v ^ 2 + v * (C₀ * δ) with hB
  have hdiff : ∀ t, |q t - v * Wfun t| ≤ B := by
    intro t
    have h1 := hnear t
    rw [zero_add] at h1
    have h2 : |v * V t - v * Wfun t| ≤ v * (C₀ * δ) := by
      rw [← mul_sub, abs_mul, abs_of_pos hv0]
      exact mul_le_mul_of_nonneg_left (hVW t) hv0.le
    exact (abs_sub_le _ (v * V t) _).trans (add_le_add h1 h2)
  have h1 : |nuZero P s r p q - v * nuZero P s r p (Wfun (G := G) (h := h))| ≤ Cop * B := by
    set d : TState G h → ℝ := fun t => q t - v * Wfun t with hd
    have hbW := hbdd Wfun _ hW0 hWB
    have hbq : Bdd (2 ^ h * 2) fun t => (q t : ℂ) := fun t =>
      (hbdd q 1 hq0 (fun t => (hbelow t).2) t).trans (by
        have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ one_le_two
        linarith)
    have hbd : Bdd B fun t => (d t : ℂ) := fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hdiff t
    have hlin0 := ((hop' _ _ _ hbW hbq).2.2.2.2 (-(v : ℂ))).2.2
    have e1 : (fun x => -(v : ℂ) * (Wfun x : ℝ) + (q x : ℂ)) = fun x => (d x : ℂ) := by
      funext x
      simp only [hd]
      push_cast
      ring
    rw [e1, Laplace.nuZero_cast, Laplace.nuZero_cast, Laplace.nuZero_cast] at hlin0
    have h2 : nuZero P s r p d = nuZero P s r p q - v * nuZero P s r p (Wfun (G := G) (h := h)) := by
      apply Complex.ofReal_injective
      rw [hlin0]
      push_cast
      ring
    have h3 := (hop' _ _ _ hbd hbd).2.2.1
    rw [Laplace.nuZero_cast, Complex.norm_real, Real.norm_eq_abs, h2] at h3
    exact h3
  have h2 := hnuw G P δ hP (hδ.trans ((min_le_left _ _).trans (min_le_right _ _))) r p
    (hr.trans ((min_le_left _ _).trans (min_le_right _ _)))
    ⟨le_trans (by linarith [(min_le_left _ _ : ρ ≤ min ρP ρN).trans (min_le_right _ _)]) hp.1, hp.2⟩
  rw [← hsdef, ← hudef] at h2
  have h3 : |v * u - g / s| ≤ v * e := by
    have : v * u - g / s = (s * u * v - g) / s := by field_simp
    rw [this, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    refine hsuv.trans ?_
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : η₁ ≤ e * s) hv0.le
    linear_combination this
  have h4 : |v * nuZero P s r p (Wfun (G := G) (h := h)) - v * u| ≤ v * e := by
    rw [← mul_sub, abs_mul, abs_of_pos hv0]
    exact mul_le_mul_of_nonneg_left h2 hv0.le
  have h5 : Cop * B ≤ v * (2 * e) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hvC hδe) hv0.le
    rw [hB]
    linear_combination this
  have h6 : v * (4 * e) ≤ η * g := by
    have := mul_le_mul_of_nonneg_left hvg hη.le
    rw [he]
    linear_combination this / 2
  have := (abs_sub_le (nuZero P s r p q) (v * nuZero P s r p (Wfun (G := G) (h := h))) (g / s)).trans
    (add_le_add h1 (abs_sub_le _ (v * u) _))
  linarith

end StageB
end ArwLongrange
