/-
`PerturbPiece` (line 132 of the text, last sentence; used at line 163). `M` moves by
`O(e + |p - p'|)` run by run. For `γ` one has `(γ' - γ) ℓ' V = ℓ' ((M' - M) V)` with
`ℓ' V = 1 + O(δ)`, so that no error in `δ` is left.

`SpectrumPiece` is a premise of the plan which the proof does not use.
-/
import LongRange.Tree.PerturbVisits
import LongRange.Tree.RankReal

namespace ArwLongrange
namespace StageB

theorem perturbPiece_of : RankPiece → SpectrumPiece → PerturbPiece := by
  intro hRank _ h hh lam hlam C₀ hC₀
  obtain ⟨δ₁, ρ, C₁, hδ₁, hρ0, hρc, hC₁, rank⟩ := rank_real hRank h hh lam hlam
  set w : ℝ := 2 ^ h * 2 with hw
  have hw0 : 0 < w := by positivity
  set N : ℝ := 2 * 125 ^ (2 ^ h) with hN
  have hN0 : 0 < N := by positivity
  set CM : ℝ := 2 ^ h * 125 ^ (2 ^ h) * 2 with hCM
  have hCM0 : 0 < CM := by positivity
  set Bv : ℝ := w + C₀ with hBv
  have hBv0 : 0 < Bv := by positivity
  set D : ℝ := 4 * N * C₀ + C₀ * Bv with hD
  have hD0 : 0 < D := by positivity
  set C : ℝ := max CM (2 * ((4 * N + C₀) * (CM * Bv))) with hC
  set δ₀ : ℝ := min (min δ₁ 1) (1 / (2 * D)) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (lt_min hδ₁ one_pos) (by positivity)
  refine ⟨δ₀, ρ, C, hδ₀0, hρ0, lt_max_of_lt_left hCM0, ?_⟩
  intro G _ _ P P' δ e hP hP' hδ he r p p' hr hp hp'
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have hδa : δ ≤ δ₁ := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδb : δ ≤ 1 := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδd : δ ≤ 1 / (2 * D) := hδ.trans (min_le_right _ _)
  have hs := sOf_mem hlam
  have hr2 : |r| ≤ 2 := by
    rw [abs_le]
    have := abs_le.1 hr
    constructor <;> linarith [hs.1, hs.2]
  have hpI : ∀ q : ℝ, q ∈ Set.Icc (1 - ρ) 1 → q ∈ Set.Icc (0 : ℝ) 1 := fun q hq =>
    ⟨by linarith [hq.1], hq.2⟩
  have he0 : 0 ≤ e := (tsum_nonneg fun x => abs_nonneg _).trans he
  set τ : ℝ := e + |p - p'| with hτ
  have hτ0 : 0 ≤ τ := add_nonneg he0 (abs_nonneg _)
  set M : (TState G h → ℝ) → TState G h → ℝ := meanOp P (sOf lam) r p with hM
  set M' : (TState G h → ℝ) → TState G h → ℝ := meanOp P' (sOf lam) r p' with hM'
  have part : ∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f → ∀ t,
      |M f t - M' f t| ≤ CM * τ * B := by
    intro f B hf t
    have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
    have kids : ∀ T : ℕ → TCell G,
        |∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0|
          ≤ 2 * B := by
      intro T
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have term : ∀ j : Fin 2,
          |(if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0)| ≤ B := by
        intro j
        split_ifs
        · exact hf _
        · simpa using hB
      refine (Finset.sum_le_sum fun j _ => term j).trans (le_of_eq ?_)
      simp
    have := visits_diff hP hP' he hs hr2 (hpI p hp) (hpI p' hp')
      (List.range' (2 ^ h) (2 ^ h)) kids t.tree
    rw [List.length_range'] at this
    refine this.trans (le_of_eq ?_)
    rw [hCM]
    push_cast
    ring
  refine ⟨fun f B hf t => (part f B hf t).trans ?_, ?_⟩
  · have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ0) hB
  intro γ γ' V l V' l' hS hS'
  have Wbd : Bdd w (Wfun (G := G) (h := h) : TState G h → ℝ) := by
    intro x
    unfold Wfun
    rw [Real.norm_natCast, hw]
    exact_mod_cast frontier_le_two_pow x
  have Vbd : Bdd Bv V := by
    intro x
    have h1 : ‖V x - Wfun x‖ ≤ C₀ := (hS.V_near x).trans (by nlinarith)
    have h2 := norm_le_norm_add_norm_sub' (V x) (Wfun x : ℝ)
    linarith [Wbd x]
  set ν : (TState G h → ℝ) → ℝ := nu P' (sOf lam) r p' with hν
  have νW : 1 / 4 ≤ ν Wfun := (rank G P' δ hP' hδa r p' hr hp').2
  have hνW0 : (0 : ℝ) < ν Wfun := lt_of_lt_of_le (by norm_num) νW
  have hr2' : ‖r‖ ≤ 2 := by rwa [Real.norm_eq_abs]
  have hp2' : ‖p'‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hpI p' hp').1]
    linarith [(hpI p' hp').2]
  have νbd : ∀ (u : TState G h → ℝ) (A : ℝ), Bdd A u → |ν u| ≤ N * A := by
    intro u A hu
    exact rootMean_norm hP' hs hr2' hp2' hh none hu
  have lsum : ∀ (u : TState G h → ℝ) (A : ℝ), Bdd A u → Summable fun x => l' x * u x := by
    intro u A hu
    refine Summable.of_norm_bounded (hS'.l_summable.norm.mul_right A) fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu x) (norm_nonneg _)
  have lbd : ∀ (u : TState G h → ℝ) (A : ℝ), Bdd A u → |rowSum l' u| ≤ (4 * N + C₀) * A := by
    intro u A hu
    have hA : 0 ≤ A := (norm_nonneg _).trans (hu fun _ => blank)
    have h1 : |rowSum l' u - ν u / ν Wfun| ≤ C₀ * δ * A := hS'.l_near u A hu
    have h2 : |ν u / ν Wfun| ≤ 4 * N * A := by
      rw [abs_div, abs_of_pos hνW0, div_le_iff₀ hνW0]
      refine (νbd u A hu).trans ?_
      have := mul_le_mul_of_nonneg_left νW (show 0 ≤ 4 * N * A by positivity)
      linarith
    have h3 : C₀ * δ * A ≤ C₀ * A := by
      have := mul_le_mul_of_nonneg_left hδb (show 0 ≤ C₀ * A by positivity)
      linarith
    have h4 := abs_sub_abs_le_abs_sub (rowSum l' u) (ν u / ν Wfun)
    linarith
  have lV : 1 / 2 ≤ rowSum l' V := by
    have h1 : |rowSum l' V - ν V / ν Wfun| ≤ C₀ * δ * Bv := hS'.l_near V Bv Vbd
    set d : TState G h → ℝ := fun x => -1 * Wfun x + V x with hd
    have dbd : Bdd (C₀ * δ) d := by
      intro x
      rw [hd]
      change ‖-1 * (Wfun x : ℝ) + V x‖ ≤ C₀ * δ
      rw [show -1 * (Wfun x : ℝ) + V x = V x - Wfun x by ring]
      exact hS.V_near x
    have νd : ν d = -1 * ν Wfun + ν V :=
      rootMean_lin hP' hs hr2' hp2' none (B := max w Bv)
        (fun x => (Wbd x).trans (le_max_left _ _)) (fun x => (Vbd x).trans (le_max_right _ _)) (-1)
    have h2 : |ν V / ν Wfun - 1| ≤ 4 * N * (C₀ * δ) := by
      rw [show ν V / ν Wfun - 1 = ν d / ν Wfun by
        rw [νd]
        field_simp
        ring, abs_div, abs_of_pos hνW0, div_le_iff₀ hνW0]
      refine (νbd d _ dbd).trans ?_
      have := mul_le_mul_of_nonneg_left νW (show 0 ≤ 4 * N * (C₀ * δ) by positivity)
      linarith
    have h3 : D * δ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hδd hD0.le
      rwa [show D * (1 / (2 * D)) = 1 / 2 by field_simp] at this
    have h4 := abs_sub_le (rowSum l' V) (ν V / ν Wfun) 1
    have h5 : C₀ * δ * Bv + 4 * N * (C₀ * δ) = D * δ := by
      rw [hD]
      ring
    have := (abs_le.1 (h4.trans (add_le_add h1 h2))).1
    linarith
  -- the identity `(γ' - γ) ℓ' V = ℓ' ((M' - M) V)`
  have MV : M V = fun x => γ * V x := funext hS.right
  set g : TState G h → ℝ := fun x => -1 * M V x + M' V x with hg
  have gbd : Bdd (CM * τ * Bv) g := by
    intro x
    rw [hg]
    change ‖-1 * M V x + M' V x‖ ≤ CM * τ * Bv
    rw [show -1 * M V x + M' V x = -(M V x - M' V x) by ring, norm_neg]
    exact part V Bv Vbd x
  have MVbd : Bdd (|γ| * Bv) (M V) := by
    intro x
    rw [MV, norm_mul]
    exact mul_le_mul_of_nonneg_left (Vbd x) (abs_nonneg _)
  have M'Vbd : Bdd (|γ| * Bv + CM * τ * Bv) (M' V) := by
    intro x
    have h1 := norm_add_le (M V x) (g x)
    rw [show M V x + g x = M' V x by simp only [hg]; ring] at h1
    exact h1.trans (add_le_add (MVbd x) (gbd x))
  have key : rowSum l' g = (γ' - γ) * rowSum l' V := by
    have e1 : (fun x => l' x * g x) = fun x => -1 * (l' x * M V x) + l' x * M' V x := by
      funext x
      simp only [hg]
      ring
    have e2 : rowSum l' g = -1 * rowSum l' (M V) + rowSum l' (M' V) := by
      unfold rowSum
      rw [e1, ((lsum _ _ MVbd).mul_left _).tsum_add (lsum _ _ M'Vbd), tsum_mul_left]
    have e3 : rowSum l' (M V) = γ * rowSum l' V := by
      unfold rowSum
      rw [← tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [MV]
      ring
    have e4 : rowSum l' (M' V) = γ' * rowSum l' V := hS'.left V Bv Vbd
    rw [e2, e3, e4]
    ring
  have h1 := lbd g _ gbd
  rw [key, abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) lV)] at h1
  have h2 := mul_le_mul_of_nonneg_left lV (abs_nonneg (γ' - γ))
  have h3 : |γ' - γ| ≤ 2 * ((4 * N + C₀) * (CM * Bv)) * τ := by
    have e : 2 * ((4 * N + C₀) * (CM * Bv)) * τ = 2 * ((4 * N + C₀) * (CM * τ * Bv)) := by ring
    linarith
  rw [abs_sub_comm]
  exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ0)

end StageB
end ArwLongrange
