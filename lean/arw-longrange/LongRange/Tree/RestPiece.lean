/-
`RestPiece` (line 132 of the text): the rest of `M ^ n` is at most `C 2 ^ (-n)`.

`g = f - (ℓ f) V` satisfies `ℓ g = 0`, a property which `M` keeps. There `ν g = O(δ)`, so that
`M ^ h g = W ν g + O(δ)` is small, and `M ^ n g = M ^ n f - γ ^ n (ℓ f) V`. No contour is used.
-/
import LongRange.Tree.OperatorPiece
import LongRange.Tree.RankReal

namespace ArwLongrange
namespace StageB

theorem RestPiece_holds : RestPiece := by
  intro hRank h hh lam hlam C₀ hC₀
  obtain ⟨δ₁, ρ, C₁, hδ₁, hρ0, hρc, hC₁, rank⟩ := rank_real hRank h hh lam hlam
  obtain ⟨C₂, hC₂, op⟩ := OperatorPiece_holds h hh
  set w : ℝ := 2 ^ h * 2 with hw
  have hw0 : 0 < w := by positivity
  set D : ℝ := w * (C₀ * (C₂ * w)) + C₁ with hD
  have hD0 : 0 < D := by positivity
  set K : ℝ := 1 + (4 * C₂ + C₀) * (w + C₀) with hK
  have hK0 : 0 < K := by positivity
  set E : ℝ := (2 * max C₂ 1) ^ h with hE
  have hE0 : 0 < E := pow_pos (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_right _ _))) _
  set δ₀ : ℝ := min (min δ₁ 1) (1 / (2 ^ h * D)) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (lt_min hδ₁ one_pos) (by positivity)
  refine ⟨δ₀, ρ, E * K, hδ₀0, hρ0, mul_pos hE0 hK0, ?_⟩
  intro G _ _ P δ hP hδ r p hr hp γ V l hcol hrow f B hf n t
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have hδa : δ ≤ δ₁ := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδb : δ ≤ 1 := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδd : δ ≤ 1 / (2 ^ h * D) := hδ.trans (min_le_right _ _)
  have hs := sOf_mem hlam
  have hr2 : ‖(r : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := abs_le.1 hr
    constructor <;> linarith [hs.1, hs.2]
  have hp2 : ‖(p : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hp.1, hp.2]
  -- the real operator
  set M : (TState G h → ℝ) → TState G h → ℝ := meanOp P (sOf lam) r p with hM
  set ν : (TState G h → ℝ) → ℝ := nu P (sOf lam) r p with hν
  have cbdd : ∀ (u : TState G h → ℝ) (A : ℝ), Bdd A u → Bdd A (fun x => (u x : ℂ)) := by
    intro u A hu x
    rw [Complex.norm_real]
    exact hu x
  have opC := (op G P δ hP (sOf lam) hs r p hr2 hp2).2.2
  have Mbd : ∀ (u : TState G h → ℝ) (A : ℝ), Bdd A u → Bdd (C₂ * A) (M u) := by
    intro u A hu x
    have := (opC _ _ A (cbdd u A hu) (cbdd u A hu)).1 x
    rwa [meanOp_cast, Complex.norm_real] at this
  have νbd : ∀ (u : TState G h → ℝ) (A : ℝ), Bdd A u → |ν u| ≤ C₂ * A := by
    intro u A hu
    have := (opC _ _ A (cbdd u A hu) (cbdd u A hu)).2.1
    rwa [nu_cast, Complex.norm_real] at this
  have Mlin : ∀ (u v : TState G h → ℝ) (A A' c : ℝ), Bdd A u → Bdd A' v →
      M (fun x => c * u x + v x) = fun x => c * M u x + M v x := by
    intro u v A A' c hu hv
    have hu' : Bdd (max A A') (fun x => (u x : ℂ)) :=
      cbdd u _ fun x => (hu x).trans (le_max_left _ _)
    have hv' : Bdd (max A A') (fun x => (v x : ℂ)) :=
      cbdd v _ fun x => (hv x).trans (le_max_right _ _)
    funext x
    have := ((opC _ _ _ hu' hv').2.2.2.2 (c : ℂ)).1 x
    have e : (fun x => (c : ℂ) * (u x : ℂ) + (v x : ℂ))
        = fun x => ((c * u x + v x : ℝ) : ℂ) := by
      funext y
      push_cast
      ring
    rw [e, meanOp_cast, meanOp_cast, meanOp_cast] at this
    beta_reduce at this
    exact_mod_cast this
  have rankh := (rank G P δ hP hδa r p hr hp).1
  have Wbd : Bdd w (Wfun (G := G) (h := h) : TState G h → ℝ) := by
    intro x
    unfold Wfun
    rw [Real.norm_natCast, hw]
    exact_mod_cast frontier_le_two_pow x
  have νW : 1 / 4 ≤ ν Wfun := (rank G P δ hP hδa r p hr hp).2
  obtain ⟨-, -, -, hVW, hVe⟩ := hcol
  obtain ⟨-, hls, hln, hlV, hlM⟩ := hrow
  have Vbd : Bdd (w + C₀) V := by
    intro x
    have h1 : ‖V x - Wfun x‖ ≤ C₀ := (hVW x).trans (by nlinarith)
    have h2 := norm_le_norm_add_norm_sub' (V x) (Wfun x : ℝ)
    linarith [Wbd x]
  have lsum : ∀ (u : TState G h → ℝ) (A : ℝ), Bdd A u → Summable fun x => l x * u x := by
    intro u A hu
    refine Summable.of_norm_bounded (hls.norm.mul_right A) fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu x) (norm_nonneg _)
  -- on the kernel of the row
  have ker_h : ∀ (u : TState G h → ℝ) (A : ℝ), Bdd A u → rowSum l u = 0 →
      Bdd ((1 / 2) ^ h * A) (M^[h] u) := by
    intro u A hu h0 x
    have hA : 0 ≤ A := (norm_nonneg _).trans (hu x)
    have h1 := hln u A hu
    rw [h0, zero_sub, abs_neg, abs_div] at h1
    have hνW0 : (0 : ℝ) < ν Wfun := lt_of_lt_of_le (by norm_num) νW
    rw [abs_of_pos (show 0 < nu P (sOf lam) r p Wfun from hνW0), div_le_iff₀ hνW0] at h1
    have h2 : ν Wfun ≤ C₂ * w := (le_abs_self _).trans (νbd _ _ Wbd)
    have h3 : |ν u| ≤ C₀ * δ * A * (C₂ * w) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h4 : ‖Wfun x * ν u‖ ≤ w * (C₀ * δ * A * (C₂ * w)) := by
      rw [norm_mul]
      exact mul_le_mul (Wbd x) h3 (norm_nonneg _) hw0.le
    have h5 : ‖M^[h] u x - Wfun x * ν u‖ ≤ C₁ * δ * A := rankh u A hu x
    have h6 := norm_le_norm_add_norm_sub' (M^[h] u x) (Wfun x * ν u)
    have h7 : D * δ ≤ (1 / 2) ^ h := by
      have := mul_le_mul_of_nonneg_left hδd hD0.le
      rwa [show D * (1 / (2 ^ h * D)) = (1 / 2) ^ h by
        rw [div_pow, one_pow]; field_simp] at this
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h7 hA)
    refine h6.trans ((add_le_add h4 h5).trans (le_of_eq ?_))
    rw [hD]
    ring
  have ker_k : ∀ (k : ℕ) (u : TState G h → ℝ) (A : ℝ), Bdd A u → rowSum l u = 0 →
      Bdd (C₂ ^ k * A) (M^[k] u) ∧ rowSum l (M^[k] u) = 0 := by
    intro k u A hu h0
    induction k with
    | zero => exact ⟨by simpa using hu, h0⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rw [pow_succ', mul_assoc]
        exact Mbd _ _ ih.1
      · rw [hlM _ _ ih.1, ih.2, mul_zero]
  have decay : ∀ (n : ℕ) (u : TState G h → ℝ) (A : ℝ), Bdd A u → rowSum l u = 0 →
      Bdd (E * (1 / 2) ^ n * A) (M^[n] u) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u A hu h0 x
      have hA : 0 ≤ A := (norm_nonneg _).trans (hu x)
      rcases lt_or_ge n h with hn | hn
      · refine ((ker_k n u A hu h0).1 x).trans (mul_le_mul_of_nonneg_right ?_ hA)
        have h1 : C₂ ^ n ≤ max C₂ 1 ^ h :=
          (pow_le_pow_left₀ hC₂.le (le_max_left _ _) n).trans
            (pow_le_pow_right₀ (le_max_right _ _) hn.le)
        have h2 : (1 : ℝ) ≤ 2 ^ h * (1 / 2) ^ n := by
          have : (1 / 2 : ℝ) ^ h ≤ (1 / 2) ^ n :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.le
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by positivity))
          rw [← mul_pow]
          norm_num
        refine h1.trans ?_
        rw [hE, mul_pow, mul_right_comm]
        exact le_mul_of_one_le_left (by positivity) h2
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        have h1 := ih m (by omega) _ _ (ker_h u A hu h0) (ker_k h u A hu h0).2
        rw [← Function.iterate_add_apply] at h1
        refine (h1 x).trans (le_of_eq ?_)
        rw [pow_add]
        ring
  -- the splitting of `f`
  set c : ℝ := rowSum l f with hc
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  have cbd : |c| ≤ (4 * C₂ + C₀) * B := by
    have h1 := hln f B hf
    have h2 : |ν f / ν Wfun| ≤ 4 * C₂ * B := by
      have hνW0 : (0 : ℝ) < ν Wfun := lt_of_lt_of_le (by norm_num) νW
      rw [abs_div, abs_of_pos hνW0, div_le_iff₀ hνW0]
      refine (νbd f B hf).trans ?_
      have := mul_le_mul_of_nonneg_left νW (show 0 ≤ 4 * C₂ * B by positivity)
      linarith
    have h3 : C₀ * δ * B ≤ C₀ * B := by
      have := mul_le_mul_of_nonneg_left hδb (show 0 ≤ C₀ * B by positivity)
      linarith
    have h4 := abs_sub_abs_le_abs_sub c (ν f / ν Wfun)
    change |c - ν f / ν Wfun| ≤ C₀ * δ * B at h1
    linarith
  set g : TState G h → ℝ := fun x => -c * V x + f x with hg
  have gbd : Bdd (K * B) g := by
    intro x
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg]
    have h1 := mul_le_mul cbd (Vbd x) (norm_nonneg _) (by positivity)
    rw [← Real.norm_eq_abs] at h1
    have h2 := hf x
    rw [hK]
    linarith
  have g0 : rowSum l g = 0 := by
    have e : (fun x => l x * g x) = fun x => -c * (l x * V x) + l x * f x := by
      funext x
      simp only [hg]
      ring
    unfold rowSum
    rw [e, ((lsum V _ Vbd).mul_left _).tsum_add (lsum f B hf), tsum_mul_left]
    change -c * rowSum l V + rowSum l f = 0
    rw [hlV, ← hc]
    ring
  have fbd : ∀ k, ∃ A, Bdd A (M^[k] f) := by
    intro k
    induction k with
    | zero => exact ⟨B, hf⟩
    | succ k ih =>
      obtain ⟨A, hA⟩ := ih
      rw [Function.iterate_succ_apply']
      exact ⟨_, Mbd _ _ hA⟩
  have split : ∀ k, M^[k] g = fun x => -(c * γ ^ k) * V x + M^[k] f x := by
    intro k
    induction k with
    | zero =>
      funext x
      simp [hg]
    | succ k ih =>
      obtain ⟨A, hA⟩ := fbd k
      rw [Function.iterate_succ_apply', ih, Mlin V (M^[k] f) _ A _ Vbd hA]
      funext x
      rw [Function.iterate_succ_apply', show M V x = γ * V x from hVe x]
      ring
  have := decay n g (K * B) gbd g0 t
  rw [split n] at this
  have e : M^[n] f t - γ ^ n * V t * c = -(c * γ ^ n) * V t + M^[n] f t := by ring
  rw [e, ← Real.norm_eq_abs]
  exact this.trans (le_of_eq (by ring))

end StageB
end ArwLongrange
