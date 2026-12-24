/-
`RankPiece` at real parameters near `r = s` and `p = 1`: `M ^ h = W ν + O(δ)`, and `ν W` stays
away from `0`.
-/
import LongRange.Tree.RealOps

namespace ArwLongrange
namespace StageB

lemma sOf_mem {lam : ℝ} (hlam : 0 < lam) : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sOf
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

lemma rank_real (hRank : RankPiece) (h : ℕ) (hh : 1 ≤ h) (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 →
        (∀ (u : TState G h → ℝ) (A : ℝ), Bdd A u → ∀ x,
          |(meanOp P (sOf lam) r p)^[h] u x - Wfun x * nu P (sOf lam) r p u| ≤ C * δ * A) ∧
        1 / 4 ≤ nu P (sOf lam) r p (Wfun (G := G) (h := h)) := by
  obtain ⟨δ₁, ρ₁, C₁, hδ₁, hρ₁, hC₁, rank⟩ := hRank h hh lam hlam
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set δ₀ : ℝ := min δ₁ (1 / (4 * C₁)) with hδ₀
  set ρ : ℝ := min ρ₁ (1 / (4 * h)) with hρ
  have hρb : ρ ≤ 1 / (4 * h) := min_le_right _ _
  have hρc : ρ ≤ 1 / 4 := hρb.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  refine ⟨δ₀, ρ, C₁, lt_min hδ₁ (by positivity), lt_min hρ₁ (by positivity), hρc, hC₁, ?_⟩
  intro G _ _ P δ hP hδ r p hr hp
  have hδa : δ ≤ δ₁ := hδ.trans (min_le_left _ _)
  have hδc : δ ≤ 1 / (4 * C₁) := hδ.trans (min_le_right _ _)
  have near : NearPar lam ρ₁ (r : ℂ) (p : ℂ) := by
    have hρa : ρ ≤ ρ₁ := min_le_left _ _
    refine ⟨?_, p, ⟨by linarith [hp.1], hp.2⟩, by simpa using hρ₁.le⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hr.trans hρa
  refine ⟨fun u A hu x => ?_, ?_⟩
  · have cbdd : Bdd A (fun x => (u x : ℂ)) := by
      intro x
      rw [Complex.norm_real]
      exact hu x
    have := (((rank G P δ hP hδa r p near).1 _ A cbdd).1) x
    rw [iterate_meanOp_cast, nu_cast, Wfun_cast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real] at this
    exact this
  · have h1 := (rank G P δ hP hδa r p near).2.2
    have e : (Wfun (G := G) (h := h) : TState G h → ℂ)
        = fun x => ((Wfun x : ℝ) : ℂ) := funext fun x => Wfun_cast x
    have eb : bOf lam (r : ℂ) (p : ℂ) = ((bOf lam r p : ℝ) : ℂ) := by simp [bOf]
    rw [e, nu_cast, eb, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h1
    have h2 : C₁ * δ ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hδc hC₁.le
      rwa [show C₁ * (1 / (4 * C₁)) = 1 / 4 by field_simp] at this
    have hs := sOf_mem hlam
    have hb : 1 - 2 * ρ ≤ bOf lam r p := by
      have h3 := (abs_le.1 hr).1
      have h4 : 1 - ρ ≤ uOf lam + r := by
        unfold uOf
        linarith
      have h5 : (1 - ρ) * (1 - ρ) ≤ p * (uOf lam + r) :=
        mul_le_mul hp.1 h4 (by linarith) (by linarith [hp.1])
      have h6 : bOf lam r p = p * (uOf lam + r) := by simp [bOf]
      rw [h6]
      refine le_trans ?_ h5
      nlinarith [sq_nonneg ρ]
    have hbh : 1 / 2 ≤ bOf lam r p ^ h := by
      have h3 : 2 * ρ * h ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right hρb (show (0 : ℝ) ≤ h by positivity)
        rw [show 1 / (4 * (h : ℝ)) * h = 1 / 4 by field_simp] at this
        linarith
      have h4 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * ρ) by linarith) h
      have h5 : (1 + -(2 * ρ)) ^ h ≤ bOf lam r p ^ h :=
        pow_le_pow_left₀ (by linarith) (by linarith) h
      linarith
    have := (abs_le.1 h1).1
    linarith

end StageB
end ArwLongrange
