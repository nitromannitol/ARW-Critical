/-
The eigenvalue of `M` near `1` and its nonnegative eigenvector near `W` (line 132), from the bounds
on the operators and the rank identities. The eigenvector is near `W`, so it is nonnegative where
`W` is at least `1`; where `W = 0` it vanishes since `M ^ h` does.
-/
import LongRange.Tree.EigenTools
import LongRange.Tree.RealOps

open ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

/-- The real operators `M` and `ν` on bounded functions of states. -/
lemma real_ops {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} (P : G → ℝ) (s r p C₁ : ℝ)
    (hC₁ : 0 ≤ C₁)
    (hOp : ∀ (f g : TState G h → ℂ) (B : ℝ), Bdd B f → Bdd B g →
      (∀ t, ‖meanOp P s (r : ℂ) (p : ℂ) f t‖ ≤ C₁ * B) ∧ ‖nu P s (r : ℂ) (p : ℂ) f‖ ≤ C₁ * B ∧
      ∀ c : ℂ,
        (∀ t, meanOp P s (r : ℂ) (p : ℂ) (fun x => c * f x + g x) t
          = c * meanOp P s (r : ℂ) (p : ℂ) f t + meanOp P s (r : ℂ) (p : ℂ) g t) ∧
        nu P s (r : ℂ) (p : ℂ) (fun x => c * f x + g x)
          = c * nu P s (r : ℂ) (p : ℂ) f + nu P s (r : ℂ) (p : ℂ) g) :
    ∃ (M : lp (fun _ : TState G h => ℝ) ∞ →L[ℝ] lp (fun _ : TState G h => ℝ) ∞)
      (N : lp (fun _ : TState G h => ℝ) ∞ →L[ℝ] ℝ),
      (∀ f t, M f t = meanOp P s r p f t) ∧ (∀ f, N f = nu P s r p f) ∧ ‖N‖ ≤ C₁ := by
  have hb : ∀ f : lp (fun _ : TState G h => ℝ) ∞, Bdd ‖f‖ (fun x => ((f x : ℝ) : ℂ)) := by
    intro f t
    rw [Complex.norm_real]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero f t
  have hmax : ∀ f g : lp (fun _ : TState G h => ℝ) ∞,
      Bdd (max ‖f‖ ‖g‖) (fun x => ((f x : ℝ) : ℂ)) ∧
      Bdd (max ‖f‖ ‖g‖) (fun x => ((g x : ℝ) : ℂ)) := fun f g =>
    ⟨fun t => (hb f t).trans (le_max_left _ _), fun t => (hb g t).trans (le_max_right _ _)⟩
  have hbd : ∀ (f : lp (fun _ : TState G h => ℝ) ∞) t,
      ‖meanOp P s r p (fun x => f x) t‖ ≤ C₁ * ‖f‖ := by
    intro f t
    have := (hOp _ _ _ (hb f) (hb f)).1 t
    rwa [meanOp_cast, Complex.norm_real] at this
  have hmem : ∀ f : lp (fun _ : TState G h => ℝ) ∞,
      Memℓp (meanOp P s r p (fun x => f x)) ∞ := by
    intro f
    refine memℓp_infty ⟨C₁ * ‖f‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hbd f t
  have hlin : ∀ (c : ℝ) (f g : lp (fun _ : TState G h => ℝ) ∞),
      (∀ t, meanOp P s r p (fun x => c * f x + g x) t
        = c * meanOp P s r p (fun x => f x) t + meanOp P s r p (fun x => g x) t) ∧
      nu P s r p (fun x => c * f x + g x)
        = c * nu P s r p (fun x => f x) + nu P s r p (fun x => g x) := by
    intro c f g
    have := (hOp _ _ _ (hmax f g).1 (hmax f g).2).2.2 (c : ℂ)
    have e : (fun x => (c : ℂ) * ((f x : ℝ) : ℂ) + ((g x : ℝ) : ℂ))
        = fun x => (((c * f x + g x : ℝ)) : ℂ) := by
      funext x
      push_cast
      rfl
    rw [e] at this
    simp only [meanOp_cast, nu_cast] at this
    exact ⟨fun t => by exact_mod_cast this.1 t, by exact_mod_cast this.2⟩
  have hadd : ∀ f g : lp (fun _ : TState G h => ℝ) ∞,
      (∀ t, meanOp P s r p (fun x => (f + g) x) t
        = meanOp P s r p (fun x => f x) t + meanOp P s r p (fun x => g x) t) ∧
      nu P s r p (fun x => (f + g) x)
        = nu P s r p (fun x => f x) + nu P s r p (fun x => g x) := by
    intro f g
    have e : (fun x => (f + g) x) = fun x => 1 * f x + g x := by
      funext x
      rw [one_mul]
      rfl
    rw [e]
    simpa only [one_mul] using hlin 1 f g
  have hzero : (∀ t, meanOp P s r p (fun x => (0 : lp (fun _ : TState G h => ℝ) ∞) x) t = 0) ∧
      nu P s r p (fun x => (0 : lp (fun _ : TState G h => ℝ) ∞) x) = 0 := by
    have h1 := hadd 0 0
    rw [add_zero] at h1
    exact ⟨fun t => by have := h1.1 t; linarith, by have := h1.2; linarith⟩
  have hsmul : ∀ (c : ℝ) (f : lp (fun _ : TState G h => ℝ) ∞),
      (∀ t, meanOp P s r p (fun x => (c • f) x) t = c * meanOp P s r p (fun x => f x) t) ∧
      nu P s r p (fun x => (c • f) x) = c * nu P s r p (fun x => f x) := by
    intro c f
    have e : (fun x => (c • f) x)
        = fun x => c * f x + (0 : lp (fun _ : TState G h => ℝ) ∞) x := by
      funext x
      change c * f x = c * f x + 0
      rw [add_zero]
    rw [e]
    have h1 := hlin c f 0
    refine ⟨fun t => ?_, ?_⟩
    · rw [h1.1 t, hzero.1 t, add_zero]
    · rw [h1.2, hzero.2, add_zero]
  let Ml : lp (fun _ : TState G h => ℝ) ∞ →ₗ[ℝ] lp (fun _ : TState G h => ℝ) ∞ :=
    { toFun := fun f => ⟨meanOp P s r p (fun x => f x), hmem f⟩
      map_add' := fun f g => by
        refine lp.ext (funext fun t => ?_)
        exact (hadd f g).1 t
      map_smul' := fun c f => by
        refine lp.ext (funext fun t => ?_)
        exact (hsmul c f).1 t }
  let Nl : lp (fun _ : TState G h => ℝ) ∞ →ₗ[ℝ] ℝ :=
    { toFun := fun f => nu P s r p (fun x => f x)
      map_add' := fun f g => (hadd f g).2
      map_smul' := fun c f => (hsmul c f).2 }
  have hN : ∀ f, ‖Nl f‖ ≤ C₁ * ‖f‖ := by
    intro f
    have := (hOp _ _ _ (hb f) (hb f)).2.1
    rw [nu_cast, Complex.norm_real] at this
    exact this
  have hM : ∀ f, ‖Ml f‖ ≤ C₁ * ‖f‖ := fun f =>
    lp.norm_le_of_forall_le (mul_nonneg hC₁ (norm_nonneg _)) (hbd f)
  refine ⟨Ml.mkContinuous C₁ hM, Nl.mkContinuous C₁ hN, fun f t => rfl, fun f => rfl,
    LinearMap.mkContinuous_norm_le _ hC₁ _⟩

theorem ColumnPiece_of (hOp : OperatorPiece) : ColumnPiece := by
  intro hRank h hh lam hlam
  obtain ⟨C₁, hC₁, hOp⟩ := hOp h hh
  obtain ⟨δR, ρR, C₂, hδR, hρR, hC₂, hRank⟩ := hRank h hh lam hlam
  set K : ℝ := max (max 1 C₁) (2 ^ h * 2) with hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKC : C₁ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  obtain ⟨ε₀, hε₀, h4K, heig⟩ := eigen_of_rank K hK1 h
  have hs0 : 0 ≤ sOf lam := by
    unfold sOf
    positivity
  have hs1 : sOf lam ≤ 1 := by
    unfold sOf
    rw [div_le_one (by linarith)]
    linarith
  set ρ : ℝ := min (min ρR (ε₀ / 2)) (1 / 16) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρR (by positivity)) (by norm_num)
  have hρR' : ρ ≤ ρR := (min_le_left _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ16 : ρ ≤ 1 / 16 := min_le_right _ _
  refine ⟨min δR (ε₀ / C₂), ρ, 4 * K * C₂, lt_min hδR (by positivity), hρ0, by positivity, ?_⟩
  intro G _ _ P δ hP hδ r p hr hp
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have hδR' : δ ≤ δR := hδ.trans (min_le_left _ _)
  set ε : ℝ := C₂ * δ with hε
  have hε0 : 0 ≤ ε := mul_nonneg hC₂.le hδ0
  have hεε : ε ≤ ε₀ := by
    have := mul_le_mul_of_nonneg_left (hδ.trans (min_le_right _ _)) hC₂.le
    rwa [mul_div_cancel₀ _ hC₂.ne'] at this
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have hp1 : p ≤ 1 := hp.2
  have hr2 : ‖(r : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := abs_le.1 hr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hp2 : ‖(p : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hp0]
    linarith
  have hnear : NearPar lam ρR (r : ℂ) (p : ℂ) := by
    refine ⟨?_, p, ⟨by linarith [hp.1], hp1⟩, by simpa using hρR.le⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hr.trans hρR'
  have hbb : |bOf lam r p - 1| ≤ ε₀ := by
    have e : bOf lam r p - 1 = p * (r - sOf lam) + (p - 1) := by
      simp [bOf, uOf]
      ring
    have h1 : |p * (r - sOf lam)| ≤ ρ := by
      rw [abs_mul, abs_of_nonneg hp0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans hr
    have h2 : |p - 1| ≤ ρ := abs_le.2 ⟨by linarith [hp.1], by linarith⟩
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have hR := hRank G P δ hP hδR' (r : ℂ) (p : ℂ) hnear
  obtain ⟨M, N, hM, hN, hNn⟩ := real_ops (h := h) P (sOf lam) r p C₁ hC₁.le (fun f g B hf hg => by
    have := (hOp G P δ hP (sOf lam) ⟨hs0, hs1⟩ r p hr2 hp2).2.2 f g B hf hg
    exact ⟨this.1, this.2.1, fun c => ⟨(this.2.2.2.2 c).1, (this.2.2.2.2 c).2.1⟩⟩)
  have hWle : ∀ t : TState G h, ‖(Wfun t : ℝ)‖ ≤ 2 ^ h * 2 := by
    intro t
    rw [Wfun, Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast frontier_le_two_pow t
  have hWmem : Memℓp (fun t : TState G h => (Wfun t : ℝ)) ∞ := by
    refine memℓp_infty ⟨2 ^ h * 2, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hWle t
  set W : lp (fun _ : TState G h => ℝ) ∞ := ⟨_, hWmem⟩ with hW
  have hWn : ‖W‖ ≤ K :=
    (lp.norm_le_of_forall_le (by positivity) hWle).trans (le_max_right _ _)
  have hpow : ∀ (n : ℕ) f, ⇑((M ^ n) f) = (meanOp P (sOf lam) r p)^[n] ⇑f := by
    intro n
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f
      rw [pow_succ, Function.iterate_succ_apply]
      change ⇑((M ^ n) (M f)) = _
      rw [ih]
      congr 1
      exact funext (hM f)
  have hbdd : ∀ f : lp (fun _ : TState G h => ℝ) ∞, Bdd ‖f‖ (fun x => ((f x : ℝ) : ℂ)) := by
    intro f t
    rw [Complex.norm_real]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero f t
  have hrank1 : ‖M ^ h - N.smulRight W‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε0 fun f => ?_
    refine lp.norm_le_of_forall_le (mul_nonneg hε0 (norm_nonneg _)) fun t => ?_
    have h1 := (hR.1 _ _ (hbdd f)).1 t
    rw [iterate_meanOp_cast, nu_cast, Wfun_cast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real] at h1
    have e : ((M ^ h - N.smulRight W) f) t
        = (meanOp P (sOf lam) r p)^[h] (fun x => f x) t - Wfun t * nu P (sOf lam) r p (fun x => f x) := by
      change (M ^ h) f t - N f * Wfun t = _
      rw [hpow, hN, mul_comm]
    rw [e]
    exact h1
  have hrank2 : ∀ f, |N (M f) - bOf lam r p * N f| ≤ ε * ‖f‖ := by
    intro f
    have h1 := (hR.1 _ _ (hbdd f)).2
    rw [meanOp_cast, nu_cast, nu_cast, bOf_cast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real] at h1
    rw [hN, hN, show ⇑(M f) = meanOp P (sOf lam) r p (fun x => f x) from funext (hM f)]
    exact h1
  have hrank3 : |N W - bOf lam r p ^ h| ≤ ε := by
    have h1 := hR.2.2
    have e : (Wfun (G := G) (h := h) : TState G h → ℂ) = fun x => ((Wfun x : ℝ) : ℂ) :=
      funext Wfun_cast
    rw [e, nu_cast, bOf_cast, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real] at h1
    rw [hN]
    exact h1
  obtain ⟨V, γ, μ, hμ, -, hVh, hVM, hVW, hγ⟩ := heig _ M N W (bOf lam r p) ε
    (hNn.trans hKC) hWn hε0 hεε hbb hrank1 hrank2 hrank3
  have hVt : ∀ t, |V t - Wfun t| ≤ 4 * K * ε := by
    intro t
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero (V - W) t
    exact this.trans hVW
  have hC : 4 * K * ε = 4 * K * C₂ * δ := by rw [hε]; ring
  have hzero : ∀ t : TState G h, frontier t = 0 → V t = 0 := by
    intro t ht
    have h1 := congrFun (congrArg (fun x : lp (fun _ : TState G h => ℝ) ∞ => ⇑x) hVh) t
    rw [hpow, iterate_of_frontier_zero P (sOf lam) r p _ hh ht] at h1
    have h2 : μ * V t = 0 := h1.symm
    exact (mul_eq_zero.1 h2).resolve_left (by linarith : (0 : ℝ) < μ).ne'
  refine ⟨γ, fun t => V t, hC ▸ hγ, fun t => ?_, hzero, fun t => hC ▸ hVt t, fun t => ?_⟩
  · rcases Nat.eq_zero_or_pos (frontier t) with ht | ht
    · exact (hzero t ht).ge
    · have h1 : (1 : ℝ) ≤ Wfun t := by
        rw [Wfun]
        exact_mod_cast ht
      have h2 : 4 * K * ε ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hεε (by positivity)).trans h4K
      have := (abs_le.1 (hVt t)).1
      linarith
  · rw [← hM, hVM]
    rfl

end StageB
end ArwLongrange
