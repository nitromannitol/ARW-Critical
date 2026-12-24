/-
At real parameters the complex `A_h` is the real one (lines 126 to 129): the complex solution of
`eq:aug` is unique, its real part solves the real system, and every real solution is a complex one.
-/
import LongRange.StageBTree

open MeasureTheory ArwMonotonicity

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

/-! ## Real parameters inside complex ones -/

private lemma visits_ofReal (P : G → ℝ) (s r p : ℝ) (l : List ℕ) (g : (ℕ → TCell G) → ℝ) :
    visits P s (r : ℂ) (p : ℂ) l (fun T => (g T : ℂ))
      = fun t => ((visits P s r p l g t : ℝ) : ℂ) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext t
    simp only [visits]
    rw [ih]
    unfold visit
    split_ifs with hm
    · rw [Complex.ofReal_tsum]
      refine tsum_congr fun x => ?_
      cases hb : lastBit t m (posOf t (m / 2) + x) <;>
        simp [oldSum, emitSum, bern, binw]
    · rfl

private lemma meanOp_ofReal (P : G → ℝ) (s r p : ℝ) (f : TState G h → ℝ) :
    meanOp P s (r : ℂ) (p : ℂ) (fun x => (f x : ℂ))
      = fun t => ((meanOp P s r p f t : ℝ) : ℂ) := by
  funext t
  unfold meanOp
  have e : (fun T : ℕ → TCell G => ∑ j : Fin 2,
        if (j : ℕ) < ((T 1).kids : ℕ) then (f (childState h T j) : ℂ) else 0)
      = fun T => ((∑ j : Fin 2,
        if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0 : ℝ) : ℂ) := by
    funext T
    simp [apply_ite ((↑) : ℝ → ℂ)]
  rw [e, visits_ofReal]

private lemma nu_ofReal (P : G → ℝ) (s r p : ℝ) (f : TState G h → ℝ) :
    nu P s (r : ℂ) (p : ℂ) (fun x => (f x : ℂ)) = ((nu P s r p f : ℝ) : ℂ) := by
  unfold nu rootMean
  simp [oldSum, emitSum, bern, binw, visits_ofReal]

omit [DecidableEq G] in
private lemma Ffun_ofReal (t : TState G h) : (Ffun t : ℂ) = ((Ffun t : ℝ) : ℂ) := by
  simp [Ffun, apply_ite ((↑) : ℝ → ℂ)]

/-- `branchA` is read off a solution which is the only one. -/
lemma branchA_eq_of_unique {𝕜 : Type} [RCLike 𝕜] {P : G → ℝ} {s : ℝ} {r p : 𝕜}
    {V : TState G h → 𝕜} {a : 𝕜} (hsol : IsSol P s r p (fun _ => 0) 1 V a)
    (huniq : ∀ V' a', IsSol P s r p (fun _ => 0) 1 V' a' → V' = V ∧ a' = a) :
    branchA P s r p h = -a := by
  have hex : ∃ Va : (TState G h → 𝕜) × 𝕜, IsSol P s r p (fun _ => 0) 1 Va.1 Va.2 :=
    ⟨(V, a), hsol⟩
  have hA : branchA P s r p h = -hex.choose.2 := by
    unfold branchA; rw [dite_eq_left hex]
  rw [hA, (huniq _ _ hex.choose_spec).2]

/-- **At real parameters the complex `A_h` is the real one**: the complex solution of `eq:aug` is
unique, its real part solves the real system, and every real solution is a complex one. -/
theorem branchA_ofReal (hOp : OperatorPiece) (hSys : SystemPiece) :
    ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ : ℝ, 0 < δ₀ ∧ 0 < ρ ∧
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
        ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 / 16 : ℝ) 1 →
          branchA P (sOf lam) (r : ℂ) (p : ℂ) h = ((branchA P (sOf lam) r p h : ℝ) : ℂ) := by
  intro h hh lam hlam
  obtain ⟨CO, -, HO⟩ := hOp h hh
  obtain ⟨δ₁, ρ₁, CS, hδ₁, hρ₁, -, HS⟩ := hSys h hh lam hlam
  refine ⟨δ₁, min ρ₁ (1 / 64), hδ₁, lt_min hρ₁ (by norm_num), ?_⟩
  intro G _ _ P δ hP hδ r p hr hp
  set s := sOf lam with hsdef
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hsdef]; unfold sOf
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hr' : ‖(r : ℂ) - s‖ ≤ min ρ₁ (1 / 64) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hr
  have hr2 : ‖(r : ℂ)‖ ≤ 2 := by
    have h0 := (abs_le.1 (hr.trans (min_le_right _ _))).1
    have h1 := (abs_le.1 (hr.trans (min_le_right _ _))).2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hpn : ‖(p : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) hp.1)]
    linarith [hp.2]
  have hnear : NearPar lam ρ₁ (r : ℂ) (p : ℂ) :=
    ⟨hr'.trans (min_le_left _ _), p, hp, by simpa using hρ₁.le⟩
  have hzero : Bdd (0 : ℝ) (fun _ : TState G h => (0 : ℂ)) := fun t => by simp
  obtain ⟨V, a, hS, hV, -, huniq⟩ := HS G P δ hP hδ (r : ℂ) p hnear (fun _ => 0) 1 0 hzero
  rw [zero_add, norm_one, mul_one] at hV
  obtain ⟨-, -, HL⟩ := HO G P δ hP s hs (r : ℂ) p hr2 hpn
  set Vr : TState G h → ℝ := fun t => (V t).re with hVr
  set Vi : TState G h → ℝ := fun t => (V t).im with hVi
  have hVrB : Bdd CS (fun t => (Vr t : ℂ)) := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hV t)
  have hViB : Bdd CS (fun t => (Vi t : ℂ)) := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (hV t)
  have hdec : V = fun t => Complex.I * (Vi t : ℂ) + (Vr t : ℂ) := by
    funext t
    rw [add_comm, mul_comm]
    exact (Complex.re_add_im (V t)).symm
  have hlin := (HL _ _ CS hViB hVrB).2.2.2.2 Complex.I
  have hMV : ∀ t, meanOp P s (r : ℂ) p V t
      = Complex.I * ((meanOp P s r p Vi t : ℝ) : ℂ)
        + ((meanOp P s r p Vr t : ℝ) : ℂ) := fun t => by
    conv_lhs => rw [hdec]
    rw [hlin.1 t, meanOp_ofReal, meanOp_ofReal]
  have hνV : nu P s (r : ℂ) p V = Complex.I * ((nu P s r p Vi : ℝ) : ℂ)
      + ((nu P s r p Vr : ℝ) : ℂ) := by
    conv_lhs => rw [hdec]
    rw [hlin.2.1, nu_ofReal, nu_ofReal]
  have hVrS : IsSol P s r p (fun _ => (0 : ℝ)) 1 Vr a.re := by
    refine ⟨⟨CS, fun t => (Complex.abs_re_le_norm _).trans (hV t)⟩, fun t => ?_, ?_⟩
    · have H := congrArg Complex.re (hS.2.1 t)
      rw [hMV, Ffun_ofReal] at H
      simpa [hVr] using H
    · have H := congrArg Complex.re hS.2.2
      rw [hνV] at H
      simpa using H
  have hcast : ∀ (W : TState G h → ℝ) (b : ℝ), IsSol P s r p (fun _ => (0 : ℝ)) 1 W b →
      (fun t => (W t : ℂ)) = V ∧ (b : ℂ) = a := by
    intro W b hW
    obtain ⟨⟨B, hB⟩, heq, hνW⟩ := hW
    refine huniq _ _ ⟨⟨B, fun t => ?_⟩, fun t => ?_, ?_⟩
    · rw [Complex.norm_real]; exact hB t
    · rw [meanOp_ofReal, Ffun_ofReal]
      have H := congrArg ((↑) : ℝ → ℂ) (heq t)
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_zero] at H ⊢
      exact H
    · rw [nu_ofReal, hνW, Complex.ofReal_one]
  have hRuniq : ∀ (W : TState G h → ℝ) (b : ℝ), IsSol P s r p (fun _ => (0 : ℝ)) 1 W b →
      W = Vr ∧ b = a.re := by
    intro W b hW
    obtain ⟨h1, h2⟩ := hcast W b hW
    refine ⟨funext fun t => ?_, ?_⟩
    · simp [hVr, ← congrFun h1 t]
    · rw [← h2, Complex.ofReal_re]
  rw [branchA_eq_of_unique hS huniq, branchA_eq_of_unique hVrS hRuniq, Complex.ofReal_neg,
    (hcast _ _ hVrS).2]

end StageB
end ArwLongrange
