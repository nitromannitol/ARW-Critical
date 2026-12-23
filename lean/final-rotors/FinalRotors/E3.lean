/-
The trial potential lemma, ending in `TrialExists` of D4.lean: seven statements as `def ... : Prop`
and the proof that they give it.

  statement     uses
  e3_contract   nothing
  e3_lip        nothing
  e3_abstract   e3_contract, e3_lip
  e3_sup        nothing
  e3_rowS       e3_abstract, e3_sup, weightUpper, weightMeans   (first row)
  e3_rowP       the same                                        (second row)
  e3_rowM       the same                                        (third row)

`e3_sup` has finite sums only. The clause `tails` of `THyp` is `sum_Z2` (first two rows; in the second at the
point `y - (1+i)/2`) and `sum_Ref` (third row) of WtailSums.lean.

The main part of the proof does not depend on the row. It is stated once, for data `TData` with the hypotheses
`THyp`, and applied three times.

The rows. In all three `B h = β h̄` with `‖β‖ = ε`, which is symmetric as a real matrix, and the normalised
position is `R p / q` with `‖R‖ = 1`:
  dual vertices `H_k`           `R = i`,  `β = i μ`   (`B = -MJ`)
  vertices `P_ℓ`                `R = 1`,  `β = μ`     (`B = M`)
  vertices and midpoints `V`    `R = 1`,  `β = μ`
`B` is nearly diagonal if `|β.im| ≤ σ² ε`. The phase at a point `v` is `z + β conj (R v / q)`.
-/
import FinalRotors.E2b

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory

/-- The data of one row: positions, their points, indices, the two unit changes of an index, the ramp index
`t`, the index `tw` of the tails, the periodic parts `U` and the weights `w y a` at the phase `y`. -/
structure TData (Pos A : Type) where
  pt : Pos → ℂ
  nxt : Fin 2 → A → A
  t : A → ℂ
  tw : A → ℂ
  U : A → Pos → ℝ
  w : ℂ → A → ℝ

/-- What the proof of the trial potential lemma uses. `Cw` is the constant of the weight tail bounds, `Ct` of the
sums of the tails, `Cu` of
the growth of `U` in the index, `CU` of the sup norm of `U`. -/
structure THyp {Pos A : Type} (d : TData Pos A) (Cw Ct Cu CU σ : ℝ) (s : Scale) (qc β z R : ℂ) : Prop where
  Rn : ‖R‖ = 1
  q5 : 5 ≤ ‖qc‖
  qσ : (σ ^ 3)⁻¹ ≤ ‖qc‖
  eps_lo : σ ^ 3 ≤ ‖β‖
  eps_hi : ‖β‖ ≤ 2 * σ ^ 3
  nxt_inj : ∀ j, Function.Injective (d.nxt j)
  t_nxt : ∀ j a, d.t (d.nxt j a) = d.t a + toC (unitStep j)
  tw_nxt : ∀ j a, d.tw (d.nxt j a) = d.tw a + toC (unitStep j)
  near : ∀ a, ‖d.t a - d.tw a‖ ≤ 2
  tails : ∀ γ, Allowed s γ → ∀ y, Summable (fun a => Wtail γ y (d.tw a) * (1 + ‖d.tw a - y‖) ^ 2) ∧
    ∑' a, Wtail γ y (d.tw a) * (1 + ‖d.tw a - y‖) ^ 2 ≤ Ct
  w_nonneg : ∀ y a, 0 ≤ d.w y a
  w_sum : ∀ y, HasSum (d.w y) 1
  w_diff : ∀ y a, DifferentiableAt ℝ (fun v => d.w v a) y
  w_tail : ∀ γ, Allowed s γ → ∀ y a,
    d.w y a + sval σ s * ‖fderiv ℝ (fun v => d.w v a) y‖ ≤ Cw * Wtail γ y (d.tw a)
  U_lip : ∀ a a' p, |d.U a p - d.U a' p| ≤ Cu * (1 + ‖d.tw a - d.tw a'‖)
  U_sup : ∀ a p, |d.U a p| ≤ CU * ‖qc‖ ^ 2
  /-- Either `𝒮` vanishes, or `B` is nearly diagonal and `𝒮` splits into separate periodic components with
mean zero. -/
  S : (∀ y, HasSum (fun a => (d.w y a : ℂ) * (d.t a - y)) 0) ∨
    (|β.im| ≤ σ ^ 2 * ‖β‖ ∧ ∃ φ₁ φ₂ : ℝ → ℝ, Continuous φ₁ ∧ Continuous φ₂ ∧
      Function.Periodic φ₁ 1 ∧ Function.Periodic φ₂ 1 ∧
      (∫ u in (0 : ℝ)..1, φ₁ u) = 0 ∧ (∫ u in (0 : ℝ)..1, φ₂ u) = 0 ∧
      (∀ u, |φ₁ u| ≤ 1) ∧ (∀ u, |φ₂ u| ≤ 1) ∧
      ∀ y, HasSum (fun a => (d.w y a : ℂ) * (d.t a - y)) ((φ₁ y.re : ℂ) + (φ₂ y.im : ℂ) * I))

namespace TData

variable {Pos A : Type} (d : TData Pos A) (qc β z R : ℂ)

/-- `B_a(p)`, as a point of the plane. -/
noncomputable def Bc (a : A) (p : Pos) : ℂ :=
  ((d.U (d.nxt 0 a) p - d.U a p : ℝ) : ℂ) + ((d.U (d.nxt 1 a) p - d.U a p : ℝ) : ℂ) * I

/-- `y = ζ_p - B X`. -/
noncomputable def yv (p : Pos) (X : ℂ) : ℂ :=
  z + β * (starRingEnd ℂ) (R * d.pt p / qc) - β * (starRingEnd ℂ) X

/-- The right side of the equation for `X`. -/
noncomputable def Phi (p : Pos) (X : ℂ) : ℂ := -∑' a, (d.w (d.yv qc β z R p X) a : ℂ) * d.Bc a p

/-- `𝓕(p, X)`. `X · B X = Re (X · conj (β X̄))`. -/
noncomputable def Fc (G : ℂ → ℝ) (p : Pos) (X : ℂ) : ℝ :=
  (∑' a, d.w (d.yv qc β z R p X) a *
      (d.U a p + ((d.t a - d.yv qc β z R p X) * (starRingEnd ℂ) X).re))
    + G (d.yv qc β z R p X) - (X * (starRingEnd ℂ) (β * (starRingEnd ℂ) X)).re / 2

end TData

/-- The equation for `X` has a bounded solution, and the contraction gives the distance of any
`Y` from it. -/
def e3_contract : Prop :=
  ∀ Cw Ct Cu CU : ℝ, ∃ C σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
    ∀ (Pos A : Type) (d : TData Pos A) (s : Scale) (qc β z R : ℂ), THyp d Cw Ct Cu CU σ s qc β z R →
      ∃ X : Pos → ℂ, (∀ p, X p = d.Phi qc β z R p (X p)) ∧ (∀ p, ‖X p‖ ≤ C) ∧
        ∀ p Y, ‖Y - X p‖ ≤ 2 * ‖Y - d.Phi qc β z R p Y‖

/-- The primitive `G` and the bound `≲ σ²` for the derivative of `𝓕` in `X`, on every bounded
set of `X`. -/
def e3_lip : Prop :=
  ∀ Cw Ct Cu CU K : ℝ, ∃ C σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
    ∀ (Pos A : Type) (d : TData Pos A) (s : Scale) (qc β z R : ℂ), THyp d Cw Ct Cu CU σ s qc β z R →
      ∃ G : ℂ → ℝ, (∀ y, |G y| ≤ C / ‖β‖) ∧
        ∀ p X Y, ‖X‖ ≤ K → ‖Y‖ ≤ K →
          |d.Fc qc β z R G p Y - d.Fc qc β z R G p X| ≤ C * σ ^ 2 * ‖Y - X‖

/-- The trial potential lemma for one row. -/
def e3_abstract : Prop :=
  ∀ Cw Ct Cu CU : ℝ, ∃ C σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
    ∀ (Pos A : Type) (d : TData Pos A) (s : Scale) (qc β z R : ℂ), THyp d Cw Ct Cu CU σ s qc β z R →
      ∃ F : Pos → ℝ, (∀ p, |F p| ≤ C * ‖qc‖ ^ 2) ∧
        ∀ xc : ℂ, TrialEst σ C (‖β‖ / ‖qc‖ ^ 2) s d.pt xc (fun p p' => R * (d.pt p' - d.pt p) / qc) F d.U
          d.t d.tw (d.w (z + β * (starRingEnd ℂ) (R * xc / qc))) (z + β * (starRingEnd ℂ) (R * xc / qc))

/-- The periodic parts are `O(Q²)`, for every index; no covariance is used. -/
def e3_sup : Prop :=
  ∃ CU : ℝ, ∀ (q m : Z2), 5 ≤ ‖toC q‖ → ∀ (T : TorusFields q m) (R : RotorFields T),
    (∀ k H, IsStream q (T.E0 k) H → ∀ f, |H f| ≤ CU * ‖toC q‖ ^ 2) ∧
    (∀ ℓ P, IsPot q (T.al0 ℓ) P → ∀ x, |P x| ≤ CU * ‖toC q‖ ^ 2) ∧
    (∀ k ℓ, Compatible k ℓ → ∀ U : MidPos → ℝ, IsMid T R k ℓ U → ∀ p, |U p| ≤ CU * ‖toC q‖ ^ 2)

/-! ### The three rows -/

/-- The order of the constants of `TrialExists`, for one row. -/
def TrialRow (c0 Cu : ℝ)
    (Goal : ℝ → ℝ → ℝ → Scale → Bool → ℂ → ℂ → (q m : Z2) → TorusFields q m → Prop) : Prop :=
  ∃ C : ℝ, ∀ Cst : ℝ, 0 ≤ Cst → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∃ Q₀ : ℝ,
    ∀ (one : Bool) (lam : ℂ) (q m : Z2), Approx one σ c0 lam q m → Q₀ ≤ ‖toC q‖ →
    ∀ (T : TorusFields q m) (R : RotorFields T), UniformRefs Cu T R → ∀ (s : Scale) (θ : ℂ),
      Goal C Cst σ s one lam θ q m T

/-- The first row: the potential on the dual vertices `f + (1+i)/2`. -/
def e3_rowS : Prop :=
  ∀ c0 Cu : ℝ, 0 < c0 → TrialRow c0 Cu fun C Cst σ s one lam θ q m T =>
    ∃ Fs : Z2 → ℝ, (∀ p, |Fs p| ≤ C * ‖toC q‖ ^ 2) ∧
      ∀ H : Z2 → Z2 → ℝ, (∀ k, IsStream q (T.E0 k) (H k)) → ∀ x : Z2,
        TrialEst σ C (epsOf lam q m / NN q) s (fun p => toC p + hhalf) (toC x)
          (fun p p' => I * (toC p' - toC p) / toC q) Fs H toC toC
          (fun k => ∑' ℓ, wt_a Cst σ s one (zetaAt T lam θ x) k ℓ) (zetaAt T lam θ x)

/-- The second row: the potential on the vertices. -/
def e3_rowP : Prop :=
  ∀ c0 Cu : ℝ, 0 < c0 → TrialRow c0 Cu fun C Cst σ s one lam θ q m T =>
    ∃ Fp : Z2 → ℝ, (∀ p, |Fp p| ≤ C * ‖toC q‖ ^ 2) ∧
      ∀ P : Z2 → Z2 → ℝ, (∀ ℓ, IsPot q (T.al0 ℓ) (P ℓ)) → ∀ x : Z2,
        TrialEst σ C (epsOf lam q m / NN q) s toC (toC x)
          (fun p p' => (toC p' - toC p) / toC q) Fp P (fun ℓ => toC ℓ + hhalf) (fun ℓ => toC ℓ + hhalf)
          (fun ℓ => ∑' k, wt_a Cst σ s one (zetaAt T lam θ x) k ℓ) (zetaAt T lam θ x)

/-- The third row: the potential on vertices and midpoints. -/
def e3_rowM : Prop :=
  ∀ c0 Cu : ℝ, 0 < c0 → TrialRow c0 Cu fun C Cst σ s one lam θ q m T =>
    ∀ R : RotorFields T, UniformRefs Cu T R →
    ∃ Fm : MidPos → ℝ, (∀ p, |Fm p| ≤ C * ‖toC q‖ ^ 2) ∧
      ∀ U : {a : Z2 × Z2 // Compatible a.1 a.2} → MidPos → ℝ, (∀ a, IsMid T R a.1.1 a.1.2 (U a)) → ∀ x : Z2,
        TrialEst σ C (epsOf lam q m / NN q) s (fun p => toC p.1 / 2) (toC x)
          (fun p p' => (toC p'.1 - toC p.1) / (2 * toC q)) Fm U (fun a => toC a.1.2 + hhalf)
          (fun a => toC a.1.1) (fun a => wt_a Cst σ s one (zetaAt T lam θ x) a.1.1 a.1.2) (zetaAt T lam θ x)

/-! ### The composition -/

namespace E3

theorem mono {Pos A : Type} {σ C C' err : ℝ} {s : Scale} {pt : Pos → ℂ} {xc : ℂ} {h : Pos → Pos → ℂ}
    {F : Pos → ℝ} {U : A → Pos → ℝ} {t tw : A → ℂ} {w : A → ℝ} {ζ : ℂ}
    (H : TrialEst σ C err s pt xc h F U t tw w ζ) (hC : C ≤ C') (herr : 0 ≤ err) :
    TrialEst σ C' err s pt xc h F U t tw w ζ := by
  intro p p' hp hp' z0 γ hγ
  refine (H p p' hp hp' z0 γ hγ).trans (mul_le_mul_of_nonneg_right hC (add_nonneg ?_ herr))
  exact mul_nonneg (sq_nonneg _) (tsum_nonneg fun a => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))

end E3

theorem trialExists_of (hc : e3_contract) (hl : e3_lip) (ha : e3_contract → e3_lip → e3_abstract)
    (hs : e3_sup) (hw : weightUpper) (hm : weightMeans)
    (h1 : e3_abstract → e3_sup → weightUpper → weightMeans → e3_rowS)
    (h2 : e3_abstract → e3_sup → weightUpper → weightMeans → e3_rowP)
    (h3 : e3_abstract → e3_sup → weightUpper → weightMeans → e3_rowM) :
    ∀ c0 Cu : ℝ, 0 < c0 → TrialExists c0 Cu := by
  intro c0 Cu hc0
  have ha' := ha hc hl
  obtain ⟨C1, k1⟩ := h1 ha' hs hw hm c0 Cu hc0
  obtain ⟨C2, k2⟩ := h2 ha' hs hw hm c0 Cu hc0
  obtain ⟨C3, k3⟩ := h3 ha' hs hw hm c0 Cu hc0
  refine ⟨max C1 (max C2 C3), fun Cst hCst => ?_⟩
  obtain ⟨σ1, p1, k1⟩ := k1 Cst hCst
  obtain ⟨σ2, p2, k2⟩ := k2 Cst hCst
  obtain ⟨σ3, p3, k3⟩ := k3 Cst hCst
  refine ⟨min σ1 (min σ2 σ3), lt_min p1 (lt_min p2 p3), fun σ hσ hle => ?_⟩
  obtain ⟨Q1, k1⟩ := k1 σ hσ (hle.trans (min_le_left _ _))
  obtain ⟨Q2, k2⟩ := k2 σ hσ (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Q3, k3⟩ := k3 σ hσ (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨max Q1 (max Q2 Q3), fun one lam q m hA hQ T R hR s θ => ?_⟩
  obtain ⟨Fs, bs, es⟩ := k1 one lam q m hA ((le_max_left _ _).trans hQ) T R hR s θ
  obtain ⟨Fp, bp, ep⟩ := k2 one lam q m hA (((le_max_left _ _).trans (le_max_right _ _)).trans hQ) T R hR s θ
  obtain ⟨Fm, bm, em⟩ :=
    k3 one lam q m hA (((le_max_right _ _).trans (le_max_right _ _)).trans hQ) T R hR s θ R hR
  have l1 : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
  have l2 : C2 ≤ max C1 (max C2 C3) := (le_max_left _ _).trans (le_max_right _ _)
  have l3 : C3 ≤ max C1 (max C2 C3) := (le_max_right _ _).trans (le_max_right _ _)
  have herr : 0 ≤ epsOf lam q m / NN q := div_nonneg (norm_nonneg _) (Complex.normSq_nonneg _)
  have hQ2 : (0 : ℝ) ≤ ‖toC q‖ ^ 2 := sq_nonneg _
  exact ⟨{
    Fs := Fs
    Fp := Fp
    Fm := Fm
    Fs_bound := fun p => (bs p).trans (mul_le_mul_of_nonneg_right l1 hQ2)
    Fp_bound := fun p => (bp p).trans (mul_le_mul_of_nonneg_right l2 hQ2)
    Fm_bound := fun p => (bm p).trans (mul_le_mul_of_nonneg_right l3 hQ2)
    est_s := fun H hH x => E3.mono (es H hH x) l1 herr
    est_p := fun P hP x => E3.mono (ep P hP x) l2 herr
    est_m := fun U hU x => E3.mono (em U hU x) l3 herr }⟩

end FinalRotors
