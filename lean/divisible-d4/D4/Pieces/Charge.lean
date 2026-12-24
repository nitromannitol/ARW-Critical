-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The statements for §6.2 (the limit of the finite-set calculation,
l.949-1122).  Each is a `Prop`; none is proved here.
`L` is the age cutoff of eq:collapse; the level of the event `E_x` is `|d|`.
`F_k` is `coarseSigma h k`, not the pinned field.
-/
import D4.PieceDefs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- A family of inputs, one for each age cutoff `L > 0` with `τ(L) ≥ 1`, at `N = τ(L)`:
the process `Ψ^L` of the last `L` units of variance (l.1012-1016).  Only `L → ∞`
matters. -/
def IsAgeFamily {Ω : Type} [MeasurableSpace Ω] (χ : ℝ → ℝ) (P : Measure Ω)
    (Ψ : ℝ → ℝ → Z4 → Ω → ℝ) (Fl : ℝ → Z4 → Ω → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → 1 ≤ tau χ L → IsLatticeInput χ (tau χ L) P (Ψ L) (Fl L)

/-- The coefficients of prop:charge (l.949-962). -/
structure IsCoeff (χ : ℝ → ℝ) (J : ℕ → ℝ → ℝ) (Jlim : ℝ → ℝ) : Prop where
  limit : ∀ M : ℕ, 1 ≤ M → ∀ z : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Ψ : ℝ → ℝ → Z4 → Ω → ℝ) (Fl : ℝ → Z4 → Ω → ℝ),
    IsAgeFamily χ P Ψ Fl → Tendsto (fun L => JML χ M L P (Ψ L) z) atTop (𝓝 (J M z))
  continuous : ∀ M, 1 ≤ M → Continuous (J M)
  monotone : ∀ M, 1 ≤ M → Monotone (J M)
  zero : ∀ M, 1 ≤ M → ∀ z ≤ 0, J M z = 0
  nonneg : ∀ M, 1 ≤ M → ∀ z, 0 ≤ J M z
  double : ∀ M, 1 ≤ M → ∀ z, J (2 * M) z ≤ J M z
  lim_continuous : Continuous Jlim
  lim_monotone : Monotone Jlim
  lim_uniform : ∀ Z : ℝ, TendstoUniformlyOn (fun k => J (2 ^ k)) Jlim atTop (Set.Icc (-Z) Z)

/-- eq:blockmeasure (l.956-961), on a coupling: the convergence in law of the text
follows from it. -/
def ChargeLimit (χ : ℝ → ℝ) (J : ℕ → ℝ → ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ), IsCoupling χ Nk P h Fl X F Xlim →
  ∀ b : ℕ, 1 ≤ b → ∀ D : Ω → Measure E4, IsBarrierMeasure P X b D →
  ∀ M : ℕ, 1 ≤ M → ∀ d : ℝ, ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
    TendstoL1 P (fun j ω => blockPairing (Nk j) M (payoff (Vsc χ (Nk j)) b d (h j) ω) φ)
      (fun ω => Real.exp (2 * d) * J M (b + d) * ∫ x, φ x ∂D ω)

/-! ### Replacing the early parts of neighbouring paths (l.964-1009) -/

/-- C11. The variance of the difference of two paths up to `n - L`, for `L` large
(l.978-980). -/
def C11_replacedVariance : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ M : ℕ, 1 ≤ M →
  ∃ C L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ x : Z4, ∀ y ∈ cubeOf M x, ∀ s ∈ Set.Icc 0 (Vsc χ N - L),
    ∫ ω, (h s y ω - h s x ω) ^ 2 ∂P ≤ C * Real.exp (-2 * L)

/-- C12. The tilt and the chaining (l.981-997), written without the change of
measure. -/
def C12_chaining : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ M : ℕ, 1 ≤ M → ∀ b d ε η : ℝ,
  0 < b → 0 < ε → 0 < η → ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ x : Z4, ∀ y ∈ cubeOf M x,
    let n := Vsc χ N
    N ^ 2 * (P {ω | Below n b h ω x ∧ mlat n - d ≤ h n x ω ∧
      ∃ s ∈ Set.Icc 0 (n - L), ε < |h s y ω - h s x ω|}).toReal ≤ η

/-- C13. eq:collapse (l.968-976, l.999-1009): first `N`, then `L`. -/
def C13_collapse : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ M : ℕ, 1 ≤ M → ∀ b d η : ℝ,
  0 < b → 0 < η → ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl → ∀ x : Z4,
    let n := Vsc χ N
    Integrable (fun ω => charge (cubeOf M x) (payoff n b d h ω) x -
        charge (cubeOf M x) (payoff n b d (colPath n L h x) ω) x) P ∧
    N ^ 2 * ∫ ω, |charge (cubeOf M x) (payoff n b d h ω) x -
        charge (cubeOf M x) (payoff n b d (colPath n L h x) ω) x| ∂P ≤ η

/-! ### The coefficient (l.1011-1084) -/

/-- C14. The last `L` units of variance have the law of `Ψ^L` and are independent
of the earlier fields (l.1012-1016). -/
def C14_lastUnits : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ N L : ℝ, 0 < N → 0 < L →
  L ≤ Vsc χ N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Ψ : ℝ → Z4 → Ω' → ℝ) (Fl' : Z4 → Ω' → ℝ), IsLatticeInput χ (tau χ L) P' Ψ Fl' →
  let n := Vsc χ N
  let last : Ω → Set.Icc (0 : ℝ) L × Z4 → ℝ := fun ω p =>
    h (n - L + p.1) p.2 ω - h (n - L) p.2 ω
  IdentDistrib last (fun ω' (p : Set.Icc (0 : ℝ) L × Z4) => Ψ p.1 p.2 ω') P P' ∧
  IndepFun last (fun ω (q : Set.Icc (0 : ℝ) (n - L) × Z4) => h q.1 q.2 ω) P

/-- C15. `J_{M,L}` and the tagged `J_{x,Q,L}` (eq:scalar, l.1019-1034): the
integrals converge, vanish for `z ≤ 0`, are monotone, and the tags average to
`J_{M,L}`. -/
def C15_scalar : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ M : ℕ, 1 ≤ M → ∀ L : ℝ, 0 < L →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Ψ : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ (tau χ L) P Ψ Fl →
  (∀ x ∈ cube M 0, ∀ z : ℝ, (∀ u : ℝ, Integrable (fun ω => charge (cube M 0)
        (Rpay 2 L u z Ψ ω) x) P) ∧
      IntegrableOn (fun u => (z - u) * Real.exp (-2 * u) *
        ∫ ω, charge (cube M 0) (Rpay 2 L u z Ψ ω) x ∂P) (Set.Iio z)) ∧
  (∀ z ≤ 0, JML χ M L P Ψ z = 0) ∧ Monotone (JML χ M L P Ψ) ∧
  ∀ z, JML χ M L P Ψ z =
    (∑ x ∈ cube M 0, Jint χ (fun H => charge (cube M 0) H x) L P Ψ z) / (M : ℝ) ^ 4

/-- C16. The density of the gap at time `n - L` and the conditional expectation of
the replaced charge (l.1036-1044). -/
def C16_conditionalFormula : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ N L k : ℝ, 0 < N →
  0 < L → 0 ≤ k → k < Vsc χ N - L → ∀ M : ℕ, 1 ≤ M → ∀ b d : ℝ,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Ψ : ℝ → Z4 → Ω' → ℝ) (Fl' : Z4 → Ω' → ℝ), IsLatticeInput χ (tau χ L) P' Ψ Fl' →
  ∀ x : Z4,
    let n := Vsc χ N
    let a := slope n
    let v := n - L - k
    let z := b + d
    let α : Ω → ℝ := fun ω => b + a * k - h k x ω
    P[fun ω => charge (cubeOf M x) (payoff n b d (colPath n L h x) ω) x|coarseSigma h k]
      =ᵐ[P] fun ω => open scoped Classical in
        if ∀ s ∈ Set.Icc 0 k, h s x ω - a * s ≤ b then
          ∫ r in Set.Ioi 0, Real.exp (a * (r - α ω) - a ^ 2 * v / 2) *
            killedDensity v (α ω) r *
            ∫ ω', charge (cubeOf M x) (Rpay a L (z - r) z Ψ ω') x ∂P'
        else 0

/-- C17. The passage from the slope `a` to the slope `2` (l.1061-1064): no atom of
the maxima. -/
def C17_slope : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ L : ℝ, 0 < L → ∀ z r : ℝ, 0 < r →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Ψ : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ (tau χ L) P Ψ Fl →
  ∀ (Q : Finset Z4), ∀ x ∈ Q,
    Tendsto (fun a => ∫ ω, charge Q (Rpay a L (z - r) z Ψ ω) x ∂P) (𝓝 2)
      (𝓝 (∫ ω, charge Q (Rpay 2 L (z - r) z Ψ ω) x ∂P))

/-- C18. eq:conditional (l.1046-1064). -/
def C18_conditional : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ M : ℕ, 1 ≤ M → ∀ b d L k ε : ℝ,
  0 < b → 0 < L → 0 ≤ k → 0 < ε →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Ψ : ℝ → Z4 → Ω' → ℝ) (Fl' : Z4 → Ω' → ℝ), IsLatticeInput χ (tau χ L) P' Ψ Fl' →
  ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl → ∀ x : Z4,
    let n := Vsc χ N
    let a := slope n
    let main : Ω → ℝ := fun ω => open scoped Classical in
      (if ∀ s ∈ Set.Icc 0 k, h s x ω - a * s ≤ b then
        (b + a * k - h k x ω) * Real.exp (2 * h k x ω - 2 * k) else 0) *
      (Real.exp (2 * d) *
        Jint χ (fun H => charge (cube M 0) H fun i => x i % (M : ℤ)) L P' Ψ (b + d))
    Integrable main P ∧
    ∫ ω, |N ^ 2 * (P[fun ω => charge (cubeOf M x) (payoff n b d (colPath n L h x) ω) x|
      coarseSigma h k]) ω - main ω| ∂P ≤ ε

/-- C27. An age family exists for every admissible `χ`: the product of the spaces of
S09.  Without it the limit clause of `IsCoeff` says nothing. -/
def C27_ageFamily : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (Ψ : ℝ → ℝ → Z4 → Ω → ℝ) (Fl : ℝ → Z4 → Ω → ℝ), IsAgeFamily χ P Ψ Fl

/-- C19. eq:meanC (l.1066-1070): existence of `J_M(z)` and the mean of the total
charge. -/
def C19_mean : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ J : ℕ → ℝ → ℝ,
  (∀ M : ℕ, 1 ≤ M → ∀ z : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Ψ : ℝ → ℝ → Z4 → Ω → ℝ) (Fl : ℝ → Z4 → Ω → ℝ),
    IsAgeFamily χ P Ψ Fl → Tendsto (fun L => JML χ M L P (Ψ L) z) atTop (𝓝 (J M z))) ∧
  ∀ M : ℕ, 1 ≤ M → ∀ b d ε : ℝ, 0 < b → 0 < ε → ∀ᶠ N : ℝ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl → ∀ q : Z4,
      |N ^ 2 / (M : ℝ) ^ 4 * ∫ ω, total (cube M q) (payoff (Vsc χ N) b d h ω) ∂P -
        b * Real.exp (2 * d) * J M (b + d)| ≤ ε

/-- C20. The Lipschitz bound in `d`, uniform in `M` and `N` (l.1071-1073). -/
def C20_lipschitz : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ b R : ℝ, 0 < b → 0 < R →
  ∃ C : ℝ, ∀ᶠ N : ℝ in atTop, ∀ M : ℕ, 1 ≤ M →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl → ∀ q : Z4,
  ∀ d ∈ Set.Icc (-R) R, ∀ d' ∈ Set.Icc (-R) R,
    N ^ 2 / (M : ℝ) ^ 4 * |∫ ω, total (cube M q) (payoff (Vsc χ N) b d h ω) ∂P -
      ∫ ω, total (cube M q) (payoff (Vsc χ N) b d' h ω) ∂P| ≤ C * |d - d'|

/-- C21. The properties of `J_M` and the dyadic limit `J` (l.1071-1076). -/
def C21_coefficients : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ J Jlim, IsCoeff χ J Jlim

/-- C23. The conditional mean of the block measure converges to the measure at the
scale `k` (l.1086-1099). -/
def C23_coarseLimit : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ), IsCoupling χ Nk P h Fl X F Xlim →
  ∀ b : ℕ, 1 ≤ b → ∀ M : ℕ, 1 ≤ M → ∀ d : ℝ, ∀ φ : E4 → ℝ, Continuous φ →
    HasCompactSupport φ → ∀ k : ℕ,
    TendstoL1 P (fun j => P[fun ω => blockPairing (Nk j) M
        (payoff (Vsc χ (Nk j)) b d (h j) ω) φ|coarseSigma (h j) k])
      (fun ω => Real.exp (2 * d) * J M (b + d) * ∫ x, φ x ∂approxMeasure X b k ω)

/-- C24. Increments after time `k` at sites farther apart than `R τ(n - k)` are
independent of each other and of the earlier fields (l.1101-1102). -/
def C24_farCubes : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ R : ℝ, 0 < R ∧
  ∀ N k : ℝ, 0 < N → 0 ≤ k → k ≤ Vsc χ N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ Q1 Q2 : Finset Z4, (∀ x ∈ Q1, ∀ y ∈ Q2, R * tau χ (Vsc χ N - k) < ‖toE x - toE y‖) →
    let incr : (Q : Finset Z4) → Ω → Set.Icc k (Vsc χ N) × Q → ℝ := fun _ ω p =>
      h p.1 p.2 ω - h k p.2 ω
    IndepFun (incr Q1) (incr Q2) P ∧
    IndepFun (fun ω => (incr Q1 ω, incr Q2 ω))
      (fun ω (q : Set.Icc (0 : ℝ) k × Z4) => h q.1 q.2 ω) P

/-- C25. The error of the conditional mean (l.1103-1109). -/
def C25_variance : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ M : ℕ, 1 ≤ M → ∀ b d : ℝ, 0 < b →
  ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
  ∃ C : ℝ, ∀ k : ℕ, ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
    let Lam : Ω → ℝ := fun ω => blockPairing N M (payoff (Vsc χ N) b d h ω) φ
    MemLp Lam 2 P ∧
    ∫ ω, (Lam ω - (P[Lam|coarseSigma h k]) ω) ^ 2 ∂P ≤ C * Real.exp (-2 * (k : ℝ))

/-- C26. The assembly (l.1109-1121). -/
def C26_chargeLimit : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  ChargeLimit χ J

end D4
