-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The statements for §8 and the end of the proof (l.1337-1532).  Each is a
`Prop`; none is proved here.
-/
import D4.Pieces.Evolution

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-- A coupling with all the measures `D_b`, `b ≥ 1`. -/
structure CData (χ : ℝ → ℝ) (Nk : ℕ → ℝ) (P : Measure Ω) (h : ℕ → ℝ → Z4 → Ω → ℝ)
    (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ)
    (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4) : Prop where
  coupling : IsCoupling χ Nk P h Fl X F Xlim
  barrier : ∀ b, 1 ≤ b → IsBarrierMeasure P X b (D b)
  good : ∀ᵐ ω ∂P, ∀ b, 1 ≤ b → GoodMeasure (D b ω)
  mono : ∀ᵐ ω ∂P, ∀ b b', 1 ≤ b → b ≤ b' → D b ω ≤ D b' ω

/-- `v_b`, for every `b ≥ 1`, jointly measurable and solving the equation with
`D_b` and the source `g b`. -/
def Sols (P : Measure Ω) (D : ℕ → Ω → Measure E4) (g : ℕ → Ω → E4 → ℝ → ℝ)
    (v : ℕ → Ω → ℝ → E4 → ℝ≥0∞) : Prop :=
  ∀ b, 1 ≤ b → Measurable (fun q : Ω × ℝ × E4 => v b q.1 q.2.1 q.2.2) ∧
    ∀ᵐ ω ∂P, Solves (D b ω) (g b ω) (v b ω)

/-- The unit cube with lower corner `z`. -/
def unitBox (z : E4) : Set E4 := {x | ∀ i, x i ∈ Set.Icc (z i) (z i + 1)}

/-- eq:meanrate (l.1344-1356), for every unit cube with one constant: the values and
the sources `γ_b([0,1] × Q)` (l.1348). -/
def R01_meanRate : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  EvolutionLimit χ Jlim → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4),
    CData χ Nk P h Fl X F Xlim D → ∀ v : ℕ → Ω → ℝ → E4 → ℝ≥0∞,
    Sols P D (fun b _ => cutSource Jlim b 0 fun _ => 0) v →
    ∀ b : ℕ, 1 ≤ b → ∀ z : E4, ∫⁻ ω, (∫⁻ x in unitBox z, v b ω 1 x) ∂P ≤ C ∧
      ∫⁻ ω, (∫⁻ r in Set.Ioo (0 : ℝ) 1, ∫⁻ y in unitBox z,
        srcVal (cutSource Jlim b 0 fun _ => 0) y (v b ω r y) ∂D b ω) ∂P ≤ C

/-- `J(1) > 0` (l.1357-1362). -/
def R02_positive : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  EvolutionLimit χ Jlim → 0 < Jlim 1

/-- The restriction of a finite-energy measure to the points of bounded potential
has a bounded potential everywhere (l.1364-1372). -/
def R03_potential : Prop := ∀ (μ : Measure E4) (Q : Set E4), MeasurableSet Q → ∀ L : ℝ≥0∞,
  let A : Set E4 := {x ∈ Q | ∫⁻ y in Q, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂μ ≤ L}
  ∀ x : E4, ∫⁻ y, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂μ.restrict A ≤ 4 * L

/-- eq:J (l.1340-1387): the coefficient has a positive finite limit. -/
def R04_finite : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  EvolutionLimit χ Jlim → ∃ Jinf : ℝ, 0 < Jinf ∧ Tendsto Jlim atTop (𝓝 Jinf)

/-- The evolution with the pinned field as default, `f = F` (l.1389-1411). -/
def PinnedEvolution (χ : ℝ → ℝ) (Jlim : ℝ → ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4),
    CData χ Nk P h Fl X F Xlim D → ∀ A : ℕ, ∀ v : ℕ → Ω → ℝ → E4 → ℝ≥0∞,
    Sols P D (fun b ω => cutSource Jlim b A fun x => F x ω) v →
    ∀ T : ℝ, 0 < T → ∀ b : ℕ, 1 ≤ b → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → TendstoL1 P
      (fun k ω => latticePairing (Nk k) (fun x => Sval
        (fun y => payoff (Vsc χ (Nk k)) b (A + Fl k y ω) (h k) ω y)
        ⌊T * Nk k ^ 2⌋₊ x) φ)
      (fun ω => ∫ x, (v b ω T x).toReal * φ x)

/-- R05. Removal of the clipping (l.1398-1411). -/
def R05_pinned : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  EvolutionLimit χ Jlim → (∃ Jinf : ℝ, Tendsto Jlim atTop (𝓝 Jinf)) → PinnedEvolution χ Jlim

/-- `V_{N,A} = S_j((Y_N - m + A)_+)` (l.1414-1418). -/
noncomputable def VNA (χ : ℝ → ℝ) (N A : ℝ) (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (ω : Ω)
    (j : ℕ) (x : Z4) : ℝ :=
  Sval (fun y => max (YN χ N h Fl ω y - mlat (Vsc χ N) + A) 0) j x

/-- R06. eq:removeb (l.1419-1435): `v_{∞,A} = ⨆ b, v_b`. -/
def R06_removeBarrier : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  PinnedEvolution χ Jlim →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4),
    CData χ Nk P h Fl X F Xlim D → ∀ A : ℕ, ∀ v : ℕ → Ω → ℝ → E4 → ℝ≥0∞,
    Sols P D (fun b ω => cutSource Jlim b A fun x => F x ω) v → ∀ T : ℝ, 0 < T →
    (∀ᵐ ω ∂P, ∀ᵐ x : E4, ∀ t, Monotone fun b => v (b + 1) ω t x) ∧
    (∀ K : Set E4, IsCompact K →
      (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∫⁻ ω, (∫⁻ x in K, ⨆ b, v (b + 1) ω T x) ∂P ≤ C)) ∧
    ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → TendstoL1 P
      (fun k ω => latticePairing (Nk k)
        (VNA χ (Nk k) A (h k) (Fl k) ω ⌊T * Nk k ^ 2⌋₊) φ)
      (fun ω => ∫ x, (⨆ b, v (b + 1) ω T x).toReal * φ x)

/-- R07. eq:shift (l.1437-1452): with `c_0 = ½ log J_∞` and `z_b = w_{b,A+c_0} + A + c_0`,
the two increasing limits agree. -/
def R07_shift : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  ∀ Jinf : ℝ, 0 < Jinf → Tendsto Jlim atTop (𝓝 Jinf) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ) (D : ℕ → Ω → Measure E4),
    IsInput χ P X F → (∀ b, 1 ≤ b → IsBarrierMeasure P X b (D b)) →
    (∀ᵐ ω ∂P, ∀ b, 1 ≤ b → GoodMeasure (D b ω)) →
    (∀ᵐ ω ∂P, ∀ b b', 1 ≤ b → b ≤ b' → D b ω ≤ D b' ω) →
  ∀ A : ℕ, 0 ≤ (A : ℝ) + Real.log Jinf / 2 → ∀ v z : ℕ → Ω → ℝ → E4 → ℝ≥0∞,
    Sols P D (fun b ω => cutSource Jlim b A fun x => F x ω) v →
    Sols P D (fun _ ω => lawSource (A + Real.log Jinf / 2) fun x => F x ω) z →
  ∀ T : ℝ, 0 < T → ∀ᵐ ω ∂P, ∀ᵐ x : E4, (⨆ b, v (b + 1) ω T x) = ⨆ b, z (b + 1) ω T x

/-- R08. eq:default (l.1455-1492), by concavity of the mean odometer. -/
def R08_default : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ T C0 ε : ℝ, 0 < T → 0 < C0 → 0 < ε →
  ∃ A0 : ℝ, ∀ A : ℝ, A0 ≤ A → ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
    ∀ x : Z4, ‖toE x‖ ≤ C0 * N →
      let j := ⌊T * N ^ 2⌋₊
      let e : Ω → ℝ := fun ω => VNA χ N A h Fl ω j x - A -
        (Sval (YN χ N h Fl ω) j x - mlat (Vsc χ N))
      Integrable e P ∧ (∀ᵐ ω ∂P, 0 ≤ e ω) ∧ ∫ ω, e ω ∂P ≤ ε

/-- R09. The lower bound for the decreasing family (l.1494-1504). -/
def R09_lower : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4),
    CData χ Nk P h Fl X F Xlim D → PinnedEvolution χ Jlim →
  ∀ v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞,
    (∀ A : ℕ, Sols P D (fun b ω => cutSource Jlim b A fun x => F x ω) (v A)) →
  ∀ T : ℝ, 0 < T → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → (∀ x, 0 ≤ φ x) → ∃ C : ℝ, ∀ A : ℕ,
    Integrable (fun ω => ∫ x, ((⨆ b, v A (b + 1) ω T x).toReal - A) * φ x) P ∧
    -C ≤ ∫ ω, (∫ x, ((⨆ b, v A (b + 1) ω T x).toReal - A) * φ x) ∂P

/-- R10. The limits from monotonicity and the two bounds (l.133-139, l.1453-1454,
l.1494-1504): `u b A = w_{b,A}(T)`. -/
def R10_limits : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (u : ℕ → ℕ → Ω → E4 → ℝ),
  (∀ b A, Measurable (Function.uncurry (u b A))) →
  (∀ᵐ q ∂P.prod (volume : Measure E4),
    (∀ A, MonotoneOn (fun b => u b A q.1 q.2) (Set.Ici 1)) ∧
    ∀ b, 1 ≤ b → Antitone fun A => u b A q.1 q.2) →
  (∀ K : Set E4, IsCompact K →
    let Q := P.prod (volume.restrict K)
    (∀ b A, 1 ≤ b → MemLp (fun q : Ω × E4 => u b A q.1 q.2) 1 Q) ∧
    (∀ A, ∃ C : ℝ, ∀ b, 1 ≤ b → ∫ q, u b A q.1 q.2 ∂Q ≤ C) ∧
    ∃ C : ℝ, ∀ A : ℕ, ∀ᶠ b in atTop, -C ≤ ∫ q, u b A q.1 q.2 ∂Q) →
  ∃ (wA : ℕ → Ω → E4 → ℝ) (W : Ω → E4 → ℝ),
    (∀ A, Measurable (Function.uncurry (wA A))) ∧ Measurable (Function.uncurry W) ∧
    (∀ K : Set E4, IsCompact K →
      let Q := P.prod (volume.restrict K)
      (∀ A, MemLp (fun q : Ω × E4 => wA A q.1 q.2) 1 Q) ∧
      MemLp (fun q : Ω × E4 => W q.1 q.2) 1 Q ∧
      (∀ A, Tendsto (fun b => eLpNorm (fun q : Ω × E4 => u b A q.1 q.2 - wA A q.1 q.2) 1 Q)
        atTop (𝓝 0)) ∧
      Tendsto (fun A => eLpNorm (fun q : Ω × E4 => wA A q.1 q.2 - W q.1 q.2) 1 Q) atTop (𝓝 0)) ∧
    ∀ᵐ q ∂P.prod (volume : Measure E4), Antitone fun A => wA A q.1 q.2

/-- R11. The right side has the same law on every space carrying the fields
(l.887-891, l.1531). -/
def R11_transfer : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim D v W, IsConstruction P X F Xlim D v W →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X' : ℝ≥0 → E4 → Ω' → ℝ) (F' : E4 → Ω' → ℝ), IsInput χ P' X' F' →
  ∀ Xlim' D' v' W', IsConstruction P' X' F' Xlim' D' v' W' →
  ∀ T : ℝ, 0 < T → ∀ (m : ℕ) (φ : Fin m → E4 → ℝ), (∀ i, IsTestFn Set.univ (φ i)) →
    IdentDistrib (fun ω i => limitPairing P F Xlim W T (φ i) ω)
      (fun ω i => limitPairing P' F' Xlim' W' T (φ i) ω) P P'

/-- R12. `Z_N → c_0 + W(T)` on tests (l.1506-1510). -/
def R12_tested : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ T : ℝ, 0 < T → ∃ c0 : ℝ,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4),
    CData χ Nk P h Fl X F Xlim D →
  ∀ v W, IsConstruction P X F Xlim D v W → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
    TendstoL1 P
      (fun k ω => latticePairing (Nk k) (fun x =>
        Sval (YN χ (Nk k) (h k) (Fl k) ω) ⌊T * Nk k ^ 2⌋₊ x - mlat (Vsc χ (Nk k))) φ)
      (fun ω => ∫ x, (c0 + W T ω x) * φ x)

/-- R13. The centring (l.1510-1523). -/
def R13_centre : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ T : ℝ, 0 < T → ∀ c0 : ℝ,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4),
    CData χ Nk P h Fl X F Xlim D →
  ∀ v W, IsConstruction P X F Xlim D v W →
    (∀ φ : E4 → ℝ, IsTestFn Set.univ φ → TendstoL1 P
      (fun k ω => latticePairing (Nk k) (fun x =>
        Sval (YN χ (Nk k) (h k) (Fl k) ω) ⌊T * Nk k ^ 2⌋₊ x - mlat (Vsc χ (Nk k))) φ)
      (fun ω => ∫ x, (c0 + W T ω x) * φ x)) →
    ∃ Wbar : ℝ, (∀ᵐ x : E4, ∫ ω, W T ω x ∂P = Wbar) ∧
      Tendsto (fun k => Sandpile.meanOdometer (massesLaw nuStar) ⌊T * Nk k ^ 2⌋₊ -
        mlat (Vsc χ (Nk k))) atTop (𝓝 (c0 + Wbar))

/-- R14. Convergence of finitely many tests, on every space carrying the right side
and for every `ν` (l.1506-1524). -/
def R14_finiteDim : Prop := ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim D v W, IsConstruction P X F Xlim D v W →
  ∀ (m : ℕ) (φ : Fin m → E4 → ℝ), (∀ i, IsTestFn Set.univ (φ i)) →
    TendstoInDistribution (fun (N : ℝ) (σ : Sandpile.Site 4 → ℝ) (i : Fin m) =>
        latticePairing N (fun x => Sandpile.odometer σ ⌊T * N ^ 2⌋₊ x -
          Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊) (φ i))
      atTop (fun ω i => ν / nuStar * limitPairing P F Xlim W T (φ i) ω)
      (fun _ => massesLaw ν) P

/-- R15. Tightness and the finite-dimensional convergence give the convergence in
`H^{-s}(U)` (l.1525-1532). -/
def R15_gluing : Prop := ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → ∀ (s : ℝ) (hs : 0 < s)
  (U : Set E4) (hU : IsDomain U),
  letI : MeasurableSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := borel _
  haveI : BorelSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := ⟨rfl⟩
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : (E4 → ℝ) → Ω → ℝ),
    (∀ (m : ℕ) (φ : Fin m → E4 → ℝ), (∀ i, IsTestFn Set.univ (φ i)) →
      TendstoInDistribution (fun (N : ℝ) (σ : Sandpile.Site 4 → ℝ) (i : Fin m) =>
          latticePairing N (fun x => Sandpile.odometer σ ⌊T * N ^ 2⌋₊ x -
            Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊) (φ i))
        atTop (fun ω i => Z (φ i) ω) (fun _ => massesLaw ν) P) →
    ∃ Γ : Ω → domainSobolevZero hs.le U →L[ℝ] ℝ, Measurable Γ ∧
      (∀ φ : testFnSubmodule U, ∀ᵐ ω ∂P, Γ ω (domainTestMapZero hs.le U φ) = Z φ.1 ω) ∧
      TendstoInDistribution (fun N : ℝ => latticeField hs.le hU ν T N) atTop Γ
        (fun _ => massesLaw ν) P

/-- R16. The solutions before the limits have the same joint law, with the fields,
on every space carrying them (l.887-891, l.1531).  The level `a` is real. -/
def R16_transfer : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4), IsScaleLimit P X Xlim →
    (∀ b, 1 ≤ b → IsBarrierMeasure P X b (D b)) →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X' : ℝ≥0 → E4 → Ω' → ℝ) (F' : E4 → Ω' → ℝ), IsInput χ P' X' F' →
  ∀ (Xlim' : (E4 → ℝ) → Ω' → ℝ) (D' : ℕ → Ω' → Measure E4), IsScaleLimit P' X' Xlim' →
    (∀ b, 1 ≤ b → IsBarrierMeasure P' X' b (D' b)) →
  ∀ (m : ℕ) (b : Fin m → ℕ) (a T : Fin m → ℝ) (φ : Fin m → E4 → ℝ), (∀ i, 1 ≤ b i) →
    (∀ i, Continuous (φ i) ∧ HasCompactSupport (φ i)) → (∀ i x, 0 ≤ φ i x) →
  ∀ (m' : ℕ) (ψ : Fin m' → E4 → ℝ), (∀ j, IsTestFn Set.univ (ψ j)) →
  ∀ (v : Fin m → Ω → ℝ → E4 → ℝ≥0∞) (v' : Fin m → Ω' → ℝ → E4 → ℝ≥0∞),
    (∀ i, Measurable (fun q : Ω × ℝ × E4 => v i q.1 q.2.1 q.2.2) ∧
      ∀ᵐ ω ∂P, Solves (D (b i) ω) (lawSource (a i) fun x => F x ω) (v i ω)) →
    (∀ i, Measurable (fun q : Ω' × ℝ × E4 => v' i q.1 q.2.1 q.2.2) ∧
      ∀ᵐ ω ∂P', Solves (D' (b i) ω) (lawSource (a i) fun x => F' x ω) (v' i ω)) →
  IdentDistrib
    (fun ω => ((fun i => ∫⁻ x, ENNReal.ofReal (φ i x) * v i ω (T i) x),
      (fun j => ∫ x, F x ω * ψ j x), (fun j => Xlim (ψ j) ω)))
    (fun ω => ((fun i => ∫⁻ x, ENNReal.ofReal (φ i x) * v' i ω (T i) x),
      (fun j => ∫ x, F' x ω * ψ j x), (fun j => Xlim' (ψ j) ω))) P P'

/-- `w_{b,A}(T) = v_{b,A}(T) - A`. -/
noncomputable def lawU (v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞) (T : ℝ) : ℕ → ℕ → Ω → E4 → ℝ :=
  fun b A ω x => (v b A ω T x).toReal - A

/-- R17. The order and the two bounds of R10 on every space carrying the fields
(l.133-139, l.1437-1504). -/
def R17_lawBounds : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  ∀ Jinf : ℝ, 0 < Jinf → Tendsto Jlim atTop (𝓝 Jinf) → PinnedEvolution χ Jlim →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ D : ℕ → Ω → Measure E4, (∀ b, 1 ≤ b → IsBarrierMeasure P X b (D b)) →
  ∀ v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞,
    (∀ b A : ℕ, 1 ≤ b → Measurable (fun q : Ω × ℝ × E4 => v b A q.1 q.2.1 q.2.2) ∧
      ∀ᵐ ω ∂P, Solves (D b ω) (lawSource A fun x => F x ω) (v b A ω)) →
  ∀ T : ℝ, 0 < T →
    (∀ᵐ q ∂P.prod (volume : Measure E4),
      (∀ A, MonotoneOn (fun b => lawU v T b A q.1 q.2) (Set.Ici 1)) ∧
      ∀ b, 1 ≤ b → Antitone fun A => lawU v T b A q.1 q.2) ∧
    ∀ K : Set E4, IsCompact K →
      let Q := P.prod (volume.restrict K)
      (∀ b A, 1 ≤ b → MemLp (fun q : Ω × E4 => lawU v T b A q.1 q.2) 1 Q) ∧
      (∀ A, ∃ C : ℝ, ∀ b, 1 ≤ b → ∫ q, lawU v T b A q.1 q.2 ∂Q ≤ C) ∧
      ∃ C : ℝ, ∀ A : ℕ, ∀ᶠ b in atTop, -C ≤ ∫ q, lawU v T b A q.1 q.2 ∂Q

end D4
