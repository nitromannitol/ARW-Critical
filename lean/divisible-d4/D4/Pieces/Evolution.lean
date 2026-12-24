-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The statements for §7 (prop:evolution, l.1123-1336).  Each is a `Prop`;
none is proved here.

All convergences are stated on a coupling, where the coarse paths converge almost
surely and `h_n` converges in `L²` on tests.  The limit of the tests of `v` is
then a limit in `L¹` on the same space, so it is joint with the tests of `h_n`
(limit `X`), with `F_N` and with the default `f_N`, in one vector: this is what
eq:removeb and the end of the proof use (l.1435, l.1506-1516).  The default `f_N`
may be random.
-/
import D4.Pieces.Charge

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-- A coupling with the measure `D_b` and a uniformly bounded default `f_N → f`
(l.1125-1131). -/
structure EvData (χ : ℝ → ℝ) (Nk : ℕ → ℝ) (P : Measure Ω) (h : ℕ → ℝ → Z4 → Ω → ℝ)
    (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ)
    (Xlim : (E4 → ℝ) → Ω → ℝ) (b : ℕ) (D : Ω → Measure E4) (Cf : ℝ)
    (fN : ℕ → Ω → Z4 → ℝ) (f : Ω → E4 → ℝ) : Prop where
  coupling : IsCoupling χ Nk P h Fl X F Xlim
  one_le_b : 1 ≤ b
  barrier : IsBarrierMeasure P X b D
  good : ∀ᵐ ω ∂P, GoodMeasure (D ω)
  measurable_fN : ∀ k x, Measurable fun ω => fN k ω x
  measurable_f : Measurable (Function.uncurry f)
  continuous_f : ∀ ω, Continuous (f ω)
  bound_fN : ∀ k ω x, |fN k ω x| ≤ Cf
  bound_f : ∀ ω y, |f ω y| ≤ Cf
  tendsto_f : ∀ᵐ ω ∂P, ∀ K : Set E4, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ∀ x : Z4, (Nk k)⁻¹ • toE x ∈ K → |fN k ω x - f ω ((Nk k)⁻¹ • toE x)| ≤ ε

/-- `H = H^{A + f_N}` (l.1129-1131). -/
noncomputable def evPay (χ : ℝ → ℝ) (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (b : ℕ) (A : ℝ)
    (fN : ℕ → Ω → Z4 → ℝ) (k : ℕ) (ω : Ω) : Z4 → ℝ :=
  fun x => payoff (Vsc χ (Nk k)) b (A + fN k ω x) (h k) ω x

/-- prop:evolution (l.1133-1141). -/
def EvolutionLimit (χ : ℝ → ℝ) (Jlim : ℝ → ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (b : ℕ) (D : Ω → Measure E4) (Cf : ℝ)
    (fN : ℕ → Ω → Z4 → ℝ) (f : Ω → E4 → ℝ),
    EvData χ Nk P h Fl X F Xlim b D Cf fN f → ∀ A T : ℝ, 0 ≤ A → 0 < T →
    ∃ v : Ω → ℝ → E4 → ℝ≥0∞, Measurable (fun q : Ω × ℝ × E4 => v q.1 q.2.1 q.2.2) ∧
      (∀ᵐ ω ∂P, Solves (D ω) (cutSource Jlim b A (f ω)) (v ω)) ∧
      ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → TendstoL1 P
        (fun k ω => latticePairing (Nk k)
          (fun x => Sval (evPay χ Nk h b A fN k ω) ⌊T * Nk k ^ 2⌋₊ x) φ)
        (fun ω => ∫ x, (v ω T x).toReal * φ x)

/-- The corner of the cube containing `x`. -/
def corner (M : ℕ) (x : Z4) : Z4 := fun i => (M : ℤ) * (x i / (M : ℤ))

/-- The sum of l.1262-1266, with `C_Q(H^{d})` at the cube corner. -/
noncomputable def repSum (N : ℝ) (M J : ℕ) (d : ℝ × E4 → ℝ) (n b : ℝ) (h : ℝ → Z4 → Ω → ℝ)
    (ω : Ω) (ψ : ℝ × E4 → ℝ) : ℝ :=
  (N ^ 4)⁻¹ * ∑ j ∈ Finset.range (J + 1), ∑' q : Z4,
    let t : ℝ × E4 := ((j : ℝ) / N ^ 2, N⁻¹ • toE fun i => (M : ℤ) * q i)
    total (cube M q) (payoff n b (d t) h ω) * ψ t

/-! ### The discrete identities and the compactness (l.1143-1185) -/

/-- E01. eq:duhamel (l.1143-1147). -/
def E01_duhamel : Prop := ∀ (H : Z4 → ℝ) (C : ℝ), (∀ x, 0 ≤ H x ∧ H x ≤ C) →
  (∀ x, Monotone fun j => Sval H j x) ∧
  (∀ j x, 0 ≤ rho H j x ∧ rho H (j + 1) x ≤ rho H j x) ∧
  (∀ j x, Sval H j x = ∑ i ∈ Finset.range (j + 1), walkPow i (rho H (j - i)) x) ∧
  (∀ j x, H x ≤ Sval H j x ∧ Sval H j x ≤ C ∧ rho H j x * (Sval H j x - H x) = 0)

/-- E02. The one-site problem gives the limit of `ω_N` (l.1154-1157). -/
def E02_oneSite : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  ChargeLimit χ J →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ), IsCoupling χ Nk P h Fl X F Xlim →
  ∀ b : ℕ, 1 ≤ b → ∀ D : Ω → Measure E4, IsBarrierMeasure P X b D →
  ∀ d : ℝ, ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
    TendstoL1 P (fun k ω => omegaPair (Nk k) (payoff (Vsc χ (Nk k)) b d (h k) ω) φ)
      (fun ω => greenM 0 0 * Real.exp (2 * d) * J 1 (b + d) * ∫ x, φ x ∂D ω)

/-- E03. Tightness of `γ_N` and the domination of every limit (l.1158-1164). -/
def E03_domination : Prop := ∀ (Nk : ℕ → ℝ), Tendsto Nk atTop atTop → (∀ k, 1 ≤ Nk k) →
  ∀ μ : Measure E4, IsLocallyFiniteMeasure μ → ∀ w : ℕ → Z4 → ℝ,
  (∀ k x, 0 ≤ w k x) → (∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun k => omegaPair (Nk k) (w k) φ) atTop (𝓝 (∫ x, φ x ∂μ))) →
  ∀ r : ℕ → ℕ → Z4 → ℝ, (∀ k j x, 0 ≤ r k j x ∧ r k j x ≤ w k x) → ∀ T : ℝ, 0 < T →
  (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ γ : Measure (ℝ × E4), IsLocallyFiniteMeasure γ ∧
    SourceTendsto (Nk ∘ σ) T (r ∘ σ) γ) ∧
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ γ : Measure (ℝ × E4), IsLocallyFiniteMeasure γ →
    SourceTendsto (Nk ∘ σ) T (r ∘ σ) γ →
    γ.restrict (Set.Icc 0 T ×ˢ Set.univ) ≤ (timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ)

/-! ### Macroscopic times (l.1185-1222) -/

/-- E04. eq:B, for one realisation: parity local limit theorem, summation by parts
in the alternating sum, removal of the spatial cutoff. -/
def E04_macroTimes : Prop := ∀ (Nk : ℕ → ℝ), Tendsto Nk atTop atTop → (∀ k, 1 ≤ Nk k) →
  ∀ μ : Measure E4, GoodMeasure μ → ∀ w : ℕ → Z4 → ℝ, MassBounds Nk w →
  ∀ r : ℕ → ℕ → Z4 → ℝ, (∀ k j x, 0 ≤ r k j x ∧ r k j x ≤ w k x) →
  (∀ k x, Antitone fun j => r k j x) → ∀ T : ℝ, 0 < T → ∀ γ : Measure (ℝ × E4),
  IsLocallyFiniteMeasure γ → SourceTendsto Nk T r γ →
  γ.restrict (Set.Icc 0 T ×ˢ Set.univ) ≤ (timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ) →
  ∀ δ : ℝ, 0 < δ →
    ContinuousOn (fun q : ℝ × E4 => Bcont δ γ q.1 q.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ z, 0 ≤ Bcont δ γ t z) ∧
    ∀ K : Set E4, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ j : ℕ, j ≤ ⌊T * Nk k ^ 2⌋₊ → ∀ x : Z4, (Nk k)⁻¹ • toE x ∈ K →
        |Bsum (Nk k) δ (r k) j x -
          Bcont δ γ ((j : ℝ) / Nk k ^ 2) ((Nk k)⁻¹ • toE x)| ≤ ε

/-- E13. The weights `(b + L) H^{L+1}` satisfy `MassBounds` almost surely along a
further subsequence (l.1205-1222).  `ρ_j ≤ (b + L) H^{L+1}` when `A + f_N ≤ L`
(l.1150-1165). -/
def E13_massBounds : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  ChargeLimit χ J →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (b : ℕ) (D : Ω → Measure E4) (Cf : ℝ)
    (fN : ℕ → Ω → Z4 → ℝ) (f : Ω → E4 → ℝ),
    EvData χ Nk P h Fl X F Xlim b D Cf fN f → ∀ L : ℝ, 0 ≤ L →
  ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
  ∀ᵐ ω ∂P, MassBounds (Nk ∘ σ ∘ τ) (fun k x =>
    ((b : ℝ) + L) * payoff (Vsc χ (Nk (σ (τ k)))) b (L + 1) (h (σ (τ k))) ω x)

/-! ### Bounded lattice distances (l.1224-1257) -/

/-- E05. eq:eerror.  Order of limits: `N`, then `M`, then `δ` (the cut `h` of the
proof is inside). -/
def E05_shortDistance : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ b A Cf : ℝ, 0 < b → 0 ≤ A →
  0 ≤ Cf → ∀ K : Set E4, IsCompact K → ∀ η T ε : ℝ, 0 < η → η < T → 0 < ε →
  ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 → ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
  ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ f : Ω → Z4 → ℝ, (∀ x, Measurable fun ω => f ω x) → (∀ ω x, |f ω x| ≤ Cf) →
    let n := Vsc χ N
    let H : Ω → Z4 → ℝ := fun ω x => payoff n b (A + f ω x) h ω x
    let S : Ω → ℝ := fun ω => (N ^ 4)⁻¹ * ∑ j ∈ Finset.Icc ⌈η * N ^ 2⌉₊ ⌊T * N ^ 2⌋₊,
      ∑' x : Z4, open scoped Classical in
        if N⁻¹ • toE x ∈ K ∧ Ev n b (A + Cf + 2) h ω x then |eerr N δ M (H ω) j x| else 0
    Integrable S P ∧ ∫ ω, S ω ∂P ≤ ε

/-! ### Identification of the source (l.1259-1317) -/

/-- E06. eq:replacementbound (l.1272-1285).  `ρ` solves (eq:lcp) on the sites of `Q`
in `E`; the hypotheses `B ≥ 0` and `d' ≤ L` make the comparison charges vanish off
`E`. -/
def E06_finiteCompare : Prop := ∀ (Ω : Type) (Q E : Finset Z4) (n b L : ℝ)
  (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (d d' B e ρ : Z4 → ℝ), E ⊆ Q →
  (∀ x ∈ Q, x ∈ E ↔ Ev n b L h ω x) → (∀ x ∈ Q, 0 ≤ ρ x) → (∀ x ∈ Q, x ∉ E → ρ x = 0) →
  (∀ x ∈ Q, 0 ≤ B x) → (∀ x ∈ Q, d x ≤ L) → (∀ x ∈ Q, d' x ≤ L) →
  (∀ x ∈ Q, payoff n b (d x) h ω x ≤ B x + greenOn Q ρ x + e x) →
  (∀ x ∈ Q, ρ x * (B x + greenOn Q ρ x + e x - payoff n b (d x) h ω x) = 0) →
    |∑ x ∈ Q, ρ x - total Q (fun x => payoff n b (d' x) h ω x)| ≤
      ∑ x ∈ E, (|e x| + |d x - B x - d' x|)

/-- E07. `γ_N(ψ)` against the sum over cubes: E06 summed, and the weight frozen at
the cube corner (l.1262-1288). -/
def E07_replaceSum : Prop := ∀ (Ω : Type) (n b L A C : ℝ) (h : ℝ → Z4 → Ω → ℝ) (ω : Ω)
  (N δ : ℝ) (M J : ℕ) (fN : Z4 → ℝ) (f : E4 → ℝ) (Bz : ℝ → E4 → ℝ) (ψ : ℝ × E4 → ℝ),
  1 ≤ N → 1 ≤ M → 0 ≤ b → (∀ x, A + fN x ≤ L) → (∀ y, A + f y ≤ L) → (∀ t z, 0 ≤ Bz t z) →
  (∀ x, payoff n b (A + fN x) h ω x ≤ C) → Continuous ψ → HasCompactSupport ψ →
    let H : Z4 → ℝ := fun x => payoff n b (A + fN x) h ω x
    let d' : ℝ × E4 → ℝ := fun q => A + f q.2 - Bz q.1 q.2
    |gammaPair N J (rho H) ψ - repSum N M J d' n b h ω ψ| ≤
      (N ^ 4)⁻¹ * ∑ j ∈ Finset.range (J + 1), ∑' x : Z4,
        let t : ℝ := (j : ℝ) / N ^ 2
        let z : E4 := N⁻¹ • toE (corner M x)
        (|ψ (t, z)| * (open scoped Classical in
            if Ev n b L h ω x then |eerr N δ M H j x| + |Bsum N δ (rho H) j x - Bz t z| +
              |fN x - f z| else 0) +
          rho H j x * |ψ (t, N⁻¹ • toE x) - ψ (t, z)|)

/-- E08. eq:sourceapprox (l.1290-1304): for one realisation, from the block
measures at rational levels, by interpolation between two levels. -/
def E08_sourceApprox : Prop := ∀ (Ω : Type) (Nk n : ℕ → ℝ), Tendsto Nk atTop atTop →
  (∀ k, 1 ≤ Nk k) → ∀ (M : ℕ), 1 ≤ M → ∀ (b L T : ℝ), 0 < T →
  ∀ (h : ℕ → ℝ → Z4 → Ω → ℝ) (ω : Ω) (J : ℝ → ℝ), Continuous J → Monotone J →
  (∀ z, 0 ≤ J z) → ∀ μ : Measure E4, IsLocallyFiniteMeasure μ →
  (∀ q : ℚ, (q : ℝ) ≤ L + 1 → ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun k => blockPairing (Nk k) M (payoff (n k) b q (h k) ω) φ) atTop
      (𝓝 (Real.exp (2 * (q : ℝ)) * J (b + q) * ∫ x, φ x ∂μ))) →
  (∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
    ∃ C, ∀ k, |omegaPair (Nk k) (payoff (n k) b (L + 1) (h k) ω) φ| ≤ C) →
  ∀ d : ℝ × E4 → ℝ, ContinuousOn d (Set.Icc 0 T ×ˢ Set.univ) →
  (∀ q ∈ Set.Icc 0 T ×ˢ (Set.univ : Set E4), d q ≤ L) →
  ∀ ψ : ℝ × E4 → ℝ, Continuous ψ → HasCompactSupport ψ →
    Tendsto (fun k => repSum (Nk k) M ⌊T * Nk k ^ 2⌋₊ d (n k) b (h k) ω ψ) atTop
      (𝓝 (∫ q in Set.Icc 0 T ×ˢ Set.univ,
        ψ q * (Real.exp (2 * d q) * J (b + d q)) ∂timeSpace μ))

/-- E09. Subsequence and almost sure representation (l.1166-1176): the same joint
laws, the same coupling properties, and `γ_N` converging. -/
def E09_represent : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  ChargeLimit χ J →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (b : ℕ) (D : Ω → Measure E4) (Cf : ℝ)
    (fN : ℕ → Ω → Z4 → ℝ) (f : Ω → E4 → ℝ),
    EvData χ Nk P h Fl X F Xlim b D Cf fN f → ∀ A T : ℝ, 0 ≤ A → 0 < T →
  ∀ σ : ℕ → ℕ, StrictMono σ →
  ∃ τ : ℕ → ℕ, StrictMono τ ∧
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
    (h' : ℕ → ℝ → Z4 → Ω' → ℝ) (Fl' : ℕ → Z4 → Ω' → ℝ) (X' : ℝ≥0 → E4 → Ω' → ℝ)
    (F' : E4 → Ω' → ℝ) (Xlim' : (E4 → ℝ) → Ω' → ℝ) (D' : Ω' → Measure E4)
    (fN' : ℕ → Ω' → Z4 → ℝ) (f' : Ω' → E4 → ℝ) (γ : Ω' → Measure (ℝ × E4)),
    EvData χ (Nk ∘ σ ∘ τ) P' h' Fl' X' F' Xlim' b D' Cf fN' f' ∧ Measurable γ ∧
    (∀ k, IdentDistrib
      (fun ω => ((fun p : ℝ × Z4 => h (σ (τ k)) p.1 p.2 ω), fN (σ (τ k)) ω,
        (fun p : ℝ≥0 × E4 => X p.1 p.2 ω), (fun x => F x ω), f ω))
      (fun ω => ((fun p : ℝ × Z4 => h' k p.1 p.2 ω), fN' k ω,
        (fun p : ℝ≥0 × E4 => X' p.1 p.2 ω), (fun x => F' x ω), f' ω)) P P') ∧
    ∀ᵐ ω ∂P', IsLocallyFiniteMeasure (γ ω) ∧
      SourceTendsto (Nk ∘ σ ∘ τ) T
        (fun k => rho (evPay χ (Nk ∘ σ ∘ τ) h' b A fN' k ω)) (γ ω)

/-- E10. On such a space the limit is the source of eq:cutpde (l.1306-1316):
`B_δ ↑ heat γ`, then `M → ∞` and `δ ↓ 0`. -/
def E10_identify : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  ChargeLimit χ J →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (b : ℕ) (D : Ω → Measure E4) (Cf : ℝ)
    (fN : ℕ → Ω → Z4 → ℝ) (f : Ω → E4 → ℝ),
    EvData χ Nk P h Fl X F Xlim b D Cf fN f → ∀ A T : ℝ, 0 ≤ A → 0 < T →
  ∀ γ : Ω → Measure (ℝ × E4), Measurable γ →
  (∀ᵐ ω ∂P, IsLocallyFiniteMeasure (γ ω) ∧
    SourceTendsto Nk T (fun k => rho (evPay χ Nk h b A fN k ω)) (γ ω)) →
  ∀ᵐ ω ∂P, (γ ω).restrict (Set.Icc 0 T ×ˢ Set.univ) =
    ((timeSpace (D ω)).restrict (Set.Icc 0 T ×ˢ Set.univ)).withDensity fun q =>
      ENNReal.ofReal (cutSource Jlim b A (f ω) q.2 (heatOf (γ ω) q.1 q.2).toReal)

/-- E11. The observation time (l.1320-1335), for one realisation. -/
def E11_terminal : Prop := ∀ (Nk : ℕ → ℝ), Tendsto Nk atTop atTop → (∀ k, 1 ≤ Nk k) →
  ∀ μ : Measure E4, GoodMeasure μ → ∀ w : ℕ → Z4 → ℝ, MassBounds Nk w →
  ∀ r : ℕ → ℕ → Z4 → ℝ, (∀ k j x, 0 ≤ r k j x ∧ r k j x ≤ w k x) → ∀ T : ℝ, 0 < T →
  ∀ γ : Measure (ℝ × E4), IsLocallyFiniteMeasure γ → SourceTendsto Nk T r γ →
  γ.restrict (Set.Icc 0 T ×ˢ Set.univ) ≤ (timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ) →
  ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
    Integrable (fun x => (heatOf γ T x).toReal * φ x) ∧
    Tendsto (fun k => latticePairing (Nk k) (fun x =>
        ∑ i ∈ Finset.range (⌊T * Nk k ^ 2⌋₊ + 1),
          walkPow i (r k (⌊T * Nk k ^ 2⌋₊ - i)) x) φ) atTop
      (𝓝 (∫ x, (heatOf γ T x).toReal * φ x))

/-- E12. The assembly (l.1317, l.1335): every subsequence has a further one with the
same limit, which is the solution of lem:heat for `D_b` and `f`. -/
def E12_evolutionLimit : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ J Jlim, IsCoeff χ J Jlim →
  ChargeLimit χ J → EvolutionLimit χ Jlim

end D4
