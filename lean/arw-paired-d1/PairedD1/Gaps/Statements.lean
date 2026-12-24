/-
The coupling of copies of the stacks across gaps when the bits are not independent, and what changes
in the steps that use the coupling. A statement about the law takes a set `𝓜` of models.
Definitions, statements and the assemblies. Line numbers "l." are those of `paired.tex`.
-/
import PairedD1.Common.Model
import PairedD1.Paths.Statements
import PairedD1.Variance.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwHyper
open scoped Topology ENNReal NNReal

namespace ArwPaired

/-! ### The coupling of the gap lists with an error (l.1074-1080, used at l.1576) -/

/-- Between any two of the index ranges `δ j + [-r j, r j]` there are at least `b` unused
indices. -/
def Separated {K : ℕ} (r : Fin K → ℕ) (δ : Fin K → ℤ) (b : ℕ) : Prop :=
  ∀ j j', j ≠ j' → (r j : ℤ) + r j' + b < |δ j - δ j'|

/-- The arrows and the bits at one site. -/
abbrev SiteStacks : Type := (ℤ → Bool) × (ℤ → Bool)

/-- The stacks `W` have the arrows and the bits of `s` read from the left jump number `d`, on all
gaps of index at most `r` in absolute value: from the left jump `-r` up to, not including, the left
jump `r + 1`. -/
def SiteAgrees (s : SiteStacks) (d : ℤ) (r : ℕ) (W : SiteStacks) : Prop :=
  let o := leftIdx s.1 d
  let a : ℤ → Bool := fun k => s.1 (o + k)
  ∀ k : ℤ, leftIdx a (-(r : ℤ)) ≤ k → k < leftIdx a ((r : ℤ) + 1) →
    W.1 k = s.1 (o + k) ∧ W.2 k = s.2 (o + k)

/-- `SiteAgrees` at the site `x` of an environment. -/
def WindowAgrees (ω : LineEnv) (x d : ℤ) (r : ℕ) (W : LineEnv) : Prop :=
  SiteAgrees (ω.1 x, ω.2 x) d r (W.1 x, W.2 x)

/-- The coupling of l.1074-1080 with the error `n * K * 3 ^ (-b)`, the premise that takes the
place of `Paths.GapCoupling`. Finitely many centres `δ j i`, counted in left jumps, for the site
`i + 1`, each a function of the sites `1, ..., i`; one radius `r j` for each copy; and a number `b`
of unused gaps. The copies `W j` are mutually independent with the law of the stacks. The
probability that some copy fails to agree at some separated site is at most `n * K * 3 ^ (-b)`.
The coupling may depend on `b`. -/
def GapCoupling (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ (n K : ℕ) (δ : Fin K → ℕ → LineEnv → ℤ),
    (∀ j i, Measurable (δ j i)) →
    (∀ (j : Fin K) (i : ℕ) (ω ω' : LineEnv),
      (∀ x : ℤ, 1 ≤ x → x ≤ i → ω.1 x = ω'.1 x ∧ ω.2 x = ω'.2 x) → δ j i ω = δ j i ω') →
    ∀ (r : Fin K → ℕ) (b : ℕ),
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (ω₀ : Ω' → LineEnv)
      (W : Fin K → Ω' → LineEnv), IsProbabilityMeasure μ ∧ Measurable ω₀ ∧
      (∀ j, Measurable (W j)) ∧ μ.map ω₀ = lawLeft lam ∧ (∀ j, μ.map (W j) = lawLeft lam) ∧
      iIndepFun W μ ∧
      μ {w | ∃ i < n,
          Separated r (fun j => δ j i (ω₀ w)) b ∧
          ¬ ∀ j, WindowAgrees (ω₀ w) (i + 1) (δ j i (ω₀ w)) (r j) (W j w)}
        ≤ n * K * (3 : ℝ≥0∞)⁻¹ ^ b

/-- The exact coupling `Paths.GapCoupling` (independent bits) is in particular a coupling with the
error. -/
theorem GapCoupling_of_exact (𝓜 : Set Model) (h : Paths.GapCoupling 𝓜) : GapCoupling 𝓜 := by
  intro lam hlam n K δ hm ha r b
  obtain ⟨Ω', mΩ', μ, ω₀, W, hμ, h₀, hW, hl, hlW, hi, hae⟩ := h lam hlam n K δ hm ha r
  refine ⟨Ω', mΩ', μ, ω₀, W, hμ, h₀, hW, hl, hlW, hi,
    (measure_mono_null ?_ (ae_iff.1 hae)).trans_le zero_le⟩
  rintro w ⟨i, hin, hsep, hbad⟩ hgood
  exact hbad fun j => hgood i hin
    (fun j j' hj => lt_of_le_of_lt (le_add_of_nonneg_right (Int.natCast_nonneg b))
      (hsep j j' hj)) j

/-- The walk: the exact coupling, already proved (`GapCouplingPiece_holds`). -/
def WalkGapCoupling : Prop := Paths.GapCoupling walkModels

/-- The sandpile (l.1074-1080). -/
def PileGapCoupling : Prop := ∀ ρ : ℝ, GapCoupling (pileModels ρ)

/-! ### The steps of the sandpile coupling

At one site the arrows cut the indices into gaps between left jumps, and one fair phase fixes all
bits. The copies take the arrows of the coupling for activated random walk, which moves whole gaps, and new phases.
The phase wanted by a copy is the bit of the given stacks at the centre of its window. The unused
gaps between two windows make the wanted phases nearly independent. -/

/-- The arrows at one site. -/
noncomputable def arrowLaw : Measure (ℤ → Bool) :=
  Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure

/-- The arrows and the bits at one site of the sandpile. -/
noncomputable def pileSite : Measure SiteStacks := arrowLaw.prod parityRow

/-- The length of the gap number `m`: from the left jump `m` to the left jump `m + 1`. -/
noncomputable def gapLen (a : ℤ → Bool) (m : ℤ) : ℕ := (leftIdx a (m + 1) - leftIdx a m).toNat

/-- The law of one gap. -/
noncomputable def gapLaw : Measure ℕ := arrowLaw.map fun a => gapLen a 0

/-- The position of the left jump number `m` when the gaps are `D` and the left jump number zero
is at the index zero. -/
def gapPos (D : ℤ → ℕ) (m : ℤ) : ℤ :=
  (∑ t ∈ Finset.Ico 0 m, (D t : ℤ)) - ∑ t ∈ Finset.Ico m 0, (D t : ℤ)

/-- The indices of the gaps that the windows use. -/
def usedGaps {K : ℕ} (r : Fin K → ℕ) (δ : Fin K → ℤ) : Set ℤ := {t | ∃ j, |t - δ j| ≤ (r j : ℤ)}

/-- l.1074 and the first half of l.1078: the gaps are independent with one law, `(-1) ^ D` has the
mean `-1/3`, and the positions of the left jumps are the sums of the gaps. -/
def GapLawStmt : Prop :=
  arrowLaw.map (fun (a : ℤ → Bool) (m : ℤ) => gapLen a m)
      = Measure.infinitePi (fun _ : ℤ => gapLaw) ∧
    (∫ d, (-1 : ℝ) ^ d ∂gapLaw = -(1 / 3)) ∧
    ∀ᵐ a ∂arrowLaw, ∀ m : ℤ, leftIdx a m = gapPos (gapLen a) m

/-- l.1074-1078: the phases. `D` are the gaps and `h` is the fair phase, so that the bit at the
left jump `m` is `h` exclusive-or the parity of `gapPos D m`. For windows with `b` unused gaps
between them there are new phases `H`, with some further randomness `υ`, which are fair and
independent of one another and of the used gaps, and which all equal the wanted ones except with
probability `K * 3 ^ (-b)`. -/
def PhaseStmt : Prop :=
  ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν], (∫ d, (-1 : ℝ) ^ d ∂ν = -(1 / 3)) →
  ∀ (K : ℕ) (r : Fin K → ℕ) (b : ℕ),
    ∃ (U : Type) (_ : MeasurableSpace U) (υ : Measure U), IsProbabilityMeasure υ ∧
      ∀ δ : Fin K → ℤ, Separated r δ b →
      ∃ H : (ℤ → ℕ) → Bool → U → Fin K → Bool,
        Measurable (fun p : (ℤ → ℕ) × Bool × U => H p.1 p.2.1 p.2.2) ∧
        ((Measure.infinitePi fun _ : ℤ => ν).prod ((coin (1 / 2)).toMeasure.prod υ)).map
            (fun p => ((fun t : usedGaps r δ => p.1 t), H p.1 p.2.1 p.2.2))
          = ((Measure.infinitePi fun _ : ℤ => ν).map
                (fun (D : ℤ → ℕ) (t : usedGaps r δ) => D t)).prod
              (Measure.infinitePi fun _ : Fin K => (coin (1 / 2)).toMeasure) ∧
        ((Measure.infinitePi fun _ : ℤ => ν).prod ((coin (1 / 2)).toMeasure.prod υ))
            {p | ∃ j, H p.1 p.2.1 p.2.2 j ≠ xor p.2.1 (decide (Odd (gapPos p.1 (δ j))))}
          ≤ K * (3 : ℝ≥0∞)⁻¹ ^ b

/-- One site: the given stacks and the copies on one space. Each copy family is independent with
the law of the site for every choice of centres, and agrees on the windows, up to the error, when
the windows are separated. -/
def OneSiteStmt : Prop :=
  ∀ (K : ℕ) (r : Fin K → ℕ) (b : ℕ),
    ∃ (Y : Type) (_ : MeasurableSpace Y) (ρ : Measure Y) (given : Y → SiteStacks)
      (copy : (Fin K → ℤ) → Y → Fin K → SiteStacks),
      IsProbabilityMeasure ρ ∧ MeasurePreserving given ρ pileSite ∧
      (∀ δ, MeasurePreserving (copy δ) ρ (Measure.infinitePi fun _ : Fin K => pileSite)) ∧
      ∀ δ, Separated r δ b →
        ρ {y | ¬ ∀ j, SiteAgrees (given y) (δ j) (r j) (copy δ y j)}
          ≤ K * (3 : ℝ≥0∞)⁻¹ ^ b

def GapLawPiece : Prop := GapLawStmt

def PhasePiece : Prop := PhaseStmt

/-- The arrows of the copies by moving whole gaps, the phases from `PhaseStmt`. -/
def OneSitePiece : Prop := GapLawStmt → PhaseStmt → OneSiteStmt

/-- The sites one after the other: the centres at a site are fixed by the sites before it. -/
def SitesPiece : Prop := OneSiteStmt → PileGapCoupling

/-- The coupling of the sandpile from the four steps. -/
theorem PileGapCoupling_of (h1 : GapLawPiece) (h2 : PhasePiece) (h3 : OneSitePiece)
    (h4 : SitesPiece) : PileGapCoupling :=
  h4 (h3 h1 h2)

/-! ### The steps that take the coupling (l.1576 takes it as l.1085-1096 does)

Each is the step for activated random walk with `GapCoupling 𝓜` in the place of `Paths.GapCoupling 𝓜`. The small
theorems give back the steps for activated random walk,
so what uses those apply. -/

/-- `Paths.SepPiece` with the coupling with the error. -/
def SepPiece (𝓜 : Set Model) : Prop :=
  Paths.LocalStmt 𝓜 → GapCoupling 𝓜 → Paths.LimitCoupling 𝓜 → ShiftId → ShiftLaw 𝓜 →
    ShiftTail 𝓜 → GoodAE 𝓜 → Paths.QStmt 𝓜 → Paths.SepLimit 𝓜

theorem SepPiece_exact (𝓜 : Set Model) (h : SepPiece 𝓜) : Paths.SepPiece 𝓜 :=
  fun h1 h2 => h h1 (GapCoupling_of_exact 𝓜 h2)

section

open ArwHyper.Variance

/-- `Variance.StripCouplePiece` with the coupling with the error. -/
def StripCouplePiece (𝓜 : Set Model) : Prop :=
  SquareStmt 𝓜 → ShiftId → GoodAE 𝓜 → ShiftLaw 𝓜 → ShiftTail 𝓜 → RecordsScaleHyp 𝓜 →
    RecordsRate 𝓜 → GapCoupling 𝓜 → DiscStmt 𝓜

theorem StripCouplePiece_exact (𝓜 : Set Model) (h : StripCouplePiece 𝓜) :
    Variance.StripCouplePiece 𝓜 :=
  fun h1 h2 h3 h4 h5 h6 h7 h8 => h h1 h2 h3 h4 h5 h6 h7 (GapCoupling_of_exact 𝓜 h8)

/-- `Variance.StripPiece` with the coupling with the error. -/
def StripPiece (𝓜 : Set Model) : Prop :=
  EvMeasurableStmt → DataStmt → Paths.ReflectStmt → ShiftId → GoodAE 𝓜 → Restriction →
    Paths.LocalStmt 𝓜 → GapCoupling 𝓜 → Paths.LimitCoupling 𝓜 → ShiftLaw 𝓜 → ShiftTail 𝓜 →
    RecordsScaleHyp 𝓜 → RecordsRate 𝓜 → NeedFamily 𝓜 → ForBoth 𝓜 Strip

theorem StripPiece_exact (𝓜 : Set Model) (h : StripPiece 𝓜) : Variance.StripPiece 𝓜 :=
  fun h1 h2 h3 h4 h5 h6 h7 h8 => h h1 h2 h3 h4 h5 h6 h7 (GapCoupling_of_exact 𝓜 h8)

end

end ArwPaired
