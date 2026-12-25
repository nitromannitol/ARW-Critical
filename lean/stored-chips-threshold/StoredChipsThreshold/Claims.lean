import StoredChipsThreshold.Defs
import Mathlib.Data.ZMod.Defs

/-! The claims of the threshold theorem, each a closed statement. Which claim uses which is written
in `StoredChipsThreshold.ThresholdFromClaims`: there every claim is taken in the form "the claims
that it uses imply it".

"Negligible" is written out: for every `N` there is a constant `C` with failure
probability at most `C / L^N` for every `L ≥ 1`. The place of `C` in the order of the quantifiers
says what it may depend on. The density enters as a number `ρ` with `StoredChips.Concentration R d
ρ`; the density theorem gives one. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights Concentration centred poissonInput)

namespace HeightStacks.Threshold

/- In this file `shift d z V` is the translate `V + z` of a set of sites. -/
export ArwDensity (shift)

/-! ### Jump counts on finite sets -/

/-- `JumpCountEquation`. The jump counts solve their equation and are `0` outside `V`; the counts of
a legal list that ends stable are the jump counts; these grow with the input and with `V`; they are
measurable and have finite means, so they are finite almost surely; and no particle is lost except
by leaving `V`. -/
def JumpCountEquation : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d],
    (∀ (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (b : HtSt R d),
      required V t e b (jumps V t e b) = jumps V t e b ∧ ∀ x ∉ V, jumps V t e b x = 0) ∧
    (∀ (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (b : HtSt R d) (l : List (Site d)),
      LegalList V t e b l → StableAt V t e b (fun y => l.count y) →
        ∀ x, jumps V t e b x = (l.count x : ℕ∞)) ∧
    (∀ (V W : Finset (Site d)) (t t' : Site d → ℕ) (e : DirSt d) (b : HtSt R d),
      V ⊆ W → t ≤ t' → jumps V t e b ≤ jumps W t' e b) ∧
    (∀ (V : Finset (Site d)) (t : Site d → ℕ) (x0 : Site d → Fin (R.B + 1)),
      (∀ x, Measurable fun ω : DirSt d × HtSt R d => jumps V t ω.1 ω.2 x) ∧
      (∀ᵐ ω ∂stackLaw R d x0, ∀ x, jumps V t ω.1 ω.2 x ≠ ⊤) ∧
      ∫⁻ ω, ∑ x ∈ V, ENat.toENNReal (jumps V t ω.1 ω.2 x) ∂stackLaw R d x0 < ⊤) ∧
    (∀ (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (b : HtSt R d),
      (∀ x k, (b x (k + 1) : ℕ) ≤ (b x k : ℕ) + 1) → (∀ x, jumps V t e b x ≠ ⊤) →
      (∀ x ∈ V, madeJumps V t (e, b) x + (terminal V t (e, b) x : ℕ)
          = arrived V t (e, b) x + (b x 0 : ℕ)) ∧
      ∑ x ∈ V, (t x + (b x 0 : ℕ))
        = ∑ x ∈ V, (terminal V t (e, b) x : ℕ)
          + ∑ y ∈ V, ((Finset.range (madeJumps V t (e, b) y)).filter
              fun k => nbr y (e y k) ∉ V).card)

/-- `FreshAfterStabilization`. After the stabilization the unused directions are fresh and
independent of what was read, and the later heights are independent chains of the rule from the
terminal heights. -/
def FreshAfterStabilization : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (V : Finset (Site d)) (t : Site d → ℕ)
    (x0 : Site d → Fin (R.B + 1))
    (S : Set ((Site d → ℕ) × (Site d → ℕ) × DirSt d × HtSt R d)) (D : Set (DirSt d))
    (H : Set (HtSt R d)),
    MeasurableSet S → MeasurableSet D → MeasurableSet H →
    stackLaw R d x0 {ω | readPart V t ω ∈ S ∧ after ω.1 (madeJumps V t ω) ∈ D ∧
        after ω.2 (arrived V t ω) ∈ H}
      = ∫⁻ ω in {ω | readPart V t ω ∈ S},
          dirLaw d D * heightLaw R d (terminal V t ω) H ∂stackLaw R d x0

/-- `WalkCompletion`. The visits of the walks of the input, completed to exit, are the jumps
plus the visits of the walks that carry the terminal particles on along the unused directions. -/
def WalkCompletion : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : HtSt R d), FromZero b → (∀ x, jumps V t e b x ≠ ⊤) →
    walkVisits V t e = jumps V t e b
      + walkVisits V (fun x => (terminal V t (e, b) x : ℕ)) (after e (madeJumps V t (e, b)))

/-- `RestrictionAndTranslation`. On a subset the jump counts are those of the subset with the jumps
from the rest as additional input; they commute with translations, and so does the law. -/
def RestrictionAndTranslation : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d],
    (∀ (V A : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (b : HtSt R d), A ⊆ V →
      (∀ y, jumps V t e b y ≠ ⊤) → ∀ x ∈ A,
        jumps A (fun y => t y + deliver (V \ A) e (madeJumps V t (e, b)) y) e b x
          = jumps V t e b x) ∧
    (∀ (z : Site d) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (b : HtSt R d)
      (y : Site d),
      jumps (V.image fun w => w - z) (fun w => t (w + z)) (fun w => e (w + z))
        (fun w => b (w + z)) y = jumps V t e b (y + z)) ∧
    (∀ (z : Site d) (x0 : Site d → Fin (R.B + 1)),
      MeasurePreserving
        (fun ω : DirSt d × HtSt R d => ((fun w => ω.1 (w + z)), fun w => ω.2 (w + z)))
        (stackLaw R d x0) (stackLaw R d fun w => x0 (w + z)))

/-- `LegalListSupremum`. The jump count is the supremum over the legal lists, and when it is finite
one legal list has exactly these counts. -/
def LegalListSupremum : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : HtSt R d),
    (∀ x, jumps V t e b x = ⨆ (l : List (Site d)) (_ : LegalList V t e b l), (l.count x : ℕ∞)) ∧
    ((∀ x, jumps V t e b x ≠ ⊤) →
      ∃ l, LegalList V t e b l ∧ ∀ x, (l.count x : ℕ∞) = jumps V t e b x)

/-- `ArrivalsAsStacks`. From the maps of `StoredChipsThreshold.Statements` to directions and
heights: the heights after the arrivals, with the directions, have the law `stackLaw` from the
height `0`; for every input the jump counts of the statement are those of
`StoredChipsThreshold.Defs` whenever the heights rise by at most `1`, which holds almost surely; so
fixation is the same for both. -/
def ArrivalsAsStacks : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d],
    MeasurePreserving (fun σ : StoredChips.Stacks R d => (σ.2, StoredChips.heightAfter σ))
      (StoredChips.stacksLaw R d) (stackLaw R d fun _ => 0) ∧
    (∀ᵐ ω ∂stackLaw R d fun _ => 0, FromZero ω.2) ∧
    (∀ σ : StoredChips.Stacks R d, FromZero (StoredChips.heightAfter σ) →
      ∀ (V : Finset (Site d)) (t : Site d → ℕ) (x : Site d),
        StoredChips.jumps V t σ x = jumps V t σ.2 (StoredChips.heightAfter σ) x) ∧
    ∀ p : ℝ≥0, StoredChips.Fixates R d p ↔
      ∀ᵐ ω ∂testLaw R d p, ∃ M : ℕ, ∀ n : ℕ, jumps (centred 0 n) ω.1 ω.2.1 ω.2.2 0 ≤ M

/-! ### Green function, walks, and residues of visit counts -/

/-- `KilledWalkGreenBounds`. Bounds for the Green function of the walk killed outside a subset `V`
of a cube of side `m`, with `gBound d m = m` for `d = 1` and `log (2m)` otherwise; its symmetry; and
the lifetime from the centre of `Q_L(x)`. -/
def KilledWalkGreenBounds : Prop :=
  ∀ (d : ℕ) [NeZero d],
    (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d) (V : Finset (Site d)),
      V ⊆ shift d z (cube d m) → (∀ x, 0 ≤ gpot V 1 x ∧ gpot V 1 x ≤ C * (m : ℝ) ^ 2) ∧
        ∀ x y, 0 ≤ greenAt d V x y ∧ greenAt d V x y ≤ C * gBound d m) ∧
    (∀ (V : Finset (Site d)) (x y : Site d), greenAt d V x y = greenAt d V y x) ∧
    ∀ (x : Site d) (L : ℕ), 1 ≤ L →
      (L : ℝ) ^ 2 ≤ gpot (centred x L) 1 x ∧ gpot (centred x L) 1 x ≤ d * (L : ℝ) ^ 2

/-- The mean of a complex function over the neighbours of `x`. -/
noncomputable def nbrAvgC {d : ℕ} (f : Site d → ℂ) (x : Site d) : ℂ :=
  (∑ a : Fin d × Bool, f (nbr x a)) / (2 * (d : ℂ))

/-- `v_x`: the mean of the product of the `σ` at the sites visited by one walk from `x`
until it leaves `V`, the start included. For `x` outside `V` the product is empty. -/
noncomputable def charMean {d : ℕ} [NeZero d] (V : Finset (Site d)) (σ : Site d → ℂ)
    (x : Site d) : ℂ :=
  ∫ e, ∏ y ∈ V, σ y ^ (walkVisits V (Pi.single x 1) e y).toNat ∂dirLaw d

/-- `CharacterEquation`. For roots of unity `σ` of order `a` on a finite set `V`: `|v| ≤ 1`, `v = σ
(P v)` on `V` and `v = 1` outside. -/
def CharacterEquation : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (a : ℕ), 1 ≤ a → ∀ σ : Site d → ℂ,
    (∀ x ∈ V, σ x ^ a = 1) →
    (∀ x, ‖charMean V σ x‖ ≤ 1) ∧ (∀ x ∈ V, charMean V σ x = σ x * nbrAvgC (charMean V σ) x) ∧
      ∀ x ∉ V, charMean V σ x = 1

/-- `CharacterMean`. For the visits `Z` from deterministic starts `h` the mean of `∏ σ_x ^ Z_x` is
`∏ v_x ^ h_x`. -/
def CharacterMean : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (a : ℕ), 1 ≤ a → ∀ σ : Site d → ℂ,
    (∀ x ∈ V, σ x ^ a = 1) → ∀ h : Site d → ℕ,
      ∫ e, ∏ x ∈ V, σ x ^ (walkVisits V h e x).toNat ∂dirLaw d = ∏ x ∈ V, charMean V σ x ^ h x

/-- `FewCharacters`. On a cube of side `m`, with `s = P |v|^2 - |P v|^2`: `s ≥ 0` and `1 - |v|^2 =
G_Q s`; and if the sum of `s` is below `c / g_m`, then `σ` is one of at most `a` vectors. -/
def FewCharacters : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : ℕ), 1 ≤ a → ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ z : Site d,
    ∃ T : Finset (shift d z (cube d m) → ℂ), T.card ≤ a ∧ ∀ σ : Site d → ℂ,
      (∀ x ∈ shift d z (cube d m), σ x ^ a = 1) →
      let Q := shift d z (cube d m)
      let v := charMean Q σ
      let s : Site d → ℝ := fun x =>
        ArwStacks.nbrAvg (fun y => ‖v y‖ ^ 2) x - ‖nbrAvgC v x‖ ^ 2
      (∀ x, 0 ≤ s x) ∧ (∀ x ∈ Q, 1 - ‖v x‖ ^ 2 = gpot Q s x) ∧
        (∑ x ∈ Q, s x < c / gBound d m → (fun x : shift d z (cube d m) => σ x) ∈ T)

/-- `ResidueMixing` (Lemma `mix`). On a cube `Q` of side `m`, if the mean visits are at least `b`,
then every vector of residues modulo `a` has probability at most `a^(-|Q|) (a + a^|Q| exp (-c b /
g_m))`. -/
def ResidueMixing : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : ℕ), 1 ≤ a → ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ z : Site d,
    let Q := shift d z (cube d m)
    ∀ (h : Site d → ℕ) (b : ℝ), (∀ x ∈ Q, b ≤ gpot Q (fun y => (h y : ℝ)) x) →
      ∀ β : Site d → ZMod a,
        dirLaw d {e | ∀ x ∈ Q, ∃ r : ℕ, walkVisits Q h e x = r ∧ (r : ZMod a) = β x}
          ≤ ENNReal.ofReal (((a : ℝ) + (a : ℝ) ^ Q.card * Real.exp (-(c * b / gBound d m)))
              / (a : ℝ) ^ Q.card)

/-- `VisitDeviation` (the estimate (walk)), for deterministic starts on every cube of side `m`.
An infinite count counts as a deviation. -/
def VisitDeviation : Prop :=
  ∀ (d : ℕ) [NeZero d], ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ z : Site d,
    let Q := shift d z (cube d m)
    ∀ (h : Site d → ℕ), ∀ x ∈ Q, ∀ s : ℝ, 0 < s →
      let w := gpot Q (fun y => (h y : ℝ)) x
      dirLaw d {e | ¬ ∃ r : ℕ, walkVisits Q h e x = r ∧ |(r : ℝ) - w| ≤ s}
        ≤ ENNReal.ofReal (2 * Real.exp (-(c * s ^ 2 / (gBound d m * (w + s)))))

/-- `InputVisitDeviation`. The same bound when the starts are deterministic ones, independent
Poisson ones, and those of the particles which the first `bd y` directions at the exterior sites `y`
send into the cube; the last are independent trials with at most one start each. -/
def InputVisitDeviation : Prop :=
  ∀ (d : ℕ) [NeZero d], ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ z : Site d,
    let Q := shift d z (cube d m)
    ∀ (h bd : Site d → ℕ) (p : ℝ≥0), ∀ x ∈ Q, ∀ s : ℝ, 0 < s →
      let w := gpot Q (fun y => (h y : ℝ) + p + enterMean Q (fun u => (bd u : ℝ)) y) x
      ((poissonInput d p).prod (dirLaw d))
          {ω | ¬ ∃ r : ℕ, walkVisits Q (testInput Q (fun y => h y + ω.1 y) bd ω.2) ω.2 x = r ∧
            |(r : ℝ) - w| ≤ s}
        ≤ ENNReal.ofReal (2 * Real.exp (-(c * s ^ 2 / (gBound d m * (w + s)))))

/-! ### The two stages -/

/-- `LegalWithStoredParticles`. A site that holds more than `B` particles sends one whatever its
heights are: a list that is legal when `B` particles are stored at every site and the input is `h₁ ≤
h` is legal for the heights `b` and the input `h`. -/
def LegalWithStoredParticles : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (B : ℕ) (b : Site d → ℕ → Fin (B + 1))
    (h₁ h : Site d → ℕ) (e : DirSt d) (l : List (Site d)), FromZero b → h₁ ≤ h →
    LegalList V h₁ e (fun _ => store B) l → LegalList V h e b l

/-- `HeldParticleVisits`. For `k ≥ C (m^2 + g_m m^d)`, the walks that carry on the particles held
after the first stage make fewer than `k/16` visits at every site, except with probability `C m^d
exp (-c k / g_m)`. -/
def HeldParticleVisits : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d], ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ z : Site d,
    let Q := shift d z (cube d m)
    ∀ (h : Site d → ℕ) (k : ℝ), C * ((m : ℝ) ^ 2 + gBound d m * (m : ℝ) ^ d) ≤ k →
      dirLaw d {e | ∃ x ∈ Q, ¬ ∃ r : ℕ,
          walkVisits Q
            (fun y => (terminal Q (fun u => h u / 2) (e, fun _ => store R.B) y : ℕ))
            (after e (firstJ R.B Q h e)) x = r ∧ (r : ℝ) < k / 16}
        ≤ ENNReal.ofReal (C * (m : ℝ) ^ d * Real.exp (-(c * k / gBound d m)))

/-- `FirstStageFills`. If moreover the mean visits `G_Q h` are at least `k/2`, then after the first
stage every site holds `B` particles, with the same exception. -/
def FirstStageFills : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d], ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ z : Site d,
    let Q := shift d z (cube d m)
    ∀ (h : Site d → ℕ) (k : ℝ), C * ((m : ℝ) ^ 2 + gBound d m * (m : ℝ) ^ d) ≤ k →
      (∀ x ∈ Q, k / 2 ≤ gpot Q (fun y => (h y : ℝ)) x) →
      dirLaw d {e | ¬ Full R.B Q h e}
        ≤ ENNReal.ofReal (C * (m : ℝ) ^ d * Real.exp (-(c * k / gBound d m)))

/-- `TwoStagesLegal`. If the first stage fills every site, both stages together are legal for the
heights `b`, and the jump counts are those of both stages, the excess `B - b_x(l_x)`, and those of
the run that goes on from there. -/
def TwoStagesLegal : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (B : ℕ) (b : Site d → ℕ → Fin (B + 1))
    (h : Site d → ℕ) (e : DirSt d), FromZero b → Full B V h e →
    (∀ l₁ l₂ : List (Site d), LegalList V (fun x => h x / 2) e (fun _ => store B) l₁ →
      (∀ x, l₁.count x = firstJ B V h e x) →
      LegalList V (fun x => (h x + 1) / 2) (after e (firstJ B V h e)) (fun _ => store 0) l₂ →
      LegalList V h e b (l₁ ++ l₂)) ∧
    ((∀ x, secondVisits B V h e x ≠ ⊤) → ∀ x, jumps V h e b x
      = (bothJ B V h e x + excess V (after b (bothA B V h e)) x : ℕ)
        + restartJumps V (after e (bothJ B V h e), after b (bothA B V h e)) x)

/-- `TwoStagesJumps`. In the same case the jumps of both stages are `l_x - B`, so that the
required output still to come at `x` is `B - b_x(l_x)`; and the run that goes on from there has the
terminal heights of the whole stabilization. -/
def TwoStagesJumps : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (B : ℕ) (b : Site d → ℕ → Fin (B + 1))
    (h : Site d → ℕ) (e : DirSt d), FromZero b → Full B V h e →
    (∀ x, secondVisits B V h e x ≠ ⊤) →
    (∀ x ∈ V, bothJ B V h e x + B = bothA B V h e x) ∧
    ((∀ x, jumps V h e b x ≠ ⊤) → ∀ x ∈ V, terminal V h (e, b) x
      = restartHeights V (after e (bothJ B V h e), after b (bothA B V h e)) x)

/-- `StoredStabilizationFinite`. A stabilization in which every site stores `B` particles is almost
surely finite; the directions that it reads form a stopping set; and the others are fresh given what
it reads. -/
def StoredStabilizationFinite : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (B : ℕ) (s : Site d → ℕ),
    let u : DirSt d → Site d → ℕ := fun e => madeJumps V s (e, fun _ => store B)
    (∀ᵐ e ∂dirLaw d, ∀ x, jumps V s e (fun _ => store B) x ≠ ⊤) ∧
    (∀ e e' : DirSt d, (∀ x, jumps V s e (fun _ => store B) x ≠ ⊤) →
      (∀ x k, k < u e x → e' x k = e x k) →
        jumps V s e' (fun _ => store B) = jumps V s e fun _ => store B) ∧
    ∀ (S : Set ((Site d → ℕ) × DirSt d)) (D : Set (DirSt d)), MeasurableSet S → MeasurableSet D →
      dirLaw d {e | (u e, usedDirs e (u e)) ∈ S ∧ after e (u e) ∈ D}
        = dirLaw d {e | (u e, usedDirs e (u e)) ∈ S} * dirLaw d D

/-- `SecondStageVisits`. The visits of the second stage are almost surely finite, independent of
what the first stage reads, and distributed as the visits of walks from `⌈h/2⌉` on fresh directions.
-/
def SecondStageVisits : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (B : ℕ) (h : Site d → ℕ),
    (∀ᵐ e ∂dirLaw d, ∀ x, secondVisits B V h e x ≠ ⊤) ∧
    ∀ (S : Set ((Site d → ℕ) × DirSt d)) (A : Set (Site d → ℕ)), MeasurableSet S → MeasurableSet A →
      dirLaw d {e | (firstJ B V h e, usedDirs e (firstJ B V h e)) ∈ S ∧
          (fun x => (secondVisits B V h e x).toNat) ∈ A}
        = dirLaw d {e | (firstJ B V h e, usedDirs e (firstJ B V h e)) ∈ S}
          * dirLaw d {e | (fun x => (walkVisits V (fun y => (h y + 1) / 2) e x).toNat) ∈ A}

/-- `StageHeightsIndependent`. The chains start from `0`, independent of the directions: given the
directions, and so both stages, the heights `b_x(l_x)` are independent with the laws `K^(l_x)(0,
·)`. -/
def StageHeightsIndependent : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ) (S : Set (DirSt d)),
    MeasurableSet S → ∀ y : Site d → Fin (R.B + 1),
    stackLaw R d (fun _ => 0) {ω | ω.1 ∈ S ∧ ∀ x ∈ V, ω.2 x (bothA R.B V h ω.1 x) = y x}
      = ∫⁻ e in S, ∏ x ∈ V, kPow R (bothA R.B V h e x) 0 (y x) ∂dirLaw d

/-- `FreshAfterStages`. Given what both stages read and the heights `b_x(l_x) = y_x`, the directions
not yet used are fresh and the later heights are independent chains from `y`. -/
def FreshAfterStages : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ)
    (S : Set ((Site d → ℕ) × (Site d → ℕ) × DirSt d)) (y : Site d → Fin (R.B + 1))
    (D : Set (DirSt d)) (H : Set (HtSt R d)),
    MeasurableSet S → MeasurableSet D → MeasurableSet H →
    let E : Set (DirSt d × HtSt R d) :=
      {ω | (firstJ R.B V h ω.1, bothJ R.B V h ω.1, usedDirs ω.1 (bothJ R.B V h ω.1)) ∈ S ∧
        ∀ x ∈ V, ω.2 x (bothA R.B V h ω.1 x) = y x}
    stackLaw R d (fun _ => 0) (E ∩ {ω | after ω.1 (bothJ R.B V h ω.1) ∈ D ∧
        after ω.2 (bothA R.B V h ω.1) ∈ H})
      = stackLaw R d (fun _ => 0) E
        * (dirLaw d D * heightLaw R d (fun x => if x ∈ V then y x else 0) H)

/-! ### The sampler -/

/-- The positive directions of an environment on `V`, the first one at the index `0`. -/
def posDirs {R : Rule} {d : ℕ} {V : Finset (Site d)}
    (ω : Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool) : V → ℕ → Fin d × Bool :=
  fun i n => ω.1 i ((n : ℤ) + 1)

/-- The heights of an environment on `V` from the index `B` on. -/
def laterHeights {R : Rule} {d : ℕ} {V : Finset (Site d)}
    (ω : Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool) : V → ℕ → Fin (R.B + 1) :=
  fun i n => ω.2 i ((R.B : ℤ) + n)

/-- `StationaryStacksHeights`. Under the stationary stacks of the first theorem the heights at the
index `B` are independent with the invariant law `mu` of the chain, the positive directions are
fresh and the later heights are chains of the rule; and for the source `B` at every site the
terminal heights are the end of the run from `B` particles at every site that keeps the heights at
the index `B`. The law `mu` is that of `siteLaw`, so its uniqueness is not used. -/
def StationaryStacksHeights : Prop :=
  ∀ (R : Rule) (mu : PMF (Fin (R.B + 1))), IsSiteLaw R mu (siteLaw R) →
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)),
    (∀ (x : Heights R V) (D : Set (V → ℕ → Fin d × Bool)) (H : Set (V → ℕ → Fin (R.B + 1))),
      MeasurableSet D → MeasurableSet H →
      (gridNet d V).lawF (nuK R V)
          {ω | (∀ i, laterHeights ω i 0 = x i) ∧ posDirs ω ∈ D ∧ laterHeights ω ∈ H}
        = (∏ i, mu (x i)) * (dirStack (gridNet d V) D * heightStack R x H)) ∧
    ∀ᵐ ω ∂(gridNet d V).lawF (nuK R V), ∀ i : V,
      (gridNet d V).eta ω (fun _ => (R.B : ℤ)) i
        = restartHeights V (extend (posDirs ω) fun _ => ((0 : Fin d), true),
            extend (laterHeights ω) fun _ => 0) i

/-- `StationaryFromStored`. The run from `B` particles at every site that keeps independent heights
of the law `mu` ends with the stationary law `π_V` of the first theorem. -/
def StationaryFromStored : Prop :=
  ∀ (R : Rule) (mu : PMF (Fin (R.B + 1))), IsSiteLaw R mu (siteLaw R) →
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (y : Heights R V),
    ∑ x : Heights R V, (∏ i, mu (x i))
        * stackLaw R d (extend x 0) {ω | ∀ i : V, restartHeights V ω i = y i}
      = ENNReal.ofReal (statVec R V y)

/-- `StationaryWeightBound` (the form used by the paper). If the heights kept have weights of at
most `C` times the product of `mu`, every event of the terminal heights has at most `C` times its
probability under `π_V`. By the first theorem `π_V` is the one stationary law of the driven chain.
-/
def StationaryWeightBound : Prop :=
  ∀ (R : Rule) (mu : PMF (Fin (R.B + 1))), IsSiteLaw R mu (siteLaw R) →
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (C : ℝ≥0∞) (w : Heights R V → ℝ≥0∞),
    (∀ x, w x ≤ C * ∏ i, mu (x i)) → ∀ E : Set (Heights R V),
      ∑ x : Heights R V, w x
          * stackLaw R d (extend x 0) {ω | (fun i : V => restartHeights V ω i) ∈ E}
        ≤ C * ENNReal.ofReal (StoredChips.prob (statVec R V) E)

/-! ### Large jump counts -/

/-- `CyclicClasses` (the estimate (cyclic)). There are a period `a`, classes modulo `a` through
which the chain moves cyclically, `0` in the class `0`, and constants such that for every invariant
`mu` and every `t` the law `K^t(0, ·)` is at most `(1 + C exp (-c t)) a mu` on the class of `t` and
`0` elsewhere. -/
def CyclicClasses : Prop :=
  ∀ R : Rule, ∃ (a : ℕ) (cl : Fin (R.B + 1) → ZMod a) (C c : ℝ), 1 ≤ a ∧ 0 < C ∧ 0 < c ∧
    cl 0 = 0 ∧ (∀ h k, R.K h k ≠ 0 → cl k = cl h + 1) ∧
    ∀ mu : PMF (Fin (R.B + 1)), mu.bind R.K = mu → ∀ (t : ℕ) (j : Fin (R.B + 1)),
      (kPow R t 0 j).toReal
        ≤ if cl j = (t : ZMod a) then (1 + C * Real.exp (-(c * t))) * a * (mu j).toReal else 0

/-- `LargeJumpCounts` (Proposition `high`). On a cube `Q` of side `m`, for deterministic input and
`k ≥ C (m^2 + g_m m^d)`: the probability that every site makes at least `k` jumps and the terminal
heights are in `E` is at most `C π_Q(E) + C m^d exp (-c k / g_m)`. -/
def LargeJumpCounts : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d], ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ z : Site d,
    let Q := shift d z (cube d m)
    ∀ (h : Site d → ℕ) (E : Set (Heights R Q)) (k : ℝ),
      C * ((m : ℝ) ^ 2 + gBound d m * (m : ℝ) ^ d) ≤ k →
      stackLaw R d (fun _ => 0) {ω | (∀ x ∈ Q, k ≤ (madeJumps Q h ω x : ℝ)) ∧
          (fun i : Q => terminal Q h ω i) ∈ E}
        ≤ ENNReal.ofReal (C * StoredChips.prob (statVec R Q) E
            + C * (m : ℝ) ^ d * Real.exp (-(c * k / gBound d m)))

/-- `BoundaryInputCount`. For a cube `Q` of side `m = ⌊L^(1/(2d))⌋` there are at most `exp (C
m^(d-1) log L)` additional inputs on its inner boundary such that, whenever every site of `Q`
receives at most `L^A` particles from outside `Q`, the stabilization in a larger set is on `Q` the
one in `Q` with one of these inputs. -/
def BoundaryInputCount : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (A : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L → ∀ z : Site d,
    let Q := shift d z (cube d (side d L))
    ∃ T : Finset (Site d → ℕ),
      (T.card : ℝ) ≤ Real.exp (C * (side d L : ℝ) ^ (d - 1) * Real.log L) ∧
      (∀ s ∈ T, ∀ x, s x ≠ 0 → x ∈ Q ∧ ∃ a, nbr x a ∉ Q) ∧
      ∀ (W : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (b : HtSt R d), Q ⊆ W →
        (∀ y, jumps W t e b y ≠ ⊤) →
        (∀ y ∈ Q, deliver (W \ Q) e (madeJumps W t (e, b)) y ≤ L ^ A) →
        ∃ s ∈ T, ∀ x ∈ Q, jumps W t e b x = jumps Q (t + s) e b x ∧
          terminal W t (e, b) x = terminal Q (t + s) (e, b) x

/-- `SmallCubeAverages`. In a region `W` of diameter at most `2 A L`, except negligibly, in every
cube of side `⌊L^(1/(2d))⌋` in `W` whose sites make at least `δ L^2` jumps each and receive at most
`L^A` particles each from the rest of `W`, the mean terminal height is within `δ` of `ρ`. The input
is random with any law `μ`, independent of the stacks, together with what the first `bd y`
directions at the exterior sites `y` of `W` deliver. The constant does not depend on `W`, `μ`, `bd`.
-/
def SmallCubeAverages : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ →
  ∀ (δ : ℝ) (A N : ℕ), 0 < δ → ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L →
    ∀ (x : Site d) (W : Finset (Site d)), W ⊆ centred x (A * L) →
    ∀ (μ : Measure (Site d → ℕ)) [IsProbabilityMeasure μ] (bd : Site d → ℕ),
      (μ.prod (stackLaw R d fun _ => 0)) {ω | ∃ z : Site d,
          let Q := shift d z (cube d (side d L))
          let t := testInput W ω.1 bd ω.2.1
          Q ⊆ W ∧ (∀ y ∈ Q, δ * (L : ℝ) ^ 2 ≤ (madeJumps W t ω.2 y : ℝ)) ∧
            (∀ y ∈ Q, deliver (W \ Q) ω.2.1 (madeJumps W t ω.2) y ≤ L ^ A) ∧
            δ < |(∑ y ∈ Q, ((terminal W t ω.2 y : ℕ) : ℝ)) / (Q.card : ℝ) - ρ|}
        ≤ ENNReal.ofReal (C / (L : ℝ) ^ N)

/-! ### Tests on cubes -/

/-- `HarmonicExtension`. `harm Q f` is the harmonic extension of `f`, and the only one; it lies
between the bounds of `f` on the exterior boundary; and the mean visits at `x` of walks with `p`
starts at every site of `Q` and the starts `enterMean Q f` of the particles that enter, counted by
`G_Q (start, x)`, are `H_Q f + p τ_Q`. -/
def HarmonicExtension : Prop :=
  ∀ (d : ℕ) [NeZero d] (Q : Finset (Site d)),
    (∀ f : Site d → ℝ, IsHarmExt Q f (harm Q f)) ∧
    (∀ f g : Site d → ℝ, IsHarmExt Q f g → g = harm Q f) ∧
    (∀ (f : Site d → ℝ) (lo hi : ℝ), (∀ y ∈ outerBd Q, lo ≤ f y ∧ f y ≤ hi) →
      ∀ x ∈ Q, lo ≤ harm Q f x ∧ harm Q f x ≤ hi) ∧
    ∀ (f : Site d → ℝ) (p : ℝ), ∀ x ∈ Q,
      ∑ y ∈ Q, (p + enterMean Q f y) * greenAt d Q y x = harm Q f x + p * gpot Q 1 x

/-- `RawEstimate` (the estimate (raw)). For exterior counts at most `C₀ L^2`, except negligibly
`U` is finite and within `δ L^2` of `H_Q b + p τ_Q - G_Q η` at every site of `Q_L(x)`. The constant
depends on `b` only through `C₀`, and not on `x`. -/
def RawEstimate : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (p : ℝ≥0) (C₀ δ : ℝ) (N : ℕ), 0 < δ →
  ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → ∀ (x : Site d) (bd : Site d → ℕ),
    (∀ y ∈ outerBd (centred x L), (bd y : ℝ) ≤ C₀ * (L : ℝ) ^ 2) →
      testLaw R d p {ω | ∃ z ∈ centred x L, ¬ ∃ r : ℕ,
          testJumps (centred x L) ω.1 bd ω.2.1 ω.2.2 z = r ∧
          |(r : ℝ) - (harm (centred x L) (fun y => (bd y : ℝ)) z + p * gpot (centred x L) 1 z
            - gpot (centred x L) (testEta (centred x L) bd ω) z)| ≤ δ * (L : ℝ) ^ 2}
        ≤ ENNReal.ofReal (C / (L : ℝ) ^ N)

/-- `PotentialOfSmallMeans` (in place of the compactness argument of the paper). If `|f| ≤ C` on
`Q_L(x)` and every mean of `f` over a cube of side `⌊L^(1/(2d))⌋` in it is at most `ε`, then `G_Q f
≤ err ε L * L^2`, where `err` depends on `d` and `C` only and tends to `0` as `ε` tends to `0` and
`L` to infinity. -/
def PotentialOfSmallMeans : Prop :=
  ∀ (d : ℕ) [NeZero d] (C : ℝ), ∃ err : ℝ → ℕ → ℝ,
    Tendsto (fun q : ℝ × ℕ => err q.1 q.2) (𝓝[≥] 0 ×ˢ atTop) (𝓝 0) ∧
    ∀ (ε : ℝ) (L : ℕ), 0 ≤ ε → 1 ≤ L → ∀ (x : Site d) (f : Site d → ℝ),
      (∀ y ∈ centred x L, |f y| ≤ C) →
      (∀ z, shift d z (cube d (side d L)) ⊆ centred x L →
        ∑ y ∈ shift d z (cube d (side d L)), f y ≤ ε * (side d L : ℝ) ^ d) →
      ∀ y ∈ centred x L, gpot (centred x L) f y ≤ err ε L * (L : ℝ) ^ 2

/-- `ResponseEstimate` (the estimate (response)). There is `C₁`, depending on `d` and `B` only,
such that for exterior counts between `C₁ L^2` and `C₀ L^2`, except negligibly, `U` is finite and
within `δ L^2` of `H_Q b + (p - ρ) τ_Q` at every site of `Q_L(x)`. The constant depends on `b` only
through `C₀`, and not on `x`. -/
def ResponseEstimate : Prop :=
  ∀ (d : ℕ) [NeZero d] (B : ℕ), ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ R : Rule, R.B = B →
  ∀ ρ : ℝ, Concentration R d ρ →
  ∀ (p : ℝ≥0) (C₀ δ : ℝ) (N : ℕ), 0 < δ →
  ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → ∀ (x : Site d) (bd : Site d → ℕ),
    (∀ y ∈ outerBd (centred x L),
      C₁ * (L : ℝ) ^ 2 ≤ (bd y : ℝ) ∧ (bd y : ℝ) ≤ C₀ * (L : ℝ) ^ 2) →
      testLaw R d p {ω | ∃ z ∈ centred x L, ¬ ∃ r : ℕ,
          testJumps (centred x L) ω.1 bd ω.2.1 ω.2.2 z = r ∧
          |(r : ℝ) - (harm (centred x L) (fun y => (bd y : ℝ)) z
            + (p - ρ) * gpot (centred x L) 1 z)| ≤ δ * (L : ℝ) ^ 2}
        ≤ ENNReal.ofReal (C / (L : ℝ) ^ N)

/-- `UpperTest` (upper test). For a stabilization in any finite `W` whose input in the cube is at
most that of the test and whose exterior sites make at most `bd` jumps, the jumps in the cube are at
most those of the test. The cube may cross the boundary of `W`. -/
def UpperTest : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (x : Site d) (L : ℕ) (W : Finset (Site d))
    (t t' bd : Site d → ℕ) (e : DirSt d) (b : HtSt R d),
    (∀ y ∈ centred x L, y ∈ W → t' y ≤ t y) →
    (∀ y ∈ outerBd (centred x L), jumps W t' e b y ≤ bd y) →
    ∀ y ∈ centred x L, jumps W t' e b y ≤ testJumps (centred x L) t bd e b y

/-- `LowerTest` (lower test). If the cube and its exterior boundary lie in `W`, the input in the
cube is at least that of the test and the exterior sites make at least `bd` jumps, then the jumps in
the cube are at least those of the test. -/
def LowerTest : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (x : Site d) (L : ℕ) (W : Finset (Site d))
    (t t' bd : Site d → ℕ) (e : DirSt d) (b : HtSt R d),
    centred x L ∪ outerBd (centred x L) ⊆ W → (∀ y ∈ centred x L, t y ≤ t' y) →
    (∀ y ∈ outerBd (centred x L), (bd y : ℕ∞) ≤ jumps W t' e b y) →
    ∀ y ∈ centred x L, testJumps (centred x L) t bd e b y ≤ jumps W t' e b y

/-! ### Fixation below the density -/

/-- `GrowthEstimate` (the estimate (grow)). For `0 ≤ p < ρ` there is `κ > 0` such that, except
negligibly in `M`: whenever `x` makes `M` jumps in the stabilization in some finite `W`, with at
most the given input at distance less than `√M` from `x`, a site at distance at most `√M` makes at
least `(1 + κ) M` jumps. -/
def GrowthEstimate : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ →
  ∀ p : ℝ≥0, (p : ℝ) < ρ → ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∀ x : Site d,
    testLaw R d p {ω | ∃ (W : Finset (Site d)) (t : Site d → ℕ),
        (∀ y, (supNorm (y - x) : ℝ) < Real.sqrt M → t y ≤ ω.1 y) ∧ madeJumps W t ω.2 x = M ∧
        ∀ y, (supNorm (y - x) : ℝ) ≤ Real.sqrt M → (madeJumps W t ω.2 y : ℝ) < (1 + κ) * M}
      ≤ ENNReal.ofReal (C / (M : ℝ) ^ N)

/-- `GrowthChain`. If at every good site of value `M ≥ M₀` some site at distance at most `C √M`
has at least the value `(1 + κ) M`, and the values are bounded, then from every site of value at
least `M₀` one comes to a site of value at least `M₀` that is not good, within the distance `C' √M`,
where `M` is the value of the last good site before it and `C'` depends on `κ` and `C` only. -/
def GrowthChain : Prop :=
  ∀ (d : ℕ) [NeZero d] (κ C : ℝ), 0 < κ → 0 ≤ C → ∃ C' : ℝ, 0 < C' ∧
    ∀ (u : Site d → ℕ) (good : Site d → Prop) (M₀ : ℕ), 1 ≤ M₀ → (∃ n : ℕ, ∀ y, u y ≤ n) →
      (∀ x, good x → M₀ ≤ u x → ∃ y, (supNorm (y - x) : ℝ) ≤ C * Real.sqrt (u x) ∧
        (1 + κ) * (u x : ℝ) ≤ u y) →
      ∀ x₀, M₀ ≤ u x₀ → ∃ y, M₀ ≤ u y ∧ ¬ good y ∧
        (y = x₀ ∨ ∃ x, good x ∧ M₀ ≤ u x ∧ (1 + κ) * (u x : ℝ) ≤ u y ∧
          (supNorm (x - x₀) : ℝ) ≤ C' * Real.sqrt (u x) ∧
          (supNorm (y - x₀) : ℝ) ≤ C' * Real.sqrt (u x))

/-- `FixationBelow`. There is fixation below the density. -/
def FixationBelow : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ →
    ∀ p : ℝ≥0, (p : ℝ) < ρ → StoredChips.Fixates R d p

/-! ### Fixation above the density -/

/-- `LimitsUnderFixation`. Under fixation at `p > 0` the limits of the jump counts along the centred
cubes are almost surely finite at every site, also after every finite addition to the input; and the
lower test holds for these limits. -/
def LimitsUnderFixation : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d],
    (∀ p : ℝ≥0, 0 < p → StoredChips.Fixates R d p → ∀ᵐ ω ∂testLaw R d p,
      ∀ s : Site d → ℕ, (Function.support s).Finite → ∀ x, limJumps (ω.1 + s) ω.2 x ≠ ⊤) ∧
    ∀ (x : Site d) (L : ℕ) (t t' bd : Site d → ℕ) (ω : DirSt d × HtSt R d),
      (∀ y ∈ centred x L, t y ≤ t' y) →
      (∀ y ∈ outerBd (centred x L), (bd y : ℕ∞) ≤ limJumps t' ω y) →
      ∀ y ∈ centred x L, testJumps (centred x L) t bd ω.1 ω.2 y ≤ limJumps t' ω y

/-- The expansion fails at `x` from the radius `r` to `r + 1`: for some input `t'` that is
at least the given one, the limits `U'` are at least `w_r` everywhere, but less than `w_(r+1)` at
`x`. A number `n` is at least `w` when it is at least `⌈w⌉`. -/
def expandFail {R : Rule} {d : ℕ} (a : ℝ) (r : ℕ) (x : Site d) :
    Set ((Site d → ℕ) × DirSt d × HtSt R d) :=
  {ω | ∃ t' : Site d → ℕ, ω.1 ≤ t' ∧ (∀ y, (⌈bump a r y⌉₊ : ℕ∞) ≤ limJumps t' ω.2 y) ∧
    limJumps t' ω.2 x < ⌈bump a (r + 1) x⌉₊}

/-- `InnerExpansion`. At the inner sites, `|x| ≤ (1 - β) r`, the expansion fails with negligible
probability; here `a = (p - ρ) / 2`. -/
def InnerExpansion : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ → ∀ p : ℝ≥0, ρ < p →
  ∀ (β : ℝ) (N : ℕ), 0 < β → β < 1 → ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → ∀ x : Site d,
    normSq x ≤ ((1 - β) * r) ^ 2 →
      testLaw R d p (expandFail (((p : ℝ) - ρ) / 2) r x) ≤ ENNReal.ofReal (C / (r : ℝ) ^ N)

/-- `ExitDisplacement`. For the exit displacement `Y` of the walk from the centre of `Q_L(x)` and
a unit vector `e`: `E (e · Y)^2 = τ_Q / d` and `E (-e · Y)_+ ≥ L / (2 d^(3/2))`, with `H_Q` for the
means; and a lower bound for `H_Q w_r` at the centre when `|x| ≤ r + 1`. In the last bound the term
`2 r + 1` stands for `3 β r^2` of the paper, which is larger for large `r`. -/
def ExitDisplacement : Prop :=
  ∀ (d : ℕ) [NeZero d] (x : Site d) (L : ℕ), 1 ≤ L →
    (∀ e : Fin d → ℝ, ∑ i, e i ^ 2 = 1 →
      harm (centred x L) (fun y => (∑ i, e i * ((y i : ℝ) - x i)) ^ 2) x
          = gpot (centred x L) 1 x / d ∧
        (L : ℝ) / (2 * (d * Real.sqrt d))
          ≤ harm (centred x L) (fun y => max (-∑ i, e i * ((y i : ℝ) - x i)) 0) x) ∧
    ∀ (a : ℝ) (r : ℕ), 0 < a → normSq x ≤ ((r : ℝ) + 1) ^ 2 →
      a * (Real.sqrt (normSq x) * L / (d * Real.sqrt d) - (2 * r + 1) - d * (L : ℝ) ^ 2)
        ≤ harm (centred x L) (bump a r) x

/-- `ExpansionEverywhere`. Except with probability negligible in `r` the expansion from `r` to `r +
1` fails at no site. The outer sites are treated here, with `β` chosen for them; the inner ones are
those of `InnerExpansion`. -/
def ExpansionEverywhere : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ → ∀ p : ℝ≥0, ρ < p →
  ∀ N : ℕ, ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
    testLaw R d p (⋃ x : Site d, expandFail (((p : ℝ) - ρ) / 2) r x)
      ≤ ENNReal.ofReal (C / (r : ℝ) ^ N)

/-- `FixationFailsAbove`. Above the density fixation does not hold almost surely. -/
def FixationFailsAbove : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ →
    ∀ p : ℝ≥0, ρ < p → ¬ StoredChips.Fixates R d p

end HeightStacks.Threshold
