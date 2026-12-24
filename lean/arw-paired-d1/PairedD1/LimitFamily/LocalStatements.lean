/-
Activated random walk in dimension one: the discrete statements of the locality proof
(lines 1041 to 1098, used again at lines 1572 to 1590).

Definitions and statements.
-/

import PairedD1.Common.Source
import PairedD1.Common.Scales
import PairedD1.Common.Kept
import PairedD1.Maps.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-! ### `paths:eq:local` (lines 1047 to 1050) -/

/-- All least solutions on the length `n' j`, with `n' j / N -> l`, at all integer inputs of size
at most `h D_n` at once. `C` is chosen before `l`, `h` and `t`; the `o(1)` of the text is the
`ε`, for fixed `l`, `h`, `t`. The phases are arbitrary. -/
def LocalStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S → RateHyp S →
    B < 2 / 3 → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℝ), 0 < l → ∀ n' : ℕ → ℕ,
      Tendsto (fun j => (n' j : ℝ) / S.n j) atTop (𝓝 l) → ∀ h t : ℝ, 1 ≤ h → 1 ≤ t →
      ∀ θ : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        lawLeft lam {ω | ∃ a c : ℤ,
          |(a : ℝ)| ≤ h * bigD (S.Q j) (n' j) ∧ |(c : ℝ)| ≤ h * bigD (S.Q j) (n' j) ∧
          ∃ i : Fin (n' j), C * (h + t) * bigD (S.Q j) (n' j)
            < |(zsolS (balanced (lam.rho) (θ j)) ω 0 (n' j) a c i : ℝ)|
              + |(ysolS (balanced (lam.rho) (θ j)) ω 0 (n' j) a c i : ℝ)|}
          ≤ ENNReal.ofReal (C * Real.exp (-t) + ε)

/-! ### The coupling of the gap lists (lines 1088 to 1091) -/

/-- The stacks of both kinds at the site `x`, read from the index `o` on. -/
def readFrom (ω : LineEnv) (x o : ℤ) : (ℤ → Bool) × (ℤ → Bool) :=
  (fun k => ω.1 x (o + k), fun k => ω.2 x (o + k))

/-- Finitely many centres `δ j i`, counted in left jumps, for the site `i + 1`, each a function
of the sites `1, ..., i` (as `dlt` is), and one radius `r j` for each copy. The copies `W j` are
mutually independent with the law `P^L`. At each site where the index ranges
`δ j i + [-r j, r j]` are disjoint, every copy has the entries of the given stacks, read from the
left jump `δ j i`, on all gaps of index at most `r j` in absolute value: from the left jump
`-r j` up to, not including, the left jump `r j + 1`. -/
def GapCoupling (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ (n K : ℕ) (δ : Fin K → ℕ → LineEnv → ℤ),
    (∀ j i, Measurable (δ j i)) →
    (∀ (j : Fin K) (i : ℕ) (ω ω' : LineEnv),
      (∀ x : ℤ, 1 ≤ x → x ≤ i → ω.1 x = ω'.1 x ∧ ω.2 x = ω'.2 x) → δ j i ω = δ j i ω') →
    ∀ r : Fin K → ℕ,
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (ω₀ : Ω' → LineEnv)
      (W : Fin K → Ω' → LineEnv), IsProbabilityMeasure μ ∧ Measurable ω₀ ∧
      (∀ j, Measurable (W j)) ∧ μ.map ω₀ = lawLeft lam ∧ (∀ j, μ.map (W j) = lawLeft lam) ∧
      iIndepFun W μ ∧
      ∀ᵐ w ∂μ, ∀ i < n,
        (∀ j j', j ≠ j' → (r j : ℤ) + r j' < |δ j i (ω₀ w) - δ j' i (ω₀ w)|) →
        ∀ j,
          let e := readFrom (ω₀ w) (i + 1) (leftIdx ((ω₀ w).1 (i + 1)) (δ j i (ω₀ w)))
          ∀ k : ℤ, leftIdx e.1 (-(r j : ℤ)) ≤ k → k < leftIdx e.1 ((r j : ℤ) + 1) →
            (W j w).1 (i + 1) k = e.1 k ∧ (W j w).2 (i + 1) k = e.2 k

/-! ### From the discrete maps to the limit (lines 1093 to 1098 and 1588 to 1590) -/

/-- At level `i` there is a coupling of the given stacks with mutually independent stacks `W j`
such that, outside probability `p + ε`, for every copy: the input translations `da`, `dc` are
within `ε` of `(α j, γ j)` in input units, the response shifts `z` within `ε` of the affine term
`((α - γ) / l, (γ - α) / l)` in response units, and the map of the given stacks on `(0, l]` at
`(a, c)` is the map of `W j` at the translated inputs, shifted by `z`, on the whole box of radius
`h j + g` input units around `(α j, γ j)`: the boxes enlarged by the margin `g` (line 1583; line
1095 takes `g = l q(l)`). -/
def DiscAgree (lam : Model) (θ : ℝ) (S : Scales) (i : ℕ) (l : ℚ) {K : ℕ} (α γ h : Fin K → ℝ)
    (g p ε : ℝ) : Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (ω₀ : Ω' → LineEnv)
    (W : Fin K → Ω' → LineEnv) (da dc : Fin K → Ω' → ℤ) (z : Fin K → Ω' → ℝ × ℝ),
    IsProbabilityMeasure μ ∧ Measurable ω₀ ∧ (∀ j, Measurable (W j)) ∧
    (∀ j, Measurable (da j)) ∧ (∀ j, Measurable (dc j)) ∧ (∀ j, Measurable (z j)) ∧
    μ.map ω₀ = lawLeft lam ∧ (∀ j, μ.map (W j) = lawLeft lam) ∧ iIndepFun W μ ∧
    μ {w | ∃ j : Fin K,
        ε < |(da j w : ℝ) / S.inUnit i - α j| ∨ ε < |(dc j w : ℝ) / S.inUnit i - γ j| ∨
        ε < |(z j w).1 / S.unit i - (α j - γ j) / l| ∨
        ε < |(z j w).2 / S.unit i - (γ j - α j) / l| ∨
        ∃ a c : ℤ, |(a : ℝ) / S.inUnit i - α j| ≤ h j + g ∧
          |(c : ℝ) / S.inUnit i - γ j| ≤ h j + g ∧
          resp lam θ (ω₀ w) 0 ⌊(S.n i : ℚ) * l⌋.toNat a c
            ≠ resp lam θ (W j w) 0 ⌊(S.n i : ℚ) * l⌋.toNat (a - da j w) (c - dc j w) + z j w}
      ≤ ENNReal.ofReal (p + ε)

/-- Agreement of the discrete maps outside probability `p + o(1)` gives a coupling of the
limiting map with independent copies of itself that agree with it on the boxes outside
probability `p`. -/
def LimitCoupling (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S →
  ∀ (φ : ℕ → ℕ), StrictMono φ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ),
    IsLimitFamily P F G R lam κ q S φ →
  ∀ (l : ℚ), 0 < l → ∀ (K : ℕ) (α γ h : Fin K → ℝ) (p : ℝ), (∀ j, 0 ≤ h j) → 0 ≤ p →
  ∀ g : ℝ, 0 < g → ∀ θ : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      DiscAgree lam (θ (φ j)) S (φ j) l α γ h g p ε) →
  ∃ Γ : Measure (MapData × (Fin K → MapData)), IsProbabilityMeasure Γ ∧
    Γ.map Prod.fst = mapLaw P F G l ∧
    Γ.map Prod.snd = Measure.pi (fun _ => mapLaw P F G l) ∧
    Γ {x | ∃ (j : Fin K) (a c : ℝ), |a - α j| ≤ h j ∧ |c - γ j| ≤ h j ∧
        x.1.ev a c ≠ (x.2 j).ev a c}
      ≤ ENNReal.ofReal p

end ArwHyper.Paths
