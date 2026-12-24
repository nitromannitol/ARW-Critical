/-
The steps of the proof of the limiting family of response maps on the line, for abstract scales and
a general model.

There are two layers. The statements `...Stmt` are what one step concludes. The types `L...` are the
steps themselves: what a step may use, and what it has to prove. The middle of the proof is the
structure `Rep`: one probability space carrying, at every level, copies of countably many discrete
quantities, which converge almost surely. The limiting maps `limF`, `limG`, `limR` are explicit
functions of the limit of these copies.
-/

import PairedD1.Common.Kept

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-! ## The discrete side -/

/-- The two responses as integers. -/
noncomputable def respI (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) : ℤ × ℤ :=
  (⌊(resp lam θ ω u m a c).1⌋, ⌊(resp lam θ ω u m a c).2⌋)

/-- The interval of the sites `u+1, ..., u+m`, cut after `k` sites: the number of jumps arriving
at the left portion from the right, and the right response of the left portion. -/
noncomputable def cutInt (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (k m : ℕ) (a c : ℤ) : ℤ × ℤ :=
  if h : 0 < k ∧ k < m then
    let y := sol lam θ ω u m a c
    let s : ℤ := count (ω.1 (u + k + 1)) {false} (y ⟨k, h.2⟩)
    let r : ℤ := count (ω.1 (u + k)) {true} (y ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) h.2⟩)
    (s, s - r)
  else (0, 0)

/-! ### The line -/

/-- The facts on least solutions that hold for every input at once, lines 399-405 and 747-749. -/
def LineSolveStmt (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ᵐ ω ∂lawLeft lam, ∀ (θ : ℝ) (u : ℤ) (m : ℕ),
    (∀ a c a' c' : ℤ, a ≤ a' → c ≤ c' →
      (a : ℝ) - (resp lam θ ω u m a c).1 ≤ a' - (resp lam θ ω u m a' c').1 ∧
      (c : ℝ) - (resp lam θ ω u m a c).2 ≤ c' - (resp lam θ ω u m a' c').2) ∧
    (∀ a : ℤ, Antitone fun c : ℤ => (resp lam θ ω u m a c).1) ∧
    (∀ c : ℤ, Antitone fun a : ℤ => (resp lam θ ω u m a c).2) ∧
    (∀ a c : ℤ, |(resp lam θ ω u m a c).1 + (resp lam θ ω u m a c).2| ≤ m)

/-! ### One cut of the discrete system -/

/-- The discrete cut, lines 942-946: the cut input is the least `s` with `H s + J (s - H s) >= 0`,
and the responses of the whole interval are those of the two portions. -/
def LineCutStmt (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ᵐ ω ∂lawLeft lam, ∀ (θ : ℝ) (u : ℤ) (k m : ℕ), 0 < k → k < m →
    ∀ a c : ℤ,
      let s := (cutInt lam θ ω u k m a c).1
      let h := (cutInt lam θ ω u k m a c).2
      let H : ℤ → ℤ := fun v => (respI lam θ ω u k a v).2
      IsLeast {v : ℤ | 0 ≤ H v + (respI lam θ ω (u + k) (m - k) (v - H v) c).1} s ∧
      H s = h ∧
      H s + (respI lam θ ω (u + k) (m - k) (s - H s) c).1 = 0 ∧
      resp lam θ ω u m a c
        = ((resp lam θ ω u k a s).1, (resp lam θ ω (u + k) (m - k) (s - h) c).2)

/-- One-sided comparison, `scale:eq:oneside` (lines 494-500), for the first and the last `r`
sites, with the inside input taken at either end. -/
def OneSidedStmt (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ᵐ ω ∂lawLeft lam, ∀ (θ : ℝ) (u : ℤ) (r m : ℕ), 0 < r → r < m →
    ∀ a c a' c' : ℤ, a ≤ a' → c ≤ c' →
      (cutInt lam θ ω u r m a c).1 ≤ (cutInt lam θ ω u r m a' c').1 ∧
      (∀ v ∈ [(cutInt lam θ ω u r m a c).1, (cutInt lam θ ω u r m a' c').1],
        (resp lam θ ω u m a' c').1 - (resp lam θ ω u m a c).1
          ≤ (resp lam θ ω u r a' v).1 - (resp lam θ ω u r a v).1) ∧
      (∀ w ∈ [(cutInt lam θ ω u (m - r) m a c).1 - (cutInt lam θ ω u (m - r) m a c).2,
          (cutInt lam θ ω u (m - r) m a' c').1 - (cutInt lam θ ω u (m - r) m a' c').2],
        (resp lam θ ω u m a' c').2 - (resp lam θ ω u m a c).2
          ≤ (resp lam θ ω (u + (m - r : ℕ)) r w c').2 - (resp lam θ ω (u + (m - r : ℕ)) r w c).2)

/-- The cut input and the cut flux are tight, for portions of comparable lengths (line 948). -/
def CutTightStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B τ A : ℝ), Consts 𝓜 lam b B → 0 < τ → 0 ≤ A → ∀ ε : ℝ, 0 < ε →
    ∃ (K Q0 : ℝ) (m0 : ℕ), ∀ (n : ℕ) (Q : ℕ → ℝ), ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
      ∀ (θ : ℝ) (u : ℤ) (k m : ℕ), m0 ≤ k → m0 ≤ m - k → 0 < k → k < m → m ≤ n →
        τ * m ≤ k → τ * m ≤ ((m - k : ℕ) : ℝ) →
        ∀ a c : ℤ, |(a : ℝ)| ≤ A * bigD Q m → |(c : ℝ)| ≤ A * bigD Q m →
          lawLeft lam {ω | K * bigD Q m < |((cutInt lam θ ω u k m a c).1 : ℝ)| ∨
            K * Q m < |((cutInt lam θ ω u k m a c).2 : ℝ)|} ≤ ENNReal.ofReal ε

/-! ### Increases and oscillation -/

/-- Anchors: zero translated to near a given point (lines 786-797 and 917). The left input `A` is
fixed, the right input `Δ` is random, and `j` is the shift of the two responses. -/
def AnchorStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B : ℝ), Consts 𝓜 lam b B → ∀ R δ η : ℝ, 0 < δ → 0 < η →
    ∃ (Q0 : ℝ) (m0 : ℕ), ∀ (n : ℕ) (Q : ℕ → ℝ), ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
      ∀ m : ℕ, m0 ≤ m → 1 ≤ m → m ≤ n → ∀ θ α γ : ℝ, |α| ≤ R → |γ| ≤ R →
        ∃ (T : LineEnv → LineEnv) (Δ : LineEnv → ℤ) (A j : ℤ),
          MeasurePreserving T (lawLeft lam) (lawLeft lam) ∧ Measurable Δ ∧
          (∀ᵐ ω ∂lawLeft lam,
            resp lam θ ω 0 m A (Δ ω) = resp lam θ (T ω) 0 m 0 0 + (-(j : ℝ), (j : ℝ))) ∧
          |(A : ℝ) - α * bigD Q m| ≤ δ * bigD Q m ∧
          |(j : ℝ) - (γ - α) * Q m| ≤ δ * Q m ∧
          lawLeft lam {ω | δ * bigD Q m < |(Δ ω : ℝ) - γ * bigD Q m|} ≤ ENNReal.ofReal η

/-- The two anchors of line 915, at `(α, γ) ∓ (2δ, 2δ)`: with high probability there are actual
inputs within `δ` of both centres, in input units, whose responses differ by at most `ε` response
units. `δ` can be taken below any given bound. The windows bracket the box of radius `δ` of
`OscStmt`. -/
def AnchorGapStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B : ℝ), Consts 𝓜 lam b B → ∀ α γ ε δ₁ : ℝ, 0 < ε → 0 < δ₁ →
    ∃ (δ Q0 : ℝ) (m0 : ℕ), 0 < δ ∧ δ ≤ δ₁ ∧
      ∀ (n : ℕ) (Q : ℕ → ℝ), ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
      ∀ m : ℕ, m0 ≤ m → 1 ≤ m → m ≤ n → ∀ θ : ℝ,
        lawLeft lam {ω | ¬ ∃ a c a' c' : ℤ,
          |(a : ℝ) - (α - 2 * δ) * bigD Q m| ≤ δ * bigD Q m ∧
          |(c : ℝ) - (γ - 2 * δ) * bigD Q m| ≤ δ * bigD Q m ∧
          |(a' : ℝ) - (α + 2 * δ) * bigD Q m| ≤ δ * bigD Q m ∧
          |(c' : ℝ) - (γ + 2 * δ) * bigD Q m| ≤ δ * bigD Q m ∧
          bigger (resp lam θ ω 0 m a c - resp lam θ ω 0 m a' c') ≤ ε * Q m}
          ≤ ENNReal.ofReal ε

/-! ## The countable family and its representation (lines 922 and 948) -/

/-- Names of the countably many quantities: values at rational inputs, largest increases on a box
`K` at mesh `2 ^ (-k)`, and cuts at rational inputs. -/
abbrev Coord : Type :=
  (ℚ × ℚ × ℚ × ℚ × Bool) ⊕ (ℚ × ℚ × ℕ × ℕ) ⊕ (ℚ × ℚ × ℚ × ℚ × ℚ × Bool)

/-- Response `s` (`false` left, `true` right) on `(x, y]` at the rational inputs `a`, `c`. -/
def vc (x y a c : ℚ) (s : Bool) : Coord := .inl (x, y, a, c, s)

def rc (x y : ℚ) (K k : ℕ) : Coord := .inr (.inl (x, y, K, k))

/-- `s = false`: the cut input; `s = true`: the cut flux. -/
def cc (x w y a c : ℚ) (s : Bool) : Coord := .inr (.inr (x, w, y, a, c, s))

def pick (s : Bool) (p : ℝ × ℝ) : ℝ := if s then p.2 else p.1

/-- The largest positive increase of either normalized response over ordered integer inputs in
the box `K` (in input units) at distance at most `2 ^ (-k)`. -/
noncomputable def riseSup (lam : Model) (θ : ℝ) (S : Scales) (j : ℕ) (x y : ℚ) (K k : ℕ) (ω : LineEnv) :
    ℝ :=
  let N : ℤ := ⌊(K : ℝ) * S.inUnit j⌋
  let box := Finset.Icc (-N) N
  ((box ×ˢ box) ×ˢ (box ×ˢ box)).fold max 0 fun p =>
    if p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 ∧ ((p.2.1 - p.1.1 : ℤ) : ℝ) ≤ S.inUnit j / 2 ^ k ∧
        ((p.2.2 - p.1.2 : ℤ) : ℝ) ≤ S.inUnit j / 2 ^ k then
      max ((discAt lam θ S j x y p.2.1 p.2.2 ω).1 - (discAt lam θ S j x y p.1.1 p.1.2 ω).1)
        ((discAt lam θ S j x y p.2.1 p.2.2 ω).2 - (discAt lam θ S j x y p.1.1 p.1.2 ω).2)
    else 0

/-- The family at level `j`, at the phase `θ j`. It is `0` at indices that are not intervals. -/
noncomputable def coord (lam : Model) (S : Scales) (j : ℕ) (ω : LineEnv) : Coord → ℝ
  | .inl (x, y, a, c, s) =>
      if x < y then
        pick s (discAt lam (S.θ j) S j x y ⌊S.inUnit j * a⌋ ⌊S.inUnit j * c⌋ ω)
      else 0
  | .inr (.inl (x, y, K, k)) => if x < y then riseSup lam (S.θ j) S j x y K k ω else 0
  | .inr (.inr (x, w, y, a, c, s)) =>
      if h : x < w ∧ w < y then
        pick s (discCut lam (S.θ j) S j ⟨x, w, y, h.1, h.2, a, c⟩ ω)
      else 0

/-- One probability space with copies of the family at the levels `φ j`, converging almost
surely. -/
structure Rep (lam : Model) (S : Scales) (φ : ℕ → ℕ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  Yd : ℕ → Ω → Coord → ℝ
  Y : Ω → Coord → ℝ
  meas_d : ∀ j, Measurable (Yd j)
  meas : Measurable Y
  law : ∀ j, P.map (Yd j) = (lawLeft lam).map fun ω => coord lam S (φ j) ω
  conv : ∀ᵐ ω ∂P, Tendsto (fun j => Yd j ω) atTop (𝓝 (Y ω))

attribute [instance] Rep.mΩ Rep.prob

/-- The countable family is measurable (line 922). -/
def CoordMeasStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (S : Scales), lam ∈ 𝓜 → ∀ j, Measurable fun ω => coord lam S j ω

/-- Each member of the family is tight (lines 922 and 948). -/
def CoordTailStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S →
    ∀ i : Coord, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ j in atTop,
      lawLeft lam {ω | K < |coord lam S j ω i|} ≤ ENNReal.ofReal ε

/-- The family is measurable and each of its members is tight. -/
def CoordTightStmt (𝓜 : Set Model) : Prop := CoordMeasStmt 𝓜 ∧ CoordTailStmt 𝓜

/-- Countably many tight real variables have a subsequence with copies that converge almost
surely. No model here. -/
def SubseqRepStmt : Prop :=
  ∀ (E ι : Type) [MeasurableSpace E] [Countable ι] (μ : Measure E) [IsProbabilityMeasure μ]
    (X : ℕ → E → ι → ℝ), (∀ j, Measurable (X j)) →
    (∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ j in atTop, μ {e | K < |X j e i|} ≤ ENNReal.ofReal ε) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
        ∃ (Yd : ℕ → Ω → ι → ℝ) (Y : Ω → ι → ℝ), (∀ j, Measurable (Yd j)) ∧ Measurable Y ∧
          (∀ j, P.map (Yd j) = μ.map (X (φ j))) ∧
          ∀ᵐ ω ∂P, Tendsto (fun j => Yd j ω) atTop (𝓝 (Y ω))

/-! ## The limiting maps (lines 924-929) -/

/-- A dyadic number strictly below `a`, at distance at most `2 ^ (-n)`. -/
noncomputable def dyadBelow (n : ℕ) (a : ℝ) : ℚ := ((⌈a * 2 ^ n⌉ - 1 : ℤ) : ℚ) / 2 ^ n

/-- The extension of a function of two rationals from strictly below. -/
noncomputable def ext2 (f : ℚ → ℚ → ℝ) (a c : ℝ) : ℝ :=
  limsup (fun n => f (dyadBelow n a) (dyadBelow n c)) atTop

/-- The rational pairs that tend to `(a, c)` from strictly below. -/
noncomputable def ratBelow (a c : ℝ) : Filter (ℚ × ℚ) :=
  comap (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c))

/-- Positive increases are uniformly small on boxes. -/
def SmallRise (f : ℚ → ℚ → ℝ) : Prop :=
  ∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ p p' : ℚ × ℚ,
    |(p.1 : ℝ)| ≤ M → |(p.2 : ℝ)| ≤ M → |(p'.1 : ℝ)| ≤ M → |(p'.2 : ℝ)| ≤ M → p ≤ p' →
    (p'.1 : ℝ) - p.1 ≤ δ → (p'.2 : ℝ) - p.2 ≤ δ → f p'.1 p'.2 - f p.1 p.2 ≤ ε

/-- What small increases give. No probability here. -/
def ExtStmt : Prop :=
  ∀ f : ℚ → ℚ → ℝ, SmallRise f →
    (∀ a c : ℝ, Tendsto (fun p : ℚ × ℚ => f p.1 p.2) (ratBelow a c) (𝓝 (ext2 f a c))) ∧
    (∀ a c : ℝ, Tendsto (fun p : ℝ × ℝ => ext2 f p.1 p.2) (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c))
      (𝓝 (ext2 f a c))) ∧
    UpperSemicontinuous (fun p : ℝ × ℝ => ext2 f p.1 p.2) ∧
    (∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ p p' : ℝ × ℝ, |p.1| ≤ M → |p.2| ≤ M →
      |p'.1| ≤ M → |p'.2| ≤ M → p ≤ p' → p'.1 - p.1 ≤ δ → p'.2 - p.2 ≤ δ →
      ext2 f p'.1 p'.2 - ext2 f p.1 p.2 ≤ ε) ∧
    (∀ a c : ℝ, Tendsto (fun c' => ext2 f a c') (𝓝[<] c) (𝓝 (ext2 f a c))) ∧
    (∀ a c : ℝ, Tendsto (fun a' => ext2 f a' c) (𝓝[<] a) (𝓝 (ext2 f a c))) ∧
    ((∀ a : ℚ, Antitone fun c : ℚ => f a c) → ∀ a : ℝ, Antitone fun c => ext2 f a c) ∧
    ((∀ c : ℚ, Antitone fun a : ℚ => f a c) → ∀ c : ℝ, Antitone fun a => ext2 f a c)

section Maps

variable {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ)

/-- The limiting left response. -/
noncomputable def limF (x y : ℚ) (a c : ℝ) (ω : r.Ω) : ℝ :=
  ext2 (fun a' c' => r.Y ω (vc x y a' c' false)) a c

/-- The limiting right response. -/
noncomputable def limG (x y : ℚ) (a c : ℝ) (ω : r.Ω) : ℝ :=
  ext2 (fun a' c' => r.Y ω (vc x y a' c' true)) a c

/-- The limiting cut input: the infimum of the rationals at which `H + J` is positive. That this
is the first crossing of the text is part of the conclusion `cut`. -/
noncomputable def limR (x w y : ℚ) (a c : ℝ) (ω : r.Ω) : ℝ :=
  (⨅ (s : ℚ) (_ : 0 < limG r x w a s ω + limF r w y s c ω), (((s : ℝ)) : EReal)).toReal

end Maps

open Classical in
/-- A rational `a'` with `⌊D * a'⌋ = a`, when there is one. -/
noncomputable def ratIn (D : ℝ) (a : ℤ) : ℚ :=
  if h : ∃ a' : ℚ, ⌊D * a'⌋ = a then h.choose else 0

section Copies

variable {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ)

/-- The copy of the normalized responses at integer inputs. -/
noncomputable def ydisc (j : ℕ) (x y : ℚ) (a c : ℤ) (ω : r.Ω) : ℝ × ℝ :=
  (r.Yd j ω (vc x y (ratIn (S.inUnit (φ j)) a) (ratIn (S.inUnit (φ j)) c) false),
    r.Yd j ω (vc x y (ratIn (S.inUnit (φ j)) a) (ratIn (S.inUnit (φ j)) c) true))

/-- The copy of the normalized cut at integer inputs. -/
noncomputable def ycut (j : ℕ) (x w y : ℚ) (a c : ℤ) (ω : r.Ω) : ℝ × ℝ :=
  (r.Yd j ω (cc x w y (ratIn (S.inUnit (φ j)) a) (ratIn (S.inUnit (φ j)) c) false),
    r.Yd j ω (cc x w y (ratIn (S.inUnit (φ j)) a) (ratIn (S.inUnit (φ j)) c) true))

end Copies

/-- Every statement on a representation begins like this. -/
def OnReps (𝓜 : Set Model) (C : ∀ (lam : Model) (_b _B _κ : ℝ) (_q : ℝ → ℝ) (S : Scales) (φ : ℕ → ℕ), Rep lam S φ → Prop) :
    Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ r : Rep lam S φ, C lam b B κ q S φ r

/-- The rational values of the limit have small increases and are monotone in the opposite
input, lines 924-925. The last clause says that the limits of the largest increases
(`riseSup`) tend to zero with the mesh. -/
def SmallStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ _ _ _ r => ∀ x y : ℚ, x < y → ∀ᵐ ω ∂r.P,
    SmallRise (fun a c => r.Y ω (vc x y a c false)) ∧
    SmallRise (fun a c => r.Y ω (vc x y a c true)) ∧
    (∀ a : ℚ, Antitone fun c : ℚ => r.Y ω (vc x y a c false)) ∧
    (∀ c : ℚ, Antitone fun a : ℚ => r.Y ω (vc x y a c true)) ∧
    ∀ K : ℕ, Tendsto (fun k => r.Y ω (rc x y K k)) atTop (𝓝 0)

/-- `critical:eq:usc`, lines 925-927, along all integer inputs at once. -/
def UscStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ _ S φ r => ∀ x y : ℚ, x < y → ∀ᵐ ω ∂r.P,
    ∀ (a c : ℕ → ℤ) (α γ : ℝ),
      Tendsto (fun j => (a j : ℝ) / S.inUnit (φ j)) atTop (𝓝 α) →
      Tendsto (fun j => (c j : ℝ) / S.inUnit (φ j)) atTop (𝓝 γ) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, (ydisc r j x y (a j) (c j) ω).1 ≤ limF r x y α γ ω + ε ∧
        (ydisc r j x y (a j) (c j) ω).2 ≤ limG r x y α γ ω + ε

/-- Small increases and upper semicontinuity, lines 924-927. -/
def RisesStmt (𝓜 : Set Model) : Prop := SmallStmt 𝓜 ∧ UscStmt 𝓜

/-- Continuity at deterministic points and convergence of the copies there, lines 928-929. -/
def PointsStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ _ S φ r => ∀ x y : ℚ, x < y → ∀ α γ : ℝ,
    (∀ᵐ ω ∂r.P, ContinuousAt (fun p : ℝ × ℝ => (limF r x y p.1 p.2 ω, limG r x y p.1 p.2 ω))
      (α, γ)) ∧
    ∀ a c : ℕ → ℤ, Tendsto (fun j => (a j : ℝ) / S.inUnit (φ j)) atTop (𝓝 α) →
      Tendsto (fun j => (c j : ℝ) / S.inUnit (φ j)) atTop (𝓝 γ) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => r.P {ω | ε < bigger (ydisc r j x y (a j) (c j) ω
        - (limF r x y α γ ω, limG r x y α γ ω))}) atTop (𝓝 0)

/-- The conclusion `inputCont`, at all levels. -/
def InputContStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S →
    ∀ (x y : ℚ), x < y → ∀ (α γ : ℝ) (a c : ℕ → ℤ),
    Tendsto (fun j => (a j : ℝ) / S.inUnit j) atTop (𝓝 α) →
    Tendsto (fun j => (c j : ℝ) / S.inUnit j) atTop (𝓝 γ) → ∀ (θ : ℕ → ℝ) (ε : ℝ), 0 < ε →
    Tendsto (fun j => lawLeft lam {ω | ε < bigger
      (discAt lam (θ j) S j x y (a j) (c j) ω
        - discAt lam (θ j) S j x y ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋ ω)}) atTop (𝓝 0)

/-! ### Symmetries -/

/-- The conclusion `indep`. -/
def IndepStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ _ _ _ r => ∀ (k : ℕ) (p : Fin (k + 1) → ℚ), StrictMono p →
    iIndepFun (fun (i : Fin k) (ω : r.Ω)
      (s : {s : ℚ × ℚ // p i.castSucc ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ p i.succ}) (a c : ℝ) =>
      (limF r s.1.1 s.1.2 a c ω, limG r s.1.1 s.1.2 a c ω)) r.P

/-- The conclusion `inputShift`. -/
def ShiftInputStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ _ _ _ r => ∀ (x y : ℚ), x < y → ∀ α γ : ℝ,
    r.P.map (fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) x y (p.1 + α) (p.2 + γ) ω)
      = r.P.map (fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) x y p.1 p.2 ω)

/-- The conclusion `anyPhase`. -/
def AnyPhaseStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun lam _ _ _ _ S φ r => ∀ θ : ℕ → ℝ, ∀ (k : ℕ) (e : Fin k → Eval)
    (f : BoundedContinuousFunction (Fin k → ℝ × ℝ) ℝ),
    Tendsto (fun j => ∫ ω, f (fun i => disc lam (θ (φ j)) S (φ j) (e i) ω) ∂lawLeft lam) atTop
      (𝓝 (∫ ω, f (fun i => val (limF r) (limG r) (e i) ω) ∂r.P))

/-- One cut with a short portion. The input that enters the long portion at the cut is
the outer input of the short one, up to `o(1)` as the short portion becomes small. -/
def ShortCutStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B A : ℝ), Consts 𝓜 lam b B → 0 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ M η₀ : ℝ, 0 < η₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ (Q0 : ℝ) (m0 : ℕ), ∀ (n : ℕ) (Q : ℕ → ℝ),
      ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → ∀ (θ : ℝ) (u : ℤ) (k m : ℕ), m0 ≤ m → m ≤ n →
        0 < k → k < m → ∀ a c : ℤ, |(a : ℝ)| ≤ A * bigD Q m → |(c : ℝ)| ≤ A * bigD Q m →
          (η * m ≤ ((m - k : ℕ) : ℝ) → ((m - k : ℕ) : ℝ) ≤ 2 * η * m →
            lawLeft lam {ω | M * η * (1 + Real.log (1 / η)) * bigD Q m
              < |((cutInt lam θ ω u k m a c).1 : ℝ) - c|} ≤ ENNReal.ofReal ε) ∧
          (η * m ≤ (k : ℝ) → (k : ℝ) ≤ 2 * η * m →
            lawLeft lam {ω | M * η * (1 + Real.log (1 / η)) * bigD Q m
              < |(((cutInt lam θ ω u k m a c).1 - (cutInt lam θ ω u k m a c).2 : ℤ) : ℝ) - a|}
              ≤ ENNReal.ofReal ε)

/-- The conclusion `shift`. -/
def ShiftSpaceStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ _ _ _ r => ∀ (s : ℚ) (k : ℕ) (e : Fin k → Eval),
    r.P.map (fun ω i => val (limF r) (limG r) ⟨(e i).x + s, (e i).y + s,
      add_lt_add_left (e i).hxy s, (e i).a, (e i).c⟩ ω)
      = r.P.map (fun ω i => val (limF r) (limG r) (e i) ω)

/-! ### Moments and norms -/

/-- The exponential norm is continuous under convergence in law with all exponential
moments bounded. No model here. -/
def NormLimitStmt : Prop :=
  ∀ (E Ω : Type) [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure E) (P : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] (X : ℕ → E → ℝ) (Z : Ω → ℝ),
    (∀ j, Measurable (X j)) → Measurable Z → (∀ j e, 0 ≤ X j e) → (∀ ω, 0 ≤ Z ω) →
    (∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun j => ∫ e, f (X j e) ∂μ) atTop (𝓝 (∫ ω, f (Z ω) ∂P))) →
    (∀ M : ℝ, ∃ C : ℝ≥0, ∀ᶠ j in atTop, ∫⁻ e, ENNReal.ofReal (Real.exp (M * X j e)) ∂μ ≤ C) →
    Tendsto (fun j => normExp μ (X j)) atTop (𝓝 (normExp P Z))

/-- The conclusions `moment` and `allMoments`. -/
def MomentsStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ q _ _ r =>
    (∀ (x y : ℚ), x < y → ∀ a c : ℝ,
      ∫⁻ ω, ENNReal.ofReal
        (Real.exp (bigger (resid (limF r) (limG r) x y a c ω) / q (y - x))) ∂r.P ≤ 2) ∧
    ∀ M : ℝ, ∃ C : ℝ≥0, ∀ (x y : ℚ), x < y → ∀ a c : ℝ,
      ∫⁻ ω, ENNReal.ofReal
        (Real.exp (M * bigger (resid (limF r) (limG r) x y a c ω) / q (y - x))) ∂r.P ≤ C

/-- The conclusion `boxTail` for one representation. -/
def BoxTailOf {lam : Model} {S : Scales} {φ : ℕ → ℕ} (q : ℝ → ℝ) (r : Rep lam S φ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℚ), x < y → ∀ a₀ c₀ t : ℝ, 1 ≤ t →
    r.P {ω | ∃ a c : ℝ, |a - a₀| ≤ (y - x) * q (y - x) ∧ |c - c₀| ≤ (y - x) * q (y - x) ∧
      C * t * q (y - x) < bigger (resid (limF r) (limG r) x y a c ω)}
      ≤ ENNReal.ofReal (Real.exp (-t))

/-- The tail bound on the boxes. -/
def BoxTailStmt (𝓜 : Set Model) : Prop := OnReps 𝓜 fun _ _ _ _ q _ _ r => BoxTailOf q r

/-- The conclusion `normConv`. -/
def NormConvStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun lam _ _ _ _ S φ r => ∀ (l : ℚ), 0 < l → ∀ (m : ℕ → ℕ),
    Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 (l : ℝ)) →
    Tendsto (fun j => (⨆ θ : ℝ, normExp (lawLeft lam) (fun ω => errZero lam θ ω (m (φ j))))
      / S.unit (φ j)) atTop
      (𝓝 (normExp r.P fun ω => bigger (limF r 0 l 0 0 ω, limG r 0 l 0 0 ω)))

/-! ### The cut of the limit (lines 938-950) -/

/-- First crossings of a function without upward jumps. No probability here. -/
def CrossingStmt : Prop :=
  ∀ T g h : ℝ → ℝ, UpperSemicontinuous T →
    (∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s s' : ℝ, |s| ≤ M → |s'| ≤ M → s ≤ s' →
      s' - s ≤ δ → T s' - T s ≤ ε) →
    Tendsto T atBot atBot → Tendsto T atTop atTop → Antitone g → Antitone h →
    (∀ u : ℝ, IsLeast {s | u ≤ T s} (sInf {s | u ≤ T s}) ∧ T (sInf {s | u ≤ T s}) = u) ∧
    {u : ℝ | sInf {s | u < T s} ≠ sInf {s | u ≤ T s} ∨
      ¬ ContinuousAt g (sInf {s | u ≤ T s}) ∨
      ¬ ContinuousAt h (sInf {s | u ≤ T s})}.Countable

/-- `H + J` of line 896. -/
noncomputable def crossSum {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ) (x w y : ℚ)
    (a c : ℝ) (ω : r.Ω) (s : ℝ) : ℝ :=
  limG r x w a s ω + limF r w y s c ω

/-- `H + J` tends to minus and plus infinity (line 938). -/
def TailsStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ q _ _ r => BoxTailOf q r → ∀ x w y : ℚ, x < w → w < y → ∀ a c : ℝ,
    ∀ᵐ ω ∂r.P, Tendsto (crossSum r x w y a c ω) atBot atBot ∧
      Tendsto (crossSum r x w y a c ω) atTop atTop

/-- The pairs of an outcome and a level at which the first crossing of `H + J` is exceptional:
the strict and the weak crossing differ, or one of the external functions jumps there. -/
def excLevels {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ) (x w y : ℚ) (a c : ℝ) :
    Set (r.Ω × ℝ) :=
  {z | sInf {s | z.2 < crossSum r x w y a c z.1 s} ≠ sInf {s | z.2 ≤ crossSum r x w y a c z.1 s} ∨
    ¬ ContinuousAt (fun s => limF r x w a s z.1) (sInf {s | z.2 ≤ crossSum r x w y a c z.1 s}) ∨
    ¬ ContinuousAt (fun s => limG r w y s c z.1) (sInf {s | z.2 ≤ crossSum r x w y a c z.1 s})}

/-- The exceptional set is null measurable for the law times Lebesgue measure in the level
(lines 938-940), which the integration over levels needs. -/
def ExcMeasStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ _ _ _ r => ∀ x w y : ℚ, x < w → w < y → ∀ a c : ℝ,
    NullMeasurableSet (excLevels r x w y a c) (r.P.prod volume)

/-- Level zero is not exceptional (line 940). -/
def LevelZeroStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ _ _ _ r => ∀ x w y : ℚ, x < w → w < y → ∀ a c : ℝ, ∀ᵐ ω ∂r.P,
    sInf {s | 0 < crossSum r x w y a c ω s} = sInf {s | 0 ≤ crossSum r x w y a c ω s} ∧
    ContinuousAt (fun s => limF r x w a s ω) (sInf {s | 0 ≤ crossSum r x w y a c ω s}) ∧
    ContinuousAt (fun s => limG r w y s c ω) (sInf {s | 0 ≤ crossSum r x w y a c ω s})

/-- The discrete cut input tends to the first crossing (lines 942-948). -/
def CutInputStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ _ S φ r => ∀ x w y : ℚ, x < w → w < y → ∀ α γ : ℝ, ∀ a c : ℕ → ℤ,
    Tendsto (fun j => (a j : ℝ) / S.inUnit (φ j)) atTop (𝓝 α) →
    Tendsto (fun j => (c j : ℝ) / S.inUnit (φ j)) atTop (𝓝 γ) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun j => r.P {ω | ε < |(ycut r j x w y (a j) (c j) ω).1 - limR r x w y α γ ω|})
      atTop (𝓝 0)

/-- The discrete cut tends to the first crossing, and the cut flux to the right response
of the left portion there (lines 942-948). -/
def CutProbStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ _ S φ r => ∀ x w y : ℚ, x < w → w < y → ∀ α γ : ℝ, ∀ a c : ℕ → ℤ,
    Tendsto (fun j => (a j : ℝ) / S.inUnit (φ j)) atTop (𝓝 α) →
    Tendsto (fun j => (c j : ℝ) / S.inUnit (φ j)) atTop (𝓝 γ) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun j => r.P {ω | ε < bigger (ycut r j x w y (a j) (c j) ω
      - (limR r x w y α γ ω, limG r x w α (limR r x w y α γ ω) ω))}) atTop (𝓝 0)

/-- The conclusion `cut`, lines 893-903. -/
def CutIdStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ _ _ _ _ r =>
    ∀ (x w y : ℚ), x < w → w < y → ∀ a c : ℝ, ∀ᵐ ω ∂r.P,
      IsGLB {s : ℝ | 0 ≤ limG r x w a s ω + limF r w y s c ω} (limR r x w y a c ω) ∧
      limG r x w a (limR r x w y a c ω) ω + limF r w y (limR r x w y a c ω) c ω = 0 ∧
      limF r x y a c ω = limF r x w a (limR r x w y a c ω) ω ∧
      limG r x y a c ω = limG r w y (limR r x w y a c ω) c ω ∧
      ContinuousAt (fun s => limF r x w a s ω) (limR r x w y a c ω) ∧
      ContinuousAt (fun s => limG r w y s c ω) (limR r x w y a c ω)

/-- The conclusion `cutConv`, lines 942-950 and 992. -/
def CutConvStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun lam _ _ _ _ S φ r =>
    ∀ (k k' : ℕ) (e : Fin k → Eval) (g : Fin k' → CutAt)
      (f : BoundedContinuousFunction ((Fin k → ℝ × ℝ) × (Fin k' → ℝ × ℝ)) ℝ),
      Tendsto (fun j => ∫ ω, f (fun i => disc lam (S.θ (φ j)) S (φ j) (e i) ω,
          fun i => discCut lam (S.θ (φ j)) S (φ j) (g i) ω) ∂lawLeft lam) atTop
        (𝓝 (∫ ω, f (fun i => val (limF r) (limG r) (e i) ω, fun i =>
          (limR r (g i).x (g i).w (g i).y (g i).a (g i).c ω,
            limG r (g i).x (g i).w (g i).a
              (limR r (g i).x (g i).w (g i).y (g i).a (g i).c ω) ω)) ∂r.P))

/-- The conclusions `cut` and `cutConv`. -/
def CutStmt (𝓜 : Set Model) : Prop := CutIdStmt 𝓜 ∧ CutConvStmt 𝓜

/-! ### The last conclusions -/

/-- The conclusion `discRise`, at all levels. -/
def DiscRiseStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S →
    ∀ (x y : ℚ), x < y → ∀ (θ : ℕ → ℝ) (M ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ j in atTop, lawLeft lam {ω | ∃ a c a' c' : ℤ,
      |(a : ℝ)| ≤ M * S.inUnit j ∧ |(c : ℝ)| ≤ M * S.inUnit j ∧
      |(a' : ℝ)| ≤ M * S.inUnit j ∧ |(c' : ℝ)| ≤ M * S.inUnit j ∧
      a ≤ a' ∧ c ≤ c' ∧ (a' : ℝ) - a ≤ δ * S.inUnit j ∧ (c' : ℝ) - c ≤ δ * S.inUnit j ∧
      (ε < (discAt lam (θ j) S j x y a' c' ω).1 - (discAt lam (θ j) S j x y a c ω).1 ∨
        ε < (discAt lam (θ j) S j x y a' c' ω).2 - (discAt lam (θ j) S j x y a c ω).2)}
      ≤ ENNReal.ofReal ε

/-- The conclusion `lengthOne`. -/
def LengthOneStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ κ _ _ _ r =>
    normExp r.P (fun ω => bigger (limF r 0 1 0 0 ω, limG r 0 1 0 0 ω)) = κ

/-- The conclusion `random`, by doubling (lines 952-958). -/
def RandomStmt (𝓜 : Set Model) : Prop :=
  OnReps 𝓜 fun _ _ _ κ _ _ _ r => 0 < κ →
    ∃ e : Eval, ¬ ∃ v : ℝ × ℝ, ∀ᵐ ω ∂r.P, val (limF r) (limG r) e ω = v

/-! ## The steps -/

def L1a (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → LineSolveStmt 𝓜
def L1b (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → LineShiftStmt 𝓜
def L2a (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → LineSolveStmt 𝓜 → LineCutStmt 𝓜
def L2b (𝓜 : Set Model) : Prop := LineSolveStmt 𝓜 → LineCutStmt 𝓜 → OneSidedStmt 𝓜
def L2c (𝓜 : Set Model) : Prop := BoxBound 𝓜 → LineSolveStmt 𝓜 → LineShiftStmt 𝓜 → LineCutStmt 𝓜 → CutTightStmt 𝓜
def L3 (𝓜 : Set Model) : Prop := BoxBound 𝓜 → LineSolveStmt 𝓜 → LineShiftStmt 𝓜 → LineCutStmt 𝓜 → OneSidedStmt 𝓜 →
  IncreaseStmt 𝓜
def L4a (𝓜 : Set Model) : Prop := ChangeOrigins 𝓜 → AnchorStmt 𝓜
def L4b (𝓜 : Set Model) : Prop := BoxBound 𝓜 → UniformMoment 𝓜 → LineSolveStmt 𝓜 → LineShiftStmt 𝓜 → IncreaseStmt 𝓜 →
  AnchorStmt 𝓜 → AnchorGapStmt 𝓜
def L4c (𝓜 : Set Model) : Prop := IncreaseStmt 𝓜 → AnchorGapStmt 𝓜 → OscStmt 𝓜
def L5a (𝓜 : Set Model) : Prop := LineShiftStmt 𝓜 → CoordMeasStmt 𝓜
def L5a2 (𝓜 : Set Model) : Prop := BoxBound 𝓜 → LineShiftStmt 𝓜 → IncreaseStmt 𝓜 → CutTightStmt 𝓜 → CoordTailStmt 𝓜
def L5b : Prop := SubseqRepStmt
def L6a : Prop := ExtStmt
def L6b (𝓜 : Set Model) : Prop := LineSolveStmt 𝓜 → LineShiftStmt 𝓜 → IncreaseStmt 𝓜 → SmallStmt 𝓜
def L6b2 (𝓜 : Set Model) : Prop := ExtStmt → SmallStmt 𝓜 → UscStmt 𝓜
def L6c (𝓜 : Set Model) : Prop := LineShiftStmt 𝓜 → OscStmt 𝓜 → ExtStmt → RisesStmt 𝓜 → PointsStmt 𝓜
def L6d (𝓜 : Set Model) : Prop := LineShiftStmt 𝓜 → OscStmt 𝓜 → InputContStmt 𝓜
def L7a (𝓜 : Set Model) : Prop := LineShiftStmt 𝓜 → IndepStmt 𝓜
def L7b (𝓜 : Set Model) : Prop := ChangeOrigins 𝓜 → LineShiftStmt 𝓜 → OscStmt 𝓜 → PointsStmt 𝓜 → ShiftInputStmt 𝓜
def L8a (𝓜 : Set Model) : Prop := PhaseChange 𝓜 → LineShiftStmt 𝓜 → OscStmt 𝓜 → PointsStmt 𝓜 → AnyPhaseStmt 𝓜
def L8b1 (𝓜 : Set Model) : Prop := BoxBound 𝓜 → LineSolveStmt 𝓜 → LineShiftStmt 𝓜 → LineCutStmt 𝓜 → ShortCutStmt 𝓜
def L8b2 (𝓜 : Set Model) : Prop :=
  BoxBound 𝓜 → LineSolveStmt 𝓜 → LineShiftStmt 𝓜 → LineCutStmt 𝓜 → ShortCutStmt 𝓜 → OscStmt 𝓜 → StretchStmt 𝓜
def L8c (𝓜 : Set Model) : Prop := LineShiftStmt 𝓜 → PointsStmt 𝓜 → AnyPhaseStmt 𝓜 → StretchStmt 𝓜 → ShiftSpaceStmt 𝓜
def L9a : Prop := NormLimitStmt
def L9b (𝓜 : Set Model) : Prop :=
  UniformMoment 𝓜 → LineShiftStmt 𝓜 → PointsStmt 𝓜 → ShiftInputStmt 𝓜 → MomentsStmt 𝓜
def L9c (𝓜 : Set Model) : Prop :=
  BoxBound 𝓜 → LineShiftStmt 𝓜 → ExtStmt → RisesStmt 𝓜 → PointsStmt 𝓜 → ShiftInputStmt 𝓜 → BoxTailStmt 𝓜
def L9d (𝓜 : Set Model) : Prop :=
  UniformMoment 𝓜 → LineShiftStmt 𝓜 → PointsStmt 𝓜 → AnyPhaseStmt 𝓜 → StretchStmt 𝓜 → NormLimitStmt →
    NormConvStmt 𝓜
def L10a1 : Prop := CrossingStmt
def L10a2 (𝓜 : Set Model) : Prop := TailsStmt 𝓜
def L10b0 (𝓜 : Set Model) : Prop := ExtStmt → RisesStmt 𝓜 → BoxTailStmt 𝓜 → TailsStmt 𝓜 → ExcMeasStmt 𝓜
def L10b (𝓜 : Set Model) : Prop :=
  ExtStmt → RisesStmt 𝓜 → IndepStmt 𝓜 → ShiftInputStmt 𝓜 → CrossingStmt → BoxTailStmt 𝓜 → TailsStmt 𝓜 →
    ExcMeasStmt 𝓜 → LevelZeroStmt 𝓜
def L10c1a (𝓜 : Set Model) : Prop :=
  LineCutStmt 𝓜 → LineShiftStmt 𝓜 → CutTightStmt 𝓜 → OscStmt 𝓜 → ExtStmt → RisesStmt 𝓜 → PointsStmt 𝓜 →
    CrossingStmt → BoxTailStmt 𝓜 → TailsStmt 𝓜 → LevelZeroStmt 𝓜 → CutInputStmt 𝓜
def L10c1b (𝓜 : Set Model) : Prop :=
  LineCutStmt 𝓜 → LineShiftStmt 𝓜 → CutTightStmt 𝓜 → ExtStmt → RisesStmt 𝓜 → CrossingStmt →
    BoxTailStmt 𝓜 → TailsStmt 𝓜 → CutInputStmt 𝓜 → CutProbStmt 𝓜
def L10c2 (𝓜 : Set Model) : Prop :=
  LineCutStmt 𝓜 → LineShiftStmt 𝓜 → ExtStmt → RisesStmt 𝓜 → PointsStmt 𝓜 → CrossingStmt →
    BoxTailStmt 𝓜 → TailsStmt 𝓜 → LevelZeroStmt 𝓜 → CutProbStmt 𝓜 → CutIdStmt 𝓜
def L10c3 (𝓜 : Set Model) : Prop := LineShiftStmt 𝓜 → PointsStmt 𝓜 → CutProbStmt 𝓜 → CutConvStmt 𝓜
def L11a (𝓜 : Set Model) : Prop := LineShiftStmt 𝓜 → IncreaseStmt 𝓜 → DiscRiseStmt 𝓜
def L11b (𝓜 : Set Model) : Prop := UniformMoment 𝓜 → LineShiftStmt 𝓜 → PointsStmt 𝓜 → NormLimitStmt → LengthOneStmt 𝓜
def L11c (𝓜 : Set Model) : Prop :=
  CutStmt 𝓜 → ShiftSpaceStmt 𝓜 → ShiftInputStmt 𝓜 → MomentsStmt 𝓜 → LengthOneStmt 𝓜 → RandomStmt 𝓜

end ArwHyper
