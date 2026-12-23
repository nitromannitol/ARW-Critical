/-
`le:inverse` in five parts.  Definitions and `def ... : Prop` only; `InvRoot.lean`
proves `InverseEstimate` from the parts.

The exploration reads only the letters at the indices `1, 2, ...`; `f i k` is the letter at the
index `k + 1` of the site `i`.
-/
import ArwStacks.Sampler

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Matrix

namespace ArwStacks

universe u v

namespace Inv

variable {W : Type u} [Fintype W] [DecidableEq W] {L : W → Type v}
  [∀ i, Fintype (L i)] [∀ i, MeasurableSpace (L i)] [∀ i, MeasurableSingletonClass (L i)]

/-- The letters at the positive indices. -/
abbrev Fut (L : W → Type v) := ∀ i, ℕ → L i

def fut (e : Dirs L) : Fut L := fun i k => e i (k + 1)

noncomputable def futLaw (net : Net W L) : Measure (Fut L) :=
  Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (net.p i).toMeasure

/-- The sum of `X` over the first `r i` letters of every site. -/
noncomputable def tot (X : ∀ i, L i → ℝ) (f : Fut L) (r : W → ℕ) : ℝ :=
  ∑ i, ∑ k ∈ Finset.range (r i), X i (f i k)

/-- The number of the first `r i` letters of all sites `i` which point to `j`. -/
noncomputable def arrF (net : Net W L) (f : Fut L) (r : W → ℕ) (j : W) : ℤ :=
  ∑ i, ∑ k ∈ Finset.range (r i), if net.head i (f i k) = some j then 1 else 0

/-! ### Exploration -/

/-- A rule which names the next site to be raised, or none. -/
abbrev Rule (L : W → Type v) := Fut L → (W → ℕ) → Option W

/-- The rule looks only at the letters which have been used. -/
def Adapted (s : Rule L) : Prop :=
  ∀ (f f' : Fut L) (r : W → ℕ), (∀ i k, k < r i → f i k = f' i k) → s f r = s f' r

def run (s : Rule L) (f : Fut L) : ℕ → W → ℕ
  | 0 => 0
  | n + 1 => (s f (run s f n)).elim (run s f n)
      fun i => Function.update (run s f n) i (run s f n i + 1)

/-- Raise a site which has had fewer jumps than it has particles; stop when there is none, or
when some site has made `M` jumps. -/
noncomputable def rule (net : Net W L) (w : W → ℤ) (M : ℕ) : Rule L := fun f r =>
  if h : (∀ i, r i < M) ∧ ∃ i, (r i : ℤ) < w i + arrF net f r i then some h.2.choose else none

/-- The numbers of jumps when the exploration has stopped. -/
noncomputable def stop (net : Net W L) (w : W → ℤ) (M : ℕ) (f : Fut L) : W → ℕ :=
  run (rule net w M) f (Fintype.card W * M)

/-! ### The increments -/

/-- The Green function towards `x`, zero at the sink. -/
noncomputable def psi (net : Net W L) (x : W) (o : Option W) : ℝ :=
  o.elim 0 fun j => net.green j x

/-- The centred increment of the letter `a` at `i` in `Z x`. -/
noncomputable def zinc (net : Net W L) (x : W) (i : W) (a : L i) : ℝ :=
  psi net x (net.head i a) - (net.P *ᵥ fun j => net.green j x) i

/-- The centred indicator of the letter `c.2` at the site `c.1`. -/
noncomputable def qinc (net : Net W L) (c : Σ i, L i) (i : W) (a : L i) : ℝ :=
  (if (⟨i, a⟩ : Σ i, L i) = c then 1 else 0) - if i = c.1 then (net.p c.1 c.2).toReal else 0

end Inv

/-! ## The five parts -/

/-- Part 1, the exploration (l.415-418 and l.429-431).  The last conjunct replaces the sentence on
the order of the final increments: if the exploration stops at a solution with every count
positive, the letters at the final counts have no cycle. -/
def InvExplore : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (L : W → Type v) [∀ i, Fintype (L i)]
    (net : Net W L) (w : W → ℤ) (M : ℕ),
    Inv.Adapted (Inv.rule net w M) ∧
    ∀ f : Inv.Fut L,
      (∀ n i, Inv.run (Inv.rule net w M) f n i ≤ M) ∧
      let r := Inv.stop net w M f
      (∀ i, 0 < r i → (r i : ℤ) ≤ w i + Inv.arrF net f r i) ∧
      ((∀ i, w i + Inv.arrF net f r i ≤ r i) ∨ ∃ i, r i = M) ∧
      ((∀ i, w i + Inv.arrF net f r i = r i ∧ 0 < r i) →
        net.Acyclic fun i => f i (r i - 1))

/-- Part 2, the exponential supermartingale (l.420-425).  The text takes Taylor's theorem with
`C(d)`; the sums here have at most `M` letters at each site. -/
def InvTail : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (L : W → Type v) [∀ i, Fintype (L i)]
    [∀ i, MeasurableSpace (L i)] [∀ i, MeasurableSingletonClass (L i)]
    (net : Net W L) (s : Inv.Rule L), Inv.Adapted s →
    ∀ (M N : ℕ), (∀ f n i, Inv.run s f n i ≤ M) →
    ∀ (X : ∀ i, L i → ℝ) (g B v : ℝ), 1 ≤ g → 1 ≤ v → 1 ≤ B → (M : ℝ) ≤ 5 * B →
      (∀ i, ∑ a, (net.p i a).toReal * X i a = 0) → (∀ i a, |X i a| ≤ g) →
      ∑ i, ∑ a, (net.p i a).toReal * X i a ^ 2 ≤ 2 * g →
      Inv.futLaw net
          {f | 7 * (Real.sqrt (B * g * v) + g * v) < |Inv.tot X f (Inv.run s f N)|}
        ≤ ENNReal.ofReal (2 * Real.exp (-v))

/-- Part 3, the Green function of a transient symmetric network: the maximum principle, the
bounds of `l:green_basic` which are used, and the variance (l.421-423). -/
def InvGreen : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (L : W → Type v) [∀ i, Fintype (L i)]
    (net : Net W L), net.Transient → (∀ i j, net.P i j = net.P j i) →
    (∀ u : W → ℝ, (∀ i, 0 < u i → u i ≤ (net.P *ᵥ u) i) → ∀ i, u i ≤ 0) ∧
    (1 - net.P) * net.green = 1 ∧ net.green * (1 - net.P) = 1 ∧
    (∀ i j, net.green i j = net.green j i) ∧
    ∀ g : ℝ, 1 ≤ g → (∀ x, net.green x x ≤ g) → ∀ x,
      (∀ i, ∑ a, (net.p i a).toReal * Inv.zinc net x i a = 0) ∧
      (∀ i a, |Inv.zinc net x i a| ≤ g) ∧
      ∑ i, ∑ a, (net.p i a).toReal * Inv.zinc net x i a ^ 2 ≤ 2 * g

/-- Part 4, Step 2 of the text (l.427-431) on one outcome. -/
def InvSolves : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (L : W → Type v) [∀ i, Fintype (L i)]
    (net : Net W L), net.Transient → (∀ i j, net.P i j = net.P j i) →
    ∀ (w : W → ℤ) (B Λ : ℝ), 0 < B → Λ ≤ B / 4 →
      let h : W → ℝ := fun i => ∑ j, net.green i j * (w j : ℝ)
      (∀ i, B / 2 ≤ h i ∧ h i ≤ 2 * B) →
      ∀ f : Inv.Fut L,
        let r := Inv.stop net w ⌈4 * B⌉₊ f
        (∀ x, |Inv.tot (Inv.zinc net x) f r| ≤ Λ) →
          (∀ i, w i + Inv.arrF net f r i = r i ∧ 0 < r i) ∧ (∀ i, |(r i : ℝ) - h i| ≤ Λ)

/-- Part 5: from the conditioned environment to the fresh letters (l.413-414 and l.431). -/
def InvTransfer : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (L : W → Type v) [∀ i, Fintype (L i)]
    [∀ i, MeasurableSpace (L i)] [∀ i, MeasurableSingletonClass (L i)]
    (net : Net W L) (ν : Measure (Bits W)), Stationary ν → net.Transient →
    ∀ (t : W → ℤ) (x : W → Bool) (q : W → ℝ) (Λ : ℝ) (Bad : Set (Inv.Fut L)), MeasurableSet Bad →
      let w : W → ℤ := fun i => (if x i then 1 else 0) - t i
      (∀ e : Dirs L, Inv.fut e ∉ Bad → ∃ r : W → ℕ,
        IsLeast {z | net.Super0 e w z} (fun i => (r i : ℤ)) ∧
        (∀ i, |(r i : ℝ) - q i| ≤ Λ) ∧
        ∀ i (a : L i), |(count (e i) {a} (r i) : ℝ) - (net.p i a).toReal * (r i : ℝ)| ≤ Λ) →
      net.lawF ν {ω | net.eta ω t = x ∧
        ¬ ∀ i, |(net.ysol ω t i : ℝ) + q i| ≤ Λ ∧
          ∀ a : L i, |(count (ω.1 i) {a} (net.ysol ω t i) : ℝ)
            - (net.p i a).toReal * (net.ysol ω t i : ℝ)| ≤ Λ}
      ≤ Inv.futLaw net Bad * net.lawF ν {ω | net.eta ω t = x}

end ArwStacks
