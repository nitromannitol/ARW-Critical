import StoredChips.Claims.RestrictionAndIndependence
import ArwStacks.InvCut
import ArwStacks.ThermoCut

/-!
The steps of the proof of `SC0b`. Definitions of propositions only.

They are the bit forms `InvTransfer` of `ArwStacks/InvCut.lean` and `law`, `res`, `Delete`,
`Separated`, `BadCubes` of `ArwStacks/ThermoCut.lean`, for states with heights and independent
copies of one law `κ`. Every other definition of those two files speaks of letters or of cubes only
and is used from there.
-/

open MeasureTheory
open ArwMonotonicity ArwDensity
open scoped ENNReal Classical
open ArwStacks

namespace HeightStacks

universe u v

/-- From the conditioned environment to the fresh letters. -/
def InvTransfer (Ht : Type) [Alphabet Ht] [MeasurableSpace Ht] : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (L : W → Type v) [∀ i, Fintype (L i)]
    [∀ i, MeasurableSpace (L i)] [∀ i, MeasurableSingletonClass (L i)]
    (net : Net W L) (ν : Measure (Bits Ht W)), Stationary ν → net.Transient →
    ∀ (t : W → ℤ) (x : W → Ht) (q : W → ℝ) (Λ : ℝ) (Bad : Set (ArwStacks.Inv.Fut L)),
      MeasurableSet Bad →
      let w : W → ℤ := fun i => (hgt (x i) : ℤ) - t i
      (∀ e : Dirs L, ArwStacks.Inv.fut e ∉ Bad → ∃ r : W → ℕ,
        IsLeast {z | net.Super0 e w z} (fun i => (r i : ℤ)) ∧
        (∀ i, |(r i : ℝ) - q i| ≤ Λ) ∧
        ∀ i (a : L i), |(count (e i) {a} (r i) : ℝ) - (net.p i a).toReal * (r i : ℝ)| ≤ Λ) →
      net.lawF ν {ω | net.eta ω t = x ∧
        ¬ ∀ i, |(net.ysol ω t i : ℝ) + q i| ≤ Λ ∧
          ∀ a : L i, |(count (ω.1 i) {a} (net.ysol ω t i) : ℝ)
            - (net.p i a).toReal * (net.ysol ω t i : ℝ)| ≤ Λ}
      ≤ ArwStacks.Inv.futLaw net Bad * net.lawF ν {ω | net.eta ω t = x}

namespace Th

variable {Ht : Type} [Alphabet Ht]

/-- The terminal law of the walk on `V`. -/
noncomputable abbrev law [MeasurableSpace Ht] (d : ℕ) [NeZero d] (κ : Measure (Seq Ht))
    (V : Finset (Site d)) : Measure (V → Ht) :=
  (gridNet d V).stat (prodLaw κ V)

/-- The heights seen on a smaller set. -/
def res (d : ℕ) {U A : Finset (Site d)} (h : A ⊆ U) (η : U → Ht) : A → Ht :=
  fun x => η ⟨x.1, h x.2⟩

/-- The deletion bound for two finite sets. -/
def Delete [MeasurableSpace Ht] (κ : Measure (Seq Ht)) : Prop :=
  ∀ (d : ℕ) [NeZero d] (U A : Finset (Site d)) (h : A ⊆ U) (F : Set (A → Ht)),
    law d κ U {η | res d h η ∈ F}
      ≤ ENNReal.ofReal ((1 - walk d A).det / (1 - walk d U).det) * law d κ A F

/-- On sets with no edge between them the events are at most independent. -/
def Separated [MeasurableSpace Ht] (κ : Measure (Seq Ht)) : Prop :=
  ∀ (d : ℕ) [NeZero d] (J : Finset (Site d)) (A : Site d → Finset (Site d)),
    (∀ k ∈ J, ∀ k' ∈ J, k ≠ k' → ∀ x ∈ A k, ∀ y ∈ A k', x ≠ y ∧ ¬Adj x y) →
    ∀ (F : ∀ k, Set (A k → Ht)) (I : Finset (Site d)), I ⊆ J →
      law d κ (J.biUnion A) {η | ∀ k ∈ I, ∀ h : A k ⊆ J.biUnion A, res d h η ∈ F k}
        ≤ ∏ k ∈ I, law d κ (A k) (F k)

/-- A deviation of the average height on the large cube forces many copies to deviate. -/
def BadCubes (Ht : Type) [Alphabet Ht] : Prop :=
  1 ≤ topHgt Ht → ∀ (d : ℕ) [NeZero d] (R n : ℕ), 1 ≤ R → ∀ ρ ∈ Set.Icc (0 : ℝ) (topHgt Ht),
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    (∀ k ∈ cube d (n / (R + 1)), copy d R k ⊆ cube d n) →
    (∀ k ∈ cube d (n / (R + 1)), ∀ k' ∈ cube d (n / (R + 1)), k ≠ k' →
      ∀ x ∈ copy d R k, ∀ y ∈ copy d R k', x ≠ y ∧ ¬Adj x y) →
    ((cube d n \ copies d R (n / (R + 1))).card : ℝ) ≤ δ / (4 * topHgt Ht) * (n : ℝ) ^ d →
    ∀ η : cube d n → Ht, δ < |dev d (cube d n) ρ η| →
      ∃ I ⊆ cube d (n / (R + 1)),
        δ / (4 * topHgt Ht) * ((n / (R + 1) : ℕ) : ℝ) ^ d ≤ I.card ∧
        ∀ k ∈ I, ∀ h : copy d R k ⊆ cube d n, δ / 2 < |dev d (copy d R k) ρ (res d h η)|

end Th

end HeightStacks
