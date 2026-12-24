import StoredChips.DeletionSteps
import StoredChips.Claims.Decoupling
import StoredChips.Claims.PotentialApproximation
import ArwStacks.Sides

/-!
The steps of the proof of `SC3`. Definitions of propositions, and the detection of an excess for
real fields with any bound.

The definitions are the bit forms `Many`, `OneConfig`, `Amplified` and `Amplify` of
`ArwStacks/ThermoCut.lean`, for states with heights at most `B = topHgt Ht` and independent copies
of one law `κ`. A mean height differs from `ρ` by at most `B`, not by at most `1`. So an excess `δ` on
the large cube is seen on a proportion `δ / (2 B)` of its small cubes.
-/

open MeasureTheory Filter
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical
open ArwStacks

namespace HeightStacks

variable {Ht : Type} [Alphabet Ht]

lemma bitReal_nonneg (b : Ht) : 0 ≤ bitReal b := Nat.cast_nonneg _

lemma bitReal_le (b : Ht) : bitReal b ≤ topHgt Ht := by
  unfold bitReal
  exact Nat.cast_le.2 (hgt_le b)

namespace Th

/-- On cubes of side `r` a field with values in `[-b, b]` and mean at least `γ` has a potential whose
positive part has mean at least `c r ^ 2`. -/
def DetectAt (d r : ℕ) (b γ c : ℝ) : Prop :=
  ∀ (z : Site d) (v : ArwDensity.shift d z (cube d r) → ℝ),
    (∀ x, |v x| ≤ b) → γ * (r : ℝ) ^ d ≤ ∑ x, v x →
      c * (r : ℝ) ^ (d + 2) ≤ ∑ x, max (pot d (ArwDensity.shift d z (cube d r)) v x) 0

/-- The detection for the bound `b`, from the bound `1` by division of the field. -/
lemma detectAt_of (hDet : Detect) {d : ℕ} (hd : 1 ≤ d) {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∃ r1 : ℕ, ∀ r : ℕ, r1 ≤ r → DetectAt d r b γ c := by
  obtain ⟨c, hc, r1, -, H⟩ := hDet d hd (γ / b) (div_pos hγ hb)
  refine ⟨b * c, mul_pos hb hc, r1, fun r hr z v hv hsum => ?_⟩
  have hb' : (0 : ℝ) ≤ b⁻¹ := (inv_pos.2 hb).le
  have h1 : ∀ x, |(b⁻¹ • v) x| ≤ 1 := by
    intro x
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hb', inv_mul_le_iff₀ hb, mul_one]
    exact hv x
  have h2 : γ / b * (r : ℝ) ^ d ≤ ∑ x, (b⁻¹ • v) x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum hb'
  have h3 : ∀ x, max (pot d (ArwDensity.shift d z (cube d r)) (b⁻¹ • v) x) 0
      = b⁻¹ * max (pot d (ArwDensity.shift d z (cube d r)) v x) 0 := by
    intro x
    have h4 : pot d (ArwDensity.shift d z (cube d r)) (b⁻¹ • v) x
        = b⁻¹ * pot d (ArwDensity.shift d z (cube d r)) v x := by
      unfold pot
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [h4, mul_max_of_nonneg _ _ hb', mul_zero]
  have h5 := H r hr z (b⁻¹ • v) h1 h2
  rw [Finset.sum_congr rfl fun x _ => h3 x, ← Finset.mul_sum, le_inv_mul_iff₀ hb] at h5
  rw [mul_assoc]
  exact h5

/-! ### One large cube -/

/-- The part without probability: a configuration close to `ξ` with a deviating mean height gives
many disjoint cubes of side `r` on which `ξ` itself is detected. `σ` is the sign of the deviation. -/
def Many (Ht : Type) [Alphabet Ht] : Prop :=
  1 ≤ topHgt Ht → ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) (topHgt Ht),
    ∀ δ c ε σ : ℝ, 0 < δ → 0 < c → 2 * ε ≤ c / 2 → (σ = 1 ∨ σ = -1) → ∀ r : ℕ, 1 ≤ r →
    DetectAt d r (topHgt Ht) (δ / 2) c →
    ∀ η ξ : cube d (bigSide d r) → Ht,
    (∀ x, |pot d (cube d (bigSide d r)) (fun y => bitReal (η y) - bitReal (ξ y)) x|
      ≤ ε * (r : ℝ) ^ 2) →
    δ < σ * dev d (cube d (bigSide d r)) ρ η →
    ∃ Z : Finset (Site d),
      (∀ z ∈ Z, ArwDensity.shift d z (cube d r) ⊆ cube d (bigSide d r)) ∧
      (Z : Set (Site d)).PairwiseDisjoint (fun z => ArwDensity.shift d z (cube d r)) ∧
      δ / topHgt Ht / 2 * ((manyCount d r : ℕ) : ℝ) ≤ Z.card ∧
      ∀ z ∈ Z, ∀ h : ArwDensity.shift d z (cube d r) ⊆ cube d (bigSide d r),
        c / 2 ≤ dPos r (ArwDensity.shift d z (cube d r))
          (fun x => σ * (bitReal (res d h ξ x) - ρ))

variable [MeasurableSpace Ht]

/-- The bound for one element `ξ` of the net, with `SC0a`. `p` bounds the probability of a
detection on every translate. -/
def OneConfig (κ : Measure (Seq Ht)) : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ C : ℝ, 0 < C → TestFrom d C (fun V => prodLaw κ V) →
    ∀ ρ ∈ Set.Icc (0 : ℝ) (topHgt Ht), ∀ δ c ε σ : ℝ, 0 < δ → 0 < c → 0 < ε → ε < 1 →
    2 * ε ≤ c / 2 → C * ε ≤ c / 4 → (σ = 1 ∨ σ = -1) →
    ∃ δt : ℕ → ℝ, Tendsto δt atTop (𝓝 0) ∧ ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r →
    DetectAt d r (topHgt Ht) (δ / 2) c →
    ∀ p : ℝ≥0∞, p ≤ 1 →
    (∀ z : Site d, law d κ (ArwDensity.shift d z (cube d r))
        {ζ | c / 4 ≤ dAbs r (ArwDensity.shift d z (cube d r)) (fun x => bitReal (ζ x) - ρ)}
      + ENNReal.ofReal (δt r) ≤ p) →
    ∀ ξ : cube d (bigSide d r) → Ht,
      law d κ (cube d (bigSide d r))
        {η | (∀ x, |pot d (cube d (bigSide d r)) (fun y => bitReal (η y) - bitReal (ξ y)) x|
              ≤ ε * (r : ℝ) ^ 2) ∧ δ < σ * dev d (cube d (bigSide d r)) ρ η}
        ≤ 2 * p ^ ⌈δ / topHgt Ht / 2 * ((manyCount d r : ℕ) : ℝ)⌉₊

/-- The amplified bound, for arbitrarily large `r`. -/
def Amplified (d : ℕ) [NeZero d] (κ : Measure (Seq Ht)) (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ r2 : ℕ, ∃ r ≥ r2,
    law d κ (cube d (bigSide d r)) {η | δ < |dev d (cube d (bigSide d r)) ρ η|}
      ≤ ENNReal.ofReal (Real.exp (-((manyCount d r : ℕ) : ℝ)))

/-- The amplified bound from the hypothesis of `ThermoFrom`. -/
def Amplify (κ : Measure (Seq Ht)) : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d →
    (∃ C : ℝ, 0 < C ∧ TestFrom d C fun V => prodLaw κ V) → ∀ ρ ∈ Set.Icc (0 : ℝ) (topHgt Ht),
    ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun j => law d κ (cube d (r j))
      {η | ε < meanPot d (r j) ρ η}) atTop (𝓝 0)) →
    Amplified d κ ρ

end Th

end HeightStacks
