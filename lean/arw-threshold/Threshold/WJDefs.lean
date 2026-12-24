import Threshold.Pieces
import ArwDensity.StackProb

/-!
`WeightedJumpsPiece` from seven statements: three about one order of toppling, which needs no
probability, and four about the probability that this order makes `k` jumps inside `S`.
-/

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ}

/-! ## One order of toppling -/

/-- Some site of `S` with an active particle, if there is one. -/
noncomputable def pick (S : Finset (Site d)) (σ : Site d → Option ℕ) : Option (Site d) :=
  (S.filter fun x => 0 < actives (σ x)).toList.head?

/-- Remove the first instruction at `x`. -/
def shiftAt (x : Site d) (ξ : Site d → ℕ → Instr d) : Site d → ℕ → Instr d :=
  Function.update ξ x fun j => ξ x (j + 1)

/-- The first `T` topplings, or fewer if no site of `S` is left active, when always the site
`pick S` uses its first unread instruction. -/
noncomputable def chosen (S : Finset (Site d)) :
    ℕ → (Site d → Option ℕ) → (Site d → ℕ → Instr d) → List (Site d)
  | 0, _, _ => []
  | T + 1, σ, ξ =>
    match pick S σ with
    | none => []
    | some x => x :: chosen S T (useInstr d x (ξ x 0) σ) (shiftAt x ξ)

/-- Within `T` topplings in this order there are `k` jumps, all of them to sites of `S`. -/
def Reach (S : Finset (Site d)) :
    ℕ → (Site d → Option ℕ) → (Site d → ℕ → Instr d) → ℕ → Prop
  | 0, _, _, k => k = 0
  | T + 1, σ, ξ, k => k = 0 ∨ ∃ x, pick S σ = some x ∧
      ((ξ x 0 = none ∧ Reach S T (useInstr d x none σ) (shiftAt x ξ) k) ∨
        ∃ p, ξ x 0 = some p ∧ nbr x p ∈ S ∧
          Reach S T (useInstr d x (some p) σ) (shiftAt x ξ) (k - 1))

/-- The weight of a state. -/
noncomputable def weight (S : Finset (Site d)) (f : Site d → ℝ) (σ : Site d → Option ℕ) : ℝ :=
  ∏ x ∈ S, f x ^ count (σ x)

/-! ## The statements -/

/-- The chosen order is legal, stays in `S`, and if it ends early nothing in `S` is active. -/
def WJLegalPiece : Prop :=
  ∀ (d : ℕ) (ω : Env d) (S : Finset (Site d)) (T : ℕ),
    let l := chosen S T (initState ω.1) ω.2
    Legal ω l ∧ l.length ≤ T ∧ (∀ x ∈ l, x ∈ S) ∧
      (l.length < T → ∀ x ∈ S, actives ((runList ω l).1 x) = 0)

/-- If the walk stays in `S` and makes `n` jumps, the chosen order makes `n` jumps. -/
def WJEnoughPiece : Prop :=
  LeastActionPiece → WJLegalPiece →
    ∀ (d : ℕ) (ω : Env d), Good ω → ∀ (S : Finset (Site d)), Visited ω ⊆ ↑S →
      ∀ n : ℕ, (n : ℕ∞) ≤ J ω → ∃ T, n ≤ jumpCount ω (chosen S T (initState ω.1) ω.2)

/-- The jumps of the chosen order are counted by `Reach`. -/
def WJReachPiece : Prop :=
  ∀ (d : ℕ) (ω : Env d) (S : Finset (Site d)), Visited ω ⊆ ↑S →
    ∀ T k : ℕ, k ≤ jumpCount ω (chosen S T (initState ω.1) ω.2) →
      Reach S T (initState ω.1) ω.2 k

/-- `Reach` is an event, for a fixed state and for the initial state. -/
def WJMeasPiece : Prop :=
  ∀ (d : ℕ) (S : Finset (Site d)) (T k : ℕ),
    (∀ σ : Site d → Option ℕ, MeasurableSet {ξ : Site d → ℕ → Instr d | Reach S T σ ξ k}) ∧
      MeasurableSet {ω : Env d | Reach S T (initState ω.1) ω.2 k}

/-- The first instruction at `x` is independent of everything which remains. -/
def WJSplitPiece : Prop :=
  FreshPiece → ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    ∀ (x : Site d) (i : Instr d) (A : Set (Site d → ℕ → Instr d)), MeasurableSet A →
      (stacksLaw d lam).real {ξ | ξ x 0 = i ∧ shiftAt x ξ ∈ A}
        = (instrLaw d lam).real {i} * (stacksLaw d lam).real A

/-- A sleep keeps the weight; a jump from `x` to `y` multiplies it by `f y / f x`. -/
def WJWeightPiece : Prop :=
  ∀ (d : ℕ) (S : Finset (Site d)) (f : Site d → ℝ) (σ : Site d → Option ℕ) (x : Site d),
    x ∈ S → 0 < actives (σ x) →
      weight S f (useInstr d x none σ) = weight S f σ ∧
        ∀ p, nbr x p ∈ S →
          weight S f (useInstr d x (some p) σ) * f x = weight S f σ * f (nbr x p)

/-- The probability of `k` jumps inside `S` is at most `a ^ k` times the weight. -/
def WJBoundPiece : Prop :=
  WJMeasPiece → WJSplitPiece → WJWeightPiece → FreshPiece →
    ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
      ∀ (S : Finset (Site d)) (f : Site d → ℝ) (a : ℝ), 0 ≤ a →
        (∀ x ∈ S, 1 ≤ f x ∧
          (open Classical in ∑ p : Fin d × Bool, if nbr x p ∈ S then f (nbr x p) else 0) / (2 * d)
            ≤ a * f x) →
        ∀ (T k : ℕ) (σ : Site d → Option ℕ),
          (stacksLaw d lam).real {ξ | Reach S T σ ξ k} ≤ a ^ k * weight S f σ

/-! ## `WeightedJumpsPiece` from them -/

private lemma reach_mono (S : Finset (Site d)) (T : ℕ) :
    ∀ (σ : Site d → Option ℕ) (ξ : Site d → ℕ → Instr d) (k : ℕ),
      Reach S T σ ξ k → Reach S (T + 1) σ ξ k := by
  induction T with
  | zero => exact fun σ ξ k h => Or.inl h
  | succ T ih =>
    rintro σ ξ k (h | ⟨x, hx, ⟨h0, h⟩ | ⟨p, h0, hp, h⟩⟩)
    exacts [Or.inl h, Or.inr ⟨x, hx, Or.inl ⟨h0, ih _ _ _ h⟩⟩,
      Or.inr ⟨x, hx, Or.inr ⟨p, h0, hp, ih _ _ _ h⟩⟩]

private lemma weight_init_le (S : Finset (Site d)) (f : Site d → ℝ) (F : ℝ)
    (hf : ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ F) (b : Site d → Bool) :
    weight S f (initState b) ≤ F ^ S.card := by
  rw [weight, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun x hx => pow_nonneg (zero_le_one.trans (hf x hx).1) _)
    fun x hx => ?_
  have h1 : count (initState b x) ≤ 1 := by
    unfold initState
    split_ifs <;> simp [count]
  calc f x ^ count (initState b x) ≤ f x ^ 1 := pow_le_pow_right₀ (hf x hx).1 h1
    _ ≤ F := (pow_one (f x)).le.trans (hf x hx).2

theorem weightedJumps_of_parts (hL : WJLegalPiece) (hE : WJEnoughPiece) (hR : WJReachPiece)
    (hM : WJMeasPiece) (hS : WJSplitPiece) (hW : WJWeightPiece) (hB : WJBoundPiece) :
    WeightedJumpsPiece := by
  intro _ hGood hFresh hLA d lam ρ hd hlam hρ S f a F ha hF hf n
  have : IsProbabilityMeasure (coin ρ) := ⟨by
    rw [coin, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add hρ.1 (sub_nonneg.2 hρ.2), add_sub_cancel, ENNReal.ofReal_one]⟩
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stacksLaw d lam) := by unfold stacksLaw; infer_instance
  have hbound : 0 ≤ a ^ n * F ^ S.card := mul_nonneg (pow_nonneg ha _)
    (pow_nonneg (zero_le_one.trans hF) _)
  set E : ℕ → Set (Env d) := fun T => {ω | Reach S T (initState ω.1) ω.2 n} with hE'
  have hsub : ∀ᵐ ω ∂law d lam ρ,
      ω ∈ {ω : Env d | (n : ℕ∞) ≤ J ω ∧ Visited ω ⊆ ↑S} → ω ∈ ⋃ T, E T := by
    filter_upwards [hGood d lam ρ hd hlam hρ] with ω hω ⟨hJ, hV⟩
    obtain ⟨T, hT⟩ := hE hLA hL d ω hω S hV n hJ
    exact Set.mem_iUnion.2 ⟨T, hR d ω S hV T n hT⟩
  have hmono : Monotone E := monotone_nat_of_le_succ fun T ω h => reach_mono S T _ _ _ h
  have hT : ∀ T, law d lam ρ (E T) ≤ ENNReal.ofReal (a ^ n * F ^ S.card) := by
    intro T
    rw [law, Measure.prod_apply (hM d S T n).2]
    refine (lintegral_mono fun b => ?_).trans
      (le_of_eq (by rw [lintegral_const, measure_univ, mul_one]))
    change stacksLaw d lam {ξ | Reach S T (initState b) ξ n} ≤ _
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((hB hM hS hW hFresh d lam hd hlam S f a ha
      (fun x hx => ⟨(hf x hx).1, (hf x hx).2.2⟩) T n (initState b)).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (weight_init_le S f F (fun x hx => ⟨(hf x hx).1, (hf x hx).2.1⟩) b) (pow_nonneg ha _)
  have h : law d lam ρ {ω | (n : ℕ∞) ≤ J ω ∧ Visited ω ⊆ ↑S}
      ≤ ENNReal.ofReal (a ^ n * F ^ S.card) := by
    refine (measure_mono_ae hsub).trans ?_
    rw [hmono.measure_iUnion]
    exact iSup_le hT
  exact ENNReal.toReal_le_of_le_ofReal hbound h

end ArwThreshold
