/-
Symmetry in final rotors: the cost average lemma, the average of the reference costs
(the reference average bounds) and the proportion of sites near a wall. Seven statements and the composition.
"E" in the text is the average over the sites of the square.
The conclusion is `costAverage` of Interfaces.lean.
-/
import FinalRotors.J4
import FinalRotors.E2b
import FinalRotors.M2
import FinalRotors.Interfaces

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex MeasureTheory
open scoped ENNReal

/-! ### The three parts of `costAverage` -/

/-- `W_{k_a}^γ`, the weight of a reference as `costAverage` writes it. -/
noncomputable def wtailRef (γ : ℝ) (ζ : ℂ) (a : Ref) : ℝ := Wtail γ ζ (toC a.1.1)

/-- `M_ab = (k_a - k_b) · (l_a - l_b)`, the mass of a cost per period (the cost per period identity, the stack cost
identity on the torus). -/
def mixMass (a b : Z2 × Z2) : ℝ :=
  (((a.1 0 - b.1 0) * (a.2 0 - b.2 0) + (a.1 1 - b.1 1) * (a.2 1 - b.2 1) : ℤ) : ℝ)

/-- The second bound of the reference average bounds, for both costs. -/
def refavUpper : Prop :=
  ∃ K : ℝ, ∀ (q m : Z2), q ≠ 0 → ∀ (T : TorusFields q m) (R : RotorFields T) (lam θ : ℂ),
    epsOf lam q m ≤ 2 → ∀ (c : ℂ) (L : ℝ), ‖toC q‖ ≤ L →
      (∑' x : boxAt c L, ∑' ab : Ref × Ref, ENNReal.ofReal
          (Wtail (1 / 32) (zetaAt T lam θ x.1) (toC ab.1.1.1) * Wtail (1 / 32) (zetaAt T lam θ x.1) (toC ab.2.1.1)
            * pairF T (zetaAt T lam θ x.1) x.1 ab.1.1.1 ab.1.1.2 ab.2.1.1 ab.2.1.2)
        ≤ ENNReal.ofReal (K * (boxAt c L).ncard / NN q)) ∧
      (∑' x : boxAt c L, ∑' ab : Ref × Ref, ENNReal.ofReal
          (Wtail (1 / 32) (zetaAt T lam θ x.1) (toC ab.1.1.1) * Wtail (1 / 32) (zetaAt T lam θ x.1) (toC ab.2.1.1)
            * pairS T R (zetaAt T lam θ x.1) x.1 ab.1.1.1 ab.1.1.2 ab.2.1.1 ab.2.1.2)
        ≤ ENNReal.ofReal (K * (boxAt c L).ncard / NN q))

/-- The first estimate of the reference average bounds, for both costs, with `L_B ≥ σ^{-6} Q`. -/
def refavMain : Prop :=
  ∀ Cst : ℝ, 0 ≤ Cst → ∃ K : ℝ, ∀ σ : ℝ, 0 < σ → σ ≤ 1 / 2 → Cst * σ ^ 2 ≤ 1 / 2 →
    ∀ (one : Bool) (q m : Z2), q ≠ 0 → ∀ (T : TorusFields q m) (R : RotorFields T) (lam θ : ℂ),
      σ ^ 3 ≤ epsOf lam q m → epsOf lam q m ≤ 2 * σ ^ 3 →
      ∀ (c : ℂ) (L : ℝ), σ ^ (-(6 : ℝ)) * ‖toC q‖ ≤ L → ∀ s : Scale,
        |(CsumOf T Cst σ s one lam θ (fun ζ x a b => pairF T ζ x a.1 a.2 b.1 b.2) (boxAt c L)).toReal
            / (boxAt c L).ncard - msec Cst σ s / NN q| ≤ K * σ ^ 2 / NN q ∧
        |(CsumOf T Cst σ s one lam θ (fun ζ x a b => pairS T R ζ x a.1 a.2 b.1 b.2) (boxAt c L)).toReal
            / (boxAt c L).ncard - msec Cst σ s / NN q| ≤ K * σ ^ 2 / NN q

/-- The last assertion. -/
def wallShare : Prop :=
  ∃ K : ℝ, ∀ σ : ℝ, 0 < σ → σ ≤ 1 / 2 → ∀ (q m : Z2), q ≠ 0 → ∀ (T : TorusFields q m) (lam θ : ℂ),
    σ ^ 3 ≤ epsOf lam q m → epsOf lam q m ≤ 2 * σ ^ 3 →
    ∀ (c : ℂ) (L : ℝ), σ ^ (-(6 : ℝ)) * ‖toC q‖ ≤ L →
      (({x | x ∈ boxAt c L ∧ NearWall σ (zetaAt T lam θ x)}.ncard : ℝ) ≤ K * σ * (boxAt c L).ncard)

/-! ### The statements -/

/-- Tiling by period squares. A periodic cost against a
weight that moves little over a period may be replaced by its mean. -/
def tileAverage : Prop :=
  ∃ C : ℝ, ∀ (ι : Type) [Countable ι] (q : Z2), q ≠ 0 → ∀ (c g G : ι → Z2 → ℝ) (M : ι → ℝ) (A δ S : ℝ),
    (∀ a x, 0 ≤ c a x) → (∀ a x z, c a (x + mulG q z) = c a x) → (∀ a, ∑ᶠ x ∈ fund q, c a x = M a) →
    (∀ a x, |g a x| ≤ G a x) → 1 ≤ A → 0 ≤ δ →
    (∀ a x y, ‖toC y - toC x‖ ≤ 2 * ‖toC q‖ → G a y ≤ A * G a x ∧ |g a y - g a x| ≤ δ * G a x) →
    (∀ x, Summable (fun a => G a x * M a) ∧ ∑' a, G a x * M a ≤ S) →
    ∀ (x0 : ℂ) (L : ℝ), ‖toC q‖ ≤ L →
      (∀ x, Summable (fun a => c a x * g a x) ∧ Summable (fun a => M a * g a x)) ∧
      |(∑ᶠ x ∈ boxAt x0 L, ∑' a, c a x * g a x) - (∑ᶠ x ∈ boxAt x0 L, ∑' a, M a * g a x) / NN q|
        ≤ C * A * S * (δ + ‖toC q‖ / L) * (boxAt x0 L).ncard / NN q

/-- The polynomial `M_ab` against the exponential weights. -/
def wtailSum : Prop :=
  ∃ S : ℝ, ∀ ζ : ℂ,
    Summable (fun ab : Ref × Ref =>
      wtailRef (1 / 32) ζ ab.1 * wtailRef (1 / 32) ζ ab.2 * |mixMass ab.1.1 ab.2.1|) ∧
    ∑' ab : Ref × Ref,
      wtailRef (1 / 32) ζ ab.1 * wtailRef (1 / 32) ζ ab.2 * |mixMass ab.1.1 ab.2.1| ≤ S

/-- The function `Φ`. -/
def weightPhi : Prop :=
  ∀ Cst : ℝ, 0 ≤ Cst → ∃ C : ℝ, ∀ σ : ℝ, 0 < σ → σ ≤ 1 → Cst * σ ^ 2 ≤ 1 / 2 →
    ∀ (s : Scale) (one : Bool), ∃ Φ : ℂ → ℝ,
      (∀ z, Φ (z + 1) = Φ z ∧ Φ (z + I) = Φ z) ∧ (∀ z, |Φ z| ≤ C) ∧
      (∀ z z', |Φ z - Φ z'| ≤ C / σ * ‖z - z'‖) ∧
      (∫ z in {z : ℂ | z.re ∈ Set.Ico (0 : ℝ) 1 ∧ z.im ∈ Set.Ico (0 : ℝ) 1}, Φ z) = mSec Cst σ s ∧
      ∀ ζ : ℂ, HasSum (fun ab : Ref × Ref =>
        wt_a Cst σ s one ζ ab.1.1.1 ab.1.1.2 * wt_a Cst σ s one ζ ab.2.1.1 ab.2.1.2
          * mixMass ab.1.1 ab.2.1 / 2) (Φ ζ)

/-- `Φ` is the covariance of `k` and `l`, so the covariance identity gives its
integral because one of the two means vanishes; the derivative bound is the weight tail bounds. -/
def phiPiece : Prop := weightUpper → covIdentity → weightPhi

/-- The lattice square is carried to a square of side
`L ‖μ‖` by a similarity; a periodic Lipschitz function averages to its integral over the unit square. -/
def gridSum : Prop :=
  ∃ C : ℝ, ∀ (Φ : ℂ → ℝ) (S K : ℝ), (∀ z, Φ (z + 1) = Φ z ∧ Φ (z + I) = Φ z) → (∀ z, |Φ z| ≤ S) →
    (∀ z z', |Φ z - Φ z'| ≤ K * ‖z - z'‖) → ∀ (c μ x0 : ℂ) (L : ℝ), ‖μ‖ ≤ 2 → 1 ≤ L * ‖μ‖ →
      |(∑ᶠ x ∈ boxAt x0 L, Φ (c + μ * (starRingEnd ℂ) (toC x)))
          - (boxAt x0 L).ncard * ∫ z in {z : ℂ | z.re ∈ Set.Ico (0 : ℝ) 1 ∧ z.im ∈ Set.Ico (0 : ℝ) 1}, Φ z|
        ≤ C * (boxAt x0 L).ncard * (K * ‖μ‖ + S / (L * ‖μ‖))

/-- The second bound of the reference average bounds, from `tileAverage` with `g = G` the exponential
weights. -/
def upperPiece : Prop :=
  tileAverage → wtailSum → j4_periodCost → j4_torStack → j4_periodic → refFacts → refavUpper

/-- Freeze the weights on each period square
(`tileAverage`, the variation of the weights by the mean value theorem and the weight tail bounds), then `gridSum`
for `Φ`. -/
def mainPiece : Prop :=
  tileAverage → wtailSum → weightUpper → weightPhi → gridSum → j4_periodCost → j4_torStack →
    j4_periodic → refFacts → refavMain

/-- `gridSum` for a cut-off of the strips. -/
def wallPiece : Prop := gridSum → wallShare

/-- The three parts give `costAverage` of Interfaces.lean. -/
theorem costAverage_of_parts (hu : refavUpper) (hm : refavMain) (hw : wallShare) : costAverage := by
  intro c0 Cu Cst _ hCst
  obtain ⟨Ku, hu⟩ := hu
  obtain ⟨Km, hm⟩ := hm Cst hCst
  obtain ⟨Kw, hw⟩ := hw
  refine ⟨max Ku (max Km Kw), min (1 / 2) (1 / (2 * Cst + 2)),
    lt_min (by norm_num) (by positivity), fun σ hσ hσ0 => ⟨0, ?_⟩⟩
  intro one lam q m hA _ T R _ θ c L hL
  obtain ⟨h5, -, he1, he2, -, -⟩ := hA
  have hq : q ≠ 0 := by
    rintro rfl
    have : toC (0 : Z2) = 0 := by simp [toC, Complex.ext_iff]
    rw [this, norm_zero] at h5
    norm_num at h5
  have hσh : σ ≤ 1 / 2 := hσ0.trans (min_le_left _ _)
  have hcst : Cst * σ ^ 2 ≤ 1 / 2 := by
    have h1 : σ * (2 * Cst + 2) ≤ 1 := by
      have := hσ0.trans (min_le_right _ _)
      rwa [le_div_iff₀ (by positivity)] at this
    have h2 : Cst * σ ^ 2 ≤ Cst * σ := by
      refine mul_le_mul_of_nonneg_left ?_ hCst
      rw [pow_two]
      exact mul_le_of_le_one_left hσ.le (by linarith)
    nlinarith
  have heps : epsOf lam q m ≤ 2 := by
    have : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le (by linarith)
    linarith
  have hN : (0 : ℝ) ≤ NN q := Complex.normSq_nonneg _
  have hKu : Ku ≤ max Ku (max Km Kw) := le_max_left _ _
  have hKm : Km ≤ max Ku (max Km Kw) := (le_max_left _ _).trans (le_max_right _ _)
  have hKw : Kw ≤ max Ku (max Km Kw) := (le_max_right _ _).trans (le_max_right _ _)
  have up := hu q m hq T R lam θ heps c L hL
  have mono : ENNReal.ofReal (Ku * (boxAt c L).ncard / NN q)
      ≤ ENNReal.ofReal (max Ku (max Km Kw) * (boxAt c L).ncard / NN q) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKu (Nat.cast_nonneg _)) hN)
  refine ⟨fun hL6 s => ?_, up.1.trans mono, up.2.trans mono, fun hL6 => ?_⟩
  · have h := hm σ hσ hσh hcst one q m hq T R lam θ he1 he2 c L hL6 s
    have mono' : Km * σ ^ 2 / NN q ≤ max Ku (max Km Kw) * σ ^ 2 / NN q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKm (sq_nonneg _)) hN
    exact ⟨h.1.trans mono', h.2.trans mono'⟩
  · refine (hw σ hσ hσh q m hq T lam θ he1 he2 c L hL6).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKw hσ.le) (Nat.cast_nonneg _)

theorem costAverage_of (h1 : tileAverage) (h2 : wtailSum) (h3 : phiPiece) (h4 : gridSum)
    (h5 : upperPiece) (h6 : mainPiece) (h7 : wallPiece) (hw : weightUpper) (hc : covIdentity)
    (hF : j4_periodCost) (hS : j4_torStack) (hP : j4_periodic) (hR : refFacts) : costAverage :=
  costAverage_of_parts (h5 h1 h2 hF hS hP hR) (h6 h1 h2 hw (h3 hw hc) h4 hF hS hP hR) (h7 h4)

end FinalRotors
