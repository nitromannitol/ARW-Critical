/-
Symmetry in final rotors, o(n): the root. `finalRotorDensity` follows from named statements,
each a hypothesis of `root`; `root_closed` fixes the constants. Nothing else is proved here.
The change of period serves the transfer step only and is not on this route.

The hypotheses:
  GoodPeriods          the good periods lemma
  BadAreaOfGood        the change of variables z to lambda, and the rim of the disk
  RefsExist            the torus proposition, the midpoint construction, the uniform bounds
  InitBound            the initial bound
  WindowBound          the window step, on the square B_0 only
  region_of_large      large squares are regions (D0.lean)
  Scales               the elementary sizes of S_0, the periods and the boxes
  AverageCentres       the average over the centres
-/
import FinalRotors.D0
import FinalRotors.D4

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter Topology Complex
open scoped ENNReal

/-- `T_cut⁻¹ = r^{-1/10^6}`. -/
noncomputable def cutInv (r : ℝ) : ℝ := r ^ (-((1 : ℝ) / 10 ^ 6))

/-- The centres that are used. -/
def Ann (r : ℝ) (z : ℂ) : Prop := cutInv r ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - cutInv r

/-- The sites of the square `B₀` about `r z` whose window of radius `R` meets `X`. -/
def windows (X : Set (Fin 2 → ℤ)) (r : ℝ) (z : ℂ) (R : ℝ) : Set (Fin 2 → ℤ) :=
  {x | x ∈ boxAt (r * z) (S0 r) ∧ ∃ y ∈ X, ∀ i, |((y i : ℝ)) - x i| ≤ R}

/-- For all but a small area of centres, few exceptional sites lie in the square about the centre. -/
def LocalDensity : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ r : ℝ, r = Real.sqrt (n / Real.pi) → r₀ ≤ r →
      MeasureTheory.volume {z : ℂ | ‖z‖ < 1 ∧
          ¬ ((exceptionalSet A u ∩ boxAt (r * z) (S0 r)).ncard : ℝ) ≤ ε * S0 r ^ 2}
        ≤ ENNReal.ofReal ε

/-- Average over the centres; the rim. -/
def AverageCentres : Prop := LocalDensity → finalRotorDensity

/-- The centres that cannot be used have small area. -/
def SmallBadArea (c0 Cs : ℝ) : Prop :=
  ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ K0 : ℝ, 1 ≤ K0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop,
    MeasureTheory.volume {z : ℂ | ‖z‖ < 1 ∧
        ¬ (Ann r z ∧ ∃ q₁ m₁ q₂ m₂, GoodPair σ K0 c0 Cs r (lamOf z) q₁ m₁ q₂ m₂)}
      ≤ ENNReal.ofReal ε

def BadAreaOfGood (c0 Cs : ℝ) : Prop := GoodPeriods c0 Cs → SmallBadArea c0 Cs

/-- Sizes of the squares and periods for large `r`. `C` is any constant of another statement. -/
def Scales : Prop :=
  ∀ C : ℝ, ∀ᶠ r : ℝ in atTop, 1 ≤ S0 r ∧ C ≤ r ^ ((1 : ℝ) / 1000) ∧
    2 * S0 r + C * r ^ ((1 : ℝ) / 500) ≤ 20 * S0 r ^ 2 ∧ 4 * S0 r ≤ 20 * S0 r ^ 2 ∧
    ∀ z : ℂ, Ann r z → boxAt (r * z) (20 * S0 r ^ 2) ⊆ zdBall 2 (r - C) ∧
      (0 : Fin 2 → ℤ) ∉ boxAt (r * z) (20 * S0 r ^ 2)

/-- The initial bound. The centering `m0` and the orientations are chosen once, for both periods. -/
def InitBound (Cst c0 Cs Cu : ℝ) : Prop :=
  ∃ C σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ K0 : ℝ, 1 ≤ K0 → ∃ r₀ : ℝ,
    ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    ∀ r : ℝ, r = Real.sqrt (n / Real.pi) → r₀ ≤ r → ∀ z : ℂ, Ann r z → Region A u (boxAt (r * z) (20 * S0 r ^ 2)) →
    ∀ q₁ m₁ q₂ m₂, GoodPair σ K0 c0 Cs r (lamOf z) q₁ m₁ q₂ m₂ →
    ∃ (m0 : ℂ) (η η' : Fin 2 → AlignedRotor.Z2 → ℝ),
      IsEta (fun x => (u x : ℤ)) (boxAt (r * z) (20 * S0 r ^ 2)) η ∧
      IsEta (fun x => (rotCount A u x : ℤ)) (boxAt (r * z) (20 * S0 r ^ 2)) η' ∧
      (∀ (T : TorusFields q₁ m₁) (R : RotorFields T), UniformRefs Cu T R →
        Asum T R (trueSys (fun x => (u x : ℤ)) r z m0 η) Cst σ true (lamOf z) (theta0 r z - m0)
            (boxAt (r * z) (4 * S0 r)) ≤ ENNReal.ofReal (C * σ ^ 2 * S0 r ^ 2 / ‖toC q₁‖ ^ 2) ∧
        Asum T R (trueSys (fun x => (rotCount A u x : ℤ)) r z m0 η') Cst σ true (lamOf z) (theta0 r z - m0)
            (boxAt (r * z) (4 * S0 r)) ≤ ENNReal.ofReal (C * σ ^ 2 * S0 r ^ 2 / ‖toC q₁‖ ^ 2)) ∧
      (∀ (T : TorusFields q₂ m₂) (R : RotorFields T), UniformRefs Cu T R →
        Asum T R (trueSys (fun x => (u x : ℤ)) r z m0 η) Cst σ false (lamOf z) (theta0 r z - m0)
            (boxAt (r * z) (4 * S0 r)) ≤ ENNReal.ofReal (C * σ ^ 2 * S0 r ^ 2 / ‖toC q₂‖ ^ 2) ∧
        Asum T R (trueSys (fun x => (rotCount A u x : ℤ)) r z m0 η') Cst σ false (lamOf z) (theta0 r z - m0)
            (boxAt (r * z) (4 * S0 r)) ≤ ENNReal.ofReal (C * σ ^ 2 * S0 r ^ 2 / ‖toC q₂‖ ^ 2))

/-- The window step on `B₀`. `C` does not depend on `σ` or `K0`. -/
def WindowBound (Cst c0 Cs Cu : ℝ) : Prop :=
  ∃ C σ₀ Cw : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ K₁ : ℝ, ∀ K0 : ℝ, K₁ ≤ K0 → ∃ r₀ : ℝ,
    ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    ∀ r : ℝ, r = Real.sqrt (n / Real.pi) → r₀ ≤ r → ∀ z : ℂ, Ann r z →
    ∀ q₁ m₁ q₂ m₂, GoodPair σ K0 c0 Cs r (lamOf z) q₁ m₁ q₂ m₂ →
    Region A u (boxAt (r * z) (2 * S0 r + Cw * ‖toC q₂‖)) →
    ∀ (m0 : ℂ) (η η' : Fin 2 → AlignedRotor.Z2 → ℝ),
      IsEta (fun x => (u x : ℤ)) (boxAt (r * z) (20 * S0 r ^ 2)) η →
      IsEta (fun x => (rotCount A u x : ℤ)) (boxAt (r * z) (20 * S0 r ^ 2)) η' →
    ∀ (T₁ : TorusFields q₁ m₁) (R₁ : RotorFields T₁) (T₂ : TorusFields q₂ m₂) (R₂ : RotorFields T₂),
      UniformRefs Cu T₁ R₁ → UniformRefs Cu T₂ R₂ →
      ENNReal.ofReal (windows (exceptionalSet A u) r z ‖toC q₂‖).ncard
        ≤ ENNReal.ofReal (C * σ * S0 r ^ 2) + ENNReal.ofReal (C / σ) *
          (ENNReal.ofReal (‖toC q₁‖ ^ 2) *
              (Asum T₁ R₁ (trueSys (fun x => (u x : ℤ)) r z m0 η) Cst σ true (lamOf z) (theta0 r z - m0)
                  (boxAt (r * z) (2 * S0 r))
                + Asum T₁ R₁ (trueSys (fun x => (rotCount A u x : ℤ)) r z m0 η') Cst σ true (lamOf z) (theta0 r z - m0)
                  (boxAt (r * z) (2 * S0 r)))
            + ENNReal.ofReal (‖toC q₂‖ ^ 2) *
              (Asum T₂ R₂ (trueSys (fun x => (u x : ℤ)) r z m0 η) Cst σ false (lamOf z) (theta0 r z - m0)
                  (boxAt (r * z) (2 * S0 r))
                + Asum T₂ R₂ (trueSys (fun x => (rotCount A u x : ℤ)) r z m0 η') Cst σ false (lamOf z) (theta0 r z - m0)
                  (boxAt (r * z) (2 * S0 r))))

/-! ### The composition -/

theorem boxAt_mono (c : ℂ) {L L' : ℝ} (h : L ≤ L') : boxAt c L ⊆ boxAt c L' := by
  rintro x ⟨h1, h2, h3, h4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem boxAt_finite (c : ℂ) (L : ℝ) : (boxAt c L).Finite := by
  apply (Set.finite_Icc (![⌊c.re - L / 2⌋, ⌊c.im - L / 2⌋] : Fin 2 → ℤ) ![⌈c.re + L / 2⌉, ⌈c.im + L / 2⌉]).subset
  rintro x ⟨h1, h2, h3, h4⟩
  constructor <;> intro i <;> fin_cases i
  · exact Int.floor_le_iff.2 (by simp; linarith)
  · exact Int.floor_le_iff.2 (by simp; linarith)
  · exact Int.le_ceil_iff.2 (by simp; linarith)
  · exact Int.le_ceil_iff.2 (by simp; linarith)

theorem region_mono {A u B B'} (h : Region A u B) (hs : B' ⊆ B) : Region A u B' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x hx => h1 x (hs hx), fun x hx => h2 x ?_, fun x hx => h3 x ?_⟩
  all_goals exact Relation.TransGen.mono (fun a b hab => ⟨hs hab.1, hs hab.2.1, hab.2.2⟩) _ _ hx

theorem DsumOf_mono {q m : AlignedRotor.Z2} (T : TorusFields q m) (Cst σ : ℝ) (sc : Scale) (one : Bool) (lam θ : ℂ)
    (loss : ℂ → AlignedRotor.Z2 → AlignedRotor.Z2 → AlignedRotor.Z2 → ℝ) {Ω Ω' : Set AlignedRotor.Z2} (h : Ω ⊆ Ω') :
    DsumOf T Cst σ sc one lam θ loss Ω ≤ DsumOf T Cst σ sc one lam θ loss Ω' := by
  unfold DsumOf
  exact ENNReal.tsum_mono_subtype (fun x => ∑' a : AlignedRotor.Z2 × AlignedRotor.Z2, ENNReal.ofReal
    (wt_a Cst σ sc one (zetaAt T lam θ x) a.1 a.2 * loss (zetaAt T lam θ x) x a.1 a.2)) h

theorem Asum_mono {q m : AlignedRotor.Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (Cst σ : ℝ) (one : Bool)
    (lam θ : ℂ) {Ω Ω' : Set AlignedRotor.Z2} (h : Ω ⊆ Ω') : Asum T R X Cst σ one lam θ Ω ≤ Asum T R X Cst σ one lam θ Ω' := by
  unfold Asum
  exact add_le_add (DsumOf_mono _ _ _ _ _ _ _ _ h) (DsumOf_mono _ _ _ _ _ _ _ _ h)

theorem root (Cst c0 Cs Cu : ℝ) (hGood : GoodPeriods c0 Cs) (hArea : BadAreaOfGood c0 Cs) (hRefs : RefsExist c0 Cu)
    (hInit : InitBound Cst c0 Cs Cu) (hWin : WindowBound Cst c0 Cs Cu) (hReg : region_of_large) (hSc : Scales)
    (hAvg : AverageCentres) : finalRotorDensity := by
  apply hAvg
  intro ε hε
  obtain ⟨Ci, σi, hσi, hI⟩ := hInit
  obtain ⟨Cw, σw, Cwin, hσw, hW⟩ := hWin
  obtain ⟨σr, Qr, hσr, hRf⟩ := hRefs
  obtain ⟨σb, hσb, hB⟩ := hArea hGood
  obtain ⟨Creg, hReg⟩ := hReg
  set a : ℝ := max Cw 0 with ha
  set b : ℝ := max Ci 0 with hb
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  have hK : 0 < a * (1 + 4 * b) + 1 := by positivity
  set σ : ℝ := min (min σi σw) (min σr (min σb (ε / (a * (1 + 4 * b) + 1)))) with hσdef
  have hσ : 0 < σ := lt_min (lt_min hσi hσw) (lt_min hσr (lt_min hσb (div_pos hε hK)))
  have hσ_i : σ ≤ σi := le_trans (min_le_left _ _) (min_le_left _ _)
  have hσ_w : σ ≤ σw := le_trans (min_le_left _ _) (min_le_right _ _)
  have hσ_r : σ ≤ σr := le_trans (min_le_right _ _) (min_le_left _ _)
  have hσ_b : σ ≤ σb := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hσ_e : σ ≤ ε / (a * (1 + 4 * b) + 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hσε : a * (1 + 4 * b) * σ ≤ ε := by
    have h := (le_div_iff₀ hK).1 hσ_e
    nlinarith
  obtain ⟨K₁, hW⟩ := hW σ hσ hσ_w
  set K0 : ℝ := max K₁ 1 with hK0
  have hK01 : (1 : ℝ) ≤ K0 := le_max_right _ _
  obtain ⟨rw₀, hW⟩ := hW K0 (le_max_left _ _)
  obtain ⟨ri₀, hI⟩ := hI σ hσ hσ_i K0 hK01
  have hev := (hB σ hσ hσ_b K0 hK01 ε hε).and
    ((hSc (max (max Creg Qr) Cwin)).and (eventually_ge_atTop (max (max rw₀ ri₀) 1)))
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hev
  refine ⟨r₀, fun n A u hA r hr hrr => ?_⟩
  obtain ⟨harea, hsc, hbig⟩ := hr₀ r hrr
  obtain ⟨hS1, hCQ, h2S, h4S, hbox⟩ := hsc
  refine le_trans (MeasureTheory.measure_mono ?_) harea
  intro z hz
  refine ⟨hz.1, fun hgood => hz.2 ?_⟩
  obtain ⟨hann, q₁, m₁, q₂, m₂, hGP⟩ := hgood
  have hGP' := hGP
  obtain ⟨hA1, hA2, hQ2, hQ1, hQK, -⟩ := hGP'
  have hr1 : (1 : ℝ) ≤ r := le_trans (le_max_right _ _) hbig
  have hrw : rw₀ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
  have hri : ri₀ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig
  have hQ21 : ‖toC q₂‖ ≤ ‖toC q₁‖ :=
    le_trans (le_mul_of_one_le_left (norm_nonneg _) hK01) hQK
  have hQr2 : Qr ≤ ‖toC q₂‖ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCQ) hQ2
  obtain ⟨T₁, R₁, hU1⟩ := hRf true σ hσ hσ_r (lamOf z) q₁ m₁ hA1 (le_trans hQr2 hQ21)
  obtain ⟨T₂, R₂, hU2⟩ := hRf false σ hσ hσ_r (lamOf z) q₂ m₂ hA2 hQr2
  have hQ1pos : 0 < ‖toC q₁‖ := lt_of_lt_of_le (by norm_num) hA1.1
  have hQ2pos : 0 < ‖toC q₂‖ := lt_of_lt_of_le (by norm_num) hA2.1
  have hCreg : Creg ≤ max (max Creg Qr) Cwin := le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨hball, h0⟩ := hbox z hann
  have hRbig : Region A u (boxAt (r * z) (20 * S0 r ^ 2)) := by
    have h := hReg n A u hA (boxAt (r * z) (20 * S0 r ^ 2)) (fun x hx => ?_) h0
    · exact h
    · have hx' : zdNorm x < r - max (max Creg Qr) Cwin := hball hx
      show zdNorm x < Real.sqrt (n / Real.pi) - Creg
      rw [← hr]; linarith
  have hside : 2 * S0 r + Cwin * ‖toC q₂‖ ≤ 20 * S0 r ^ 2 := by
    have hQ : ‖toC q₂‖ ≤ r ^ ((1 : ℝ) / 500) := le_trans hQ21 hQ1
    by_cases hc : 0 ≤ Cwin
    · have hC : Cwin ≤ max (max Creg Qr) Cwin := le_max_right _ _
      have := mul_le_mul hC hQ (norm_nonneg _) (le_trans hc hC)
      linarith
    · have h3 : Cwin * ‖toC q₂‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 hc)) (norm_nonneg _)
      linarith
  obtain ⟨m0, η, η', hη, hη', hT1, hT2⟩ := hI n A u hA r hr hri z hann hRbig q₁ m₁ q₂ m₂ hGP
  have hmain := hW n A u hA r hr hrw z hann q₁ m₁ q₂ m₂ hGP (region_mono hRbig (boxAt_mono _ hside))
    m0 η η' hη hη' T₁ R₁ T₂ R₂ hU1 hU2
  have h24 : boxAt (r * z) (2 * S0 r) ⊆ boxAt (r * z) (4 * S0 r) := boxAt_mono _ (by linarith)
  have hbound : ∀ Q : ℝ, 0 < Q → ∀ x y : ℝ≥0∞, x ≤ ENNReal.ofReal (Ci * σ ^ 2 * S0 r ^ 2 / Q ^ 2) →
      y ≤ ENNReal.ofReal (Ci * σ ^ 2 * S0 r ^ 2 / Q ^ 2) →
      ENNReal.ofReal (Q ^ 2) * (x + y) ≤ ENNReal.ofReal (2 * b * σ ^ 2 * S0 r ^ 2) := by
    intro Q hQ x y hx hy
    have hle : ENNReal.ofReal (Ci * σ ^ 2 * S0 r ^ 2 / Q ^ 2) ≤ ENNReal.ofReal (b * σ ^ 2 * S0 r ^ 2 / Q ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      gcongr
      exact le_max_left _ _
    refine le_trans (mul_le_mul_left' (add_le_add (hx.trans hle) (hy.trans hle)) _) (le_of_eq ?_)
    have hnn : (0 : ℝ) ≤ b * σ ^ 2 * S0 r ^ 2 / Q ^ 2 := by positivity
    rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_mul (sq_nonneg Q)]
    congr 1
    field_simp
    ring
  have h1 := hbound _ hQ1pos _ _ (le_trans (Asum_mono _ _ _ _ _ _ _ _ h24) (hT1 T₁ R₁ hU1).1)
    (le_trans (Asum_mono _ _ _ _ _ _ _ _ h24) (hT1 T₁ R₁ hU1).2)
  have h2 := hbound _ hQ2pos _ _ (le_trans (Asum_mono _ _ _ _ _ _ _ _ h24) (hT2 T₂ R₂ hU2).1)
    (le_trans (Asum_mono _ _ _ _ _ _ _ _ h24) (hT2 T₂ R₂ hU2).2)
  have hfin : ENNReal.ofReal (windows (exceptionalSet A u) r z ‖toC q₂‖).ncard ≤ ENNReal.ofReal (ε * S0 r ^ 2) := by
    refine le_trans hmain ?_
    refine le_trans (add_le_add (ENNReal.ofReal_le_ofReal (show Cw * σ * S0 r ^ 2 ≤ a * σ * S0 r ^ 2 by
        gcongr; exact le_max_left _ _))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (show Cw / σ ≤ a / σ by gcongr; exact le_max_left _ _))
        (add_le_add h1 h2))) ?_
    have hp : (0 : ℝ) ≤ 2 * b * σ ^ 2 * S0 r ^ 2 := by positivity
    have has : (0 : ℝ) ≤ a / σ := div_nonneg ha0 hσ.le
    rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_mul has,
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg has (add_nonneg hp hp))]
    apply ENNReal.ofReal_le_ofReal
    have he : a * σ * S0 r ^ 2 + a / σ * (2 * b * σ ^ 2 * S0 r ^ 2 + 2 * b * σ ^ 2 * S0 r ^ 2)
        = a * (1 + 4 * b) * σ * S0 r ^ 2 := by
      field_simp
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hσε (sq_nonneg _)
  have hcount := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
  refine le_trans ?_ hcount
  have hsub : exceptionalSet A u ∩ boxAt (r * z) (S0 r) ⊆ windows (exceptionalSet A u) r z ‖toC q₂‖ := by
    rintro x ⟨hx, hb⟩
    exact ⟨hb, x, hx, fun i => by simp⟩
  have hf : (windows (exceptionalSet A u) r z ‖toC q₂‖).Finite :=
    (boxAt_finite (r * z) (S0 r)).subset fun x hx => hx.1
  exact_mod_cast Set.ncard_le_ncard hsub hf

/-- The root with no free constant. The order is that of the text: `c0` and `Cs` from the good periods lemma, then `Cu`
from the uniform bounds (it depends on `c0`), then `C_*` large in terms of `c0` and `Cu`,
so no hypothesis speaks of a constant before it is chosen. -/
theorem root_closed (hGood : ∃ c0 Cs : ℝ, GoodPeriods c0 Cs) (hArea : ∀ c0 Cs : ℝ, BadAreaOfGood c0 Cs)
    (hRefs : ∀ c0 : ℝ, 0 < c0 → ∃ Cu : ℝ, RefsExist c0 Cu)
    (hInit : ∀ c0 Cu : ℝ, 0 < c0 → ∃ Cst₀ : ℝ, ∀ Cst Cs : ℝ, Cst₀ ≤ Cst → InitBound Cst c0 Cs Cu)
    (hWin : ∀ Cst c0 Cs Cu : ℝ, 0 < c0 → 0 ≤ Cst → WindowBound Cst c0 Cs Cu)
    (hReg : region_of_large) (hSc : Scales) (hAvg : AverageCentres) : finalRotorDensity := by
  obtain ⟨c0, Cs, hG⟩ := hGood
  have hc0 : 0 < c0 := hG.1
  obtain ⟨Cu, hR⟩ := hRefs c0 hc0
  obtain ⟨Cst₀, hI⟩ := hInit c0 Cu hc0
  exact root (max Cst₀ 0) c0 Cs Cu hG (hArea c0 Cs) hR (hI _ Cs (le_max_left _ _))
    (hWin _ c0 Cs Cu hc0 (le_max_right _ _)) hReg hSc hAvg

end FinalRotors
