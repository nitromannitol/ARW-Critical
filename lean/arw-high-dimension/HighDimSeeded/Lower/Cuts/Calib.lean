/-
Cut of the row `CalibPiece` (`ord:eq:ident`, o.486-497).
  `TreeSandStmt`  the sandwich, conservation and the rare events, passed from the torus to
                  the tree with full history (`p < 1/8`)
  `FullRatStmt`   the tree with full history against the rational forms of `T_h` and `J_h`
  `IdentStmt`     `ΔT / NT` of `CalibStmt` and `Δ' / NT'` of the model are the same function
`calibPiece_of_cut` proves `CalibPiece`; the substitution `r = s + z τ` in a polynomial, the
uniformity in `z` of the nonvanishing of a denominator and the call of `ExtrapStmt` are in it.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Pieces2
import Mathlib.Topology.Algebra.MvPolynomial

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- The rational forms of `T_h` and `J_h`, as given by `ModelRationalStatement`. -/
def RatForm (lam : ℝ) (h : ℕ) (Δ NT NJ : MvPolynomial (Fin 3) ℝ) : Prop :=
  (∀ r p : ℝ, ev Δ r p 0 = 1 - p * (uOf lam + r)) ∧ (∀ r p : ℝ, ev NT r p 0 = 1) ∧
    (∀ r p : ℝ, ev NJ r p 0 = uOf lam + r) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (rh d lam h ∈ Set.Icc (sOf lam - δ) (sOf lam + δ) ∧ ev Δ (rh d lam h) 1 (tauOf d) = 0) ∧
      ∀ r ∈ Set.Icc (sOf lam - δ) (sOf lam + δ), ∀ p ∈ Set.Icc (0 : ℝ) 1,
        (newMean d lam h r p < ⊤ ↔ 0 < ev Δ r p (tauOf d)) ∧
        (0 < ev Δ r p (tauOf d) →
          newMean d lam h r p = ENNReal.ofReal (ev NT r p (tauOf d) / ev Δ r p (tauOf d)) ∧
          jumpMean d lam h r p = ENNReal.ofReal (ev NJ r p (tauOf d) / ev Δ r p (tauOf d)))

/-- o.486-492: for `p < 1/8` the identity holds on the tree with full history. The constant may
depend on `z` and `p`. -/
def TreeSandStmt : Prop :=
  ConserveStmt → LimitStmt → ZbarStmt → SingleFarStmt →
    ∀ lam : ℝ, 0 < lam → ∀ q L₀ : ℕ, 4 ≤ q → ∀ A₀ N Δ : MvPolynomial (Fin 3) ℝ,
      IsSandwich lam q L₀ A₀ N Δ → ∀ z p : ℝ, |z| ≤ 2 → 0 < p → p < 1 / 8 →
        ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
          let τ := tauOf d
          let r := sOf lam + z * τ
          |1 - (1 - p) * (jumpMean d lam ⊤ r p).toReal
              - (ev A₀ r p τ + ev N z p τ / ev Δ z p τ) * (newMean d lam ⊤ r p).toReal|
            ≤ C * τ ^ q * (newMean d lam ⊤ r p).toReal

/-- o.492-495: the means with full history are the rational forms up to `τ^(q+1)`. -/
def FullRatStmt : Prop :=
  FullHistoryStatement → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 1 ≤ q → 2 * q ≤ h →
    ∀ Δ' NT' NJ' : MvPolynomial (Fin 3) ℝ, RatForm lam h Δ' NT' NJ' →
      ∀ z p : ℝ, |z| ≤ 2 → 0 < p → p < 1 / 8 → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
        let τ := tauOf d
        let r := sOf lam + z * τ
        1 / 2 ≤ (newMean d lam ⊤ r p).toReal ∧
        |(1 - (1 - p) * (jumpMean d lam ⊤ r p).toReal) / (newMean d lam ⊤ r p).toReal
            - (ev Δ' r p τ - (1 - p) * ev NJ' r p τ) / ev NT' r p τ| ≤ C * τ ^ (q + 1)

/-- Two rational forms of `T_h` agree identically: they agree for small `p`, where both
denominators are positive. -/
def IdentStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, ∀ Δ' NT' NJ' : MvPolynomial (Fin 3) ℝ,
    RatForm lam h Δ' NT' NJ' → ∀ ΔT NT : MvPolynomial (Fin 3) ℝ,
      (∀ r p : ℝ, ev ΔT r p 0 = 1 - p * (uOf lam + r)) → (∀ r p : ℝ, ev NT r p 0 = 1) →
      (∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ r ∈ Set.Icc (sOf lam - δ) (sOf lam + δ),
        ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < ev ΔT r p (tauOf d) →
          newMean d lam h r p = ENNReal.ofReal (ev NT r p (tauOf d) / ev ΔT r p (tauOf d))) →
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ r p : ℝ,
        ev ΔT r p (tauOf d) * ev NT' r p (tauOf d) = ev Δ' r p (tauOf d) * ev NT r p (tauOf d)

/-- A polynomial in `(r, p, τ)` read at `r = s + z τ`, as a polynomial in `(z, p, τ)`. -/
noncomputable def shiftP (lam : ℝ) (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.bind₁ ![MvPolynomial.C (sOf lam) + MvPolynomial.X 0 * MvPolynomial.X 2,
    MvPolynomial.X 1, MvPolynomial.X 2] P

lemma ev_shiftP (lam : ℝ) (P : MvPolynomial (Fin 3) ℝ) (z p τ : ℝ) :
    ev (shiftP lam P) z p τ = ev P (sOf lam + z * τ) p τ := by
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) ![z, p, τ] (MvPolynomial.bind₁ _ P)
    = MvPolynomial.eval₂Hom (RingHom.id ℝ) ![sOf lam + z * τ, p, τ] P
  rw [MvPolynomial.eval₂Hom_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp

lemma tendsto_tauOf : Tendsto tauOf atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (2 * (d : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  refine (tendsto_inv_atTop_zero.comp h).congr fun d => ?_
  simp [tauOf, one_div]

lemma continuous_ev (P : MvPolynomial (Fin 3) ℝ) (p : ℝ) :
    Continuous fun x : ℝ × ℝ => ev P x.1 p x.2 := by
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_const
  · exact continuous_snd

/-- A denominator which does not vanish at `τ = 0` for `|z| ≤ 2` does not vanish for large `d`,
uniformly in `z`. -/
lemma ev_ne_large (P : MvPolynomial (Fin 3) ℝ) (p : ℝ)
    (hP : ∀ z : ℝ, |z| ≤ 2 → ev P z p 0 ≠ 0) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ z : ℝ, |z| ≤ 2 → ev P z p (tauOf d) ≠ 0 := by
  have key : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ z ∈ Set.Icc (-2 : ℝ) 2, ev P z p τ ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun z hz => ?_
    have h0 : ev P z p 0 ≠ 0 := hP z (abs_le.2 hz)
    have hc := ((continuous_ev P p).comp continuous_swap).tendsto ((0 : ℝ), z)
    exact (hc.eventually_ne h0).mono fun x hx => hx
  obtain ⟨d₀, h⟩ := eventually_atTop.1 (tendsto_tauOf.eventually key)
  exact ⟨d₀, fun d hd z hz => h d hd z (abs_le.1 hz)⟩

theorem calibPiece_of_cut (tree : TreeSandStmt) (rat : FullRatStmt) (ident : IdentStmt) :
    CalibPiece := by
  intro cons lim zbar far extr model full lam hlam q h L₀ hq hh _ A₀ N Δ hsand ΔT NT h0Δ h0N
    hmean
  obtain ⟨Δ', NT', NJ', hform⟩ := model lam hlam h (by omega)
  have h0NT' := hform.2.1
  set N₁ := shiftP lam A₀ * Δ + N with hN₁
  set N₂ := shiftP lam Δ' - (1 - MvPolynomial.X 1) * shiftP lam NJ' with hN₂
  set D₂ := shiftP lam NT' with hD₂
  have evN₁ : ∀ z p τ : ℝ, ev N₁ z p τ
      = ev A₀ (sOf lam + z * τ) p τ * ev Δ z p τ + ev N z p τ := by
    intro z p τ
    rw [hN₁, show ev (shiftP lam A₀ * Δ + N) z p τ
      = ev (shiftP lam A₀) z p τ * ev Δ z p τ + ev N z p τ by simp [ev], ev_shiftP]
  have evN₂ : ∀ z p τ : ℝ, ev N₂ z p τ
      = ev Δ' (sOf lam + z * τ) p τ - (1 - p) * ev NJ' (sOf lam + z * τ) p τ := by
    intro z p τ
    rw [hN₂, show ev (shiftP lam Δ' - (1 - MvPolynomial.X 1) * shiftP lam NJ') z p τ
      = ev (shiftP lam Δ') z p τ - (1 - p) * ev (shiftP lam NJ') z p τ by simp [ev],
      ev_shiftP, ev_shiftP]
  have evD₂ : ∀ z p τ : ℝ, ev D₂ z p τ = ev NT' (sOf lam + z * τ) p τ :=
    fun z p τ => ev_shiftP lam NT' z p τ
  have hD₂0 : ∀ z p : ℝ, ev D₂ z p 0 = 1 := fun z p => by rw [evD₂, h0NT']
  have hfrac : ∀ z p τ : ℝ, ev Δ z p τ ≠ 0 →
      ev N₁ z p τ / ev Δ z p τ
        = ev A₀ (sOf lam + z * τ) p τ + ev N z p τ / ev Δ z p τ := by
    intro z p τ hne
    rw [evN₁, add_div, mul_div_cancel_right₀ _ hne]
  have small : ∀ z p : ℝ, |z| ≤ 2 → 0 < p → p < 1 / 8 → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |ev N₁ z p (tauOf d) / ev Δ z p (tauOf d) - ev N₂ z p (tauOf d) / ev D₂ z p (tauOf d)|
        ≤ C * tauOf d ^ q := by
    intro z p hz hp hp8
    obtain ⟨C₁, d₁, h₁⟩ := tree cons lim zbar far lam hlam q L₀ hq A₀ N Δ hsand z p hz hp hp8
    obtain ⟨C₂, d₂, h₂⟩ := rat full lam hlam q h (by omega) hh Δ' NT' NJ' hform z p hz hp hp8
    obtain ⟨d₃, h₃⟩ := ev_ne_large Δ p fun z' hz' =>
      hsand.1 z' p hz' ⟨hp.le, by linarith⟩
    refine ⟨C₁ + |C₂|, max d₁ (max d₂ (max d₃ 1)), fun d hd => ?_⟩
    have hd1 : d₁ ≤ d := le_trans (le_max_left _ _) hd
    have hd2 : d₂ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
    have hd3 : d₃ ≤ d :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hd
    have hd0 : 1 ≤ d :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hd
    have h1 := h₁ d hd1
    obtain ⟨hT, h2⟩ := h₂ d hd2
    have hτ0 : 0 ≤ tauOf d := by unfold tauOf; positivity
    have hτ1 : tauOf d ≤ 1 := by
      unfold tauOf
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
      rw [div_le_one (by positivity)]
      linarith
    dsimp only at h1 h2 hT
    rw [hfrac z p _ (h₃ d hd3 z hz), evN₂, evD₂]
    set τ := tauOf d
    set r := sOf lam + z * τ
    set T := (newMean d lam ⊤ r p).toReal
    set J := (jumpMean d lam ⊤ r p).toReal
    set A := ev A₀ r p τ + ev N z p τ / ev Δ z p τ
    set B := (ev Δ' r p τ - (1 - p) * ev NJ' r p τ) / ev NT' r p τ
    have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
    have h3 : |(1 - (1 - p) * J) / T - A| ≤ C₁ * τ ^ q := by
      have e : (1 - (1 - p) * J) / T - A = (1 - (1 - p) * J - A * T) / T := by
        field_simp
      rw [e, abs_div, abs_of_pos hTpos, div_le_iff₀ hTpos]
      exact h1
    have h4 : |(1 - (1 - p) * J) / T - B| ≤ |C₂| * τ ^ q :=
      h2.trans (mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one hτ0 hτ1 (Nat.le_succ q))
        (pow_nonneg hτ0 _) (abs_nonneg _))
    have h5 := abs_sub_le A ((1 - (1 - p) * J) / T) B
    rw [abs_sub_comm] at h3
    rw [add_mul]
    exact h5.trans (add_le_add h3 h4)
  obtain ⟨C, d₁, h₁⟩ := extr q N₁ Δ N₂ D₂
    (fun z p hz hp => ⟨hsand.1 z p hz hp, by rw [hD₂0]; exact one_ne_zero⟩) small
  obtain ⟨d₂, h₂⟩ := ev_ne_large Δ 1 fun z hz => hsand.1 z 1 hz ⟨zero_le_one, le_rfl⟩
  obtain ⟨d₃, h₃⟩ := ev_ne_large D₂ 1 fun z _ => by rw [hD₂0]; exact one_ne_zero
  obtain ⟨d₄, h₄⟩ := ev_ne_large (shiftP lam NT) 1 fun z _ => by
    rw [ev_shiftP, h0N]; exact one_ne_zero
  obtain ⟨d₅, h₅⟩ := ident lam hlam h Δ' NT' NJ' hform ΔT NT h0Δ h0N hmean
  refine ⟨C, max d₁ (max d₂ (max d₃ (max d₄ d₅))), fun d hd z hz => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hd
  have key := h₁ d hd1 z hz
  have hΔ := h₂ d hd2 z hz
  have hNT' := h₃ d hd3 z hz
  have hNT := h₄ d hd4 z hz
  rw [evD₂] at hNT'
  rw [ev_shiftP] at hNT
  rw [hfrac z 1 _ hΔ, evN₂, evD₂, sub_self, zero_mul, sub_zero] at key
  dsimp only
  have e : ev ΔT (sOf lam + z * tauOf d) 1 (tauOf d) / ev NT (sOf lam + z * tauOf d) 1 (tauOf d)
      = ev Δ' (sOf lam + z * tauOf d) 1 (tauOf d)
        / ev NT' (sOf lam + z * tauOf d) 1 (tauOf d) := by
    rw [div_eq_div_iff hNT hNT']
    exact h₅ d hd5 _ _
  rw [e]
  exact key

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.calibPiece_of_cut
