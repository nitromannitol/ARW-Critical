/-
`ΔT / NT` of `CalibStmt` and `Δ' / NT'` of the model are the same function (a bridge used at
o.494, where `T_h` is one function). Both represent `1 / T_h` where the denominator is positive,
which holds on a box of `(r, p)` for all large `d`; a polynomial identity on a box with infinite
sides holds everywhere.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Calib

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- A polynomial which is positive at `τ = 0` on a compact set of `(r, p)` stays positive there
for all large `d`. -/
private lemma ident_pos (P : MvPolynomial (Fin 3) ℝ) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (h : ∀ x ∈ K, 0 < ev P x.1 x.2 0) :
    ∀ᶠ d in atTop, ∀ x ∈ K, 0 < ev P x.1 x.2 (tauOf d) := by
  have hc : Continuous fun y : ℝ × (ℝ × ℝ) => ev P y.2.1 y.2.2 y.1 := by
    refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
    · exact continuous_fst
  have key : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ x ∈ K, 0 < ev P x.1 x.2 τ :=
    hK.eventually_forall_of_forall_eventually fun x hx =>
      (hc.tendsto ((0 : ℝ), x)).eventually (eventually_gt_nhds (h x hx))
  exact tendsto_tauOf.eventually key

theorem IdentStmt_holds : IdentStmt := by
  intro lam hlam h Δ' NT' NJ' hform ΔT NT h0Δ h0N hmean
  obtain ⟨h0Δ', h0N', _, δ', hδ', d₁, hwin⟩ := hform
  obtain ⟨δT, hδT, d₂, hmeanT⟩ := hmean
  set s := sOf lam with hs
  have hu : uOf lam = 1 - s := rfl
  set ρ := min δ' (min δT 1) with hρ
  have hρ0 : 0 < ρ := lt_min hδ' (lt_min hδT one_pos)
  have hρ' : ρ ≤ δ' := min_le_left _ _
  have hρT : ρ ≤ δT := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set K : Set (ℝ × ℝ) := Set.Icc (s - ρ) (s + ρ) ×ˢ Set.Icc (0 : ℝ) (1 / 4) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h0 : ∀ x ∈ K, 0 < 1 - x.2 * (uOf lam + x.1) := by
    rintro ⟨r, p⟩ ⟨hr, hp⟩
    dsimp only at hr hp ⊢
    have h1 : uOf lam + r ≤ 2 := by
      rw [hu]
      linarith [hr.2]
    have h2 := mul_le_mul_of_nonneg_left h1 hp.1
    linarith [hp.2]
  have hΔT := ident_pos ΔT K hKc fun x hx => by rw [h0Δ]; exact h0 x hx
  have hΔ' := ident_pos Δ' K hKc fun x hx => by rw [h0Δ']; exact h0 x hx
  have hNT := ident_pos NT K hKc fun x _ => by rw [h0N]; exact one_pos
  have hNT' := ident_pos NT' K hKc fun x _ => by rw [h0N']; exact one_pos
  obtain ⟨d₃, hpos⟩ := eventually_atTop.1 (hΔT.and (hΔ'.and (hNT.and hNT')))
  refine ⟨max d₁ (max d₂ d₃), fun d hd r p => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨hd1, hd2, hd3⟩ := hd
  set τ := tauOf d with hτ
  -- on the box the two quotients are the mean
  have hbox : ∀ r p : ℝ, r ∈ Set.Icc (s - ρ) (s + ρ) → p ∈ Set.Icc (0 : ℝ) (1 / 4) →
      ev ΔT r p τ * ev NT' r p τ = ev Δ' r p τ * ev NT r p τ := by
    intro r p hr hp
    have hx : (r, p) ∈ K := ⟨hr, hp⟩
    obtain ⟨a, b, c, e⟩ := hpos d hd3
    have a := a _ hx
    have b := b _ hx
    have c := c _ hx
    have e := e _ hx
    dsimp only at a b c e
    have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
    have hr' : r ∈ Set.Icc (s - δ') (s + δ') :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hrT : r ∈ Set.Icc (s - δT) (s + δT) :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have m1 := hmeanT d hd2 r hrT p hp1 a
    have m2 := (((hwin d hd1).2 r hr' p hp1).2 b).1
    have heq := (ENNReal.ofReal_eq_ofReal_iff (div_pos c a).le (div_pos e b).le).1
      (m1.symm.trans m2)
    rw [div_eq_div_iff a.ne' b.ne'] at heq
    linear_combination -heq
  -- hence everywhere
  set D : MvPolynomial (Fin 3) ℝ := ΔT * NT' - Δ' * NT with hD
  have evD : ∀ r p t : ℝ, ev D r p t = ev ΔT r p t * ev NT' r p t - ev Δ' r p t * ev NT r p t := by
    intro r p t
    simp [hD, ev]
  set Q : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C τ] D with hQ
  have evQ : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x Q = ev D (x 0) (x 1) τ := by
    intro x
    change MvPolynomial.eval₂Hom (RingHom.id ℝ) x (MvPolynomial.bind₁ _ D)
      = MvPolynomial.eval₂Hom (RingHom.id ℝ) ![x 0, x 1, τ] D
    rw [MvPolynomial.eval₂Hom_bind₁]
    congr 2
    funext i
    fin_cases i <;> simp
  have hQ0 : Q = 0 := by
    refine MvPolynomial.funext_set
      ![Set.Icc (s - ρ) (s + ρ), Set.Icc (0 : ℝ) (1 / 4), Set.univ] (fun i => ?_) fun x hx => ?_
    · fin_cases i
      · exact Set.Icc_infinite (by linarith)
      · exact Set.Icc_infinite (by norm_num)
      · exact Set.infinite_univ
    · have h1 : x 0 ∈ Set.Icc (s - ρ) (s + ρ) := hx 0 trivial
      have h2 : x 1 ∈ Set.Icc (0 : ℝ) (1 / 4) := hx 1 trivial
      rw [evQ, evD, hbox _ _ h1 h2, sub_self, map_zero]
  have h1 := evQ ![r, p, 0]
  rw [hQ0, map_zero, evD] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  linarith

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.IdentStmt_holds
