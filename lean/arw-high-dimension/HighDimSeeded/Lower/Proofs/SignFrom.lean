/-
o.295-298: the signed error of the first truncated release. Off a late delivery the error vanishes
(`StayStmt`), so it is `P(late, occupied) - P(late, occupied at the truncation)`. The first term is
at least `s Z` (`HoldLateStmt`), the second at most `C τ Z` (`RedirectStmt`).
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Proofs.Shared.TruncErr

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

private lemma sign_split {Ω : Type} {V O H L : Set Ω} {ω : Ω} (hLV : ω ∈ L → ω ∈ V)
    (hst : ω ∈ V → ω ∉ L → (ω ∈ O ↔ ω ∈ H)) :
    ind V ω * (ind O ω - ind H ω) = ind (L ∩ O) ω - ind (L ∩ H) ω := by
  classical
  unfold ind
  simp only [Set.indicator_apply, Set.mem_inter_iff]
  by_cases hL : ω ∈ L
  · simp [hL, hLV hL]
  · by_cases hV : ω ∈ V
    · simp [hL, hst hV hL]
    · simp [hL, hV]

theorem SignFromPiece_holds : SignFromPiece := by
  intro stay hold redirect meas lam hlam b₀ hb p₀ hp₀
  obtain ⟨C, d₁, h⟩ := redirect lam hlam b₀ hb p₀ hp₀
  have hs0 : 0 < sOf lam := by
    unfold sOf
    positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max (max (|C| / sOf lam) (1 / sOf lam)) (1 / (1 - sOf lam)))
  refine ⟨max d₁ N, fun d hd => ?_⟩
  obtain ⟨n₀, hn⟩ := h d (le_trans (le_max_left _ _) hd)
  refine ⟨n₀, fun n hnn z p hz hp α j => ?_⟩
  have hNd : (N : ℝ) ≤ d := by exact_mod_cast le_trans (le_max_right _ _) hd
  have hmax := hN.trans_le hNd
  rw [max_lt_iff, max_lt_iff] at hmax
  obtain ⟨⟨h1, h2⟩, h3⟩ := hmax
  have hd0 : (0 : ℝ) < d := lt_trans (one_div_pos.2 hs0) h2
  have hdn : 0 < d := by exact_mod_cast hd0
  rw [div_lt_iff₀ hs0] at h1 h2
  rw [div_lt_iff₀ (sub_pos.2 hs1)] at h3
  have hτ : 0 ≤ tauOf d := by
    unfold tauOf
    positivity
  have hzτ : |z * tauOf d| ≤ 1 / d := by
    rw [abs_mul, abs_of_nonneg hτ]
    refine (mul_le_mul_of_nonneg_right hz hτ).trans_eq ?_
    unfold tauOf
    field_simp
  have hds : 1 / (d : ℝ) ≤ sOf lam := by
    rw [div_le_iff₀ hd0]
    linarith
  have hds' : 1 / (d : ℝ) ≤ 1 - sOf lam := by
    rw [div_le_iff₀ hd0]
    linarith
  have hr : sOf lam + z * tauOf d ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨a, b⟩ := abs_le.1 hzτ
    constructor <;> linarith
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have hred := hn n hnn z p hz hp α j
  dsimp only at hred ⊢
  set r := sOf lam + z * tauOf d
  have := TruncErr.isProbabilityMeasure_lawT (n := n) (p := p) hdn hlam hr
  set μ := lawT d n lam r p with hμ
  have hV := (meas d n α b₀ {j} j j).1
  obtain ⟨-, hO, hH, -, hL, -⟩ := meas d n α b₀ ∅ j j
  have hae : ∀ᵐ κ ∂μ, ind (visT α {j} j) κ *
      (ind (occT α ∅ j) κ - ind (occHat α b₀ ∅ j j) κ)
      = ind (lateEv α b₀ ∅ j j ∩ occT α ∅ j) κ
        - ind (lateEv α b₀ ∅ j j ∩ occHat α b₀ ∅ j j) κ := by
    filter_upwards [stay d n lam r p hdn hlam hr hp' α b₀ j] with κ hst
    refine sign_split (fun h => ?_) hst
    simpa using h.1
  have hint : ∀ A : Set (KEnvV (Torus d n) d), MeasurableSet A → Integrable (ind A) μ :=
    fun A hA => (integrable_const (1 : ℝ)).indicator hA
  have hval : ∀ A : Set (KEnvV (Torus d n) d), MeasurableSet A → ∫ κ, ind A κ ∂μ = μ.real A :=
    fun A hA => integral_indicator_one hA
  rw [integral_congr_ae hae, integral_sub (hint _ (hL.inter hO)) (hint _ (hL.inter hH)),
    hval _ (hL.inter hO), hval _ (hL.inter hH)]
  have hZ : Zj lam r p α b₀ j j = μ.real (lateEv α b₀ ∅ j j) := rfl
  have hlow := hold d n lam r p hdn hlam hr hp' α b₀ j
  rw [← hμ, hZ] at hlow
  rw [hZ]
  have hup : μ.real (lateEv α b₀ ∅ j j ∩ occT α ∅ j) ≤ μ.real (lateEv α b₀ ∅ j j) :=
    measureReal_mono Set.inter_subset_left
  have hCτ : C * tauOf d ≤ sOf lam / 2 := by
    unfold tauOf
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have := le_abs_self C
    nlinarith
  have hLH : μ.real (lateEv α b₀ ∅ j j ∩ occHat α b₀ ∅ j j)
      ≤ sOf lam / 2 * μ.real (lateEv α b₀ ∅ j j) :=
    hred.trans ((mul_le_mul_of_nonneg_right hCτ measureReal_nonneg).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono Set.sdiff_subset) (by positivity)))
  have h0 : 0 ≤ μ.real (lateEv α b₀ ∅ j j ∩ occHat α b₀ ∅ j j) := measureReal_nonneg
  constructor <;> linarith

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.SignFromPiece_holds
