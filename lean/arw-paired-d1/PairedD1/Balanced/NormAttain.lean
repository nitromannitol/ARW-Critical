import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal

namespace ArwHyper

lemma NormAttainStmt_balanced_mem (ρ θ : ℝ) (i : ℤ) :
    balanced ρ θ i ∈ Set.Icc ⌊ρ⌋ (⌊ρ⌋ + 1) := by
  have h : (i : ℝ) * ρ + θ = (((i : ℝ) - 1) * ρ + θ) + ρ := by ring
  have h1 := Int.le_floor_add (((i : ℝ) - 1) * ρ + θ) ρ
  have h2 := Int.le_floor_add_floor (((i : ℝ) - 1) * ρ + θ) ρ
  rw [← h] at h1 h2
  unfold balanced
  constructor <;> omega

lemma NormAttainStmt_le_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (hm : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) (v : ℝ) (hv : 0 < v)
    (hne : {s : ℝ | 0 < s ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / s)) ∂μ ≤ 2}.Nonempty)
    (hle : normExp μ X ≤ v) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / v)) ∂μ ≤ 2 := by
  have hmeas : ∀ c : ℝ, Measurable fun ω => ENNReal.ofReal (Real.exp (X ω / c)) := fun c =>
    (Real.measurable_exp.comp (hm.div_const c)).ennreal_ofReal
  have habove : ∀ u, v < u → ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / u)) ∂μ ≤ 2 := by
    intro u hu
    obtain ⟨s, hs, hsu⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt hle hu)
    refine le_trans (lintegral_mono fun ω => ?_) hs.2
    exact ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (div_le_div_of_nonneg_left (h0 ω) hs.1 hsu.le))
  have hu : Tendsto (fun k : ℕ => v + 1 / ((k : ℝ) + 1)) atTop (𝓝 v) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add v
  have hlim : ∀ ω, Tendsto
      (fun k : ℕ => ENNReal.ofReal (Real.exp (X ω / (v + 1 / ((k : ℝ) + 1))))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (X ω / v)))) := fun ω =>
    ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.div hu hv.ne'))
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / v)) ∂μ
      = ∫⁻ ω, liminf
          (fun k : ℕ => ENNReal.ofReal (Real.exp (X ω / (v + 1 / ((k : ℝ) + 1))))) atTop ∂μ :=
        lintegral_congr fun ω => (hlim ω).liminf_eq.symm
    _ ≤ liminf (fun k : ℕ =>
          ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (v + 1 / ((k : ℝ) + 1)))) ∂μ) atTop :=
        lintegral_liminf_le fun k => hmeas _
    _ ≤ 2 := liminf_le_of_frequently_le' (Frequently.of_forall fun k =>
        habove _ (lt_add_of_pos_right v (by positivity)))

theorem NormAttainStmt_holds (𝓜 : Set Model) : NormAttainStmt 𝓜 := by
  intro hshift hbound lam hlam n hn
  have hm : ∀ θ, Measurable fun ω => errZero lam θ ω n := by
    intro θ
    have h := (hshift lam hlam).1 θ 0 n 0 0
    exact h.fst.abs.max h.snd.abs
  have h0 : ∀ θ ω, 0 ≤ errZero lam θ ω n := fun θ ω => le_max_of_le_left (abs_nonneg _)
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hv0 : (0 : ℝ) < n / Real.log 2 := div_pos (by exact_mod_cast hn) hlog
  have hne : ∀ θ, {s : ℝ | 0 < s ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω n / s)) ∂lawLeft lam ≤ 2}.Nonempty := by
    intro θ
    refine ⟨n / Real.log 2, hv0, ?_⟩
    have h : ∀ᵐ ω ∂lawLeft lam,
        ENNReal.ofReal (Real.exp (errZero lam θ ω n / (n / Real.log 2))) ≤ 2 := by
      filter_upwards [hbound lam hlam n hn θ] with ω hω
      have h1 : errZero lam θ ω n / (n / Real.log 2) ≤ Real.log 2 := by
        rw [div_le_iff₀ hv0]
        have h2 : Real.log 2 * ((n : ℝ) / Real.log 2) = n := by
          field_simp
        rw [h2]
        exact hω
      have h3 := Real.exp_le_exp.2 h1
      rw [Real.exp_log two_pos] at h3
      exact (ENNReal.ofReal_le_ofReal h3).trans_eq (by simp)
    exact (lintegral_mono_ae h).trans_eq (by simp)
  set f : ℝ → ℝ := fun θ => normExp (lawLeft lam) (fun ω => errZero lam θ ω n) with hf
  set w : ℝ → Fin n → ℤ := fun θ i => balanced (lam.rho) θ (0 + 1 + i.1) with hw
  have hfac : ∀ θ θ', w θ = w θ' → f θ = f θ' := by
    intro θ θ' h
    have hsol : ∀ ω, sol lam θ ω 0 n 0 0 = sol lam θ' ω 0 n 0 0 := by
      intro ω
      unfold sol
      congr 1
      funext i
      have hi : balanced (lam.rho) θ (0 + 1 + i.1)
          = balanced (lam.rho) θ' (0 + 1 + i.1) := congrFun h i
      rw [hi]
    have herr : (fun ω => errZero lam θ ω n) = fun ω => errZero lam θ' ω n := by
      funext ω
      have hn0 : 0 < n := hn
      unfold errZero resp
      rw [dite_eq_left hn0, dite_eq_left hn0, hsol ω]
    simp only [hf, herr]
  have hwfin : (Set.range w).Finite := by
    refine (Set.Finite.pi fun _ : Fin n =>
      Set.finite_Icc ⌊lam.rho⌋ (⌊lam.rho⌋ + 1)).subset ?_
    rintro _ ⟨θ, rfl⟩ i _
    exact NormAttainStmt_balanced_mem _ _ _
  have hffin : (Set.range f).Finite := by
    refine (hwfin.image fun v => f (Function.invFun w v)).subset ?_
    rintro _ ⟨θ, rfl⟩
    exact ⟨w θ, ⟨θ, rfl⟩, hfac _ _ (Function.invFun_eq ⟨θ, rfl⟩)⟩
  have hd : dNorm lam n = sSup (Set.range f) := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact Real.iSup_nonneg fun θ => Real.sInf_nonneg fun v hv => hv.1.le
  · rw [hd]
    exact (Set.range_nonempty f).csSup_mem hffin
  · intro θ v hv hle
    refine NormAttainStmt_le_two _ _ (hm θ) (h0 θ) v hv (hne θ) (le_trans ?_ hle)
    rw [hd]
    exact le_csSup hffin.bddAbove ⟨θ, rfl⟩

end ArwHyper

#print axioms ArwHyper.NormAttainStmt_holds
