/-
Change of phase (line 934), from the shift of the two stacks with `d = j = 0`: the source of
phase `θ` is replaced by the source of phase `θ'`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open MeasureTheory ProbabilityTheory ArwStacks ArwDensity

namespace ArwHyper

namespace PhaseChangeStmtAux

lemma resp_eq_respS (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (hm : 0 < m) (a c : ℤ) :
    resp lam θ ω u m a c = respS (balanced (lam.rho) θ) ω u m a c := by
  have hs : sol lam θ ω u m a c = ysolS (balanced (lam.rho) θ) ω u m a c := rfl
  unfold resp respS outS
  simp only [dite_eq_left hm, hs]

lemma sum_balanced (ρ θ : ℝ) (i : ℕ) :
    ∑ s ∈ Finset.Ioc (0 : ℤ) i, balanced ρ θ s = ⌊(i : ℝ) * ρ + θ⌋ - ⌊θ⌋ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : Finset.Ioc (0 : ℤ) ((i + 1 : ℕ) : ℤ)
        = insert ((i : ℤ) + 1) (Finset.Ioc (0 : ℤ) (i : ℤ)) := by
      ext s
      simp only [Finset.mem_Ioc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hn : ((i : ℤ) + 1) ∉ Finset.Ioc (0 : ℤ) (i : ℤ) := by
      simp
    rw [h, Finset.sum_insert hn, ih]
    unfold balanced
    have e1 : (((i : ℤ) + 1 : ℤ) : ℝ) * ρ + θ = ((i + 1 : ℕ) : ℝ) * ρ + θ := by push_cast; ring
    have e2 : ((((i : ℤ) + 1 : ℤ) : ℝ) - 1) * ρ + θ = (i : ℝ) * ρ + θ := by push_cast; ring
    rw [e1, e2]
    ring

/-- Two balanced sources of one density differ by at most one in every partial sum. -/
lemma abs_flux (ρ θ θ' : ℝ) (i : ℕ) : |fluxAt (balanced ρ θ) (balanced ρ θ') 0 0 i| ≤ 1 := by
  unfold fluxAt
  rw [zero_add, Finset.sum_sub_distrib, sum_balanced, sum_balanced, zero_sub, abs_neg, abs_le]
  have h := Int.le_floor_add ((i : ℝ) * ρ) θ
  have h' := Int.le_floor_add ((i : ℝ) * ρ) θ'
  have g := Int.le_floor_add_floor ((i : ℝ) * ρ) θ
  have g' := Int.le_floor_add_floor ((i : ℝ) * ρ) θ'
  omega

lemma abs_traj (ρ θ θ' : ℝ) (i : ℕ) :
    |(traj (balanced ρ θ) (balanced ρ θ') 0 0 0 i : ℝ)| ≤ i := by
  have h : |traj (balanced ρ θ) (balanced ρ θ') 0 0 0 i| ≤ (i : ℤ) := by
    unfold traj
    rw [zero_add]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun k _ => abs_flux ρ θ θ' k) ?_
    simp
  exact_mod_cast h

end PhaseChangeStmtAux

open PhaseChangeStmtAux in
theorem PhaseChangeStmt_holds (𝓜 : Set Model) : PhaseChangeStmt 𝓜 := by
  intro walk shiftLaw shiftTail lam hlam ε hε
  obtain ⟨C, hC, tail⟩ := shiftTail
  set t : ℝ := max 1 (Real.log (2 / ε)) with ht
  have ht1 : 1 ≤ t := le_max_left _ _
  refine ⟨2 * C * t + 1, fun n _ θ θ' => ?_⟩
  set h : ℤ → ℤ := balanced (lam.rho) θ with hh
  set h' : ℤ → ℤ := balanced (lam.rho) θ' with hh'
  refine ⟨shiftEnv h h' 0 n 0 0, fun i ω => dlt h h' 0 0 0 ω (i - 1),
    fun i => fluxAt h h' 0 0 (i - 1), (shiftLaw lam hlam h h' 0 n 0 0).2,
    fun i => (shiftLaw lam hlam h h' 0 n 0 0).1 (i - 1),
    fun i => le_trans (abs_flux _ _ _ _) one_le_two, ?_, ?_⟩
  · filter_upwards [walk lam hlam n 0 0 h h'] with ω hω u m hm hum a c
    have h1 := hω u m hm hum a c
    have hm' : 0 < m := hm
    have e1 : u + 1 - 1 = u := by omega
    have e2 : u + m + 1 - 1 = u + m := by omega
    simp only [e1, e2]
    rw [resp_eq_respS _ _ _ _ _ hm', resp_eq_respS _ _ _ _ _ hm']
    exact h1
  · have htail := tail lam hlam h h' 0 n 0 0 n (fun i hi =>
      le_trans (abs_traj _ _ _ i) (by exact_mod_cast hi)) t ht1
    refine le_trans (measure_mono ?_) (le_trans htail (ENNReal.ofReal_le_ofReal ?_))
    · rintro ω ⟨i, hi, hlt⟩
      refine ⟨i - 1, by omega, ?_⟩
      have htr : |(traj h h' 0 0 0 (i - 1) : ℝ)| ≤ n :=
        le_trans (abs_traj _ _ _ _) (by exact_mod_cast (show i - 1 ≤ n by omega))
      have hs1 : Real.sqrt t ≤ t := by
        rw [Real.sqrt_le_left (by positivity)]
        exact le_self_pow₀ ht1 two_ne_zero
      have hsq : Real.sqrt (n * t * n) = n * Real.sqrt t := by
        rw [show (n : ℝ) * t * n = (n : ℝ) ^ 2 * t by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
      have hbound : C * (Real.sqrt (n * t * n) + n * t) ≤ 2 * C * t * n := by
        rw [hsq]
        have h0 : (n : ℝ) * Real.sqrt t ≤ n * t :=
          mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg n)
        nlinarith
      have h3 := abs_sub_abs_le_abs_sub (dlt h h' 0 0 0 ω (i - 1) : ℝ)
        (traj h h' 0 0 0 (i - 1) : ℝ)
      nlinarith
    · have h1 : Real.log (2 / ε) ≤ t := le_max_right _ _
      have h2 : 2 / ε ≤ Real.exp t := by
        rw [← Real.log_le_iff_le_exp (by positivity)]; exact h1
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
      rw [div_le_iff₀ hε] at h2
      linarith

end ArwHyper
