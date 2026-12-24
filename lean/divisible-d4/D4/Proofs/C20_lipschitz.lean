-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
C20 (l.1071-1073): the mean total charge per site, times `N²`, is Lipschitz in `d`,
uniformly in the cube and in `N`.  The charge is `ℓ¹`-Lipschitz (C03), two payoffs
differ only on the event `E_x` with level `R`, and `N² P(E_x)` is bounded (P04).
-/
import D4.Pieces.Charge
import D4.Pieces.Scales
import D4.Proofs.Shared.ChargeTotal

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma C20_lipschitz_payoff {Ω : Type} [MeasurableSpace Ω] (n b R d d' : ℝ)
    (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4) (hd : d ∈ Set.Icc (-R) R)
    (hd' : d' ∈ Set.Icc (-R) R) :
    |payoff n b d h ω x - payoff n b d' h ω x| ≤
      |d - d'| * Set.indicator {ω | Ev n b R h ω x} 1 ω := by
  classical
  have hind : 0 ≤ |d - d'| * Set.indicator {ω | Ev n b R h ω x} (1 : Ω → ℝ) ω :=
    mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  unfold payoff
  by_cases hB : Below n b h ω x
  · rw [ite_eq_left hB, ite_eq_left hB]
    by_cases hE : mlat n - R ≤ h n x ω
    · have hmem : ω ∈ {ω | Ev n b R h ω x} := ⟨hB, hE⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
      congr 1
      ring
    · push Not at hE
      have e1 : max (h n x ω - mlat n + d) 0 = 0 := max_eq_right (by linarith [hd.2])
      have e2 : max (h n x ω - mlat n + d') 0 = 0 := max_eq_right (by linarith [hd'.2])
      rw [e1, e2, sub_self, abs_zero]
      exact hind
  · rw [ite_eq_right hB, ite_eq_right hB, sub_self, abs_zero]
    exact hind

private lemma C20_lipschitz_card (M : ℕ) (q : Z4) : (cube M q).card = M ^ 4 := by
  simp [cube, Fintype.card_piFinset, Int.card_Ico]

theorem C20_lipschitz_holds (h3 : C03_total) (hP : P04_onePoint) : C20_lipschitz := by
  intro χ hχ b R hb hR
  obtain ⟨c, C, hc, hev⟩ := hP χ hχ b R hb hR.le
  refine ⟨C, ?_⟩
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with N hN hN0 M hM Ω _ P _ h Fl hh q
    d hd d' hd'
  classical
  have hn : 0 ≤ Vsc χ N := LatticeLaw_Vsc_nonneg hχ N
  set n := Vsc χ N with hndef
  set Q := cube M q with hQ
  have hEm : ∀ x, MeasurableSet {ω | Ev n b R h ω x} := fun x =>
    LatticeLaw_measurableSet_ev hn hh.measurable_h hh.continuous x
  have hA := ChargeTotal_integrable h3 hχ hh b d Q
  have hA' := ChargeTotal_integrable h3 hχ hh b d' Q
  rw [← hndef] at hA hA'
  have hi : ∀ x ∈ Q, Integrable
      (fun ω => |d - d'| * Set.indicator {ω | Ev n b R h ω x} (1 : Ω → ℝ) ω) P :=
    fun x _ => ((integrable_const (1 : ℝ)).indicator (hEm x)).const_mul _
  have h1 : |∫ ω, total Q (payoff n b d h ω) ∂P - ∫ ω, total Q (payoff n b d' h ω) ∂P| ≤
      ∑ x ∈ Q, |d - d'| * (P {ω | Ev n b R h ω x}).toReal := by
    rw [← integral_sub hA hA', ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_finsetSum _ hi)
      (Eventually.of_forall fun ω => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      exact ((h3 Q).2.2.2 _ _).trans (Finset.sum_le_sum fun x _ =>
        C20_lipschitz_payoff n b R d d' h ω x hd hd')
    · rw [integral_finsetSum _ hi]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_const_mul, integral_indicator_one (hEm x), measureReal_def]
  have h2 : N ^ 2 * ∑ x ∈ Q, |d - d'| * (P {ω | Ev n b R h ω x}).toReal ≤
      (M : ℝ) ^ 4 * (C * |d - d'|) := by
    have hsum : ∑ x ∈ Q, C * |d - d'| = (M : ℝ) ^ 4 * (C * |d - d'|) := by
      rw [Finset.sum_const, nsmul_eq_mul, hQ, C20_lipschitz_card, Nat.cast_pow]
    rw [Finset.mul_sum, ← hsum]
    refine Finset.sum_le_sum fun x _ => ?_
    have k := (hN Ω P h Fl hh x).2.1
    calc N ^ 2 * (|d - d'| * (P {ω | Ev n b R h ω x}).toReal)
        = |d - d'| * (N ^ 2 * (P {ω | Ev n b R h ω x}).toReal) := by ring
      _ ≤ |d - d'| * C := mul_le_mul_of_nonneg_left k (abs_nonneg _)
      _ = C * |d - d'| := mul_comm _ _
  have hM4 : (0 : ℝ) < (M : ℝ) ^ 4 := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hM4]
  calc N ^ 2 * |∫ ω, total Q (payoff n b d h ω) ∂P - ∫ ω, total Q (payoff n b d' h ω) ∂P|
      ≤ N ^ 2 * ∑ x ∈ Q, |d - d'| * (P {ω | Ev n b R h ω x}).toReal :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg N)
    _ ≤ (M : ℝ) ^ 4 * (C * |d - d'|) := h2
    _ = C * |d - d'| * (M : ℝ) ^ 4 := mul_comm _ _

end D4
