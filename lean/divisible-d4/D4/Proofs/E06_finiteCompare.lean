/-
eq:replacementbound: two complementarity problems are compared on the active sites.
-/
import D4.Pieces.Evolution
import D4.Pieces.Heat
import Sandpile.Support.Kernel

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma E06_finiteCompare_green (x y : Z4) : 0 ≤ greenM x y :=
  tsum_nonneg fun k => Sandpile.heatKernel_nonneg k x y

/-- Off the active set the payoff vanishes. -/
private lemma E06_finiteCompare_off {Ω : Type} (n b L : ℝ) (h : ℝ → Z4 → Ω → ℝ) (ω : Ω)
    (x : Z4) (c : ℝ) (hE : ¬ Ev n b L h ω x) (hc : c ≤ L) : payoff n b c h ω x = 0 := by
  unfold payoff
  split_ifs with hB
  · refine max_eq_right ?_
    have : ¬ mlat n - L ≤ h n x ω := fun h' => hE ⟨hB, h'⟩
    linarith
  · rfl

theorem E06_finiteCompare_holds (h1 : C01_charge) (h2 : C03_total) : E06_finiteCompare := by
  classical
  intro Ω Q E n b L h ω d d' B e ρ hEQ hmem hρ0 hρE hB hd hd' hle hcomp
  obtain ⟨H, hH⟩ : ∃ H : Z4 → ℝ, H = fun x => payoff n b (d x) h ω x - B x - e x := ⟨_, rfl⟩
  obtain ⟨H', hH'⟩ : ∃ H' : Z4 → ℝ, H' = fun x => payoff n b (d' x) h ω x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Z4 → ℝ, q = fun x => if x ∈ E then ρ x else 0 := ⟨_, rfl⟩
  have hqρ : ∀ x ∈ Q, q x = ρ x := by
    intro x hx
    by_cases hxE : x ∈ E
    · simp [hq, hxE]
    · simp [hq, hxE, hρE x hx hxE]
  have hgreen : ∀ x, greenOn E q x = greenOn Q ρ x := by
    intro x
    unfold greenOn
    rw [← Finset.sum_subset hEQ (fun y hy hyE => by rw [hρE y hy hyE, mul_zero])]
    exact Finset.sum_congr rfl fun y hy => by simp [hq, hy]
  have hqch : IsCharge E H q := by
    refine ⟨fun x hx => by simp [hq, hx], fun x hx => ?_⟩
    have hxQ := hEQ hx
    rw [hqρ x hxQ, hgreen]
    refine ⟨hρ0 x hxQ, ?_, ?_⟩
    · have := hle x hxQ
      simp only [hH]
      linarith
    · have e1 : greenOn Q ρ x - H x
          = B x + greenOn Q ρ x + e x - payoff n b (d x) h ω x := by
        simp only [hH]
        ring
      rw [e1]
      exact hcomp x hxQ
  have hsum : ∑ x ∈ Q, ρ x = total E H := by
    unfold total
    rw [← (h1 E H).2.2 q hqch, ← Finset.sum_subset hEQ (fun x hx hxE => hρE x hx hxE)]
    exact Finset.sum_congr rfl fun x hx => (hqρ x (hEQ hx)).symm
  have hoff : ∀ x ∈ Q, x ∉ E → H' x = 0 := by
    intro x hx hxE
    simp only [hH']
    exact E06_finiteCompare_off n b L h ω x _ (fun hEv => hxE ((hmem x hx).2 hEv)) (hd' x hx)
  have htot : total Q H' = total E H' := by
    have hr : IsCharge E H' (charge E H') := (h1 E H').2.1
    have hrQ : IsCharge Q H' (charge E H') := by
      refine ⟨fun x hx => hr.1 x (fun h => hx (hEQ h)), fun x hx => ?_⟩
      have hg : greenOn Q (charge E H') x = greenOn E (charge E H') x := by
        unfold greenOn
        exact (Finset.sum_subset hEQ fun y _ hy => by rw [hr.1 y hy, mul_zero]).symm
      by_cases hxE : x ∈ E
      · rw [hg]
        exact hr.2 x hxE
      · have h0 : charge E H' x = 0 := hr.1 x hxE
        refine ⟨h0.ge, ?_, by rw [h0, zero_mul]⟩
        rw [hoff x hx hxE, hg]
        exact Finset.sum_nonneg fun y hy =>
          mul_nonneg (E06_finiteCompare_green _ _) (hr.2 y hy).1
    unfold total
    rw [← (h1 Q H').2.2 _ hrQ]
    exact (Finset.sum_subset hEQ fun x _ hx => hr.1 x hx).symm
  have hlip := (h2 E).2.2.2 (fun x => max (H x) 0) H'
  rw [(h2 E).1 H] at hlip
  rw [← hH', hsum, htot]
  refine hlip.trans (Finset.sum_le_sum fun x hx => ?_)
  have hEv : Ev n b L h ω x := (hmem x (hEQ hx)).1 hx
  have hBx := hB x (hEQ hx)
  have hpay : ∀ c, payoff n b c h ω x = max (h n x ω - mlat n + c) 0 := fun c => by
    unfold payoff
    exact ite_eq_left hEv.1
  simp only [hH, hH', hpay]
  generalize h n x ω - mlat n = z
  have key : max (max (z + d x) 0 - B x) 0 = max (z + d x - B x) 0 := by
    rcases le_or_gt 0 (z + d x) with h0 | h0
    · rw [max_eq_left h0]
    · rw [max_eq_right h0.le, max_eq_right (by linarith), max_eq_right (by linarith)]
  have h1' : |max (max (z + d x) 0 - B x - e x) 0 - max (z + d x - B x) 0| ≤ |e x| := by
    rw [← key]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show max (z + d x) 0 - B x - e x - (max (z + d x) 0 - B x) = -e x by ring, abs_neg]
  have h2' : |max (z + d x - B x) 0 - max (z + d' x) 0| ≤ |d x - B x - d' x| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    congr 1
    ring
  exact (abs_sub_le _ (max (z + d x - B x) 0) _).trans (add_le_add h1' h2')

end D4
