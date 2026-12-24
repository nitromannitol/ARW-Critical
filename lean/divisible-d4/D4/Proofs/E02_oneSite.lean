import D4.Pieces.Evolution
import D4.Pieces.Heat

/-!
# The one-site problem gives the limit of the pairings

The charge of a single site is the positive part of the payoff divided by the Green value at the
origin,
so the pairing of the payoff is a constant multiple of the block pairing with blocks of side one.
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private theorem E02_cubeOf_one (x : Z4) : cubeOf 1 x = {x} := by
  unfold cubeOf cube
  ext y
  simp only [Nat.cast_one, one_mul, Int.ediv_one, Fintype.mem_piFinset, Finset.mem_Ico,
    Finset.mem_singleton]
  constructor
  · intro h
    funext i
    have := h i
    omega
  · rintro rfl i
    omega

private theorem E02_green_diag (x : Z4) : greenM x x = greenM 0 0 := by
  unfold greenM Sandpile.green
  refine tsum_congr fun k => ?_
  have h := Sandpile.heatKernel_add_right (d := 4) k 0 0 x
  rwa [zero_add] at h

private theorem E02_green_pos (c01 : C01_charge) : 0 < greenM 0 0 := by
  have hnn : 0 ≤ greenM 0 0 := by
    unfold greenM Sandpile.green
    exact tsum_nonneg fun k => Sandpile.heatKernel_nonneg _ _ _
  refine lt_of_le_of_ne hnn fun h => ?_
  have hc := ((c01 {0} fun _ => 1).2.1).2 0 (Finset.mem_singleton_self 0)
  have h1 := hc.2.1
  simp only [greenOn, Finset.sum_singleton, ← h, zero_mul] at h1
  exact absurd h1 (by norm_num)

private theorem E02_charge_singleton (c01 : C01_charge) (H : Z4 → ℝ) (x : Z4) (hH : 0 ≤ H x) :
    greenM 0 0 * charge {x} H x = H x := by
  have hG := E02_green_pos c01
  have hc := ((c01 {x} H).2.1).2 x (Finset.mem_singleton_self x)
  simp only [greenOn, Finset.sum_singleton, E02_green_diag] at hc
  obtain ⟨hq, hle, hcomp⟩ := hc
  rcases mul_eq_zero.mp hcomp with h0 | h0
  · rw [h0, mul_zero] at hle ⊢
    linarith
  · linarith

private theorem E02_pairing (c01 : C01_charge) (N : ℝ) (H : Z4 → ℝ) (hH : ∀ x, 0 ≤ H x)
    (φ : E4 → ℝ) : omegaPair N H φ = greenM 0 0 * blockPairing N 1 H φ := by
  unfold omegaPair blockPairing
  rw [mul_left_comm, ← tsum_mul_left (a := greenM 0 0)]
  congr 1
  refine tsum_congr fun x => ?_
  rw [E02_cubeOf_one, ← mul_assoc, E02_charge_singleton c01 H x (hH x)]

theorem E02_oneSite_holds (c01 : C01_charge) : E02_oneSite := by
  intro χ _ J Jlim _ hlim Ω _ P _ Nk h Fl X F Xlim hcoup b hb D hD d φ hφ hφc
  have hT := hlim Ω P Nk h Fl X F Xlim hcoup b hb D hD 1 le_rfl d φ hφ hφc
  obtain ⟨hint, hintg, hconv⟩ := hT
  have hpay : ∀ k ω x, 0 ≤ payoff (Vsc χ (Nk k)) b d (h k) ω x := by
    intro k ω x
    unfold payoff
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have heq : (fun k ω => omegaPair (Nk k) (payoff (Vsc χ (Nk k)) b d (h k) ω) φ) =
      fun k ω => greenM 0 0 *
        blockPairing (Nk k) 1 (payoff (Vsc χ (Nk k)) b d (h k) ω) φ := by
    funext k ω
    exact E02_pairing c01 _ _ (hpay k ω) φ
  have hg : (fun ω => greenM 0 0 * Real.exp (2 * d) * J 1 (b + d) * ∫ x, φ x ∂D ω) =
      fun ω => greenM 0 0 * (Real.exp (2 * d) * J 1 (b + d) * ∫ x, φ x ∂D ω) := by
    funext ω
    ring
  rw [heq, hg]
  refine ⟨fun k => (hint k).const_mul _, hintg.const_mul _, ?_⟩
  have h2 := ENNReal.Tendsto.const_mul (a := ‖greenM 0 0‖ₑ) hconv (Or.inr enorm_ne_top)
  rw [mul_zero] at h2
  refine h2.congr fun k => ?_
  rw [← eLpNorm_const_smul]
  congr 1
  funext ω
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end D4
