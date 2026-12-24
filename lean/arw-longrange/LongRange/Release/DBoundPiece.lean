import LongRange.StageBReleaseBasic
import LongRange.Release.PatMean
import LongRange.StepOne.StabMassAt
import LongRange.StepOne.StabMonoAt

/-!
**`D(S, F, C)` is at most the probability that a site of `F` is reached.**

The observable vanishes unless the site `j ∈ F` is active at the end, and the chance to reach `j`
is unchanged by the stabilization with `S` held.
-/

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release
namespace DBoundRows

open StepOne

variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

lemma patWeight_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (a : V → Bool) : 0 ≤ patWeight r a :=
  Finset.prod_nonneg fun x _ => by
    split
    · exact hr.1
    · exact sub_nonneg.2 hr.2

lemma abs_obs_le {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (F C : Finset V) {j : V} (hj : j ∈ F)
    (ζ : Conf V) : |obs r F C ζ| ≤ if actives (ζ j) = 1 then 1 else 0 := by
  unfold obs
  have hC : |∏ x ∈ C, ((if ζ x = none then (1 : ℝ) else 0) - r)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun x _ => ?_
    have := hr.1
    have := hr.2
    rw [abs_le]
    split <;> constructor <;> linarith
  by_cases h : actives (ζ j) = 1
  · have hF : |∏ i ∈ F, (if actives (ζ i) = 1 then (1 : ℝ) else 0)| ≤ 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      split <;> simp
    rw [ite_eq_left h, abs_mul]
    exact (mul_le_mul (b := 1) (d := 1) hF hC (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [Finset.prod_eq_zero hj (ite_eq_right h), zero_mul, abs_zero, ite_eq_right h]

/-- The chance to reach `j` is harmonic also with `S` held, when `j` is in `S`. -/
lemma visAt_harmonic_two {N : Data V} (hN : Admissible N) {S : Finset V} {j : V} (hj : j ∈ S) :
    HarmonicAt N (two S) Finset.univ (visAt N (fun _ => 1) j) := by
  intro ζ i _ ha
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  by_cases hij : i = j
  · rw [hij] at ha ⊢
    have h2 : 2 ≤ actives (ζ j) := by simpa [two, hj] using ha
    have hone : visAt N (fun _ => 1) j ζ = 1 :=
      visAt_of_active StabMassAt_holds hN (by omega)
    have h1 : ArwMonotonicity.topple N j (visAt N (fun _ => 1) j) ζ =
        ArwMonotonicity.topple N j (fun _ => (1 : ℝ)) ζ :=
      topple_move_congr j fun m => visAt_of_active StabMassAt_holds hN (active_of_two h2 m)
    rw [h1, topple_const, hone]
  · exact (StabSpecAt_holds V N hN _ hθ _ _).1 ζ i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
      (le_trans (two_pos S i) ha)

lemma visAt_nonneg {N : Data V} (hN : Admissible N) (j : V) (ζ : Conf V) :
    0 ≤ visAt N (fun _ => 1) j ζ := by
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  have h := StabMonoAt_holds V N hN _ hθ (Finset.univ.erase j) (fun _ => (0 : ℝ))
    (fun ξ => if 0 < actives (ξ j) then (1 : ℝ) else 0)
    (fun ξ => by split <;> norm_num) ζ
  rw [stabAt_zero StabSpecAt_holds StabUniqueAt_holds hN hθ] at h
  exact h

/-- The probability that one site is reached is the mean chance to reach it. -/
lemma reach_one {N : Data V} (hN : Admissible N) (r : ℝ) (β : V → ℕ) (j : V) :
    reach N r β {j} = ∑ a : V → Bool, patWeight r a * visAt N (fun _ => 1) j (initConf β a) := by
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  have h0 : pmean N r β (fun _ => 1) Finset.univ (noneActive (∅ : Finset V)) = 1 := by
    have e : noneActive (∅ : Finset V) = fun _ => (1 : ℝ) := by
      funext ζ
      simp [noneActive]
    unfold pmean
    simp only [e, stabAt_const_one hN hθ, mul_one, sum_patWeight]
  have h1 : ∀ η : Conf V, stabAt N (fun _ => 1) (Finset.univ.erase j) (noneActive {j}) η =
      1 - visAt N (fun _ => 1) j η := by
    intro η
    have e : noneActive ({j} : Finset V) = fun ζ => 1 * (fun _ : Conf V => (1 : ℝ)) ζ +
        (-1) * (fun ξ : Conf V => if 0 < actives (ξ j) then (1 : ℝ) else 0) ζ := by
      funext ζ
      rcases Nat.eq_zero_or_pos (actives (ζ j)) with h | h
      · simp [noneActive, h]
      · simp [noneActive, h, h.ne']
    rw [e, stabAt_lin StabSpecAt_holds StabUniqueAt_holds hN hθ, stabAt_const_one hN hθ]
    unfold visAt
    ring
  have hp : ({j} : Finset V).powerset = {∅, {j}} := rfl
  unfold reach
  rw [hp, Finset.sum_pair (Finset.singleton_ne_empty j).symm]
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty, h0, Finset.card_singleton,
    pow_one, Finset.sdiff_singleton_eq_erase]
  unfold pmean
  simp only [h1, mul_sub, mul_one, Finset.sum_sub_distrib, sum_patWeight]
  ring

end DBoundRows

open StepOne DBoundRows in
theorem DBoundPiece_holds : DBoundPiece := by
  intro V _ _ P p lam r β hNet _ _ _ hr S F C hFS _ j hj
  obtain ⟨_, _, _, hN⟩ := hNet
  set N := StepOne.chain P p lam
  have h2 := two_pos S
  have hjS := hFS hj
  have hfix : visAt N (fun _ => 1) j = stabAt N (two S) Finset.univ (visAt N (fun _ => 1) j) :=
    StabUniqueAt_holds V N hN _ h2 _ _ _ (visAt_harmonic_two hN hjS) fun _ _ => rfl
  have hle : ∀ ζ : Conf V, |obs r F C ζ| ≤ visAt N (fun _ => 1) j ζ := by
    intro ζ
    refine le_trans (abs_obs_le hr F C hj ζ) ?_
    split
    · next h => exact (visAt_of_active StabMassAt_holds hN (by omega)).ge
    · exact visAt_nonneg hN j ζ
  have hpt : ∀ η : Conf V,
      |stabAt N (two S) Finset.univ (obs r F C) η| ≤ visAt N (fun _ => 1) j η := by
    intro η
    have hup := StabMonoAt_holds V N hN _ h2 Finset.univ _ _
      (fun ζ => le_trans (le_abs_self _) (hle ζ)) η
    have hlow := StabMonoAt_holds V N hN _ h2 Finset.univ (fun ζ => (-1) * obs r F C ζ)
      (visAt N (fun _ => 1) j)
      (fun ζ => by
        have := neg_le_abs (obs r F C ζ)
        have := hle ζ
        linarith) η
    rw [stabAt_smul StabSpecAt_holds StabUniqueAt_holds hN h2] at hlow
    rw [← congrFun hfix η] at hup hlow
    rw [abs_le]
    exact ⟨by linarith, hup⟩
  rw [reach_one hN]
  unfold bigD pmean
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (patWeight_nonneg hr a)]
  exact mul_le_mul_of_nonneg_left (hpt _) (patWeight_nonneg hr a)

end Release
end StageB
end ArwLongrange
