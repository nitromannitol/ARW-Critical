/-
On a small ball inside `W` the high contacts have volume `o(n^d)`: if one site of the ball has a
value of order `n²`, every site of the ball has toppled, so the open odometer is a recurrent
function there.
-/
import OdometerGrowth.PositiveNearby
import RandomSandpile.Proofs.Sec7.MainTheoremUInterior
import RandomSandpile.Proofs.Sec9.RecurrentToppledComparison

noncomputable section

open MeasureTheory Filter Metric
open scoped Pointwise ENNReal

namespace OdometerGrowth

theorem ballVanish_of (h3 : PositiveNearby) : BallVanish := by
  intro d hd M ε hε
  obtain ⟨α, hα, hpos3⟩ := h3 d hd ((2 * (d : ℤ) + |(-M)| + |M| : ℤ) : ℝ) ε hε
  refine ⟨α / 2, half_pos hα, ?_⟩
  intro η hη hUV W hW a ρ hρ hρα hball κ hκ
  filter_upwards [hUV a ρ κ hρ hκ, eventually_ge_atTop 1] with n hn hn1
  intro D hD
  set B : Set (Site d) := discretize (ball a ρ) n with hB
  set v : Site d → ℤ := vOpen η (discretize W n) with hv
  by_cases hz : ∃ z ∈ B, ε * (n : ℝ) ^ 2 ≤ (v z : ℝ)
  swap
  · refine (measure_mono (t := (∅ : Set (Rd d))) ?_).trans (by simp)
    exact Set.iUnion₂_subset fun x hx => absurd ⟨x, hx.1, hx.2⟩ hz
  obtain ⟨z, hzB, hzv⟩ := hz
  have hBW : B ⊆ discretize W n := fun x hx => Set.smul_set_mono hball hx
  have hbd : ∀ x, -M ≤ η x ∧ η x ≤ M := fun x => abs_le.mp (hη x)
  have hne : (stabilizing ((discretize W n).indicator η) Set.univ).Nonempty :=
    RandomSandpile.PegdenSmartRegularity.freeOdometer_stabilizing_nonempty (by omega) η hW n
  -- the Laplacian of the odometer is bounded
  have hlap : ∀ x, |lapR (fun y => (v y : ℝ)) x| ≤
      ((2 * (d : ℤ) + |(-M)| + |M| : ℤ) : ℝ) := by
    intro x
    have h := RandomSandpile.freeOdometerLapBound d (-M) M η (discretize W n) hbd hne x
    have hcast : lapR (fun y => (v y : ℝ)) x = ((lap v x : ℤ) : ℝ) := by
      unfold lapR lap
      push_cast
      rfl
    rw [hcast, ← Int.cast_abs]
    exact_mod_cast h
  have hv0 : ∀ x, (0 : ℝ) ≤ (v x : ℝ) := fun x => by
    exact_mod_cast RandomSandpile.freeOdometer_nonneg η (discretize W n) x
  -- every site of the ball has toppled
  have htop : ∀ y ∈ B, 1 ≤ v y := by
    intro y hy
    have hdist : ‖toE y - toE z‖ ≤ α * n := by
      obtain ⟨p, hp, hpy⟩ := Set.mem_smul_set.1 hy
      obtain ⟨q, hq, hqz⟩ := Set.mem_smul_set.1 hzB
      have hpq : ‖p - q‖ ≤ α := by
        rw [← dist_eq_norm]
        have h1 := mem_ball.1 hp
        have h2 := mem_ball'.1 hq
        have h3 := dist_triangle p a q
        linarith
      rw [← hpy, ← hqz, ← smul_sub, norm_smul, Real.norm_natCast, mul_comm α]
      exact mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg n)
    have h := hpos3 n hn1 (fun y => (v y : ℝ)) hv0 hlap z hzv y hdist
    have h' : 0 < v y := by exact_mod_cast h
    omega
  -- so the odometer, cut off outside the closure of the ball, is a recurrent function there
  set u : Site d → ℤ := (RandomSandpile.dClosure B).indicator v with hu
  have huv : ∀ y ∈ RandomSandpile.dClosure B, u y = v y := fun y hy =>
    Set.indicator_of_mem hy v
  have hloc : u ∈ RandomSandpile.locLegal η B :=
    RandomSandpile.FreeMaxPrinciple.freeOdometer_restrict_locLegal hd hW
      (fun x => (hbd x).2) n hBW
  have hst : u ∈ RandomSandpile.stabilizing η B :=
    RandomSandpile.FreeMaxPrinciple.freeOdometer_restrict_stabilizing (by omega) hW η n hBW
  have hrec : IsRecurrentFunction η B u := by
    refine (isRecurrentFunction_iff _ _ _).2
      (RandomSandpile.isRecurrentFunction_of_toppled_locLegal Set.Subset.rfl hloc
        (fun x hx => ?_) hst.2)
    rw [huv x (RandomSandpile.subset_dClosure B hx)]
    exact htop x hx
  have hfun : (fun y => (u y : ℝ) - ql 0 (toE y)) = fun y => (u y : ℝ) := by
    funext y
    simp [ql]
  have hvol := hn u hrec
  rw [hfun] at hvol
  refine (measure_mono ?_).trans hvol
  refine Set.iUnion₂_subset fun x hx => ?_
  refine Set.Subset.trans ?_
    (Set.subset_biUnion_of_mem (u := fun x => supGrad (fun y => (u y : ℝ)) x B) hx.1)
  intro p hp y hy
  have hyD : y ∈ dClosure D := by
    rcases hy with hy | ⟨hyB, w, hw, hadj⟩
    · exact Or.inl (hD hy)
    · by_cases hyD : y ∈ D
      · exact Or.inl hyD
      · exact Or.inr ⟨hyD, w, hD hw, hadj⟩
  have h := hp y hyD
  have h1 : u y = v y := huv y hy
  have h2 : u x = v x := huv x (RandomSandpile.subset_dClosure B hx.1)
  simpa only [h1, h2] using h

theorem ballVanish : BallVanish := ballVanish_of positiveNearby

end OdometerGrowth

#print axioms OdometerGrowth.ballVanish_of
#print axioms OdometerGrowth.ballVanish
