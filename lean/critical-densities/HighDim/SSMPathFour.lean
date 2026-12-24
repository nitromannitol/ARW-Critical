/-
The families with four slots on the two-edge path, for the stochastic sandpile: the piece
`PathFourSSM`. The combinatorics is that of activated random walk (PathCoeff.lean); only the law
of the three bits of a site differs.
-/
import HighDim.SSMPieces
import HighDim.PathCoeff

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

private theorem ssm4_q (t : ℝ) : 0 ≤ tilt (1 / 2) t ∧ tilt (1 / 2) t ≤ 1 :=
  tilt_mem (by norm_num) (by norm_num) t

/-- The three bits `-2`, `-1`, `0` are `h`, `not h`, `h`. -/
private theorem ssm4_W (t : ℝ) (x : Bool × Bool × Bool) :
    pathW (ssmSite t) x = if x = (true, false, true) then tilt (1 / 2) t
      else if x = (false, true, false) then 1 - tilt (1 / 2) t else 0 := by
  have hm : Measurable fun (h : Bool) (k : ℤ) => xor h (decide (Odd k)) := Measurable.of_discrete
  have hs : MeasurableSet {c : ℤ → Bool | (c (-2), c (-1), c 0) = x} :=
    path_meas3 (MeasurableSet.of_discrete (s := {x}))
  have hpre : (fun (h : Bool) (k : ℤ) => xor h (decide (Odd k))) ⁻¹'
      {c : ℤ → Bool | (c (-2), c (-1), c 0) = x} = {h : Bool | (h, !h, h) = x} := by
    ext h
    have e2 : ¬ Odd (-2 : ℤ) := by decide
    have e1 : Odd (-1 : ℤ) := by decide
    simp [e2, e1]
  rw [pathW, measureReal_def, ssmSite, Measure.map_apply hm hs, hpre]
  obtain ⟨a, b, d⟩ := x
  have ht : {h : Bool | (h, !h, h) = (a, b, d)}
      = if (a, b, d) = (true, false, true) then {true}
        else if (a, b, d) = (false, true, false) then {false} else ∅ := by
    ext h
    cases a <;> cases b <;> cases d <;> cases h <;> simp
  rw [ht]
  split_ifs
  · rw [coin_toReal (ssm4_q t).1 (ssm4_q t).2]
    simp
  · rw [coin_toReal (ssm4_q t).1 (ssm4_q t).2]
    simp
  · simp

private theorem ssm4_P (t : ℝ) (k : Fin 5) :
    pathP ssmSite t k = if k.val < 2 then 1 - tilt (1 / 2) t else 0 := by
  rw [← path_P ssmSite t k, path_ev]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ssm4_W]
  fin_cases k <;> simp [pathI]

private theorem ssm4_sum_P (t : ℝ) :
    ∑ k : Fin 5 × Fin 5, pathP ssmSite t k.1 * pathP ssmSite t k.2
      = (2 * (1 - tilt (1 / 2) t)) ^ 2 := by
  have h : ∑ k : Fin 5, pathP ssmSite t k = 2 * (1 - tilt (1 / 2) t) := by
    simp [Fin.sum_univ_five, ssm4_P]
    ring
  rw [Fintype.sum_prod_type, sq, ← h, Finset.sum_mul_sum]

/-- The part of the coefficient of degree four which uses all four edges. -/
private theorem ssm4_full (t : ℝ) :
    (∑ F ∈ (Finset.univ : Finset (Spec (Fin 3) 4)).powerset.filter (fun F => (slots F).card = 4),
      if usedEdges F = pathE then cycleCo ssmSite t pathE F else 0)
      = (2 * (1 - tilt (1 / 2) t)) ^ 2 * (2 - 4 * tilt (1 / 2) t) := by
  rw [path_four_fam ssmSite t]
  set h : Fin 5 × Fin 5 → Bool × Bool × Bool → ℤ := fun k x =>
    (if pathI k.1 x.2.1 x.2.2 && pathI k.2 x.2.1 x.2.2 then (1 : ℤ) else 0)
      - (if pathJ k.1 x.1 x.2.2 && pathJ k.2 x.1 x.2.2
          && !pathI k.1 x.2.1 x.2.2 && !pathI k.2 x.2.1 x.2.2 then 1 else 0) with hh
  have hfam : ∀ k : (Fin 5 × Fin 5) × (Fin 5 × Fin 5),
      ∑ F ∈ pathFam k.1.1 k.2.1 k.2.2 k.1.2, cycleCo ssmSite t pathE F
        = (pathP ssmSite t k.1.1 * pathP ssmSite t k.1.2) *
          ∑ x, pathW (ssmSite t) x * ((if k.2.1 ≠ k.2.2 then h k.2 x else 0 : ℤ) : ℝ) := by
    intro k
    by_cases hk : k.2.1 ≠ k.2.2
    · simp only [ite_eq_left hk, hh]
      exact path_fam_sum ssmSite t _ _ _ _ hk
    · have : pathFam k.1.1 k.2.1 k.2.2 k.1.2 = ∅ := by simp only [pathFam, dite_eq_right hk]
      simp [this, hk]
  have hN : ∀ x : Bool × Bool × Bool,
      (∑ k : Fin 5 × Fin 5, ((if k.1 ≠ k.2 then h k x else 0 : ℤ) : ℝ))
        = (if x.2.1 && !x.2.2 then 2 else 0) - (if x.1 && !x.2.1 then 2 else 0) := by
    intro x
    rw [← Int.cast_sum]
    simp only [hh]
    rw [path_count x.1 x.2.1 x.2.2]
    push_cast
    ring
  have hW : ∑ x : Bool × Bool × Bool, pathW (ssmSite t) x *
      ((if x.2.1 && !x.2.2 then (2 : ℝ) else 0) - (if x.1 && !x.2.1 then 2 else 0))
        = 2 - 4 * tilt (1 / 2) t := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ssm4_W]
    simp
    ring
  rw [Finset.sum_congr rfl fun k _ => hfam k, Fintype.sum_prod_type]
  dsimp only
  have fin : ∑ i : Fin 5 × Fin 5, ∑ x : Bool × Bool × Bool,
      pathW (ssmSite t) x * ((if i.1 ≠ i.2 then h i x else 0 : ℤ) : ℝ)
        = 2 - 4 * tilt (1 / 2) t := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hN]
    exact hW
  simp only [← Finset.mul_sum] at fin ⊢
  simp only [fin]
  rw [← ssm4_sum_P t]
  exact (Finset.sum_mul _ _ _).symm

theorem PathFourSSM_holds : PathFourSSM := by
  intro t
  rw [← ssm4_full t]
  show ∑ E ∈ pathE.powerset, (-1 : ℝ) ^ (pathE.card - E.card) * pathSum t E 4 = _
  unfold pathSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  have h1 : ∀ E ∈ pathE.powerset,
      (-1 : ℝ) ^ (pathE.card - E.card) * cycleCo ssmSite t E F
        = ((if usedEdges F ⊆ E then (-1 : ℤ) ^ (pathE.card - E.card) else 0 : ℤ) : ℝ)
          * cycleCo ssmSite t pathE F := by
    intro E hE
    rw [path_restrict ssmSite t (Finset.mem_powerset.mp hE) F]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Int.cast_sum]
  by_cases h0 : cycleCo ssmSite t pathE F = 0
  · simp [h0]
  rw [path_sign_sub _ (path_nonzero _ t F h0).2]
  split_ifs <;> simp

end ArwHighDim
