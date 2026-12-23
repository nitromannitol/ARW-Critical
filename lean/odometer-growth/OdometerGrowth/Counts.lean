/-
`w_A` and `v` are the counts of finite legal sequences with a stable result and the least
stabilizing functions, and the scaled odometer of a subquadratic configuration
tends to `0` uniformly for every rounding convention.
-/
import OdometerGrowth.Agreement
import RandomSandpile.Proofs.Sec7.MainTheoremUInterior

noncomputable section

open Filter Topology
open scoped Pointwise

namespace OdometerGrowth

theorem sinkIsCount : SinkIsCount := by
  intro d hd η A hA
  exact ⟨(isLegal_iff _ _ _).2 (RandomSandpile.OpenMaxPrinciple.openOdometer_isLegal hd hA η),
    RandomSandpile.isLeast_openOdometer_of_finite hd η hA⟩

theorem openIsCount : OpenIsCount := by
  intro d hd η A hA
  have hne : (stabilizing (A.indicator η) Set.univ).Nonempty :=
    RandomSandpile.PegdenSmartRegularity.stabilizing_nonempty_of_finset (by omega) _ hA.toFinset
      fun z hz => by rw [Set.indicator_of_notMem (by simpa using hz)]
  have hv : IsLeast (stabilizing (A.indicator η) Set.univ) (vOpen η A) :=
    RandomSandpile.isLeast_freeOdometer hne
  refine ⟨?_, hv⟩
  -- `A` is the discretization at scale `1` of its own image in `ℝ^d`.
  have hinj : Function.Injective (RandomSandpile.toE : Site d → Rd d) := fun x y h => by
    funext i
    have := congrArg (fun p : Rd d => p i) h
    simpa using this
  have hdisc : RandomSandpile.discretize (RandomSandpile.toE '' A) 1 = A := by
    ext x
    show RandomSandpile.toE x ∈ ((1 : ℕ) : ℝ) • (RandomSandpile.toE '' A) ↔ x ∈ A
    rw [Nat.cast_one, one_smul]
    exact hinj.mem_set_image
  have hbound : ∀ x, A.indicator η x ≤ ∑ z ∈ hA.toFinset, |η z| := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun z => |η z|)
        (fun _ _ => abs_nonneg _) (hA.mem_toFinset.2 hx))
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- The library gives a finite support for the odometer; here is where `d ≥ 2` is used.
  obtain ⟨S, hS, hS0⟩ := RandomSandpile.FreeMaxPrinciple.freeOdometer_finite_support hd
    (hA.image RandomSandpile.toE).isBounded (∑ z ∈ hA.toFinset, |η z|) 1
  have hind : A.indicator (A.indicator η) = A.indicator η := by
    rw [Set.indicator_indicator, Set.inter_self]
  have hfo : RandomSandpile.freeOdometer (A.indicator η)
      (RandomSandpile.discretize (RandomSandpile.toE '' A) 1) = vOpen η A := by
    show RandomSandpile.pointwiseInf (RandomSandpile.stabilizing
        ((RandomSandpile.discretize (RandomSandpile.toE '' A) 1).indicator (A.indicator η))
        Set.univ) =
      RandomSandpile.pointwiseInf (RandomSandpile.stabilizing (A.indicator η) Set.univ)
    rw [hdisc, hind]
  have h0 : ∀ x ∉ S, vOpen η A x = 0 := fun x hx => by
    rw [← hfo]
    exact hS0 _ hbound x hx
  have hlegal : IsLegal (A.indicator η) S (vOpen η A) :=
    (isLegal_iff _ _ _).2
      (RandomSandpile.FreeMaxPrinciple.isLegal_of_isLeast_univ (by omega) hS hv h0)
  obtain ⟨n, x, -, hstep, hsum⟩ := hlegal
  exact ⟨n, x, fun _ => Set.mem_univ _, hstep, hsum⟩

theorem roundedLimit : RoundedLimit := by
  intro d _ η hη W hW hfr ρ
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hη W hW hfr (ε / 2) (half_pos hε), eventually_ge_atTop 1] with n hn hn1
  intro y
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  have h0 : (0 : ℝ) ≤ (vOpen η (discretize W n) (ρ n y) : ℝ) := by
    exact_mod_cast RandomSandpile.freeOdometer_nonneg η (discretize W n) (ρ n y)
  show dist (0 : ℝ) ((vOpen η (discretize W n) (ρ n y) : ℝ) / (n : ℝ) ^ 2) < ε
  rw [dist_zero_left, Real.norm_of_nonneg (div_nonneg h0 hnpos.le), div_lt_iff₀ hnpos]
  refine lt_of_le_of_lt (hn _) ?_
  exact mul_lt_mul_of_pos_right (half_lt_self hε) hnpos

end OdometerGrowth

#print axioms OdometerGrowth.sinkIsCount
#print axioms OdometerGrowth.openIsCount
#print axioms OdometerGrowth.roundedLimit
