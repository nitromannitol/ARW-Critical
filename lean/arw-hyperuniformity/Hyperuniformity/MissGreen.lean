/-
The Green function of the network restricted to a set of sites of the box: it is the Green matrix of
that set of lattice points, and the walk started in the set leaves it with probability at most one
(l.640-646).
-/
import Hyperuniformity.PenaltySteps
import ArwStacks.BNet
import ArwStacks.LeastExists
import ArwStacks.RestrictTransient
import ArwStacks.Restriction

open MeasureTheory
open scoped Matrix

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

namespace MissGreen

section Generic

variable {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [Fintype V] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma P_restrict (U : Finset V) (a b : U) : (net.restrict U).P a b = net.P a.1 b.1 := by
  unfold Net.P Net.restrict
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => if_congr ?_ rfl rfl
  cases net.head a.1 c with
  | none => simp
  | some j =>
    by_cases hj : j ∈ U
    · simp [hj, Subtype.ext_iff]
    · have : j ≠ b.1 := fun e => hj (e ▸ b.2)
      simp [hj, this]

omit [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma row_le_one (j : V) : ∑ k, net.P j k ≤ 1 := by
  have h1 : ∑ a, (net.p j a).toReal = 1 := by
    have h2 : ∑ a, net.p j a = 1 := by
      rw [← (net.p j).tsum_coe]
      exact (tsum_eq_sum fun a ha => absurd (Finset.mem_univ a) ha).symm
    rw [← ENNReal.toReal_sum fun a _ => (net.p j).apply_ne_top a, h2, ENNReal.toReal_one]
  simp only [Net.P, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun a _ => ?_).trans_eq h1
  cases net.head j a with
  | none => simp
  | some m => simp

/-- The walk leaves a set with probability at most one. -/
lemma exit_le_one (htr : net.Transient) (U : Finset V) (x : U) :
    ∑ j : U, (net.restrict U).green x j * ∑ k ∈ Uᶜ, net.P j.1 k ≤ 1 := by
  have hT : (net.restrict U).Transient := RestrictTransient_holds net htr U
  have hinv : (net.restrict U).green * (1 - (net.restrict U).P) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Stops.det_ne_zero _ hT))
  have hrow : ∑ j : U, (net.restrict U).green x j * (1 - ∑ b, (net.restrict U).P j b) = 1 := by
    have h : ∑ b, ((net.restrict U).green * (1 - (net.restrict U).P)) x b = 1 := by
      rw [hinv]
      simp [Matrix.one_apply]
    refine Eq.trans ?_ h
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp [Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib]
  rw [← hrow]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
    (Least.green_nonneg _ hT x j)
  have e : ∑ b, (net.restrict U).P j b = ∑ k ∈ U, net.P j.1 k := by
    simp only [P_restrict]
    exact Finset.sum_coe_sort U fun k => net.P j.1 k
  have h := Finset.sum_compl_add_sum U fun k => net.P j.1 k
  have h1 := row_le_one net j.1
  rw [e]
  linarith

end Generic

variable (d : ℕ) [NeZero d]

/-- The sites of `U` as lattice points. -/
abbrev pts {V : Finset (Site d)} (U : Finset V) : Finset (Site d) :=
  U.map (Function.Embedding.subtype _)

omit [NeZero d] in
lemma mem_pts {V : Finset (Site d)} {U : Finset V} (a : U) : (a.1 : Site d) ∈ pts d U :=
  Finset.mem_map_of_mem _ a.2

/-- The Green function of the restricted network is the Green matrix of the set. -/
lemma green_eq {V : Finset (Site d)} (U : Finset V) (a b : U) :
    ((gridNet d V).restrict U).green a b
      = greenMat d (pts d U) ⟨a.1, mem_pts d a⟩ ⟨b.1, mem_pts d b⟩ := by
  have hb : Function.Bijective fun c : U => (⟨c.1, mem_pts d c⟩ : pts d U) := by
    refine ⟨fun c c' h => ?_, fun y => ?_⟩
    · exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    · obtain ⟨z, hz, e⟩ := Finset.mem_map.1 y.2
      exact ⟨⟨z, hz⟩, Subtype.ext e⟩
  set e := Equiv.ofBijective _ hb with he
  have h1 : (1 - walk d (pts d U)).submatrix e e = 1 - ((gridNet d V).restrict U).P := by
    ext x y
    have hP : ((gridNet d V).restrict U).P x y = walk d (pts d U) (e x) (e y) :=
      (P_restrict (gridNet d V) U x y).trans (by rw [GridNetWalk_holds d V]; rfl)
    rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, hP, Matrix.one_apply,
      Matrix.one_apply]
    simp only [e.injective.eq_iff]
  have h : (greenMat d (pts d U)).submatrix e e = ((gridNet d V).restrict U).green := by
    unfold greenMat Net.green
    rw [← Matrix.inv_submatrix_equiv, h1]
  exact (congrFun (congrFun h a) b).symm

/-- The bound for the Green function of the restricted network, uniformly in the sets. -/
theorem restrict_green (free : GreenFree) (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Finset (Site d)) (U : Finset V) (a b : U),
      0 ≤ ((gridNet d V).restrict U).green a b ∧
      ((gridNet d V).restrict U).green a b
        ≤ C * (1 + (supNorm ((a.1 : Site d) - (b.1 : Site d)) : ℝ)) ^ ((2 : ℤ) - d) := by
  obtain ⟨_, C, _, hC, hfree, hle, _⟩ := free d hd
  refine ⟨C, hC, fun V U a b => ⟨?_, ?_⟩⟩
  · exact Least.green_nonneg _
      (RestrictTransient_holds (gridNet d V) (GridTransient_holds d V) U) a b
  · rw [green_eq]
    refine le_trans (le_of_eq ?_) ((hle (pts d U) a.1 b.1).trans (hfree _ _).2)
    unfold greenAt
    rw [dite_eq_left ⟨mem_pts d a, mem_pts d b⟩]

end MissGreen

end ArwLower
