/-
A countable family of test functions on the open cube which is dense for the uniform distance of
the functions and of their Laplacians: the pairs of a test function and its Laplacian, restricted
to a fixed closed cube, lie in a second countable space of continuous functions.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-- The closed cube of half side `A - A / (j + 2)`. -/
def innerBox (A : ℝ) (j : ℕ) : Set (E d) := {x | ∀ i, |x i| ≤ A - A / (j + 2)}

lemma isCompact_innerBox (A : ℝ) (j : ℕ) : IsCompact (innerBox (d := d) A j) := by
  have hc : ∀ i : Fin d, Continuous fun x : E d => x i := fun i => by fun_prop
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : innerBox (d := d) A j = ⋂ i, {x : E d | |x i| ≤ A - A / (j + 2)} := by
      ext x; simp [innerBox]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (hc i).abs continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : E d))
      (r := Real.sqrt (∑ _i : Fin d, (A - A / (j + 2)) ^ 2))).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2

lemma innerBox_subset {A : ℝ} (hA : 0 < A) (j : ℕ) :
    innerBox (d := d) A j ⊆ openCube d A := fun x hx i => by
  have : 0 < A / (j + 2) := by positivity
  exact lt_of_le_of_lt (hx i) (by linarith)

lemma exists_subset_innerBox {A : ℝ} (hA : 0 < A) {T : Set (E d)} (hT : IsCompact T)
    (hsub : T ⊆ openCube d A) : ∃ j : ℕ, T ⊆ innerBox A j := by
  have hc : ∀ i : Fin d, Continuous fun x : E d => x i := fun i => by fun_prop
  let U : ℕ → Set (E d) := fun j => ⋂ i, {x : E d | |x i| < A - A / (j + 2)}
  have hmono : Monotone U := by
    intro a b hab x hx
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hx ⊢
    intro i
    have : A / ((b : ℝ) + 2) ≤ A / ((a : ℝ) + 2) := by
      apply div_le_div_of_nonneg_left hA.le (by positivity)
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    linarith [hx i]
  have hcover : T ⊆ ⋃ j, U j := by
    intro x hx
    have h : ∀ i, ∀ᶠ j : ℕ in atTop, |x i| < A - A / (j + 2) := by
      intro i
      have h0 : Tendsto (fun j : ℕ => A - A / ((j : ℝ) + 2)) atTop (𝓝 (A - 0)) := by
        refine tendsto_const_nhds.sub (Tendsto.div_atTop tendsto_const_nhds ?_)
        exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      rw [sub_zero] at h0
      exact h0.eventually_const_lt (hsub hx i)
    obtain ⟨j, hj⟩ := (eventually_all.2 h).exists
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iInter.2 hj⟩
  obtain ⟨j, hj⟩ := hT.elim_directed_cover U
    (fun j => isOpen_iInter_of_finite fun i => isOpen_lt (hc i).abs continuous_const)
    hcover hmono.directed_le
  refine ⟨j, fun x hx i => ?_⟩
  have := Set.mem_iInter.1 (hj hx) i
  exact this.le

private lemma continuous_laplacian_of_smooth {φ : E d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (Laplacian.laplacian φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finsetSum _ fun i _ => ?_
  have h : Continuous (iteratedFDeriv ℝ 2 φ) :=
    hφ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E d) ℝ _).continuous.comp h

lemma laplacian_eq_zero_off {φ : E d → ℝ} {x : E d} (hx : x ∉ tsupport φ) :
    Laplacian.laplacian φ x = 0 := by
  have h : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

/-- Countably many of the test functions supported in a compact set approximate all of them,
together with their Laplacians. -/
private lemma exists_countable_dense_on (A : ℝ) {K : Set (E d)} (hK : IsCompact K) :
    ∃ D : Set (E d → ℝ), D.Countable ∧ (∀ φ ∈ D, IsTest A φ ∧ tsupport φ ⊆ K) ∧
      ∀ φ : E d → ℝ, IsTest A φ → tsupport φ ⊆ K → ∀ ε : ℝ, 0 < ε → ∃ ψ ∈ D,
        ∀ x, |φ x - ψ x| ≤ ε ∧ |Laplacian.laplacian φ x - Laplacian.laplacian ψ x| ≤ ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let S := {φ : E d → ℝ // IsTest A φ ∧ tsupport φ ⊆ K}
  let f : S → C(K, ℝ × ℝ) := fun φ =>
    ⟨fun x => (φ.1 x, Laplacian.laplacian φ.1 x),
      (φ.2.1.1.continuous.comp continuous_subtype_val).prodMk
        ((continuous_laplacian_of_smooth φ.2.1.1).comp continuous_subtype_val)⟩
  obtain ⟨t, htsub, htc, htd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (Set.range f)).exists_countable_dense_subset
  have hpre : ∀ g : t, ∃ φ : S, f φ = g.1 := fun g => htsub g.2
  choose pre hpre using hpre
  have : Countable t := htc.to_subtype
  refine ⟨Set.range fun g : t => (pre g).1, Set.countable_range _, ?_, ?_⟩
  · rintro φ ⟨g, rfl⟩
    exact (pre g).2
  intro φ hφ hφK ε hε
  have hmem : f ⟨φ, hφ, hφK⟩ ∈ closure t := htd ⟨_, rfl⟩
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.1 hmem ε hε
  refine ⟨(pre ⟨g, hg⟩).1, ⟨⟨g, hg⟩, rfl⟩, fun x => ?_⟩
  by_cases hx : x ∈ K
  · have h1 : dist (f ⟨φ, hφ, hφK⟩ ⟨x, hx⟩) (f (pre ⟨g, hg⟩) ⟨x, hx⟩) ≤ ε := by
      rw [hpre ⟨g, hg⟩]
      exact (ContinuousMap.dist_apply_le_dist _).trans hdist.le
    rw [Prod.dist_eq, max_le_iff] at h1
    exact h1
  · have h1 : x ∉ tsupport φ := fun h => hx (hφK h)
    have h2 : x ∉ tsupport (pre ⟨g, hg⟩).1 := fun h => hx ((pre ⟨g, hg⟩).2.2 h)
    rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
      laplacian_eq_zero_off h1, laplacian_eq_zero_off h2]
    simp [hε.le]

theorem TestC2_holds : TestC2 := by
  intro d A hA
  choose D hDc hDt hDd using fun j : ℕ =>
    exists_countable_dense_on (d := d) A (isCompact_innerBox A j)
  refine ⟨⋃ j, D j, Set.countable_iUnion hDc, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hφ
    exact (hDt j φ hj).1
  intro φ hφ
  obtain ⟨j, hj⟩ := exists_subset_innerBox hA hφ.2.1 hφ.2.2
  refine ⟨innerBox A j, isCompact_innerBox A j, innerBox_subset hA j, fun ε hε => ?_⟩
  obtain ⟨ψ, hψ, hclose⟩ := hDd j φ hφ hj ε hε
  exact ⟨ψ, Set.mem_iUnion.2 ⟨j, hψ⟩, (hDt j ψ hψ).2, hj, hclose⟩

end ArwPoint
