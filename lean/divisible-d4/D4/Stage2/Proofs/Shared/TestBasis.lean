/-
Orthonormal bases of `L²(U)` made of test functions, for an open nonempty `U` in `ℝ⁴`
(used in l.1612-1624 and l.1915-1924).

`TestBasis_exists` gives the basis, with a nonnegative first member; `TestBasis_orthonormal`
is its orthonormality written with integrals; completeness is that of the `HilbertBasis`.
-/
import D4.Stage2.NonGauss
import Mathlib.MeasureTheory.Measure.SeparableMeasure

open MeasureTheory Set
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal Topology

namespace D4

/-- Gram-Schmidt inside a dense subspace of a separable infinite dimensional space, starting
from a given nonzero vector. -/
theorem TestBasis_gramSchmidt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℝ H)
    (W : Submodule ℝ H) (hW : Dense (W : Set H)) (w0 : H) (h0 : w0 ∈ W) (hne : w0 ≠ 0) :
    ∃ e : ℕ → H, Orthonormal ℝ e ∧ (∀ n, e n ∈ W) ∧ e 0 = ‖w0‖⁻¹ • w0 ∧
      ⊤ ≤ (Submodule.span ℝ (range e)).topologicalClosure := by
  obtain ⟨t, htW, htc, hWt⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (W : Set H)).exists_countable_dense_subset
  have hsW : insert w0 t ⊆ (W : Set H) := insert_subset h0 htW
  obtain ⟨b, hbs, hw0b, hspan, hli⟩ := exists_linearIndepOn_extension (K := ℝ) (v := id)
    (s := {w0}) (t := insert w0 t) (LinearIndepOn.singleton hne)
    (singleton_subset_iff.2 (mem_insert _ _))
  rw [image_id, image_id] at hspan
  have hw0 : w0 ∈ b := hw0b rfl
  have htop : ⊤ ≤ (Submodule.span ℝ b).topologicalClosure := by
    intro x _
    have h1 : (W : Set H) ⊆ closure (Submodule.span ℝ b : Set H) :=
      hWt.trans (closure_mono ((subset_insert _ _).trans hspan))
    have h2 := closure_minimal h1 isClosed_closure (hW x)
    exact h2
  have hinf : b.Infinite := by
    intro hfin
    have : FiniteDimensional ℝ (Submodule.span ℝ b) := FiniteDimensional.span_of_finite ℝ hfin
    have hcl : (Submodule.span ℝ b).topologicalClosure = Submodule.span ℝ b :=
      IsClosed.submodule_topologicalClosure_eq (Submodule.closed_of_finiteDimensional _)
    rw [hcl] at htop
    have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := by
      rw [← top_le_iff.1 htop]; infer_instance
    exact hH (Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℝ H) ≃ₗ[ℝ] H))
  have : Countable b := ((htc.insert w0).mono hbs).to_subtype
  have : Infinite b := hinf.to_subtype
  obtain ⟨q⟩ := nonempty_equiv_of_countable (α := ℕ) (β := b)
  let p : ℕ ≃ b := (Equiv.swap 0 (q.symm ⟨w0, hw0⟩)).trans q
  let f : ℕ → H := fun n => (p n : H)
  have hf0 : f 0 = w0 := by simp [f, p]
  have hfli : LinearIndependent ℝ f := by
    have h1 : LinearIndependent ℝ (fun x : b => (x : H)) := hli
    exact h1.comp p p.injective
  have hrange : range f = b := by
    ext x; constructor
    · rintro ⟨n, rfl⟩; exact (p n).2
    · intro hx; exact ⟨p.symm ⟨x, hx⟩, by simp [f]⟩
  have hsp : Submodule.span ℝ (range (InnerProductSpace.gramSchmidtNormed ℝ f))
      = Submodule.span ℝ b := by
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt,
      hrange]
  refine ⟨InnerProductSpace.gramSchmidtNormed ℝ f,
    InnerProductSpace.gramSchmidtNormed_orthonormal hfli, fun n => ?_, ?_, ?_⟩
  · have h1 : Submodule.span ℝ b ≤ W := Submodule.span_le.2 (hbs.trans hsW)
    exact h1 (hsp ▸ Submodule.subset_span (mem_range_self n))
  · have h1 : InnerProductSpace.gramSchmidt ℝ f 0 = f 0 := by
      rw [← Nat.bot_eq_zero]; exact InnerProductSpace.gramSchmidt_bot ℝ f
    simp [InnerProductSpace.gramSchmidtNormed, h1, hf0]
  · rw [hsp]; exact htop

/-- `L²(U)` is not finite dimensional: there are disjoint bumps in a ball inside `U`. -/
theorem TestBasis_infinite {U : Set E4} {x0 : E4} {r : ℝ} (hr : 0 < r)
    (hB : Metric.ball x0 r ⊆ U) : ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict U)) := by
  intro hfin
  let ρ : ℕ → ℝ := fun k => r * (1 / 2) ^ (k + 3)
  have hρ : ∀ k, 0 < ρ k := fun k => by positivity
  let ctr : ℕ → E4 := fun k => x0 + EuclideanSpace.single 0 (4 * ρ k)
  let β : (k : ℕ) → ContDiffBump (ctr k) := fun k =>
    ⟨ρ k / 2, ρ k, half_pos (hρ k), half_lt_self (hρ k)⟩
  have hρ0 : ∀ k, ρ k ≤ r / 8 := by
    intro k
    have h1 : ((1 : ℝ) / 2) ^ (k + 3) ≤ (1 / 2) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 := mul_le_mul_of_nonneg_left h1 hr.le
    have h3 : r * (1 / 2) ^ 3 = r / 8 := by ring
    exact h2.trans h3.le
  have hsub : ∀ k, Metric.ball (ctr k) (ρ k) ⊆ U := by
    intro k
    refine (Metric.ball_subset_ball' ?_).trans hB
    have h1 : dist (ctr k) x0 = 4 * ρ k := by
      simp only [ctr, dist_self_add_left, PiLp.norm_single, Real.norm_eq_abs]
      exact abs_of_pos (mul_pos (by norm_num) (hρ k))
    have := hρ0 k
    rw [h1]; linarith
  have hm : ∀ k, MemLp (β k) 2 (volume.restrict U) := fun k =>
    ((β k).continuous.memLp_of_hasCompactSupport (β k).hasCompactSupport).restrict U
  let v : ℕ → Lp ℝ 2 (volume.restrict U) := fun k => (hm k).toLp _
  have hzero : ∀ k x, β k x ≠ 0 → x ∈ Metric.ball (ctr k) (ρ k) := by
    intro k x hx
    have : x ∈ Function.support (β k) := hx
    rwa [(β k).support_eq] at this
  have hne : ∀ k, v k ≠ 0 := by
    intro k hk
    have h1 : (β k : E4 → ℝ) =ᵐ[volume.restrict U] (0 : E4 → ℝ) := by
      refine (hm k).coeFn_toLp.symm.trans ?_
      change (v k : E4 → ℝ) =ᵐ[volume.restrict U] 0
      rw [hk]; exact Lp.coeFn_zero _ _ _
    have h1' := ae_restrict_of_ae_restrict_of_subset (hsub k) h1
    have h2 := Measure.eqOn_open_of_ae_eq h1' Metric.isOpen_ball (β k).continuous.continuousOn
      continuousOn_const
    have h3 : β k (ctr k) = 1 :=
      (β k).one_of_mem_closedBall (Metric.mem_closedBall_self (β k).rIn_pos.le)
    rw [h2 (Metric.mem_ball_self (hρ k))] at h3
    exact zero_ne_one (α := ℝ) h3
  have hfar : ∀ i k, i < k → ρ i + ρ k ≤ dist (ctr i) (ctr k) := by
    intro i k hik
    have h1 : dist (ctr i) (ctr k) = |4 * ρ i - 4 * ρ k| := by
      simp only [ctr, dist_add_left]
      rw [PiLp.dist_single_same, Real.dist_eq]
    have h2 : ρ k ≤ ρ i / 2 := by
      have h3 : ((1 : ℝ) / 2) ^ (k + 3) ≤ (1 / 2) ^ (i + 1 + 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h4 := mul_le_mul_of_nonneg_left h3 hr.le
      have h5 : r * (1 / 2) ^ (i + 1 + 3) = ρ i / 2 := by
        simp only [ρ]; ring
      exact h4.trans h5.le
    have := hρ i
    rw [h1, abs_of_nonneg (by linarith)]
    linarith
  have horth : Pairwise fun i k => inner ℝ (v i) (v k) = 0 := by
    intro i k hik
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [(hm i).coeFn_toLp, (hm k).coeFn_toLp] with x hi hk
    change inner ℝ ((v i : E4 → ℝ) x) ((v k : E4 → ℝ) x) = 0
    rw [show (v i : E4 → ℝ) x = β i x from hi, show (v k : E4 → ℝ) x = β k x from hk]
    have h0 : β i x = 0 ∨ β k x = 0 := by
      by_contra hc
      rw [not_or] at hc
      have h1 := Metric.mem_ball.1 (hzero i x hc.1)
      have h2 := Metric.mem_ball.1 (hzero k x hc.2)
      have h3 := dist_triangle_left (ctr i) (ctr k) x
      rcases lt_or_gt_of_ne hik with h | h
      · have := hfar i k h
        linarith
      · have h4 := hfar k i h
        rw [dist_comm] at h4
        linarith
    rcases h0 with h | h <;> simp [h]
  have hli := linearIndependent_of_ne_zero_of_inner_eq_zero hne horth
  exact Infinite.not_finite (α := ℕ) hli.finite

/-- A Hilbert basis of `L²(U)` whose members are test functions on `U`, the first one
nonnegative. -/
theorem TestBasis_exists {U : Set E4} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ a : ℕ → E4 → ℝ, (∀ i, IsTestFn U (a i)) ∧ (∀ x, 0 ≤ a 0 x) ∧
      ∃ e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U)),
        ∀ i, (e i : E4 → ℝ) =ᵐ[volume.restrict U] a i := by
  obtain ⟨x0, hx0⟩ := hUne
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hU x0 hx0
  have hm : ∀ g : testFnSubmodule U, MemLp (g : E4 → ℝ) 2 (volume.restrict U) := fun g =>
    (g.2.1.continuous.memLp_of_hasCompactSupport g.2.2.1).restrict U
  let T : testFnSubmodule U →ₗ[ℝ] Lp ℝ 2 (volume.restrict U) :=
    { toFun := fun g => (hm g).toLp _
      map_add' := fun f g => MemLp.toLp_add (hm f) (hm g)
      map_smul' := fun c g => MemLp.toLp_const_smul c (hm g) }
  have hTm : ∀ g, (T g : E4 → ℝ) =ᵐ[volume.restrict U] (g : E4 → ℝ) := fun g =>
    (hm g).coeFn_toLp
  have hdense : Dense (LinearMap.range T : Set (Lp ℝ 2 (volume.restrict U))) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro f hf
    have hloc : LocallyIntegrableOn (f : E4 → ℝ) U volume := by
      refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hK hKc => ?_
      have : IsFiniteMeasure (volume.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
      have h1 : MemLp (f : E4 → ℝ) 2 (volume.restrict K) :=
        (Lp.memLp f).mono_measure (Measure.restrict_mono hK le_rfl)
      exact h1.integrable one_le_two
    have h0 : ∀ᵐ x ∂volume, x ∈ U → (f : E4 → ℝ) x = 0 := by
      refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgU => ?_
      let G : testFnSubmodule U := ⟨g, hg, hgc, hgU⟩
      have h1 : inner ℝ (T G) f = 0 := hf (T G) (LinearMap.mem_range_self T G)
      rw [L2.inner_def] at h1
      have h2 : ∫ x in U, g x • (f : E4 → ℝ) x = 0 := by
        rw [← h1]
        refine integral_congr_ae ?_
        filter_upwards [hTm G] with x hx
        rw [hx, smul_eq_mul]
        exact mul_comm _ _
      rw [← h2, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hgU h), zero_smul]
    refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
    exact (ae_restrict_iff' hU.measurableSet).2 h0
  let β : ContDiffBump x0 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hβU : tsupport β ⊆ U := by
    rw [β.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp only [β]; linarith)).trans hB
  let b : testFnSubmodule U := ⟨β, β.contDiff, β.hasCompactSupport, hβU⟩
  have hne : T b ≠ 0 := by
    intro hk
    have h1 : (β : E4 → ℝ) =ᵐ[volume.restrict U] (0 : E4 → ℝ) := by
      refine (hTm b).symm.trans ?_
      rw [hk]; exact Lp.coeFn_zero _ _ _
    have h2 := Measure.eqOn_open_of_ae_eq h1 hU β.continuous.continuousOn continuousOn_const
    have h3 : β x0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
    rw [h2 hx0] at h3
    exact zero_ne_one (α := ℝ) h3
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨e, heo, heW, he0, hesp⟩ := TestBasis_gramSchmidt (TestBasis_infinite hr hB)
    (LinearMap.range T) hdense (T b) (LinearMap.mem_range_self T b) hne
  choose g hg using fun n => heW n
  let a : ℕ → testFnSubmodule U := fun i => if i = 0 then ‖T b‖⁻¹ • b else g i
  have ha : ∀ i, T (a i) = e i := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [a, ite_eq_left, map_smul, he0]
    · simp only [a, ite_eq_right hi, hg]
  refine ⟨fun i => (a i : E4 → ℝ), fun i => (a i).2, fun x => ?_,
    HilbertBasis.mk heo hesp, fun i => ?_⟩
  · change 0 ≤ (a 0 : E4 → ℝ) x
    simp only [a, ite_eq_left]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) β.nonneg
  · rw [HilbertBasis.coe_mk, ← ha i]
    exact hTm _

/-- Orthonormality of such a basis, written with integrals. -/
theorem TestBasis_orthonormal {U : Set E4} {a : ℕ → E4 → ℝ}
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U)))
    (hea : ∀ i, (e i : E4 → ℝ) =ᵐ[volume.restrict U] a i) (i k : ℕ) :
    ∫ x in U, a i x * a k x = if i = k then (1 : ℝ) else 0 := by
  have h1 : inner ℝ (e i) (e k) = ∫ x in U, a i x * a k x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hea i, hea k] with x hi hk
    rw [hi, hk]
    exact mul_comm _ _
  rw [← h1]
  exact orthonormal_iff_ite.1 e.orthonormal i k

end D4

#print axioms D4.TestBasis_exists
#print axioms D4.TestBasis_orthonormal
