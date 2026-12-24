import D4Audit.Vocabulary.Fourier

/-
Sobolev spaces on a domain, the lattice field in the dual, and smooth boundary graphs.
Declarations copied word for word from
`Sandpile/Continuum/DomainSobolev/Domain.lean`,
`Sandpile/Continuum/DomainSobolev/Lattice.lean`,
`Sandpile/Continuum/DomainSobolev/GraphCharts.lean`,
`Sandpile/Support/ContCell.lean` and
`Sandpile/Support/ContWeightedLimit.lean`
of nitromannitol/Divisible-Sandpile-Percolation at commit
db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c.
The only change is the outer namespace `D4Audit`.
-/

open MeasureTheory WithLp Set Metric
open scoped ENNReal NNReal ContDiff

namespace D4Audit

namespace Sandpile.Continuum

open LatticeProb.Sobolev

/-- The real part of the physical representative. -/
noncomputable def realPhysicalL2 (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    realFourierSpace d hs →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
  (Complex.reCLM.compLpL 2 volume).comp
    (((physicalL2 d hs).restrictScalars ℝ).comp (realFourierSpace d hs).subtypeL)

/-- Restriction of the physical representative to the domain. -/
noncomputable def domainRestriction {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    realFourierSpace d hs →L[ℝ] Lp ℝ 2 ((volume : Measure (Space d)).restrict D) :=
  (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D).comp (realPhysicalL2 d hs)

/-- The subspace of vectors vanishing on the domain. -/
noncomputable def domainKernel {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    Submodule ℝ (realFourierSpace d hs) := (domainRestriction hs D).ker

instance domainKernel_isClosed {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    IsClosed (domainKernel hs D : Set (realFourierSpace d hs)) :=
  (domainRestriction hs D).isClosed_ker

instance domainKernel_completeSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    CompleteSpace (domainKernel hs D) := (domainKernel_isClosed hs D).completeSpace_coe

/-- The Sobolev space on a domain, with the quotient norm. -/
noncomputable def domainSobolev {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :=
  realFourierSpace d hs ⧸ domainKernel hs D

noncomputable instance domainSobolev_normedAddCommGroup {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    NormedAddCommGroup (domainSobolev hs D) := inferInstanceAs
  (NormedAddCommGroup (realFourierSpace d hs ⧸ domainKernel hs D))

noncomputable instance domainSobolev_normedSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    NormedSpace ℝ (domainSobolev hs D) := inferInstanceAs
  (NormedSpace ℝ (realFourierSpace d hs ⧸ domainKernel hs D))

noncomputable instance domainSobolev_innerProductSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    InnerProductSpace ℝ (domainSobolev hs D) := by
  letI : InnerProductSpace ℝ (realFourierSpace d hs) := realFourierSpace_innerProductSpace hs
  letI : CompleteSpace (domainKernel hs D) := domainKernel_completeSpace hs D
  let : (domainKernel hs D).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (domainKernel hs D)
  exact Submodule.instQuotientInnerProductSpace (domainKernel hs D)

/-- The canonical quotient map. -/
noncomputable def domainQuotientMap {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    realFourierSpace d hs →L[ℝ] domainSobolev hs D := (domainKernel hs D).mkQL

/-- The test functions mapped into the domain quotient. -/
noncomputable def domainTestMap {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    testFnSubmodule D →ₗ[ℝ] domainSobolev hs D :=
  (domainQuotientMap hs D).toLinearMap.comp (realWeightedFourierTestMap hs D)

/-- The closure of the domain test functions in the quotient Sobolev space. -/
noncomputable def domainSobolevZero {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    Submodule ℝ (domainSobolev hs D) := (domainTestMap hs D).range.topologicalClosure

noncomputable instance domainSobolevZero_innerProductSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (D : Set (Space d)) : InnerProductSpace ℝ (domainSobolevZero hs D) :=
  Submodule.innerProductSpace (domainSobolevZero hs D)

/-- The test map with codomain restricted to the closed test space. -/
noncomputable def domainTestMapZero {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    testFnSubmodule D →ₗ[ℝ] domainSobolevZero hs D :=
  (domainTestMap hs D).codRestrict _ (fun φ =>
    (domainTestMap hs D).range.le_topologicalClosure ⟨φ, rfl⟩)

/-- Realize a domain Sobolev class as a square-integrable function on the domain. -/
noncomputable def domainL2 {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (D : Set (Space d)) :
    domainSobolev hs D →L[ℝ] Lp ℝ 2 ((volume : Measure (Space d)).restrict D) :=
  (domainKernel hs D).liftQL (domainRestriction hs D) le_rfl

end Sandpile.Continuum

namespace Sandpile.Support

open LatticeProb.Sobolev Sandpile Sandpile.Continuum

variable {d : ℕ}

/-- Every coordinate of a point of `ℝ^d` is bounded by its Euclidean norm. -/
theorem abs_coord_le_norm (z : Space d) (i : Fin d) : |z i| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  have h : |z i| = Real.sqrt (‖z i‖ ^ 2) := by
    rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]
  rw [h]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (f := fun j : Fin d => ‖z j‖ ^ 2)
    (fun j _ => sq_nonneg (‖z j‖)) (Finset.mem_univ i)

/-- A point of the ball of radius `L` embeds into the box of radius
`⌈RL⌉ + 1`, so a test function supported in that ball meets only the cells above
that box. -/
theorem floor_mem_boxFinset (R : ℝ) {L : ℝ} (z : Space d) (hz : ‖z‖ ≤ L) :
    (fun i => ⌊R * z i⌋) ∈ Sandpile.boxFinset (0 : Sandpile.Site d) (⌈|R| * L⌉₊ + 1) := by
  refine Sandpile.mem_boxFinset ?_
  show Finset.univ.sup (fun i => ((0 : Sandpile.Site d) i - ⌊R * z i⌋).natAbs) ≤ _
  refine Finset.sup_le fun i _ => ?_
  have hzi : |z i| ≤ L := le_trans (abs_coord_le_norm z i) hz
  have hb : |R * z i| ≤ |R| * L := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hzi (abs_nonneg R)
  have hceil : |R| * L ≤ (⌈|R| * L⌉₊ : ℝ) := Nat.le_ceil _
  have hup : (⌊R * z i⌋ : ℝ) ≤ (⌈|R| * L⌉₊ : ℝ) + 1 := by
    have h1 := Int.floor_le (R * z i)
    have h2 : R * z i ≤ |R| * L := le_trans (le_abs_self _) hb
    linarith
  have hlo : -((⌈|R| * L⌉₊ : ℝ) + 1) ≤ (⌊R * z i⌋ : ℝ) := by
    have h1 := Int.sub_one_lt_floor (R * z i)
    have h2 : -(|R| * L) ≤ R * z i := neg_le_of_abs_le hb
    linarith
  have hup' : ⌊R * z i⌋ ≤ ((⌈|R| * L⌉₊ : ℤ) + 1) := by exact_mod_cast hup
  have hlo' : -((⌈|R| * L⌉₊ : ℤ) + 1) ≤ ⌊R * z i⌋ := by exact_mod_cast hlo
  simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg]
  omega

/-- The `i`-th embedded coordinate map `z ↦ ⌊R * z i⌋` is measurable, as a composition of the
floor function with the `i`-th coordinate projection scaled by `R`. -/
theorem measurable_coord (R : ℝ) (i : Fin d) :
    Measurable (fun z : Space d => ⌊R * z i⌋) :=
  Int.measurable_floor.comp
    (((measurable_pi_apply i).comp (PiLp.volume_preserving_ofLp (Fin d)).measurable).const_mul R)

/-- The sites whose cells meet the support of a test function supported in the
ball of radius `L`. -/
noncomputable def supportBox (d : ℕ) (R L : ℝ) : Finset (Site d) :=
  Sandpile.boxFinset (0 : Site d) (⌈|R| * L⌉₊ + 1)

end Sandpile.Support

namespace Sandpile.Continuum

open LatticeProb.Sobolev

/-- Only finitely many lattice cells meet a bounded domain, so the embedded
lattice field is square-integrable there for every sample. -/
theorem memLp_embed_restrict {d : ℕ} {D : Set (Space d)} (hD : Bornology.IsBounded D)
    (hDm : MeasurableSet D) (R : ℝ) (f : Site d → ℝ) : MemLp (embed R f) 2 (volume.restrict D) := by
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.2 hD.measure_lt_top.ne
  obtain ⟨L, hL⟩ := hD.exists_norm_le
  have hf : Measurable (embed R f) :=
    (measurable_of_countable f).comp (measurable_pi_iff.2 (Sandpile.Support.measurable_coord R))
  apply MemLp.of_bound hf.aestronglyMeasurable
    (∑ x ∈ Sandpile.Support.supportBox d R L, ‖f x‖)
  apply (ae_restrict_iff' hDm).2
  apply Filter.Eventually.of_forall
  intro z hz
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _)
    (Sandpile.Support.floor_mem_boxFinset R z (hL z hz))

/-- The lattice field, realized through the domain L² pairing. -/
noncomputable def latticeDomainDual {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {D : Set (Space d)} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (R : ℝ) (f : Site d → ℝ) : domainSobolevZero hs D →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict D) 2 2
    ((memLp_embed_restrict hD hDm R f).toLp (embed R f))).comp
      ((domainL2 hs D).comp (domainSobolevZero hs D).subtypeL)

end Sandpile.Continuum

namespace Sandpile.Continuum

variable {X E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A rigid Euclidean chart with product-measure horizontal and vertical coordinates. -/
noncomputable def rigidChart (P : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] E) (c : E) : X × ℝ ≃ᵐ E :=
  (MeasurableEquiv.toLp 2 _).trans (P.toMeasurableEquiv.trans (MeasurableEquiv.addRight c))

/-- A local smooth graph boundary in a rigid coordinate system. -/
structure SmoothBoundaryGraph (X : Type*) (E : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (D : Set E) (c : E) where
  coordinates : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] E
  radius : ℝ
  radius_pos : 0 < radius
  height : X → ℝ
  height_zero : height 0 = 0
  smooth : ContDiffAt ℝ ∞ height 0
  interior : ∀ a ∈ ball 0 radius, ∀ y ∈ Ioo (-radius) radius,
    rigidChart coordinates c (a, y) ∈ D ↔ height a < y

end Sandpile.Continuum

end D4Audit
