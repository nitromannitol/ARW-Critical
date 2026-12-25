import StoredChipsShape.Claims

/-!
`CompactnessAndLine`, dimension one. The integral over the space of dimension one is the integral
over the line, its Laplacian is the second derivative along the line, and two integrations by parts
on an interval.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

private theorem integral_line (f : Pt 1 → ℝ) :
    ∫ x, f x = ∫ s : ℝ, f (WithLp.toLp 2 fun _ => s) := by
  have h1 : ∫ y : Fin 1 → ℝ, f (WithLp.toLp 2 y) = ∫ x, f x :=
    (PiLp.volume_preserving_toLp (Fin 1)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding f
  have h2 := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    fun s => f (WithLp.toLp 2 fun _ => s)
  refine h1.symm.trans (Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) h2)
  exact congrArg (fun z : Fin 1 → ℝ => f (WithLp.toLp 2 z))
    (funext fun i => congrArg y (Subsingleton.elim _ _))

/-- The line has the unit vector as its derivative. -/
private theorem hasDerivAt_line (t : ℝ) :
    HasDerivAt (fun s : ℝ => (WithLp.toLp 2 fun _ => s : Pt 1)) (EuclideanSpace.single 0 1) t := by
  have he : (fun s : ℝ => (WithLp.toLp 2 fun _ => s : Pt 1))
      = fun s : ℝ => s • (EuclideanSpace.single 0 1 : Pt 1) := by
    funext s
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp
  rw [he]
  simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single 0 1 : Pt 1)

private theorem laplacian_line {φ : Pt 1 → ℝ} (hφ : ContDiff ℝ 2 φ) (s : ℝ) :
    Laplacian.laplacian φ (WithLp.toLp 2 fun _ => s)
      = deriv (deriv fun s : ℝ => φ (WithLp.toLp 2 fun _ => s)) s := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hd2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) one_add_one_eq_two.le).differentiable one_ne_zero
  have h1 : (deriv fun s : ℝ => φ (WithLp.toLp 2 fun _ => s))
      = fun t : ℝ => fderiv ℝ φ (WithLp.toLp 2 fun _ => t) (EuclideanSpace.single 0 1) :=
    funext fun t => ((hd1 _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line t)).deriv
  have h2 : HasDerivAt
      (fun t : ℝ => fderiv ℝ φ (WithLp.toLp 2 fun _ => t) (EuclideanSpace.single 0 1))
      (fderiv ℝ (fderiv ℝ φ) (WithLp.toLp 2 fun _ => s) (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1)) s := by
    have h := ((hd2 _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line s)).clm_apply
      (hasDerivAt_const s (EuclideanSpace.single 0 1 : Pt 1))
    simpa using h
  rw [h1, h2.deriv, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp [iteratedFDeriv_two_apply]

/-- What two integrations by parts need of a function with two continuous derivatives. -/
private theorem deriv_facts {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) :
    (∀ x, HasDerivAt p (deriv p x) x) ∧ (∀ x, HasDerivAt (deriv p) (deriv (deriv p) x) x) ∧
      Continuous (deriv p) ∧ Continuous (deriv (deriv p)) := by
  have h := hp
  rw [← one_add_one_eq_two] at h
  have h1 : ContDiff ℝ 1 (deriv p) := (contDiff_succ_iff_deriv.1 h).2.2
  exact ⟨fun x => (hp.differentiable two_ne_zero x).hasDerivAt,
    fun x => (h1.differentiable one_ne_zero x).hasDerivAt, h1.continuous,
    h1.continuous_deriv le_rfl⟩

private theorem two_parts {p φ : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (hφ : ContDiff ℝ 2 φ) (a b : ℝ) :
    ∫ s in a..b, p s * deriv (deriv φ) s
      = p b * deriv φ b - p a * deriv φ a - (deriv p b * φ b - deriv p a * φ a)
        + ∫ s in a..b, deriv (deriv p) s * φ s := by
  obtain ⟨p1, p2, p3, p4⟩ := deriv_facts hp
  obtain ⟨q1, q2, q3, q4⟩ := deriv_facts hφ
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ => p1 x) (fun x _ => q2 x) (p3.intervalIntegrable a b) (q4.intervalIntegrable a b)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ => p2 x) (fun x _ => q1 x) (p4.intervalIntegrable a b) (q3.intervalIntegrable a b)
  rw [h1, h2]
  ring

theorem line_calculus :
    let line : ℝ → Pt 1 := fun s => WithLp.toLp 2 fun _ => s
  (∀ f : Pt 1 → ℝ, ∫ x, f x = ∫ s : ℝ, f (line s)) ∧
  (∀ φ : Pt 1 → ℝ, ContDiff ℝ 2 φ → ∀ s : ℝ,
    Laplacian.laplacian φ (line s) = deriv (deriv fun s => φ (line s)) s) ∧
  ∀ p φ : ℝ → ℝ, ContDiff ℝ 2 p → ContDiff ℝ 2 φ → ∀ a b : ℝ,
    ∫ s in a..b, p s * deriv (deriv φ) s
      = p b * deriv φ b - p a * deriv φ a - (deriv p b * φ b - deriv p a * φ a)
        + ∫ s in a..b, deriv (deriv p) s * φ s :=
  ⟨integral_line, fun _ hφ s => laplacian_line hφ s, fun _ _ hp hφ a b => two_parts hp hφ a b⟩

end HeightStacks.Shape
