import ArwDensity.PoissonInput
import ArwDensity.FamilyWired
/-
The laws from Poisson input are a monotone covariant family.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

namespace FamilyPoisson

/-- A test of the restricted pattern, as a test against the image law. -/
private lemma sum_mul_marginal {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (κ : β → α) (p : (α → Bool) → ℝ) (g : (β → Bool) → ℝ) :
    ∑ x, g x * marginal κ p x = ∑ y, g (y ∘ κ) * p y := by
  unfold marginal
  rw [← Finset.sum_fiberwise Finset.univ (fun y : α → Bool => y ∘ κ)
    (fun y => g (y ∘ κ) * p y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.mp hy).2]

/-- Domain monotonicity on `ℤ^d` for any deterministic input. -/
private lemma law_grid_mono (hd : 1 ≤ d) (hlam : 0 < lam) (U V : Finset (Site d)) (h : U ⊆ V)
    (ξ : V → ℕ) (f : (U → Bool) → ℝ) (hf : Monotone f) :
    ∑ y, f y * law (grid d lam U) (fun u : U => ξ ⟨u, h u.2⟩) y
      ≤ ∑ y : V → Bool, f (fun u : U => y ⟨u, h u.2⟩) * law (grid d lam V) ξ y := by
  set U' := Finset.univ.filter (fun v : V => (v : Site d) ∈ U) with hU'
  let e : U ≃ U' :=
    { toFun := fun u => ⟨⟨u, h u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
      invFun := fun v => ⟨(v : V), (Finset.mem_filter.mp v.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hgrid : ((grid d lam V).restrict U').relabel e = grid d lam U :=
    grid_relabel_restrict U V e fun _ => rfl
  have hdom := domainMonotonicity V (grid d lam V) (gridAdmissible d hd lam hlam V) ξ U'
  have hg : Monotone (fun x : U' → Bool => f (x ∘ e)) :=
    fun x x' hx => hf fun u => hx (e u)
  have h1 := hdom _ hg
  rw [sum_mul_marginal (Subtype.val : U' → V) (law (grid d lam V) ξ) (fun x => f (x ∘ e))] at h1
  refine le_trans (le_of_eq ?_) h1
  refine (Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) (fun y : U → Bool =>
    f y * law (grid d lam U) (fun u : U => ξ ⟨u, h u.2⟩) y) _ fun y => ?_)
  have hy : (e.arrowCongr (Equiv.refl Bool) y) ∘ e = y := by
    funext u
    simp [Equiv.arrowCongr]
  have h2 := law_relabel ((grid d lam V).restrict U') e (fun v : U' => ξ v)
    (e.arrowCongr (Equiv.refl Bool) y)
  rw [hgrid, hy] at h2
  show f y * _ = f ((e.arrowCongr (Equiv.refl Bool) y) ∘ e) * _
  rw [hy]
  exact congrArg (f y * ·) h2

end FamilyPoisson

/-- The laws from Poisson input increase with the set and are translation covariant. -/
lemma family_mu (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) :
    Family d (fun V => mu d lam V r) := by
  refine ⟨fun V y => muAdd_nonneg hd hlam V r 0 y, fun V => sum_muAdd hd hlam V r 0, ?_, ?_⟩
  · intro U V h f hf
    rw [FamilyPoisson.sum_mul_marginal (fun u : U => (⟨u, h u.2⟩ : V)) (mu d lam V r) f]
    unfold mu
    rw [sum_mul_muAdd hd hlam,
      sum_mul_muAdd hd hlam V r 0 (fun y : V → Bool => f (y ∘ fun u : U => (⟨u, h u.2⟩ : V)))]
    have hι : Function.Injective (fun u : U => (⟨u, h u.2⟩ : V)) := fun a b hab =>
      Subtype.ext (congrArg (fun v : V => (v : Site d)) hab)
    have hres := input_restrict (V := V) (U := U) r (fun u : U => (⟨u, h u.2⟩ : V)) hι
    conv_lhs => rw [← hres]
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    have hNU : Admissible (grid d lam U) := gridAdmissible d hd lam hlam U
    have hNV : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
    have hbU : ∀ ξ : V → ℕ, |stab (grid d lam U) Finset.univ (fun ζ => f (pattern ζ))
        (fun u : U => some (ξ ⟨u, h u.2⟩ + (0 : U → ℕ) u))| ≤ ∑ y, |f y| := by
      intro ξ
      rw [stab_pattern hNU f]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      have hp := lawIsProbability _ (grid d lam U) hNU (fun u : U => ξ ⟨u, h u.2⟩)
      have h1 : |lawFrom (grid d lam U) (fun u : U => some (ξ ⟨u, h u.2⟩ + (0 : U → ℕ) u)) y|
          ≤ 1 := by
        show |law (grid d lam U) (fun u : U => ξ ⟨u, h u.2⟩ + 0) y| ≤ 1
        simpa using law_abs_le hd hlam U _ y
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h1
    have hbV : ∀ ξ : V → ℕ, |stab (grid d lam V) Finset.univ
        (fun ζ => f (pattern ζ ∘ fun u : U => (⟨u, h u.2⟩ : V)))
        (fun v : V => some (ξ v + (0 : V → ℕ) v))|
          ≤ ∑ y : V → Bool, |f (y ∘ fun u : U => (⟨u, h u.2⟩ : V))| := by
      intro ξ
      rw [stab_pattern hNV (fun y => f (y ∘ fun u : U => (⟨u, h u.2⟩ : V)))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      have h1 : |lawFrom (grid d lam V) (fun v : V => some (ξ v + (0 : V → ℕ) v)) y| ≤ 1 := by
        show |law (grid d lam V) (fun v : V => ξ v + 0) y| ≤ 1
        simpa using law_abs_le hd hlam V _ y
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h1
    refine integral_mono (integrable_input r _ _ hbU) (integrable_input r _ _ hbV) fun ξ => ?_
    dsimp only
    rw [stab_pattern hNU f, stab_pattern hNV (fun y => f (y ∘ fun u : U => (⟨u, h u.2⟩ : V)))]
    have h1 := FamilyPoisson.law_grid_mono hd hlam U V h ξ f hf
    simpa only [law, Pi.zero_apply, add_zero, Function.comp_def] using h1
  · intro z V y
    let e : V ≃ shift d z V := (Equiv.addRight z).subtypeEquiv fun a => (Finset.mem_map' _).symm
    have hgrid := grid_relabel_shift (lam := lam) z V e (fun _ => rfl)
    unfold mu muAdd
    have hres := input_restrict (V := shift d z V) (U := V) r e e.injective
    conv_rhs => rw [← hres]
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have h := law_relabel (grid d lam (shift d z V)) e ξ y
    rw [hgrid] at h
    simp only [add_zero]
    exact h.symm

end ArwDensity

#print axioms ArwDensity.family_mu
