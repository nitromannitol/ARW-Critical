/-
Three facts on product measures: reading a product along an injective map of the indices, a product
over a sum of index sets, and at one site the independence of the letters which are popped from the
letters which are left.
-/
import ArwStacks.Sampler

open MeasureTheory

namespace ArwStacks

namespace Law

section Product

variable {α : Type*} [MeasurableSpace α] (p : Measure α) [IsProbabilityMeasure p]

/-- Reading a product along an injective map of the indices gives the product. -/
lemma map_comp {ι J : Type*} (g : J → ι) (hg : Function.Injective g) :
    (Measure.infinitePi fun _ : ι => p).map (fun x j => x (g j))
      = Measure.infinitePi fun _ : J => p := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  classical
  set t' : ι → Set α := Function.extend g t fun _ => Set.univ with ht'
  have h1 : ∀ j, t' (g j) = t j := fun j => hg.extend_apply _ _ j
  have h2 : ∀ i ∈ s.image g, MeasurableSet (t' i) := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    rw [h1]
    exact ht j
  have h3 : (fun (x : ι → α) j => x (g j)) ⁻¹' (s : Set J).pi t
      = ((s.image g : Finset ι) : Set ι).pi t' := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_image, Set.forall_mem_image, h1]
  have hm : Measurable fun (x : ι → α) j => x (g j) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  rw [Measure.map_apply hm (.pi s.countable_toSet fun j _ => ht j), h3, Measure.infinitePi_pi _ h2,
    Finset.prod_image hg.injOn]
  simp only [h1]

/-- A product over a sum of index sets is the product of the two products. -/
lemma map_sum (ι ι' : Type*) :
    (Measure.infinitePi fun _ : ι ⊕ ι' => p).map
        (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι' => α)
      = (Measure.infinitePi fun _ : ι => p).prod (Measure.infinitePi fun _ : ι' => p) := by
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  refine (Measure.eq_infinitePi _ fun s t ht => ?_).symm
  rw [Measure.map_apply (MeasurableEquiv.measurable _)
    (.pi s.countable_toSet fun i _ => ht i)]
  have h : (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι' => α).symm ⁻¹' (s : Set (ι ⊕ ι')).pi t
      = ((s.toLeft : Set ι).pi fun i => t (.inl i))
        ×ˢ ((s.toRight : Set ι').pi fun i => t (.inr i)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_toLeft,
      Finset.mem_toRight, Sum.forall]
    rfl
  rw [h, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht _),
    Measure.infinitePi_pi _ (fun i _ => ht _)]
  conv_rhs => rw [← s.toLeft_disjSum_toRight]
  rw [Finset.prod_disjSum]

/-- The index read after popping `k` letters: positive indices are kept. -/
def phi (k : ℕ) (l : ℤ) : ℤ := if l ≤ 0 then l - k else l

lemma injective_index (k : ℕ) :
    Function.Injective (Sum.elim (fun n : Fin k => -((n : ℕ) : ℤ)) (phi k)) := by
  rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, phi] at h
  · exact congrArg _ (Fin.ext (by omega))
  · have := a.isLt
    split at h <;> omega
  · have := b.isLt
    split at h <;> omega
  · refine congrArg _ ?_
    split at h <;> split at h <;> omega

/-- At one site: the `k` letters which are popped are independent of the letters which are left,
and these have the product law. -/
lemma site (k : ℕ) (c : Set (Fin k → α)) (hc : MeasurableSet c) (E : Set (ℤ → α))
    (hE : MeasurableSet E) :
    (Measure.infinitePi fun _ : ℤ => p)
        ((fun x (n : Fin k) => x (-((n : ℕ) : ℤ))) ⁻¹' c ∩ (fun x l => x (phi k l)) ⁻¹' E)
      = (Measure.pi fun _ : Fin k => p) c * (Measure.infinitePi fun _ : ℤ => p) E := by
  set g := Sum.elim (fun n : Fin k => -((n : ℕ) : ℤ)) (phi k) with hg
  have hm : Measurable fun (x : ℤ → α) j => x (g j) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  have h := Measure.map_map (μ := Measure.infinitePi fun _ : ℤ => p)
    (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ ℤ => α).measurable hm
  rw [map_comp p g (injective_index k), map_sum, Measure.infinitePi_eq_pi] at h
  have h' := congrArg (fun m => m (c ×ˢ E)) h
  simp only [Measure.prod_prod] at h'
  rw [h', Measure.map_apply ((MeasurableEquiv.measurable _).comp hm) (hc.prod hE)]
  rfl

end Product

end Law

end ArwStacks
