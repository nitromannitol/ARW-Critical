import ArwDensity.Defs
/-
The wired laws on the finite subsets of `ℤ^d` are a monotone covariant family.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

/-- Probability laws on the finite sets, increasing with the set and translation covariant. -/
structure Family (d : ℕ) (p : (V : Finset (Site d)) → (V → Bool) → ℝ) : Prop where
  nonneg : ∀ V y, 0 ≤ p V y
  sum_one : ∀ V, ∑ y, p V y = 1
  mono : ∀ (U V : Finset (Site d)) (h : U ⊆ V),
    StochLE (p U) (marginal (fun u : U => (⟨u, h u.2⟩ : V)) (p V))
  cov : ∀ (z : Site d) (V : Finset (Site d)) (y : shift d z V → Bool),
    p (shift d z V) y = p V (fun v => y ⟨(v : Site d) + z, Finset.mem_map_of_mem _ v.2⟩)

/-- The network on `V`, restricted to the sites of `U`, is the network on `U`. -/
lemma grid_relabel_restrict (U V : Finset (Site d))
    (e : U ≃ (Finset.univ.filter fun v : V => (v : Site d) ∈ U))
    (he : ∀ u : U, ((e u : V) : Site d) = u) :
    ((grid d lam V).restrict (Finset.univ.filter fun v : V => (v : Site d) ∈ U)).relabel e
      = grid d lam U := by
  unfold grid Data.restrict Data.relabel
  congr 1
  ext i j
  show (if Adj ((e i : V) : Site d) ((e j : V) : Site d) then (1 : ℝ) / (2 * d) else 0) = _
  rw [he, he]

/-- The finite network on a translate is the relabelled original. -/
lemma grid_relabel_shift (z : Site d) (V : Finset (Site d)) (e : V ≃ shift d z V)
    (he : ∀ v : V, (e v : Site d) = v + z) :
    (grid d lam (shift d z V)).relabel e = grid d lam V := by
  unfold grid Data.relabel
  congr 1
  ext i j
  show (if Adj ((e i : Site d)) ((e j : Site d)) then (1 : ℝ) / (2 * d) else 0) = _
  rw [he, he]
  exact if_congr (adj_add_right _ _ z) rfl rfl

/-- The wired laws are a monotone covariant family. -/
theorem family_wired (hd : 1 ≤ d) (hlam : 0 < lam) : Family d (wired d lam) where
  nonneg V y :=
    (lawIsProbability _ (grid d lam V) (gridAdmissible d hd lam hlam V) (fun _ => 1)).1 y
  sum_one V :=
    (lawIsProbability _ (grid d lam V) (gridAdmissible d hd lam hlam V) (fun _ => 1)).2
  mono U V h := wiredDomination d hd lam hlam U V h
  cov z V y := by
    let e : V ≃ shift d z V := (Equiv.addRight z).subtypeEquiv fun a => (Finset.mem_map' _).symm
    have hgrid := grid_relabel_shift (lam := lam) z V e (fun _ => rfl)
    have h := law_relabel (grid d lam (shift d z V)) e (fun _ => 1) y
    rw [hgrid] at h
    exact h.symm

end ArwDensity

#print axioms ArwDensity.grid_relabel_restrict
#print axioms ArwDensity.grid_relabel_shift
#print axioms ArwDensity.family_wired
