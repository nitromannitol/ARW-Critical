/-
The minimum principle on the graph of the periodic sandpile: on a finite nonempty set of vertices
on which the graph Laplacian of an integer function is nonpositive, every value is at least the
value at some outer neighbour of the set.
-/
import PeriodicBall.Root

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

/-- At a vertex with finitely many neighbours, the Laplacian is the sum over the neighbours of the
differences to the value at the vertex. -/
private lemma lapG_eq_sum {d : ℕ} (Γ : DetectorGraphs d) (W : Vertex d → ℤ) (v : Vertex d)
    (hfin : ((graph Γ).neighborSet v).Finite) :
    lapG Γ W v = ∑ w ∈ hfin.toFinset, (W w - W v) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, lapG, deg,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin]

/-- Suppose that `m` is the minimum of `W` on `A`, that every outer neighbour of `A` has a value
larger than `m`, and that the Laplacian is nonpositive on `A`. Then every neighbour of a point of
`A` where the minimum is attained lies in `A` and attains the minimum too. -/
private lemma nbr_mem {d : ℕ} (Γ : DetectorGraphs d)
    (hfin : ∀ v, ((graph Γ).neighborSet v).Finite) (A : Set (Vertex d)) (W : Vertex d → ℤ)
    (hlap : ∀ v ∈ A, lapG Γ W v ≤ 0) (m : ℤ) (hmin : ∀ v ∈ A, m ≤ W v)
    (hout : ∀ y ∈ outer Γ A, m < W y) (v w : Vertex d) (hv : v ∈ A ∧ W v = m)
    (hvw : (graph Γ).Adj v w) : w ∈ A ∧ W w = m := by
  have hnn : ∀ u ∈ (hfin v).toFinset, 0 ≤ W u - W v := by
    intro u hu
    rw [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet] at hu
    by_cases huA : u ∈ A
    · have := hmin u huA
      omega
    · have := hout u ⟨huA, v, hv.1, hu⟩
      omega
  have hle : ∑ u ∈ (hfin v).toFinset, (W u - W v) ≤ 0 := by
    rw [← lapG_eq_sum Γ W v (hfin v)]
    exact hlap v hv.1
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
    (le_antisymm hle (Finset.sum_nonneg hnn))
  have hw : w ∈ (hfin v).toFinset := by
    rw [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet]
    exact hvw
  have h0 := hzero w hw
  by_cases hwA : w ∈ A
  · exact ⟨hwA, by omega⟩
  · have := hout w ⟨hwA, v, hv.1, hvw⟩
    omega

/-- The minimum principle on the graph: if the Laplacian of `W` is nonpositive on a finite nonempty
set `A` of vertices, then every value of `W` in `A` is at least the value at some outer neighbour
of `A`. Otherwise the set of points of `A` where the minimum on `A` is attained would be closed
under taking neighbours, hence by connectedness it would be all vertices, which are infinitely
many. -/
theorem row19_of (h7 : Row07) : Row19 := by
  intro d hd Γ A hA hne W hlap x hx
  obtain ⟨hconn, hfin, -⟩ := h7.1 d hd Γ
  obtain ⟨v₀, hv₀, hmin⟩ := Set.exists_min_image A W hA hne
  by_contra hcon
  push Not at hcon
  have hout : ∀ y ∈ outer Γ A, W v₀ < W y := fun y hy =>
    lt_of_le_of_lt (hmin x hx) (hcon y hy)
  have hwalk : ∀ u w : Vertex d, (graph Γ).Walk u w →
      u ∈ A ∧ W u = W v₀ → w ∈ A ∧ W w = W v₀ := by
    intro u w p
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hu => ih (nbr_mem Γ hfin A W hlap (W v₀) hmin hout _ _ hu h)
  have hall : ∀ w : Vertex d, w ∈ A := fun w =>
    (hwalk v₀ w (hconn.preconnected v₀ w).some ⟨hv₀, rfl⟩).1
  have hinf : A.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun z : ℤ => ((fun _ => z, .H) : Vertex d)) ?_ (fun z => hall _)
    intro z z' h
    have := congrArg (fun v : Vertex d => v.1 ⟨0, by omega⟩) h
    simpa using this
  exact hinf hA

end LaplacianGrowth.PeriodicBall
