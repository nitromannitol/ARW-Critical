/-
The maximum principle in the plane: four times the killed Green function of a centred box plus
the potential kernel is at most the largest value of the potential kernel just outside the box.
-/
import ArwStacks.GreenPointwiseCut

open ArwMonotonicity ArwDensity

namespace ArwStacks

private lemma mem_box_of_supNorm_le {L : ℕ} {x : Site 2} (h : supNorm x ≤ L) : x ∈ box 2 L := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h1 : (x i).natAbs ≤ supNorm x :=
    Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ i)
  omega

private lemma natAbs_le_of_mem_box {L : ℕ} {x : Site 2} (h : x ∈ box 2 L) (i : Fin 2) :
    (x i).natAbs ≤ L := by
  have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h i)
  omega

private lemma supNorm_le_of_mem_box {L : ℕ} {x : Site 2} (h : x ∈ box 2 L) : supNorm x ≤ L :=
  Finset.sup_le fun i _ => natAbs_le_of_mem_box h i

/-- A neighbour of a point of the box has maximum norm at most `L + 1`. -/
private lemma supNorm_nbr_le {L : ℕ} {x y : Site 2} (hx : x ∈ box 2 L)
    (hxy : (LatticeProb.lattice 2).Adj x y) : supNorm y ≤ L + 1 := by
  obtain ⟨i, hi⟩ := hxy
  refine Finset.sup_le fun k _ => ?_
  have h1 := natAbs_le_of_mem_box hx k
  have h2 : (LatticeProb.unit i : Site 2) k = 0 ∨ (LatticeProb.unit i : Site 2) k = 1 := by
    unfold LatticeProb.unit
    rw [Pi.single_apply]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rcases hi with h | h
  · have := congrFun h k
    rw [Pi.add_apply] at this
    omega
  · have := congrFun h k
    rw [Pi.add_apply] at this
    omega

/-- If the potential kernel is at most `M` on the points of maximum norm `L + 1`, then four
times the killed Green function of the box of radius `L` from the origin is at most `M` minus the
potential kernel, at every point of the box. -/
theorem PlanarMaxPrinciple_of : PlanarMaxPrinciple := by
  intro L M hM x hx
  have : NeZero (2 : ℕ) := ⟨two_ne_zero⟩
  have hG : (LatticeProb.lattice 2).Connected := LatticeProb.Graph.Zd.latticeConnected 2
  set g : Site 2 → ℝ := LatticeProb.Graph.killedGreenReal (LatticeProb.lattice 2)
    (box 2 L : Set (Site 2)) 0 with hg
  -- the function is cut off outside the box of radius `L + 1`
  set f : Site 2 → ℝ := fun y =>
    if supNorm y ≤ L + 1 then LatticeProb.potentialKernel y / 4 + g y else M / 4 with hf
  have hfh : ∀ y, supNorm y ≤ L + 1 → f y = LatticeProb.potentialKernel y / 4 + g y :=
    fun y hy => ite_eq_left hy
  have h0 : (0 : Site 2) ∈ box 2 L :=
    Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (by simp)
  have hq : (![(L : ℤ) + 1, 0] : Site 2) ∉ box 2 L := by
    intro h
    have h1 := natAbs_le_of_mem_box h 0
    simp only [Matrix.cons_val_zero] at h1
    omega
  have hharm : ∀ y ∈ box 2 L, y ∉ (∅ : Set (Site 2)) →
      LatticeProb.Network.netLaplacian (LatticeProb.lattice 2)
        (LatticeProb.Network.unitCond (LatticeProb.lattice 2)) f y = 0 := by
    intro y hy _
    have hy1 : supNorm y ≤ L + 1 := (supNorm_le_of_mem_box hy).trans (Nat.le_succ L)
    have hcongr : LatticeProb.Graph.laplacian (LatticeProb.lattice 2) f y
        = -LatticeProb.Graph.laplacian (LatticeProb.lattice 2)
            (fun z => -(LatticeProb.potentialKernel z / 4 + g z)) y := by
      unfold LatticeProb.Graph.laplacian
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [SimpleGraph.mem_neighborFinset] at hz
      rw [hfh z (supNorm_nbr_le hy hz), hfh y hy1]
      ring
    rw [LatticeProb.Network.netLaplacian_unitCond, hcongr,
      LatticeProb.laplacian_neg_combo LatticeProb.potentialKernel g,
      LatticeProb.laplacian_potentialKernel, hg,
      LatticeProb.Network.laplacian_killedGreenReal hG (box 2 L) h0 hq (Finset.mem_coe.2 hy)]
    ring
  have hout : ∀ y : Site 2, y ∉ box 2 L → f y ≤ M / 4 := by
    intro y hy
    by_cases h : supNorm y ≤ L + 1
    · have h1 : supNorm y = L + 1 := by
        have : ¬supNorm y ≤ L := fun h' => hy (mem_box_of_supNorm_le h')
        omega
      have hg0 : g y = 0 :=
        LatticeProb.Network.killedGreenReal_eq_zero_of_not_mem hG (box 2 L) hq hy 0
      rw [hfh y h, hg0, add_zero]
      exact div_le_div_of_nonneg_right (hM y h1) (by norm_num)
    · exact le_of_eq (ite_eq_right h)
  have hmax := LatticeProb.Network.le_of_harmonicOn hG LatticeProb.Network.isCond_unitCond
    (box 2 L) ∅ f (M / 4) hq hharm hout (fun y hy => absurd hy (Set.notMem_empty y)) x
  rw [hfh x ((supNorm_le_of_mem_box hx).trans (Nat.le_succ L))] at hmax
  linarith

end ArwStacks
