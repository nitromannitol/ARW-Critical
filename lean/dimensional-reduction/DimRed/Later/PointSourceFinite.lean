module

public import DimRed.Later.Pieces
public import LatticeProb.Sandpile.FdBR.Stabilize

@[expose] public section

/-!
# The point source on the line and in the plane stabilizes, and only finitely many sites change
-/

namespace DimRed.Later

open LatticeProb LatticeProb.Sandpile

variable {d : ℕ}

/-- If the parallel odometer is constant from `T` on, `finalConf` is the configuration at `T`. -/
theorem finalConf_eq_of_stable (s₀ : Site d → ℤ) (T : ℕ)
    (hT : ∀ t : ℕ, T ≤ t → podo s₀ t = podo s₀ T) (x : Site d) :
    finalConf s₀ x = s₀ x + Sandpile.lap (podo s₀ T) x := by
  have hex : ∃ T' : ℕ, ∀ t : ℕ, T' ≤ t → podo s₀ t = podo s₀ T' := ⟨T, hT⟩
  have hsp := Classical.epsilon_spec hex
  have heq : podo s₀ (Classical.epsilon fun T' : ℕ => ∀ t : ℕ, T' ≤ t → podo s₀ t = podo s₀ T')
      = podo s₀ T := by
    have h1 := hsp _ (le_max_left _ T)
    have h2 := hT _ (le_max_right
      (Classical.epsilon fun T' : ℕ => ∀ t : ℕ, T' ≤ t → podo s₀ t = podo s₀ T') T)
    exact h1.symm.trans h2
  unfold finalConf Sandpile.pconf
  rw [heq]

/-- The data of a stabilized point source: the time, the odometer and its finite support. -/
theorem source_stable (hd : 1 ≤ d) (n : ℕ) :
    ∃ T : ℕ, (∀ t : ℕ, T ≤ t → podo (source d n) t = podo (source d n) T) ∧
      (∀ x : Site d, source d n x + Sandpile.lap (podo (source d n) T) x < 2 * (d : ℤ)) ∧
      (Function.support (podo (source d n) T)).Finite ∧
      (∀ x : Site d, sig d n x = source d n x + Sandpile.lap (podo (source d n) T) x) := by
  obtain ⟨T, hT, hstab, K, hK⟩ := fdbr_podo_stabilizes hd n (source d n) (fun x => rfl)
  refine ⟨T, hT, hstab, ?_, fun x => finalConf_eq_of_stable _ T hT x⟩
  refine (Set.finite_Icc (fun _ : Fin d => -(K : ℤ)) (fun _ => (K : ℤ))).subset ?_
  intro x hx
  have hlt : supNormNat x < K := by
    by_contra h
    exact hx (hK x (by omega))
  have hi : ∀ i, (x i).natAbs < K := fun i => lt_of_le_of_lt (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)) hlt
  exact ⟨fun i => by have := hi i; dsimp only; omega,
    fun i => by have := hi i; dsimp only; omega⟩

theorem pointSourceFinite_holds : PointSourceFinite := by
  intro d hd n
  have hd1 : 1 ≤ d := by omega
  obtain ⟨T, hT, -, hfin, hsig⟩ := source_stable hd1 n
  refine ⟨⟨T, hT⟩, ?_⟩
  set v := podo (source d n) T with hv
  set S : Set (Site d) := insert 0 (Function.support v) with hS
  have hSfin : S.Finite := hfin.insert 0
  have hbig : (S ∪ ⋃ i : Fin d, ((fun y => y - unit i) '' S ∪ (fun y => y + unit i) '' S)).Finite :=
    hSfin.union (Set.finite_iUnion fun i => (hSfin.image _).union (hSfin.image _))
  refine hbig.subset ?_
  intro x hx
  by_contra hmem
  apply hx
  rw [Set.mem_union, not_or] at hmem
  obtain ⟨h0, hnb⟩ := hmem
  have hx0 : x ≠ 0 := fun h => h0 (by rw [h]; exact Set.mem_insert _ _)
  have hvx : v x = 0 := by
    by_contra h
    exact h0 (Set.mem_insert_of_mem _ h)
  have hplus : ∀ i : Fin d, v (x + unit i) = 0 := by
    intro i
    by_contra h
    refine hnb (Set.mem_iUnion.2 ⟨i, Or.inl ⟨x + unit i, Set.mem_insert_of_mem _ h, ?_⟩⟩)
    simp
  have hminus : ∀ i : Fin d, v (x - unit i) = 0 := by
    intro i
    by_contra h
    refine hnb (Set.mem_iUnion.2 ⟨i, Or.inr ⟨x - unit i, Set.mem_insert_of_mem _ h, ?_⟩⟩)
    simp
  have hlap : Sandpile.lap v x = 0 := by
    unfold Sandpile.lap nbrSumZ
    simp [hplus, hminus, hvx]
  rw [hsig x, hlap]
  simp [source, dirac_of_ne hx0]

end DimRed.Later
