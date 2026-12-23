/-
A set of sites which have all toppled passes the burning test, for either boundary condition
(by last topplings). The odometer is the count of a legal sequence, and the
library's last-toppling lemma applies to it.
-/
import OdometerGrowth.Counts
import RandomSandpile.Proofs.Sec3.RecurrentOfToppled

noncomputable section

namespace OdometerGrowth

/-- The result of a legal sequence passes the burning test on the sites which it has toppled. -/
private theorem toppledBurn_of_isLegal {d : ℕ} (σ : Site d → ℤ) (W B : Set (Site d))
    (u : Site d → ℤ) (h : IsLegal σ W u) (hBW : B ⊆ W) (hpos : ∀ x ∈ B, 0 < u x) :
    BurnTest (fun x => σ x + lap u x) B := by
  have hleg := (isLegal_iff _ _ _).1 h
  have h0 : ∀ y, 0 ≤ u y := by
    obtain ⟨n, s, -, -, rfl⟩ := h
    intro y
    refine Finset.sum_nonneg fun i _ => ?_
    unfold dirac
    split <;> norm_num
  have hoff : ∀ y ∉ W, u y = 0 := by
    obtain ⟨n, s, hs, -, rfl⟩ := h
    intro y hy
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold dirac
    refine ite_eq_right fun e => hy ?_
    rw [e]
    exact hs i
  have hlap0 : (fun y => LatticeProb.Sandpile.lap (0 : Site d → ℤ) y + σ y) = σ := by
    funext y
    simp [LatticeProb.Sandpile.lap, LatticeProb.Sandpile.nbrSumZ]
  have hu : u ∈ RandomSandpile.locLegal σ W := by
    refine ⟨0, u, ⟨fun _ => le_rfl, fun _ _ => rfl⟩,
      ⟨h0, fun y hy => hoff y fun hW => hy (RandomSandpile.subset_dClosure W hW)⟩,
      (zero_add u).symm, fun _ _ => rfl, fun y hy => hoff y (RandomSandpile.mem_bdry.1 hy).1, ?_⟩
    rw [hlap0]
    exact hleg
  have hnf := RandomSandpile.toppledNoForbidden d B W σ u hBW hu
    fun x hx => by
      have := hpos x hx
      omega
  have e : (fun x => σ x + lap u x) = fun x => LatticeProb.Sandpile.lap u x + σ x := by
    funext x
    rw [lap_eq, add_comm]
  rw [burnTest_iff, e]
  exact hnf

theorem toppledBurn : ToppledBurn := by
  intro d hd η A B hA hBA
  constructor
  · intro h
    exact toppledBurn_of_isLegal η A B (wSink η A)
      (sinkIsCount d (by omega) η A hA).1 hBA h
  · intro h
    exact toppledBurn_of_isLegal (A.indicator η) Set.univ B (vOpen η A)
      (openIsCount d hd η A hA).1 (Set.subset_univ _) h

end OdometerGrowth

#print axioms OdometerGrowth.toppledBurn
