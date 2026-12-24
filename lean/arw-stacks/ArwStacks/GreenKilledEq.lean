/-
The Green matrix of a finite set is `2d` times the killed Green function of the lattice library.
-/
import ArwStacks.GreenPointwiseCut
import ArwStacks.GreenDiag

open ArwMonotonicity ArwDensity
open LatticeProb (lattice)
open LatticeProb.Graph (killedHeat killedGreenReal)
open scoped Matrix Classical

namespace ArwStacks

/-- One column of the Green matrix is the total mass of the visits of the killed walk. -/
private lemma greenMat_eq_killed_col {d : ℕ} (hd : 1 ≤ d) (V : Finset (Site d)) (i0 j : V) :
    greenMat d V i0 j
      = 2 * (d : ℝ) * killedGreenReal (lattice d) (V : Set (Site d)) i0 j := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset V
  have hsum : ∀ x, Summable fun k => killedHeat (lattice d) (V : Set (Site d)) k x j :=
    fun x => LatticeProb.Network.summable_killedHeat
      (LatticeProb.Graph.Zd.latticeConnected d) V hq x j
  let S : Site d → ℝ := fun x => ∑' k, killedHeat (lattice d) (V : Set (Site d)) k x j
  have hout : ∀ x ∉ V, S x = 0 := by
    intro x hx
    have h0 : ∀ k, killedHeat (lattice d) (V : Set (Site d)) k x j = 0 := by
      intro k
      have hx' : x ∉ (V : Set (Site d)) := hx
      cases k with
      | zero => exact ite_eq_right hx'
      | succ k => exact ite_eq_right hx'
    simp only [S, h0, tsum_zero]
  have hrec : ∀ i : V, S i = (Pi.single j (1 : ℝ) : V → ℝ) i + nbrAvg S i := by
    intro i
    have hi : (i : Site d) ∈ (V : Set (Site d)) := i.2
    have h0 : killedHeat (lattice d) (V : Set (Site d)) 0 i j
        = (Pi.single j (1 : ℝ) : V → ℝ) i := by
      by_cases h : i = j
      · subst h
        simp [killedHeat, hi]
      · have h' : (i : Site d) ≠ j := fun e => h (Subtype.ext e)
        simp [killedHeat, h, h']
    have hs : ∀ k, killedHeat (lattice d) (V : Set (Site d)) (k + 1) i j
        = nbrAvg (fun z => killedHeat (lattice d) (V : Set (Site d)) k z j) i := by
      intro k
      rw [LatticeProb.Graph.Zd.killedHeat_succ_walkOp, ite_eq_left hi,
        GreenBound.walkOp_eq_nbrAvg]
    have htail : ∑' k, killedHeat (lattice d) (V : Set (Site d)) (k + 1) i j = nbrAvg S i := by
      simp only [hs, nbrAvg, S]
      rw [tsum_div_const, Summable.tsum_finsetSum fun p _ => hsum _]
    change ∑' k, killedHeat (lattice d) (V : Set (Site d)) k i j = _
    rw [(hsum i).tsum_eq_zero_add, h0, htail]
  have hS : (fun i : V => S i) = fun i => greenMat d V i j := by
    have h := Restrict.eq_zero_of_harm V (fun i : V => S i - pot d V (Pi.single j 1) i) (by
      funext i
      have h1 := congrFun (show walk d V *ᵥ (fun i : V => S i - pot d V (Pi.single j 1) i)
        = walk d V *ᵥ (fun i : V => S i) - walk d V *ᵥ pot d V (Pi.single j 1) from
          Matrix.mulVec_sub _ _ _) i
      rw [h1, Pi.sub_apply, Restrict.walk_mulVec V S hout]
      have h2 := hrec i
      have h3 := Restrict.pot_eq V (Pi.single j (1 : ℝ)) i
      linarith)
    funext i
    rw [GreenBound.greenMat_eq_pot]
    exact sub_eq_zero.1 (congrFun h i)
  have hj := congrFun hS i0
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : 0 < d := hd
    positivity
  rw [LatticeProb.GreenTwoSided.killedGreenReal_eq_tsum_killedHeat_div hd V i0 j,
    mul_div_cancel₀ _ hd0]
  exact hj.symm

/-- The Green matrix `(I - P_V)⁻¹` of a finite set `V` is `2d` times the killed Green function,
for every pair of lattice points. -/
theorem GreenKilledEq_of : GreenKilledEq := by
  intro d hd V x y
  have : NeZero d := ⟨by omega⟩
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset V
  unfold greenAt
  split_ifs with h
  · exact greenMat_eq_killed_col hd V ⟨x, h.1⟩ ⟨y, h.2⟩
  · rcases not_and_or.1 h with hx | hy
    · have hx' : x ∉ (V : Set (Site d)) := hx
      have h0 : ∀ k, killedHeat (lattice d) (V : Set (Site d)) k x y = 0 := by
        intro k
        cases k with
        | zero => exact ite_eq_right hx'
        | succ k => exact ite_eq_right hx'
      rw [LatticeProb.GreenTwoSided.killedGreenReal_eq_tsum_killedHeat_div hd V x y]
      simp only [h0, tsum_zero, zero_div, mul_zero]
    · rw [LatticeProb.Network.killedGreenReal_eq_zero_of_not_mem
        (LatticeProb.Graph.Zd.latticeConnected d) V hq hy x, mul_zero]

end ArwStacks
