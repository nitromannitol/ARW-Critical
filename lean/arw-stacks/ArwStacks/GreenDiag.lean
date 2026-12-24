/-
The diagonal of the Green matrix on a set inside a cube of side `m` is at most `C log (2 m)`.

The bounds for the diagonal of the killed Green function are those of the lattice library,
for the walk on `ℤ ^ d` killed outside a set which contains the origin.  Here the set is
translated so that the given site is the origin.
-/
import ArwStacks.Green
import ArwStacks.GreenOrder
import ArwStacks.GreenPot
import ArwStacks.DiagLine
import LatticeProb.Walk.GreenAndPotential.KilledGreenDiagonal

open ArwMonotonicity ArwDensity
open LatticeProb (lattice)
open LatticeProb.Graph (killedHeat killedGreenReal)
open scoped Matrix Classical

namespace ArwStacks

namespace GreenBound

variable {d : ℕ}

lemma walkOp_eq_nbrAvg (f : Site d → ℝ) (x : Site d) : LatticeProb.walkOp f x = nbrAvg f x := by
  have hnbr : ∀ i : Fin d, nbr x (i, true) = x + LatticeProb.unit i
      ∧ nbr x (i, false) = x - LatticeProb.unit i := by
    intro i
    constructor
    all_goals
      funext k
      by_cases hk : k = i
      · subst hk
        simp [nbr, LatticeProb.unit, sub_eq_add_neg]
      · simp [nbr, LatticeProb.unit, hk, sub_eq_add_neg]
  unfold LatticeProb.walkOp LatticeProb.nbrSum nbrAvg
  rw [Fintype.sum_prod_type]
  refine congrArg (· / (2 * (d : ℝ))) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Fintype.sum_bool, (hnbr i).1, (hnbr i).2]

/-- The diagonal of the Green matrix is the total mass of the returns of the killed walk. -/
lemma greenMat_eq_killed (hd : 1 ≤ d) (V : Finset (Site d)) (j : V) :
    greenMat d V j j
      = 2 * (d : ℝ) * killedGreenReal (lattice d) (V : Set (Site d)) j j := by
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
      rw [LatticeProb.Graph.Zd.killedHeat_succ_walkOp, ite_eq_left hi, walkOp_eq_nbrAvg]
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
    rw [greenMat_eq_pot]
    exact sub_eq_zero.1 (congrFun h i)
  have hj := congrFun hS j
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : 0 < d := hd
    positivity
  rw [LatticeProb.GreenTwoSided.killedGreenReal_eq_tsum_killedHeat_div hd V j j,
    mul_div_cancel₀ _ hd0]
  exact hj.symm

/-- The Green matrix does not change under a translation of the set. -/
lemma greenMat_translate (V : Finset (Site d)) (a : Site d) (i j : V) :
    greenMat d (ArwDensity.shift d a V)
        ⟨(i : Site d) + a, Finset.mem_map_of_mem (Equiv.addRight a).toEmbedding i.2⟩
        ⟨(j : Site d) + a, Finset.mem_map_of_mem (Equiv.addRight a).toEmbedding j.2⟩
      = greenMat d V i j := by
  have hmem : ∀ x, x ∈ V ↔ x + a ∈ ArwDensity.shift d a V :=
    fun x => (Finset.mem_map' (Equiv.addRight a).toEmbedding).symm
  let e : V ≃ ArwDensity.shift d a V := (Equiv.addRight a).subtypeEquiv hmem
  have hw : (walk d (ArwDensity.shift d a V)).submatrix e e = walk d V := by
    ext x y
    have h : Adj ((x : Site d) + a) ((y : Site d) + a) ↔ Adj (x : Site d) (y : Site d) := by
      unfold Adj
      simp only [Pi.add_apply, add_sub_add_right_eq_sub]
    change (if Adj ((x : Site d) + a) ((y : Site d) + a) then 1 / (2 * (d : ℝ)) else 0)
      = if Adj (x : Site d) (y : Site d) then 1 / (2 * (d : ℝ)) else 0
    simp only [h]
  have h : (greenMat d (ArwDensity.shift d a V)).submatrix e e = greenMat d V := by
    have h1 : (1 - walk d (ArwDensity.shift d a V)).submatrix e e = 1 - walk d V := by
      rw [← hw]
      ext x y
      simp [Matrix.one_apply, e.injective.eq_iff]
    unfold greenMat
    rw [← Matrix.inv_submatrix_equiv, h1]
  exact congrFun (congrFun h i) j

end GreenBound

open GreenBound in
/-- The last inequality of `l:green_basic`. -/
theorem GreenDiag_holds (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
    ∀ (z : Site d) (V : Finset (Site d)), V ⊆ ArwDensity.shift d z (cube d m) →
      ∀ j : V, greenMat d V j j ≤ C * gBound d m := by
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨2, two_pos, fun m hm z V hV j => ?_⟩
    rw [gBound_one]
    exact DiagLine_holds m hm z V hV j
  have hd2 : 2 ≤ d := by omega
  simp only [gBound, ite_eq_right hd1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the library bound, uniformly in the dimension
  have hlib : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ B : Finset (Site d),
      (∀ x ∈ B, ∀ k, |x k| ≤ (m : ℤ)) →
      killedGreenReal (lattice d) (B : Set (Site d)) 0 0 ≤ C * Real.log (2 * (m : ℝ)) := by
    have hm2 : ∀ m : ℕ, 1 ≤ m → Real.log 2 ≤ Real.log (2 * (m : ℝ)) := by
      intro m hm
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact Real.log_le_log (by norm_num) (by linarith)
    rcases Nat.lt_or_ge d 3 with h3 | h3
    · obtain rfl : d = 2 := by omega
      obtain ⟨C, hC, h⟩ := LatticeProb.GreenTwoSided.killedGreen_diag_two_le_log
      refine ⟨2 * C, by positivity, fun m hm B hB => ?_⟩
      have h1 := h m B hB
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h2 : Real.log ((m : ℝ) + 2) ≤ 2 * Real.log (2 * (m : ℝ)) := by
        have : Real.log ((m : ℝ) + 2) ≤ Real.log ((2 * (m : ℝ)) ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      have := mul_le_mul_of_nonneg_left h2 hC.le
      linarith
    · obtain ⟨C, hC, h⟩ := LatticeProb.GreenTwoSided.killedGreen_diag_le_const_of_three_le h3
      refine ⟨C / Real.log 2, div_pos hC hlog2, fun m hm B _ => (h B).trans ?_⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left (hm2 m hm) hC.le
  obtain ⟨C, hC, h⟩ := hlib
  have hd0 : (0 : ℝ) < 2 * (d : ℝ) := by
    have : 0 < d := by omega
    positivity
  refine ⟨2 * (d : ℝ) * C, mul_pos hd0 hC, fun m hm z V hV j => ?_⟩
  let W := ArwDensity.shift d (-(j : Site d)) V
  have h0 : (0 : Site d) ∈ W := by
    have := Finset.mem_map_of_mem (Equiv.addRight (-(j : Site d))).toEmbedding j.2
    rwa [show (Equiv.addRight (-(j : Site d))).toEmbedding (j : Site d) = 0 from
      add_neg_cancel _] at this
  have htr : greenMat d W ⟨0, h0⟩ ⟨0, h0⟩ = greenMat d V j j := by
    have h := greenMat_translate V (-(j : Site d)) j j
    have e : (⟨0, h0⟩ : W) = ⟨(j : Site d) + -(j : Site d),
        Finset.mem_map_of_mem (Equiv.addRight (-(j : Site d))).toEmbedding j.2⟩ :=
      Subtype.ext (add_neg_cancel _).symm
    rw [e]
    exact h
  have hW : ∀ x ∈ W, ∀ k, |x k| ≤ (m : ℤ) := by
    intro x hx k
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    have a := mem_shift_cube (hV hy) k
    have b := mem_shift_cube (hV j.2) k
    change |y k + -((j : Site d) k)| ≤ (m : ℤ)
    rw [abs_le]
    omega
  rw [← htr, greenMat_eq_killed (by omega) W ⟨0, h0⟩, mul_assoc (2 * (d : ℝ)) C]
  exact mul_le_mul_of_nonneg_left (h m hm W hW) hd0.le

end ArwStacks
