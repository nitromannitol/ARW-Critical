/-
Below the critical density, the number of jumps from the origin when the whole lattice is
stabilized has a stretched exponential tail. This follows from the exponential tail of the number
of jumps in lattice cubes, since the centred boxes exhaust the lattice.
-/
import Spread.Pieces
import ArwPoint.GreenBox
import ArwDensity.StackProb

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

namespace TailZdProof

/-- The centred box of radius `n` is a lattice cube of side `2n + 1`. -/
lemma isCube_box (d n : ℕ) : IsCube (box d n) :=
  ⟨fun _ => -(n : ℤ), 2 * n + 1, by omega, (nbox_eq_box n).symm.trans (nbox_eq_shift n)⟩

/-- The number of jumps among the first `M` instructions grows with `M`. -/
lemma jumpsOut_mono {d : ℕ} (ω : Stacks d) (x : Site d) {M N : ℕ} (h : M ≤ N) :
    jumpsOut d ω x M ≤ jumpsOut d ω x N :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

/-- A list with infinitely many jump instructions has at least `k` jumps among its first `M`
instructions, for some `M`. -/
lemma exists_jumpsOut_ge {d : ℕ} (ω : Stacks d) (x : Site d)
    (hinf : {j | ω.2 x j ≠ none}.Infinite) (k : ℕ) : ∃ M, k ≤ jumpsOut d ω x M := by
  obtain ⟨t, ht, hcard⟩ := hinf.exists_subset_card_eq k
  refine ⟨t.sup id + 1, ?_⟩
  rw [← hcard]
  refine Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ht hj⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)

/-- For tame instructions, if at least `k` jumps leave the origin when the lattice is stabilized,
then at least `k` jumps leave it already when some centred box is stabilized. -/
lemma exists_box_jumps (hJ : JumpsMono) {d : ℕ} (ω : Stacks d) (htame : Tame d ω.2) (k : ℕ)
    (hk : (k : ℕ∞) ≤ jumpsInf d ω 0) : ∃ n, (k : ℕ∞) ≤ jumpsV d (box d n) ω 0 := by
  -- A number `M` of instructions used at the origin, with at least `k` jumps among them.
  have hM : ∃ M : ℕ, (M : ℕ∞) ≤ odometer d ω 0 ∧ k ≤ jumpsOut d ω 0 M := by
    by_cases ht : odometer d ω 0 = ⊤
    · obtain ⟨M, hM⟩ := exists_jumpsOut_ge ω 0 (htame.1 0) k
      exact ⟨M, by rw [ht]; exact le_top, hM⟩
    · refine ⟨(odometer d ω 0).toNat, (ENat.natCast_toNat ht).le, ?_⟩
      unfold jumpsInf at hk
      simp only [ht, ↓reduceIte] at hk
      exact_mod_cast hk
  obtain ⟨M, hMo, hMk⟩ := hM
  -- A finite set of sites whose stabilization uses at least `M` instructions at the origin.
  have hV : ∃ V : Finset (Site d), (M : ℕ∞) ≤ odoV d V ω 0 := by
    rcases M with _ | m
    · exact ⟨∅, by simp⟩
    · have hlt : (m : ℕ∞) < ⨆ V : Finset (Site d), odoV d V ω 0 :=
        (ENat.add_one_le_iff (ENat.natCast_ne_top m)).1 (by exact_mod_cast hMo)
      obtain ⟨V, hV⟩ := lt_iSup_iff.1 hlt
      exact ⟨V, by exact_mod_cast (ENat.add_one_le_iff (ENat.natCast_ne_top m)).2 hV⟩
  obtain ⟨V, hVM⟩ := hV
  obtain ⟨n, hn⟩ := exists_subset_box V
  refine ⟨n, le_trans ?_ (hJ d V (box d n) ω.1 ω.1 ω.2 hn (fun _ _ => le_rfl) 0).2⟩
  change (k : ℕ∞) ≤ jumpsV d V ω 0
  unfold jumpsV
  split_ifs with h
  · exact le_top
  · have h1 : (M : ℕ∞) ≤ ((odoV d V ω 0).toNat : ℕ∞) := by rwa [ENat.natCast_toNat h]
    exact_mod_cast hMk.trans (jumpsOut_mono ω 0 (Nat.cast_le.1 h1))

/-- The tail of the number of jumps from the origin in the lattice is bounded by any common bound
of the tails in the centred boxes. -/
lemma measure_le_box (hT : TameAE) (hJ : JumpsMono) {d : ℕ} {lam : ℝ} (hd : 1 ≤ d)
    (hlam : 0 < lam) (p : ℝ≥0) (k : ℕ) (B : ℝ≥0∞)
    (hB : ∀ n, stackMeasure d lam p {ω | (k : ℕ∞) ≤ jumpsV d (box d n) ω 0} ≤ B) :
    stackMeasure d lam p {ω | (k : ℕ∞) ≤ jumpsInf d ω 0} ≤ B := by
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hq : Measure.QuasiMeasurePreserving Prod.snd (stackMeasure d lam p)
      (instrMeasure d lam) := Measure.quasiMeasurePreserving_snd
  have hae : ∀ᵐ ω ∂stackMeasure d lam p, Tame d ω.2 := hq.ae (hT d lam hd hlam)
  have hN : stackMeasure d lam p {ω | ¬Tame d ω.2} = 0 := ae_iff.1 hae
  have hmono : Monotone fun n => {ω : Stacks d | (k : ℕ∞) ≤ jumpsV d (box d n) ω 0} := by
    intro a b hab ω hω
    refine le_trans hω (hJ d _ _ ω.1 ω.1 ω.2 ?_ (fun _ _ => le_rfl) 0).2
    exact Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc (by omega) (by omega)
  have hsub : {ω | (k : ℕ∞) ≤ jumpsInf d ω 0} ⊆
      {ω | ¬Tame d ω.2} ∪ ⋃ n, {ω : Stacks d | (k : ℕ∞) ≤ jumpsV d (box d n) ω 0} := by
    intro ω hk
    by_cases ht : Tame d ω.2
    · exact Or.inr (Set.mem_iUnion.2 (exists_box_jumps hJ ω ht k hk))
    · exact Or.inl ht
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hN, zero_add, hmono.measure_iUnion (μ := stackMeasure d lam p)]
  exact iSup_le hB

end TailZdProof

open TailZdProof in
/-- Below `ρ_c`, the number of jumps from the origin when `ℤ^d` is stabilized has a stretched
exponential tail, given the exponential tail in all lattice cubes. -/
theorem TailZd_holds : TailZd := by
  intro hT hJ d lam hd hlam hbox p hp
  obtain ⟨C, c, hc, hC⟩ := hbox p hp
  refine ⟨max C 0 * Real.exp c, c, hc, fun k hk => ?_⟩
  set R0 := Nat.sqrt k with hR0
  have hR1 : 1 ≤ R0 := Nat.sqrt_pos.2 hk
  have hRk : R0 ^ 2 ≤ k := Nat.sqrt_le' k
  have hstep : stackMeasure d lam p {ω | (k : ℕ∞) ≤ jumpsInf d ω 0}
      ≤ ENNReal.ofReal (C * Real.exp (-c * R0)) := by
    refine measure_le_box hT hJ (by omega) hlam p k _ fun n => ?_
    refine le_trans (measure_mono fun ω (hω : (k : ℕ∞) ≤ _) => ?_)
      (hC _ (isCube_box d n) 0 R0 hR1)
    show ((R0 ^ 2 : ℕ) : ℕ∞) ≤ _
    exact le_trans (by exact_mod_cast hRk) hω
  refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs : Real.sqrt k < R0 + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hexp : Real.exp (-c * R0) ≤ Real.exp c * Real.exp (-c * Real.sqrt k) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_lt_mul_of_pos_left hs hc])
  calc C * Real.exp (-c * R0) ≤ max C 0 * Real.exp (-c * R0) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * (Real.exp c * Real.exp (-c * Real.sqrt k)) :=
        mul_le_mul_of_nonneg_left hexp (le_max_right _ _)
    _ = max C 0 * Real.exp c * Real.exp (-c * Real.sqrt k) := by ring

end ArwSpread
