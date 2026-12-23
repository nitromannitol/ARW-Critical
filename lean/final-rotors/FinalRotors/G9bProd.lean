/-
For disjoint scale intervals the bounds multiply.

The intervals are added from the left. The set for the earlier ones, taken with the events enlarged to unions
of dyadic squares, is itself a union of squares of side `2^{-2i}` when the next interval starts at `i`.
-/
import FinalRotors.G9bCond

namespace FinalRotors

open AlignedRotor Complex MeasureTheory
open scoped ENNReal

namespace G9bProd

/-- A finer dyadic square determines the coarser one. -/
private theorem dyadOf_mono {k n : ℕ} (hk : k ≤ n) {z w : ℂ} (h : dyadOf n z = dyadOf n w) :
    dyadOf k z = dyadOf k w := by
  have co : ∀ x : ℝ, ⌊(2 : ℝ) ^ k * x⌋ = ⌊(2 : ℝ) ^ n * x⌋ / ((2 ^ (n - k) : ℕ) : ℤ) := by
    intro x
    rw [← Int.floor_div_natCast]
    congr 1
    obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    rw [Nat.add_sub_cancel_left, pow_add]
    push_cast
    field_simp
  have c0 : ⌊(2 : ℝ) ^ n * z.re⌋ = ⌊(2 : ℝ) ^ n * w.re⌋ := congrFun h 0
  have c1 : ⌊(2 : ℝ) ^ n * z.im⌋ = ⌊(2 : ℝ) ^ n * w.im⌋ := congrFun h 1
  unfold dyadOf
  rw [co z.re, co w.re, co z.im, co w.im, c0, c1]

private theorem usq_eq : usq = dyad 0 0 := by
  ext lam
  rw [G9bCond.mem_dyad]
  simp [usq, and_assoc]

/-- The unit square with the enlarged events of the intervals of `F`. -/
private def big (F : Finset (ℕ × ℕ)) : Set ℂ :=
  usq ∩ {lam | ∀ p ∈ F, lam ∈ enl (2 * p.2) {z | shortEv p.1 p.2 z}}

/-- `big F` is a union of dyadic squares, as fine as the right ends of `F`. -/
private theorem big_saturated {F : Finset (ℕ × ℕ)} {n : ℕ} (hn : ∀ p ∈ F, 2 * p.2 ≤ n) {z w : ℂ}
    (same : dyadOf n z = dyadOf n w) (hz : z ∈ big F) : w ∈ big F := by
  refine ⟨?_, fun p hp => ?_⟩
  · have h := hz.1
    rw [usq_eq] at h ⊢
    exact (dyadOf_mono (Nat.zero_le n) same).symm.trans h
  · obtain ⟨v, hv, e⟩ := hz.2 p hp
    exact ⟨v, hv, e.trans (dyadOf_mono (hn p hp) same)⟩

private theorem big_volume (C : ℝ) (hC : 1 ≤ C) (hcond : CondBound C) (F : Finset (ℕ × ℕ)) :
    (∀ p ∈ F, p.1 < p.2) → Apart F →
      volume (big F) ≤ ENNReal.ofReal (∏ p ∈ F, C * (2 : ℝ) ^ (-(2 * ((p.2 - p.1 : ℕ) : ℤ)))) := by
  classical
  have pos : ∀ q : ℕ × ℕ, 0 ≤ C * (2 : ℝ) ^ (-(2 * ((q.2 - q.1 : ℕ) : ℤ))) := fun q =>
    mul_nonneg (le_trans zero_le_one hC) (zpow_nonneg zero_le_two _)
  induction F using Finset.induction_on_max_value (fun p : ℕ × ℕ => p.1) with
  | empty =>
    intro _ _
    have e : big ∅ = dyad 0 0 := by
      rw [← usq_eq]
      ext lam
      simp [big]
    rw [e, G9bCond.volume_dyad, Finset.prod_empty]
    simp
  | insert p F notMem top ih =>
    intro lt apart
    have ltF : ∀ q ∈ F, q.1 < q.2 := fun q hq => lt q (Finset.mem_insert_of_mem hq)
    have apartF : Apart F := fun q hq q' hq' ne =>
      apart q (Finset.mem_insert_of_mem hq) q' (Finset.mem_insert_of_mem hq') ne
    have before : ∀ q ∈ F, 2 * q.2 ≤ 2 * p.1 := by
      intro q hq
      have ne : q ≠ p := fun h => notMem (h ▸ hq)
      have h := apart q (Finset.mem_insert_of_mem hq) p (Finset.mem_insert_self _ _) ne
      have a := top q hq
      have b := lt p (Finset.mem_insert_self _ _)
      have c := ltF q hq
      omega
    -- the squares of side `2^{-2 p.1}` that make up `big F`
    have fin : (dyadOf (2 * p.1) '' big F).Finite := by
      have sub : dyadOf (2 * p.1) '' big F ⊆ ↑(Fintype.piFinset fun _ : Fin 2 =>
          Finset.Ico (0 : ℤ) (2 ^ (2 * p.1))) := by
        rintro b ⟨lam, hlam, rfl⟩
        obtain ⟨r0, r1, i0, i1⟩ := hlam.1
        have co : ∀ x : ℝ, 0 ≤ x → x < 1 → ⌊(2 : ℝ) ^ (2 * p.1) * x⌋ ∈ Finset.Ico (0 : ℤ) (2 ^ (2 * p.1)) := by
          intro x x0 x1
          rw [Finset.mem_Ico]
          refine ⟨Int.floor_nonneg.2 (mul_nonneg (by positivity) x0), Int.floor_lt.2 ?_⟩
          push_cast
          exact mul_lt_of_lt_one_right (by positivity) x1
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        exact Fin.forall_fin_two.2 ⟨co _ r0 r1, co _ i0 i1⟩
      exact (Finset.finite_toSet _).subset sub
    have whole : ⋃ b ∈ fin.toFinset, dyad (2 * p.1) b = big F := by
      ext lam
      rw [Set.mem_iUnion₂]
      constructor
      · rintro ⟨b, hb, hlam⟩
        obtain ⟨z, hz, e⟩ := fin.mem_toFinset.1 hb
        exact big_saturated before (e.trans (Eq.symm hlam)) hz
      · exact fun h => ⟨_, fin.mem_toFinset.2 (Set.mem_image_of_mem _ h), rfl⟩
    have sum : ∑ b ∈ fin.toFinset, volume (dyad (2 * p.1) b) = volume (big F) := by
      refine Eq.trans ?_ (congrArg volume whole)
      refine (measure_biUnion_finset ?_ fun b _ => G9bCond.measurableSet_dyad _ _).symm
      intro b _ b' _ ne
      exact Set.disjoint_left.2 fun lam h h' => ne (h.symm.trans h')
    have cover : big (insert p F) ⊆ ⋃ b ∈ fin.toFinset,
        (dyad (2 * p.1) b ∩ enl (2 * p.2) {z | shortEv p.1 p.2 z}) := by
      intro lam hlam
      have old : lam ∈ big F := ⟨hlam.1, fun q hq => hlam.2 q (Finset.mem_insert_of_mem hq)⟩
      exact Set.mem_biUnion (fin.mem_toFinset.2 (Set.mem_image_of_mem _ old))
        ⟨rfl, hlam.2 p (Finset.mem_insert_self _ _)⟩
    refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun b _ => hcond p.1 p.2 (lt p (Finset.mem_insert_self _ _)) b).trans ?_
    rw [← Finset.mul_sum, sum, Finset.prod_insert notMem, ENNReal.ofReal_mul (pos p)]
    exact mul_le_mul_right (ih ltF apartF) _

end G9bProd

open G9bProd in
theorem prodProb_holds : prodProb := by
  intro C hC hcond F lt apart
  refine (measure_mono ?_).trans (big_volume C hC hcond F lt apart)
  exact fun lam h => ⟨h.1, fun p hp => ⟨lam, h.2 p hp, rfl⟩⟩

end FinalRotors

#print axioms FinalRotors.prodProb_holds
