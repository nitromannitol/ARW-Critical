/-
Where a jump with categories `1, …, 1, 0` up to level `m` lands: in the box of level `m - 1` which
the local step of level `m` points to, at the offsets of the jump.
-/
import LongRange.BoxTools

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace LandProof

variable {d : ℕ} {sc : Scale} {ξ : Marks d} {q : Site d × ℕ}

/-- The levels above the first category `0` do not matter. -/
private lemma lower_top {k : ℕ} (h0 : cat ξ (k + 1) q = 0) {N : ℕ} (hN : k + 1 ≤ N) :
    ∀ y : Site d, lower d sc ξ q N y = lower d sc ξ q k (vv ξ (k + 1) q) := by
  induction N, hN using Nat.le_induction with
  | base =>
    intro y
    rw [lower, ite_eq_left h0]
  | succ N _ ih =>
    intro y
    rw [lower]
    exact ih _

private lemma lower_spec (k : ℕ)
    (h1 : ∀ i, 1 ≤ i → i ≤ k → cat ξ i q = 1 ∧ offset d sc i q.1 ∈ wBox d sc i)
    (hz : ∀ i, 1 ≤ i → i ≤ k → zz ξ i q ∈ zBox d sc i) :
    ∀ y : Site d,
      boxAt d sc k (q.1 + lower d sc ξ q k y) = boxAt d sc k q.1 + y ∧
      ∀ i, 1 ≤ i → i ≤ k → offset d sc i (q.1 + lower d sc ξ q k y) = zz ξ i q := by
  induction k with
  | zero => exact fun y => ⟨rfl, fun i a b => by omega⟩
  | succ k ih =>
    intro y
    obtain ⟨hc, hw⟩ := h1 (k + 1) (by omega) le_rfl
    set y' := (side d sc (k + 1) : ℤ) • y + zz ξ (k + 1) q - offset d sc (k + 1) q.1 with hy'
    have hstep : lower d sc ξ q (k + 1) y = lower d sc ξ q k y' := by
      rw [lower, ite_eq_right (by rw [hc]; decide), ite_eq_left ⟨hc, hw⟩]
    obtain ⟨hb, ho⟩ := ih (fun i a b => h1 i a (by omega)) (fun i a b => hz i a (by omega)) y'
    have hk : boxAt d sc k (q.1 + lower d sc ξ q k y') =
        (side d sc (k + 1) : ℤ) • (boxAt d sc (k + 1) q.1 + y) + zz ξ (k + 1) q := by
      rw [hb, hy', offset, Nat.add_sub_cancel, smul_add]
      abel
    have hbox := BoxTools.boxAt_succ_of sc hk (hz (k + 1) (by omega) le_rfl)
    rw [hstep]
    refine ⟨hbox, fun i a b => ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact ho i a (by omega)
    · obtain rfl : i = k + 1 := by omega
      rw [offset, Nat.add_sub_cancel, hbox, hk, add_sub_cancel_left]

end LandProof

open LandProof in
theorem LandPiece_holds : LandPiece := by
  intro d sc ξ N q m hm hmN h1 h0 hz
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hj : jumpVec d sc ξ N q = lower d sc ξ q k (vv ξ (k + 1) q) := lower_top h0 hmN _
  obtain ⟨hb, ho⟩ := lower_spec (sc := sc) k (fun i a b => h1 i a (by omega))
    (fun i a b => hz i a (by omega)) (vv ξ (k + 1) q)
  rw [Nat.add_sub_cancel, hj]
  exact ⟨hb, fun i a b => ho i a (by omega)⟩

end Short
end ArwLongrange
