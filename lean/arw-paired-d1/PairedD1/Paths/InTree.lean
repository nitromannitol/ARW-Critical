import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements

/-!
The nodes `InTree n lev u m` of the bisection of `(0, n]`: their number at each depth, their
place in `(0, n]` and bounds for their lengths.
-/

namespace ArwHyper.Paths

/-- The nodes `(u, m)` at depth `lev`. -/
def Lib_InTree_nodes (n : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, n)}
  | lev + 1 => (Lib_InTree_nodes n lev).biUnion fun p =>
      if 2 ≤ p.2 then {(p.1, p.2 / 2), (p.1 + p.2 / 2, p.2 - p.2 / 2)} else ∅

lemma Lib_InTree_mem {n lev u m : ℕ} (h : InTree n lev u m) :
    (u, m) ∈ Lib_InTree_nodes n lev := by
  induction h with
  | root => simp [Lib_InTree_nodes]
  | left _ h2 ih =>
    rw [Lib_InTree_nodes, Finset.mem_biUnion]
    exact ⟨_, ih, by simp [h2]⟩
  | right _ h2 ih =>
    rw [Lib_InTree_nodes, Finset.mem_biUnion]
    exact ⟨_, ih, by simp [h2]⟩

lemma Lib_InTree_card (n lev : ℕ) : (Lib_InTree_nodes n lev).card ≤ 2 ^ lev := by
  induction lev with
  | zero => simp [Lib_InTree_nodes]
  | succ lev ih =>
    rw [Lib_InTree_nodes, pow_succ]
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 2 fun p _ => ?_).trans
      (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right 2 ih)
    split_ifs
    · exact Finset.card_le_two
    · simp

/-- A node lies in `(0, n]`. -/
lemma Lib_InTree_add_le {n lev u m : ℕ} (h : InTree n lev u m) : u + m ≤ n := by
  induction h <;> omega

/-- A node at depth `lev` has at least about `n / 2 ^ lev` sites. -/
lemma Lib_InTree_lower {n lev u m : ℕ} (h : InTree n lev u m) :
    n + 1 ≤ (m + 1) * 2 ^ lev := by
  induction h with
  | root => simp
  | @left lev u m _ _ ih =>
    calc n + 1 ≤ (m + 1) * 2 ^ lev := ih
      _ ≤ (2 * (m / 2 + 1)) * 2 ^ lev := Nat.mul_le_mul_right _ (by omega)
      _ = (m / 2 + 1) * 2 ^ (lev + 1) := by ring
  | @right lev u m _ _ ih =>
    calc n + 1 ≤ (m + 1) * 2 ^ lev := ih
      _ ≤ (2 * (m - m / 2 + 1)) * 2 ^ lev := Nat.mul_le_mul_right _ (by omega)
      _ = (m - m / 2 + 1) * 2 ^ (lev + 1) := by ring

/-- And at most about `n / 2 ^ lev` sites. -/
lemma Lib_InTree_upper {n lev u m : ℕ} (h : InTree n lev u m) :
    (m - 1) * 2 ^ lev ≤ n - 1 := by
  induction h with
  | root => simp
  | @left lev u m _ _ ih =>
    calc (m / 2 - 1) * 2 ^ (lev + 1) = (2 * (m / 2 - 1)) * 2 ^ lev := by ring
      _ ≤ (m - 1) * 2 ^ lev := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n - 1 := ih
  | @right lev u m _ _ ih =>
    calc (m - m / 2 - 1) * 2 ^ (lev + 1) = (2 * (m - m / 2 - 1)) * 2 ^ lev := by ring
      _ ≤ (m - 1) * 2 ^ lev := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n - 1 := ih

lemma Lib_InTree_depth {n lev u m : ℕ} (h : InTree n lev u m) (hn : 1 ≤ n) :
    2 ^ lev ≤ 2 * n := by
  cases h with
  | root => omega
  | @left lev u m h h2 =>
    have h1 : 1 * 2 ^ lev ≤ n - 1 :=
      (Nat.mul_le_mul_right _ (by omega : 1 ≤ m - 1)).trans (Lib_InTree_upper h)
    rw [pow_succ]
    omega
  | @right lev u m h h2 =>
    have h1 : 1 * 2 ^ lev ≤ n - 1 :=
      (Nat.mul_le_mul_right _ (by omega : 1 ≤ m - 1)).trans (Lib_InTree_upper h)
    rw [pow_succ]
    omega

end ArwHyper.Paths
