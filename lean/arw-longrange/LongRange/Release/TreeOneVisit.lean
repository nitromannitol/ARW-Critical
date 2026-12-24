/-
A site to which exactly one address of a block delivers: the mean of its centred bit at the end is
`s - r` with the probability that the address is occupied, and the old centred bit otherwise.
-/
import LongRange.Release.TreeCalcPiece

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type}

/-- The indicator that address `k` is occupied. -/
def occInd (k : ℕ) (σ : TrSt V) : ℝ := if k ∈ σ.occ then 1 else 0

/-- One visit to a site which is not held. -/
def TreeOneVisit : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (H : Finset V) (X : ℕ → V) (y : V),
    y ∉ H → ∀ (n k k₀ : ℕ) (σ : TrSt V), k₀ ∈ Finset.Ico k (k + n) → X k₀ = y →
    (∀ l ∈ Finset.Ico k (k + n), l ≠ k₀ → X l ≠ y) →
    treeRun s p r H X (fun τ => (if τ.bit y then (1 : ℝ) else 0) - r) n k σ =
      (s - r) * treeRun s p r H X (occInd k₀) (k₀ - k) k σ +
        ((if σ.bit y then (1 : ℝ) else 0) - r) *
          (1 - treeRun s p r H X (occInd k₀) (k₀ - k) k σ)

/-- The centred bit of a site to which no address of the block delivers is kept. -/
lemma treeRun_bit_of_avoid [Fintype V] [DecidableEq V] (s p r : ℝ) (H : Finset V) (X : ℕ → V) (y : V) (n k : ℕ)
    (σ : TrSt V) (h : ∀ l ∈ Finset.Ico k (k + n), X l ≠ y) :
    treeRun s p r H X (fun τ => (if τ.bit y then (1 : ℝ) else 0) - r) n k σ =
      (if σ.bit y then (1 : ℝ) else 0) - r := by
  have := treeFactor V s p r H X y (fun b _ => (if b then (1 : ℝ) else 0) - r) (fun _ => 1) n k σ h
  simpa only [mul_one, treeConst V s p r H X 1 n k σ] using this

/-- The delivery to `y` itself draws a new bit with density `s`. -/
lemma trStep_newBit [DecidableEq V] (s p r : ℝ) (H : Finset V) (y : V) (hy : y ∉ H) (k : ℕ) (σ : TrSt V) :
    trStep s p r H y k (fun τ => (if τ.bit y then (1 : ℝ) else 0) - r) σ = s - r := by
  have h : ∀ b c r₁ r₂, (trNext H y k b c r₁ r₂ σ).bit y = b := fun b c r₁ r₂ => by
    simp only [trNext, ite_eq_right hy, Function.update_self]
  simp only [trStep, h, Fintype.sum_bool, bw, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem TreeOneVisit_holds : TreeOneVisit := by
  intro V _ _ s p r H X y hy n k k₀ σ hk hXk hX
  rw [Finset.mem_Ico] at hk
  obtain ⟨a, rfl⟩ : ∃ a, k₀ = k + a := ⟨k₀ - k, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + (b + 1) := ⟨n - a - 1, by omega⟩
  rw [Nat.add_sub_cancel_left]
  set g : TrSt V → ℝ := fun τ => (if τ.bit y then (1 : ℝ) else 0) - r with hg
  set c : ℝ := (if σ.bit y then (1 : ℝ) else 0) - r with hc
  -- after the visit nothing reaches `y`
  have hafter : treeRun s p r H X g b (k + a + 1) = g := by
    funext τ
    refine treeRun_bit_of_avoid s p r H X y b (k + a + 1) τ fun l hl => ?_
    rw [Finset.mem_Ico] at hl
    exact hX l (Finset.mem_Ico.2 ⟨by omega, by omega⟩) (by omega)
  -- the run from the visiting address on
  have hat : treeRun s p r H X g (b + 1) (k + a) = fun τ =>
      (s - r) * occInd (k + a) τ + 1 * (g τ * (1 - occInd (k + a) τ)) := by
    funext τ
    by_cases h : k + a ∈ τ.occ
    · simp only [treeRun, ite_eq_left h, hXk, hafter, occInd]
      rw [hg, trStep_newBit s p r H y hy]
      ring
    · simp only [treeRun, ite_eq_right h, hafter, occInd]
      ring
  -- before the visit nothing reaches `y`
  have hbefore : ∀ l ∈ Finset.Ico k (k + a), X l ≠ y := fun l hl => by
    rw [Finset.mem_Ico] at hl
    exact hX l (Finset.mem_Ico.2 ⟨by omega, by omega⟩) (by omega)
  have hfac : treeRun s p r H X (fun τ => g τ * (1 - occInd (k + a) τ)) a k σ =
      c * treeRun s p r H X (fun τ => 1 - occInd (k + a) τ) a k σ :=
    treeFactor V s p r H X y (fun b _ => (if b then (1 : ℝ) else 0) - r) _ a k σ hbefore
  have hsub : treeRun s p r H X (fun τ => 1 - occInd (k + a) τ) a k σ =
      1 - treeRun s p r H X (occInd (k + a)) a k σ := by
    have := treeLin V s p r H X 1 (-1) (fun _ => 1) (occInd (k + a)) a k σ
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, treeConst V s p r H X 1 a k σ] at this
    exact this
  rw [treeComp V s p r H X g a (b + 1) k σ, hat,
    treeLin V s p r H X (s - r) 1 (occInd (k + a)) (fun τ => g τ * (1 - occInd (k + a) τ)) a k σ,
    hfac, hsub, one_mul]

end Release
end StageB
end ArwLongrange
