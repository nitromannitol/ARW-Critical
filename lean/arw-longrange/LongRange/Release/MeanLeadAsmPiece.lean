/-
The mean over the steps of the coefficients of the leading value of the first release is `eq:first`
(lines 224-228): `MeanLeadAsmPiece` of `StageBReleaseWalk`. The leading value is a constant plus a
multiple of one centred bit; the probabilities of the two returns at depth two come from the law of
the positions.
-/
import LongRange.StageBReleaseWalk

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

section MeanLead

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The coefficients of the leading value along given positions. -/
private lemma cf_mPath (hM : CubeMonoPiece) (s p r : ℝ) (X : ℕ → V) (v : V) (B : Finset V) :
    cf (fun _ => r) (mPath s p r X v) B =
      (if B = ∅ then s - r + s * (1 - s) * p ^ 2 *
        ((if X 2 = v then 1 - s + s * r else 0) + (if X 3 = v then (1 - s) * r else 0)) else 0) +
      (if B = {X 1} then s * (1 - s) * p ^ 2 *
        ((if X 2 = v then s else 0) + (if X 3 = v then 1 - s else 0)) else 0) := by
  set a0 : ℝ := s - r + s * (1 - s) * p ^ 2 *
    ((if X 2 = v then 1 - s + s * r else 0) + (if X 3 = v then (1 - s) * r else 0)) with ha0
  set a1 : ℝ := s * (1 - s) * p ^ 2 *
    ((if X 2 = v then s else 0) + (if X 3 = v then 1 - s else 0)) with ha1
  have h0 : cf (fun _ => r) (fun _ : V → Bool => a0) B = if B = ∅ then a0 else 0 := by
    have h := hM V (fun _ => r) a0 ∅ ∅ (by simp) (by simp) B
    simpa only [Finset.prod_empty, mul_one, Finset.empty_union] using h
  have h1 : cf (fun _ => r) (fun x : V → Bool => a1 * ((if x (X 1) then (1 : ℝ) else 0) - r)) B =
      if B = {X 1} then a1 else 0 := by
    have h := hM V (fun _ => r) a1 ∅ {X 1} (by simp) (by simp) B
    simpa only [Finset.prod_empty, Finset.prod_singleton, mul_one, Finset.empty_union] using h
  have hm : mPath s p r X v =
      fun x => a0 + a1 * ((if x (X 1) then (1 : ℝ) else 0) - r) := by
    funext x
    simp only [mPath, ha0, ha1]
    split_ifs <;> ring
  have hadd : ∀ f g : (V → Bool) → ℝ, cf (fun _ => r) (fun x => f x + g x) B =
      cf (fun _ => r) f B + cf (fun _ => r) g B := by
    intro f g
    simp only [cf, add_mul, Finset.sum_add_distrib]
  rw [hm, hadd (fun _ => a0), h0, h1]

end MeanLead

/-- **The mean of the leading value** (lines 224-228). -/
theorem MeanLeadAsmPiece_holds : MeanLeadAsmPiece := by
  classical
  intro hW hL hM V _ _ _ P ε c s p r D hK hD v B
  obtain ⟨-, -, -, hcomp, hone⟩ := hW.1 V P ε c hK
  obtain ⟨hstep, hlaw, -, -⟩ := hL hW
  have h4 : 4 ≤ 2 ^ D := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hD)
  have hPs : ∀ x y : V, P x y = P y x := fun x y => by
    rw [← hone x y, ← hone y x]
    exact (hW.1 V P ε c hK).2.2.1 1 x y
  have hmass : ∑ Y : Fin (2 ^ D) → V, pathW P D Y = 1 := by
    unfold pathW
    rw [← Fintype.prod_sum (fun (_ : Fin (2 ^ D)) a => P 0 a)]
    simp [hK.sum 0]
  have hprob : ∀ (E : (Fin (2 ^ D) → V) → Prop) [DecidablePred E],
      pathProb P D E = ∑ Y, pathW P D Y * if E Y then 1 else 0 := by
    intro E _
    unfold pathProb
    exact Finset.sum_congr rfl fun Y _ => by split_ifs <;> rfl
  have hX1 : ∀ Y : Fin (2 ^ D) → V, posY D v Y 1 = v + Y ⟨1, by omega⟩ := fun Y => by
    have h1 : 1 < 2 ^ D := by omega
    unfold posY
    rw [heapPos.eq_2, show (0 + 1) / 2 = 0 from rfl, heapPos.eq_1]
    simp only [zero_add, dite_eq_left h1]
  have hq : ∀ k, k = 2 ∨ k = 3 →
      pathProb P D (fun Y => posY D v Y k = v) = ∑ i, P v i ^ 2 := by
    intro k hk
    have hsize : Nat.size k = 2 :=
      le_antisymm (Nat.size_le.2 (by rcases hk with rfl | rfl <;> norm_num))
        (Nat.lt_size.2 (by rcases hk with rfl | rfl <;> norm_num))
    rw [hlaw V P ε c hK D v k (by omega) v, hsize, ← hcomp 1 1 v v]
    exact Finset.sum_congr rfl fun z _ => by rw [hone, hone, hPs z v, sq]
  have hqi : ∀ k, k = 2 ∨ k = 3 → ∀ i,
      pathProb P D (fun Y => posY D v Y 1 = i ∧ posY D v Y k = v) = P v i ^ 2 := by
    intro k hk i
    have hE : ∀ Y Y' : Fin (2 ^ D) → V, (∀ j : Fin (2 ^ D), (j : ℕ) < k → Y j = Y' j) →
        (posY D v Y 1 = i ↔ posY D v Y' 1 = i) := fun Y Y' h => by
      rw [hX1, hX1, h ⟨1, by omega⟩ (show 1 < k by omega)]
    rw [hstep V P ε c hK D v k (by omega) (by omega) (fun Y => posY D v Y 1 = i) hE v,
      show k / 2 = 1 by omega, Finset.sum_eq_single i]
    · have h1 : pathProb P D (fun Y => posY D v Y 1 = i ∧ posY D v Y 1 = i) = P v i := by
        have he : (fun Y : Fin (2 ^ D) → V => posY D v Y 1 = i ∧ posY D v Y 1 = i) =
            fun Y => posY D v Y 1 = i := funext fun Y => propext and_self_iff
        rw [he, hlaw V P ε c hK D v 1 (by omega) i, Nat.size_one, hone]
      rw [h1, hPs i v, sq]
    · intro z _ hz
      have h0 : pathProb P D (fun Y => posY D v Y 1 = i ∧ posY D v Y 1 = z) = 0 := by
        rw [hprob]
        refine Finset.sum_eq_zero fun Y _ => ?_
        rw [ite_eq_right (fun h => hz (h.2.symm.trans h.1)), mul_zero]
      rw [h0, zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h
  simp only [cf_mPath hM, mul_add (pathW P D _), Finset.sum_add_distrib]
  unfold lead
  congr 1
  · split_ifs with hB
    · have h2 := hq 2 (Or.inl rfl)
      have h3 := hq 3 (Or.inr rfl)
      rw [hprob] at h2 h3
      have hsum : ∑ Y : Fin (2 ^ D) → V, pathW P D Y * (s - r + s * (1 - s) * p ^ 2 *
            ((if posY D v Y 2 = v then 1 - s + s * r else 0) +
              (if posY D v Y 3 = v then (1 - s) * r else 0))) =
          (s - r) * (∑ Y : Fin (2 ^ D) → V, pathW P D Y) +
            s * (1 - s) * p ^ 2 * (1 - s + s * r) *
              (∑ Y : Fin (2 ^ D) → V, pathW P D Y * if posY D v Y 2 = v then 1 else 0) +
            s * (1 - s) * p ^ 2 * ((1 - s) * r) *
              (∑ Y : Fin (2 ^ D) → V, pathW P D Y * if posY D v Y 3 = v then 1 else 0) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun Y _ => by split_ifs <;> ring
      rw [hsum, hmass, h2, h3]
      ring
    · simp
  · have hsplit : ∀ (Y : Fin (2 ^ D) → V) (a : ℝ),
        pathW P D Y * (if B = {posY D v Y 1} then a else 0) =
          ∑ i, if B = {i} then pathW P D Y * (if posY D v Y 1 = i then a else 0) else 0 := by
      intro Y a
      rw [Finset.sum_eq_single (posY D v Y 1)]
      · split_ifs <;> simp_all
      · intro i _ hi
        rw [ite_eq_right (Ne.symm hi), mul_zero, ite_self]
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hB
    · have h2 := hqi 2 (Or.inl rfl) i
      have h3 := hqi 3 (Or.inr rfl) i
      rw [hprob] at h2 h3
      have hsum : ∑ Y : Fin (2 ^ D) → V, pathW P D Y * (if posY D v Y 1 = i then
            s * (1 - s) * p ^ 2 * ((if posY D v Y 2 = v then s else 0) +
              (if posY D v Y 3 = v then 1 - s else 0)) else 0) =
          s * (1 - s) * p ^ 2 * s * (∑ Y : Fin (2 ^ D) → V,
              pathW P D Y * if posY D v Y 1 = i ∧ posY D v Y 2 = v then 1 else 0) +
            s * (1 - s) * p ^ 2 * (1 - s) * (∑ Y : Fin (2 ^ D) → V,
              pathW P D Y * if posY D v Y 1 = i ∧ posY D v Y 3 = v then 1 else 0) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Y _ => ?_
        by_cases h1 : posY D v Y 1 = i
        · simp only [h1, true_and, ite_true]
          split_ifs <;> ring
        · simp [h1]
      rw [hsum, h2, h3]
      ring
    · exact Finset.sum_const_zero

end

end Release
end StageB
end ArwLongrange
