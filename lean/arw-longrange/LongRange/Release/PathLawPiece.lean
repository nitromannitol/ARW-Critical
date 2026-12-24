/-
The law of the positions of the addresses of the release tree (lines 225-229), second part: two
addresses, and the two children of address one. `PathLawPiece` of `StageBReleaseWalk`.
-/
import LongRange.Release.PathLawStep

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwLongrange
namespace StageB
namespace Release
namespace PathLaw

noncomputable section

private lemma path_two_lt (hB : WalkBasic) {V : Type} [Fintype V] [DecidableEq V]
    [AddCommGroup V] {P : V → V → ℝ} {ε c : ℝ} (hK : Kernel P ε c) (D : ℕ) (v : V) (l : ℕ) :
    ∀ k, k < l → l < 2 ^ D → ∃ m a b : ℕ, m + a = Nat.size k ∧ m + b = Nat.size l ∧ 1 ≤ b ∧
      ∀ x y : V, pathProb P D (fun Y => posY D v Y k = x ∧ posY D v Y l = y) =
        ∑ z, walkPow P m v z * walkPow P a z x * walkPow P b z y := by
  obtain ⟨-, -, -, hcomp, hone⟩ := hB V P ε c hK
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro k hkl hl
    have hl1 : 1 ≤ l := by omega
    have hstep : ∀ x y : V, pathProb P D (fun Y => posY D v Y k = x ∧ posY D v Y l = y) =
        ∑ t, pathProb P D (fun Y => posY D v Y k = x ∧ posY D v Y (l / 2) = t) * P t y := by
      intro x y
      refine path_step V P ε c hK D v l hl1 hl (fun Y => posY D v Y k = x) ?_ y
      intro Y Y' h
      rw [posY_congr v Y Y' k (fun i hi => h i (by omega))]
    by_cases hhalf : k = l / 2
    · refine ⟨Nat.size k, 0, 1, rfl, by rw [size_half hl1, hhalf], le_rfl, fun x y => ?_⟩
      have hk2 : ∀ t : V, pathProb P D (fun Y => posY D v Y k = x ∧ posY D v Y (l / 2) = t) =
          if x = t then walkPow P (Nat.size k) v x else 0 := by
        intro t
        rw [← hhalf]
        split_ifs with hxt
        · subst hxt
          rw [pathProb_congr P D (fun Y => and_self_iff)]
          exact path_one hB V P ε c hK D v k (by omega) x
        · exact pathProb_false P D fun Y h => hxt (h.1.symm.trans h.2)
      rw [hstep]
      simp only [hk2, walk_zero, hone, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hpair : ∃ m a b : ℕ, m + a = Nat.size k ∧ m + b = Nat.size (l / 2) ∧
          ∀ x t : V, pathProb P D (fun Y => posY D v Y k = x ∧ posY D v Y (l / 2) = t) =
            ∑ z, walkPow P m v z * walkPow P a z x * walkPow P b z t := by
        rcases lt_or_gt_of_ne hhalf with h | h
        · obtain ⟨m, a, b, h1, h2, -, h3⟩ := ih (l / 2) (by omega) k h (by omega)
          exact ⟨m, a, b, h1, h2, h3⟩
        · obtain ⟨m, a, b, h1, h2, -, h3⟩ := ih k hkl (l / 2) h (by omega)
          refine ⟨m, b, a, h2, h1, fun x t => ?_⟩
          rw [pathProb_congr P D (fun Y => and_comm), h3]
          exact Finset.sum_congr rfl fun z _ => by ring
      obtain ⟨m, a, b, h1, h2, h3⟩ := hpair
      refine ⟨m, a, b + 1, h1, by rw [size_half hl1]; omega, by omega, fun x y => ?_⟩
      rw [hstep]
      simp only [h3, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← hcomp b 1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [hone]; ring

private lemma path_two (hB : WalkBasic) : PathLawTwo := by
  intro V _ _ _ P ε c hK D v k l hk hl hkl
  rcases lt_or_gt_of_ne hkl with h | h
  · obtain ⟨m, a, b, h1, h2, h3, h4⟩ := path_two_lt hB hK D v l k h hl
    exact ⟨m, a, b, h1, h2, by omega, h4⟩
  · obtain ⟨m, a, b, h1, h2, h3, h4⟩ := path_two_lt hB hK D v k l h hk
    refine ⟨m, b, a, h2, h1, by omega, fun x y => ?_⟩
    rw [pathProb_congr P D (fun Y => and_comm), h4]
    exact Finset.sum_congr rfl fun z _ => by ring

private lemma path_siblings (hB : WalkBasic) : PathSiblings := by
  intro V _ _ _ P ε c hK D v l
  obtain ⟨-, -, hsymm, hcomp, hone⟩ := hB V P ε c hK
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl2 hl w
    have h4 : 3 < 2 ^ D := by
      have : 1 < D := by
        by_contra h
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : D ≤ 1)
        omega
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 2 ≤ D)
      omega
    have hPs : ∀ x y : V, P x y = P y x := fun x y => by
      rw [← hone x y, hsymm, hone]
    have hbase : pathProb P D (fun Y => posY D v Y 2 = v ∧ posY D v Y 3 = v) =
        ∑ a, P v a ^ 3 := by
      have h3 := path_step V P ε c hK D v 3 (by norm_num) h4 (fun Y => posY D v Y 2 = v)
        (fun Y Y' h => by rw [posY_congr v Y Y' 2 (fun i hi => h i (by omega))]) v
      rw [h3]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h2 := path_step V P ε c hK D v 2 (by norm_num) (by omega) (fun Y => posY D v Y 1 = z)
        (fun Y Y' h => by rw [posY_congr v Y Y' 1 (fun i hi => h i (by omega))]) v
      have h1 : pathProb P D (fun Y => posY D v Y 1 = z ∧ posY D v Y 1 = z) = P v z := by
        rw [pathProb_congr P D (fun Y => and_self_iff),
          path_one hB V P ε c hK D v 1 (by omega) z, Nat.size_one, hone]
      have h21 : pathProb P D (fun Y => posY D v Y 1 = z ∧ posY D v Y 2 = v) =
          P v z * P z v := by
        rw [h2, show (2 : ℕ) / 2 = 1 from rfl, Finset.sum_eq_single z, h1]
        · intro t _ ht
          rw [pathProb_false P D fun Y h => ht (h.2.symm.trans h.1), zero_mul]
        · exact fun h => absurd (Finset.mem_univ z) h
      rw [show (3 : ℕ) / 2 = 1 from rfl, pathProb_congr P D (fun Y => and_comm), h21, hPs z v]
      ring
    rcases Nat.lt_or_ge l 4 with hsmall | hbig
    · have hsize : Nat.size l - 2 = 0 := by
        have : Nat.size l ≤ 2 := Nat.size_le.2 (by omega)
        omega
      rw [hsize, walk_zero]
      split_ifs with hvw
      · subst hvw
        rw [mul_one, ← hbase]
        refine pathProb_congr P D fun Y => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
        · exact h.1
        · exact h.2
      · rw [mul_zero]
        refine pathProb_false P D fun Y => ?_
        rintro ⟨h, hw⟩
        obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
        · exact hvw (h.1.symm.trans hw)
        · exact hvw (h.2.symm.trans hw)
    · have hstep := path_step V P ε c hK D v l (by omega) hl
        (fun Y => posY D v Y 2 = v ∧ posY D v Y 3 = v)
        (fun Y Y' h => by
          rw [posY_congr v Y Y' 2 (fun i hi => h i (by omega)),
            posY_congr v Y Y' 3 (fun i hi => h i (by omega))]) w
      have hs : Nat.size l - 2 = (Nat.size (l / 2) - 2) + 1 := by
        have h2 : 1 < Nat.size (l / 2) := Nat.lt_size.2 (by omega)
        rw [size_half (by omega : 1 ≤ l)]
        omega
      rw [hstep, hs, ← hcomp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [ih (l / 2) (by omega) (by omega) (by omega) z, hone, mul_assoc]

end

end PathLaw

/-- **The law of the positions** (lines 225-229). -/
theorem PathLawPiece_holds : PathLawPiece := fun hW =>
  ⟨PathLaw.path_step, PathLaw.path_one hW.1, PathLaw.path_two hW.1, PathLaw.path_siblings hW.1⟩

end Release
end StageB
end ArwLongrange
