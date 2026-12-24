/-
The probabilities of the events on the positions of the release tree which the two facts on the
second release use (line 235): the step weights sum to one, `pathProb` is monotone and
subadditive, and visits, returns and pairs of addresses follow from the bounds on the positions.
-/
import LongRange.StageBReleaseSecond
import LongRange.Release.PathOneAsmPiece

namespace ArwLongrange
namespace StageB
namespace Release

open PathBound

theorem PathTotal_holds : PathTotal := by
  intro V _ _ _ P D h
  unfold pathW
  rw [← Fintype.prod_sum fun (_ : Fin (2 ^ D)) b => P 0 b]
  simp [h 0]

theorem PathUnion_holds : PathUnion := by
  intro V _ _ _ P D h0
  exact ⟨fun E F h => prob_mono h0 h, prob_or_le h0, prob_exists_le h0⟩

theorem PathMeanDiff_holds : PathMeanDiff := by
  intro V _ _ _ P D h0 f g M E h
  unfold pathProb
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Y _ => ?_)
  have hW : 0 ≤ pathW P D Y := Finset.prod_nonneg fun k _ => h0 _ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hW, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h Y) hW

namespace PathBound

variable {V : Type} [Fintype V] [AddCommGroup V] {P : V → V → ℝ} {D : ℕ}

/-- The union over the addresses above the truncation. -/
lemma prob_addr_le (h0 : ∀ x y, 0 ≤ P x y) (E : ℕ → (Fin (2 ^ D) → V) → Prop) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ k ∈ Finset.Ico 1 (2 ^ D), pathProb P D (E k) ≤ B) :
    pathProb P D (fun Y => ∃ k ∈ Finset.Ico 1 (2 ^ D), E k Y) ≤ 2 ^ D * B := by
  refine (prob_exists_le h0 _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hB
  exact_mod_cast (Nat.card_Ico _ _).le.trans (Nat.sub_le _ _)

end PathBound

theorem PathVisits_holds (hw : WalkFactsPiece) (hl : PathLawPiece) : PathVisits := by
  intro V _ _ _ P ε c h C hC D hD j hS
  obtain ⟨-, hone, -, -⟩ := hl hw
  obtain ⟨hS1, hS2, hS3⟩ := hS
  have hε : 0 ≤ ε := (h.nonneg j j).trans (h.le j j)
  have hB1 : 0 ≤ C * ε := mul_nonneg hC.le hε
  have hB2 : 0 ≤ C * ε ^ 2 := mul_nonneg hC.le (sq_nonneg ε)
  have hD2 : 1 < 2 ^ D := Nat.one_lt_two_pow (by omega)
  have h1 : ∀ a : V, pathProb P D (fun Y => posY D j Y 1 = a) = P j a := fun a => by
    rw [hone V P ε c h D j 1 hD2 a, Nat.size_one, walkPow_one]
  refine ⟨h1, fun y => ?_, ?_, fun v => ?_, fun a b => ?_⟩
  · exact prob_addr_le h.nonneg _ hB1 fun k hk => (hS1 k hk y).1
  · refine prob_addr_le h.nonneg _ hB2 fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · rw [h1, h.diag]
      exact hB2
    · exact hS2 k (Finset.mem_Ico.2 ⟨hk2, hk.2⟩) j
  · refine (prob_mono h.nonneg (F := fun Y => ∃ k ∈ Finset.Ico 1 (2 ^ D),
      posY D j Y k = v ∧ posY D j Y 1 ≠ v) fun Y hY => ?_).trans
        (prob_addr_le h.nonneg _ hB2 fun k hk => ?_)
    · obtain ⟨⟨k, hk, hkv⟩, h1v⟩ := hY
      exact ⟨k, hk, hkv, h1v⟩
    rw [Finset.mem_Ico] at hk
    rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · rw [prob_congr (F := fun _ => False) fun Y => ⟨fun a => a.2 a.1, False.elim⟩, prob_false]
      exact hB2
    · exact (prob_mono h.nonneg fun Y a => a.1).trans
        (hS2 k (Finset.mem_Ico.2 ⟨hk2, hk.2⟩) v)
  · have h4 : (4 : ℝ) ^ D * (C * ε ^ 2) = 2 ^ D * (2 ^ D * (C * ε ^ 2)) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
    rw [h4]
    refine prob_addr_le h.nonneg _ (mul_nonneg (by positivity) hB2) fun k hk => ?_
    refine prob_addr_le h.nonneg _ hB2 fun l hl1 => ?_
    by_cases hkl : k = l
    · rw [prob_congr (F := fun _ => False) fun Y => ⟨fun a => a.1 hkl, False.elim⟩, prob_false]
      exact hB2
    · exact (prob_mono h.nonneg fun Y a => a.2).trans (hS3 k hk l hl1 hkl a b)

theorem SecondPathPiece_holds : SecondPathPiece := fun hw hl =>
  ⟨PathTotal_holds, PathUnion_holds, PathMeanDiff_holds, PathVisits_holds hw hl⟩

end Release
end StageB
end ArwLongrange
