/-
A late hit has probability `O(ε^3)` (line 229): two two-step returns cost the sum of the cubes of
one step, and every return of length at least three costs `c ε^3`. The union bounds for `pathProb`
are here as well.
-/
import LongRange.Release.WalkFactsPiece

namespace ArwLongrange
namespace StageB
namespace Release

namespace PathBound

variable {V : Type} [Fintype V] [AddCommGroup V] {P : V → V → ℝ} {D : ℕ}

lemma prob_congr {E F : (Fin (2 ^ D) → V) → Prop} (h : ∀ Y, E Y ↔ F Y) :
    pathProb P D E = pathProb P D F := by
  rw [show E = F from funext fun Y => propext (h Y)]

lemma prob_false : pathProb P D (fun _ => False) = 0 := by
  simp [pathProb]

lemma prob_mono (h0 : ∀ x y, 0 ≤ P x y) {E F : (Fin (2 ^ D) → V) → Prop}
    (h : ∀ Y, E Y → F Y) : pathProb P D E ≤ pathProb P D F := by
  unfold pathProb
  refine Finset.sum_le_sum fun Y _ =>
    mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => h0 _ _)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h Y h1) h2
  · exact zero_le_one
  · exact le_rfl

lemma prob_or_le (h0 : ∀ x y, 0 ≤ P x y) (E F : (Fin (2 ^ D) → V) → Prop) :
    pathProb P D (fun Y => E Y ∨ F Y) ≤ pathProb P D E + pathProb P D F := by
  unfold pathProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => h0 _ _)
  by_cases hE : E Y <;> by_cases hF : F Y <;> simp [hE, hF]

lemma prob_exists_le (h0 : ∀ x y, 0 ≤ P x y) (s : Finset ℕ)
    (E : ℕ → (Fin (2 ^ D) → V) → Prop) :
    pathProb P D (fun Y => ∃ k ∈ s, E k Y) ≤ ∑ k ∈ s, pathProb P D (E k) := by
  induction s using Finset.induction_on with
  | empty => simp [prob_false]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (le_of_eq (prob_congr (F := fun Y => E a Y ∨ ∃ k ∈ s, E k Y)
      fun Y => by simp)) ?_
    exact (prob_or_le h0 _ _).trans (add_le_add le_rfl ih)

omit [AddCommGroup V] in
/-- The sum of the cubes of one step. -/
lemma sum_cube_le (h0 : ∀ x y, 0 ≤ P x y) {ε M : ℝ} (hε : ∀ x y, P x y ≤ ε) (v : V)
    (h2 : ∑ a, P v a ^ 2 ≤ M) : ∑ a, P v a ^ 3 ≤ ε * M := by
  calc ∑ a, P v a ^ 3 ≤ ∑ a, ε * P v a ^ 2 := Finset.sum_le_sum fun a _ => by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (hε v a) (sq_nonneg _)
    _ ≤ ε * M := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h2 ((h0 v v).trans (hε v v))

end PathBound

open PathBound

theorem PathOneAsmPiece_holds : PathOneAsmPiece := by
  intro hw hl q hq c hc
  obtain ⟨-, hone, -, hsib⟩ := hl hw
  refine ⟨2 * c + (2 ^ (2 * q) : ℕ) * c, by positivity, ?_⟩
  intro V _ _ _ P ε h h3 v
  have hN : 4 < 2 ^ (2 * q) :=
    lt_of_lt_of_le (by norm_num : 4 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hε : 0 ≤ ε := (h.nonneg v v).trans (h.le v v)
  have hA : pathProb P (2 * q)
      (fun Y => posY (2 * q) v Y 2 = v ∧ posY (2 * q) v Y 3 = v) ≤ 2 * c * ε ^ 3 := by
    have e := hsib V P ε c h (2 * q) v 2 le_rfl (by omega) v
    have h2 : Nat.size 2 = 2 := le_antisymm (Nat.size_le.2 (by norm_num))
      (Nat.lt_size.2 (by norm_num))
    rw [h2, Nat.sub_self, walkPow_zero, ite_eq_left rfl, mul_one] at e
    rw [prob_congr (F := fun Y => (posY (2 * q) v Y 2 = v ∧ posY (2 * q) v Y 3 = v) ∧
      posY (2 * q) v Y 2 = v) (fun Y => ⟨fun a => ⟨a, a.1⟩, And.left⟩), e]
    exact (sum_cube_le h.nonneg h.le v (hw.2.2.2.2.2 V P ε c h hc v)).trans_eq (by ring)
  have hB : ∀ k ∈ Finset.Ico 4 (2 ^ (2 * q)),
      pathProb P (2 * q) (fun Y => posY (2 * q) v Y k = v) ≤ c * ε ^ 3 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [hone V P ε c h (2 * q) v k hk.2 v]
    exact hw.2.2.2.1 V P ε c h h3 _ (Nat.lt_size.2 hk.1) v v
  have hcard : ((Finset.Ico 4 (2 ^ (2 * q))).card : ℝ) ≤ (2 ^ (2 * q) : ℕ) := by
    exact_mod_cast (Nat.card_Ico _ _).le.trans (Nat.sub_le _ _)
  have hsum : ∑ k ∈ Finset.Ico 4 (2 ^ (2 * q)),
      pathProb P (2 * q) (fun Y => posY (2 * q) v Y k = v) ≤ (2 ^ (2 * q) : ℕ) * (c * ε ^ 3) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hB).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (by linarith) (pow_nonneg hε 3))
  unfold LateHit
  refine (prob_or_le h.nonneg _ _).trans ?_
  refine (add_le_add hA ((prob_exists_le h.nonneg _ _).trans hsum)).trans_eq (by ring)

end Release
end StageB
end ArwLongrange
