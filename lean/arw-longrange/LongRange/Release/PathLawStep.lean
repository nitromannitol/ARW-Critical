/-
The law of the positions of the addresses of the release tree (lines 225-229), first part: the step
of one address is drawn again, independently of everything which reads the steps of earlier
addresses; this gives the law of one step of the tree and the law of one address.
-/
import LongRange.StageBReleaseWalk

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwLongrange
namespace StageB
namespace Release
namespace PathLaw

noncomputable section

section Coord

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One coordinate of a product of laws can be drawn again. -/
lemma sum_coord {n : ℕ} (w : V → ℝ) (hw : ∑ a, w a = 1) (i : Fin n)
    (F : (Fin n → V) → V → ℝ) (hF : ∀ Y a b, F (Function.update Y i a) b = F Y b) :
    ∑ Y : Fin n → V, (∏ k, w (Y k)) * F Y (Y i) =
      ∑ Y : Fin n → V, (∏ k, w (Y k)) * ∑ a, w a * F Y a := by
  have _ := ‹DecidableEq V›
  have hinv : Function.Involutive
      (fun q : (Fin n → V) × V => (Function.update q.1 i q.2, q.1 i)) := by
    rintro ⟨Y, a⟩
    simp
  have hprod : ∀ (Y : Fin n → V) (a : V),
      (∏ k, w (Function.update Y i a k)) * w (Y i) = (∏ k, w (Y k)) * w a := by
    intro Y a
    rw [← Finset.mul_prod_erase Finset.univ (fun k => w (Function.update Y i a k))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k => w (Y k)) (Finset.mem_univ i),
      Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)],
      Function.update_self]
    ring
  have h1 : ∑ Y : Fin n → V, (∏ k, w (Y k)) * F Y (Y i) =
      ∑ q : (Fin n → V) × V, (∏ k, w (q.1 k)) * w q.2 * F q.1 (q.1 i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hw, mul_one]
  have h2 : ∑ Y : Fin n → V, (∏ k, w (Y k)) * ∑ a, w a * F Y a =
      ∑ q : (Fin n → V) × V, (∏ k, w (q.1 k)) * w q.2 * F q.1 q.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2]
  refine Fintype.sum_equiv (hinv.toPerm _) _ _ fun q => ?_
  simp only [Function.Involutive.coe_toPerm]
  rw [hprod, hF]

/-- The number of binary digits drops by one upon halving. -/
lemma size_half {k : ℕ} (hk : 1 ≤ k) : Nat.size k = Nat.size (k / 2) + 1 := by
  have hbit := Nat.bit_testBit_zero_shiftRight_one k
  rw [Nat.shiftRight_one] at hbit
  conv_lhs => rw [← hbit]
  rw [Nat.size_bit (by rw [hbit]; omega)]

end Coord

section Path

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

lemma posY_zero (D : ℕ) (v : V) (Y : Fin (2 ^ D) → V) : posY D v Y 0 = v := by
  have _ := ‹Fintype V›
  have _ := ‹DecidableEq V›
  rw [posY, heapPos.eq_1]

lemma posY_step {D k : ℕ} (v : V) (Y : Fin (2 ^ D) → V) (hk : 1 ≤ k) (hk' : k < 2 ^ D) :
    posY D v Y k = posY D v Y (k / 2) + Y ⟨k, hk'⟩ := by
  have _ := ‹Fintype V›
  have _ := ‹DecidableEq V›
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold posY
  rw [heapPos.eq_2]
  simp only [dite_eq_left hk']

/-- The position of an address reads the steps up to it only. -/
lemma posY_congr {D : ℕ} (v : V) (Y Y' : Fin (2 ^ D) → V) (m : ℕ)
    (h : ∀ i : Fin (2 ^ D), (i : ℕ) ≤ m → Y i = Y' i) : posY D v Y m = posY D v Y' m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [posY_zero, posY_zero]
    | succ m =>
      have hhalf : posY D v Y ((m + 1) / 2) = posY D v Y' ((m + 1) / 2) :=
        ih _ (by omega) (fun i hi => h i (by omega))
      unfold posY at hhalf ⊢
      rw [heapPos.eq_2, heapPos.eq_2, hhalf]
      by_cases hm : m + 1 < 2 ^ D
      · simp only [dite_eq_left hm]
        rw [h ⟨m + 1, hm⟩ le_rfl]
      · simp only [dite_eq_right hm]

lemma pathProb_congr (P : V → V → ℝ) (D : ℕ) {E E' : (Fin (2 ^ D) → V) → Prop}
    (h : ∀ Y, E Y ↔ E' Y) : pathProb P D E = pathProb P D E' :=
  have _ := ‹DecidableEq V›
  congrArg (pathProb P D) (funext fun Y => propext (h Y))

lemma pathProb_false (P : V → V → ℝ) (D : ℕ) {E : (Fin (2 ^ D) → V) → Prop}
    (h : ∀ Y, ¬E Y) : pathProb P D E = 0 :=
  have _ := ‹DecidableEq V›
  Finset.sum_eq_zero fun Y _ => by rw [ite_eq_right (h Y), mul_zero]

lemma walk_zero (P : V → V → ℝ) (x y : V) : walkPow P 0 x y = if x = y then 1 else 0 := by
  have _ := ‹AddCommGroup V›
  simp [walkPow, Matrix.one_apply]

lemma path_step : PathStepLaw := by
  intro V _ _ _ P ε c hK D v l hl hlD E hE y
  set i : Fin (2 ^ D) := ⟨l, hlD⟩ with hi
  set F : (Fin (2 ^ D) → V) → V → ℝ :=
    fun Y b => if E Y ∧ posY D v Y (l / 2) + b = y then 1 else 0 with hFdef
  have hshift : ∀ z, P 0 (y - z) = P z y := fun z => by
    have h := hK.shift 0 (y - z) z
    rw [zero_add, sub_add_cancel] at h
    exact h.symm
  have hF : ∀ Y a b, F (Function.update Y i a) b = F Y b := by
    intro Y a b
    have hne : ∀ j : Fin (2 ^ D), (j : ℕ) < l → Function.update Y i a j = Y j := fun j hj =>
      Function.update_of_ne (fun h => by
        rw [h, hi] at hj
        exact lt_irrefl _ hj) _ _
    have h1 : E (Function.update Y i a) ↔ E Y := hE _ _ hne
    have h2 : posY D v (Function.update Y i a) (l / 2) = posY D v Y (l / 2) :=
      posY_congr v _ _ _ (fun j hj => hne j (by omega))
    simp only [hFdef, h1, h2]
  have hL : pathProb P D (fun Y => E Y ∧ posY D v Y l = y) =
      ∑ Y : Fin (2 ^ D) → V, (∏ k, P 0 (Y k)) * F Y (Y i) := by
    unfold pathProb pathW
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [hFdef, posY_step v Y hl hlD, hi]
  have hR : ∑ z, pathProb P D (fun Y => E Y ∧ posY D v Y (l / 2) = z) * P z y =
      ∑ Y : Fin (2 ^ D) → V, (∏ k, P 0 (Y k)) *
        ∑ z, (if E Y ∧ posY D v Y (l / 2) = z then (1 : ℝ) else 0) * P z y := by
    unfold pathProb pathW
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
  rw [hL, hR, sum_coord (fun a => P 0 a) (hK.sum 0) i F hF]
  refine Finset.sum_congr rfl fun Y _ => ?_
  congr 1
  by_cases hEY : E Y
  · have hiff : ∀ a, (posY D v Y (l / 2) + a = y) ↔ (a = y - posY D v Y (l / 2)) := fun a => by
      rw [eq_sub_iff_add_eq, add_comm]
    simp only [hFdef, hEY, true_and, hiff, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hshift _
  · simp [hFdef, hEY]

lemma path_one (hB : WalkBasic) : PathLawOne := by
  intro V _ _ _ P ε c hK D v k
  obtain ⟨-, -, -, hcomp, hone⟩ := hB V P ε c hK
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk x
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hmass : ∑ Y : Fin (2 ^ D) → V, pathW P D Y = 1 := by
        unfold pathW
        rw [← Fintype.prod_sum (fun (_ : Fin (2 ^ D)) a => P 0 a)]
        simp [hK.sum 0]
      rw [Nat.size_zero, walk_zero]
      unfold pathProb
      simp only [posY_zero]
      rw [← Finset.sum_mul, hmass, one_mul]
    · have h := path_step V P ε c hK D v k hk0 hk (fun _ => True) (fun _ _ _ => Iff.rfl) x
      simp only [true_and] at h
      rw [h, size_half hk0, ← hcomp]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [ih (k / 2) (by omega) (by omega) z, hone]

end Path

end

end PathLaw
end Release
end StageB
end ArwLongrange
