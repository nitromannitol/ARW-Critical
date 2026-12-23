/-
The square of side `l` around a lattice point, and the average of a difference of a bounded function on it
.
-/
import FinalRotors.H3

namespace FinalRotors

open LaplacianGrowth hiding Z2
open AlignedRotor AlignedRotor.Circuit

namespace CenStrip

/-- The square `boxAt (toC c) l` as a finite set. -/
noncomputable def sq (c : Z2) (l : ℕ) : Finset Z2 :=
  Fintype.piFinset fun k => Finset.Ico (c k - (l / 2 : ℕ)) (c k - (l / 2 : ℕ) + l)

theorem mem_sq {c x : Z2} {l : ℕ} :
    x ∈ sq c l ↔ ∀ k, c k - (l / 2 : ℕ) ≤ x k ∧ x k < c k - (l / 2 : ℕ) + l := by
  simp only [sq, Fintype.mem_piFinset, Finset.mem_Ico]

theorem coe_sq (c : Z2) (l : ℕ) : (sq c l : Set Z2) = boxAt (toC c) l := by
  ext x
  have key : ∀ k, (c k - (l / 2 : ℕ) ≤ x k ∧ x k < c k - (l / 2 : ℕ) + l) ↔
      ((c k : ℝ) - l / 2 ≤ x k ∧ (x k : ℝ) < c k + l / 2) := fun k => by
    have e1 : (c k : ℝ) - l / 2 ≤ x k ↔ 2 * c k - l ≤ 2 * x k := by
      rw [← Int.cast_le (R := ℝ)]
      push_cast
      constructor <;> intro h <;> linarith
    have e2 : (x k : ℝ) < c k + l / 2 ↔ 2 * x k < 2 * c k + l := by
      rw [← Int.cast_lt (R := ℝ)]
      push_cast
      constructor <;> intro h <;> linarith
    rw [e1, e2]
    omega
  have r0 : (toC c).re = (c 0 : ℝ) := by simp [toC]
  have r1 : (toC c).im = (c 1 : ℝ) := by simp [toC]
  rw [Finset.mem_coe, mem_sq, Fin.forall_fin_two, key 0, key 1]
  change _ ↔ (toC c).re - (l : ℝ) / 2 ≤ x 0 ∧ (x 0 : ℝ) < (toC c).re + (l : ℝ) / 2 ∧
    (toC c).im - (l : ℝ) / 2 ≤ x 1 ∧ (x 1 : ℝ) < (toC c).im + (l : ℝ) / 2
  rw [r0, r1, and_assoc]

theorem card_sq (c : Z2) (l : ℕ) : (sq c l).card = l * l := by
  simp [sq, Fintype.card_piFinset, pow_two]

/-- A square and its translate by a unit differ in one line of `l` points. -/
theorem card_shift (c : Z2) (l : ℕ) (i : Fin 2) : (sq (c + unitStep i) l \ sq c l).card = l := by
  have e : sq (c + unitStep i) l ∩ sq c l = Fintype.piFinset fun k =>
      Finset.Ico (c k - (l / 2 : ℕ) + unitStep i k) (c k - (l / 2 : ℕ) + l) := by
    ext x
    simp only [Finset.mem_inter, mem_sq, Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply,
      Fin.forall_fin_two]
    fin_cases i <;> simp [unitStep] <;> omega
  have h : (sq (c + unitStep i) l ∩ sq c l).card = l * (l - 1) := by
    rw [e, Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Ico, Int.card_Ico]
    fin_cases i
    · have a : unitStep 0 0 = 1 ∧ unitStep 0 1 = 0 := by simp [unitStep]
      simp only [Fin.zero_eta, a.1, a.2]
      rw [show (c 0 - (l / 2 : ℕ) + l - (c 0 - (l / 2 : ℕ) + 1)).toNat = l - 1 by omega,
        show (c 1 - (l / 2 : ℕ) + l - (c 1 - (l / 2 : ℕ) + 0)).toNat = l by omega, Nat.mul_comm]
    · have a : unitStep 1 0 = 0 ∧ unitStep 1 1 = 1 := by simp [unitStep]
      simp only [Fin.mk_one, a.1, a.2]
      rw [show (c 0 - (l / 2 : ℕ) + l - (c 0 - (l / 2 : ℕ) + 0)).toNat = l by omega,
        show (c 1 - (l / 2 : ℕ) + l - (c 1 - (l / 2 : ℕ) + 1)).toNat = l - 1 by omega]
  have h' := Finset.card_sdiff_add_card_inter (sq (c + unitStep i) l) (sq c l)
  rw [h, card_sq] at h'
  have : l * (l - 1) + l = l * l := by
    cases l with
    | zero => rfl
    | succ n => simp [Nat.mul_succ]
  omega

theorem card_shift' (c : Z2) (l : ℕ) (i : Fin 2) : (sq c l \ sq (c + unitStep i) l).card = l := by
  have h := card_shift c l i
  have a := Finset.card_sdiff_add_card_inter (sq (c + unitStep i) l) (sq c l)
  have b := Finset.card_sdiff_add_card_inter (sq c l) (sq (c + unitStep i) l)
  rw [Finset.inter_comm, card_sq] at b
  rw [card_sq] at a
  omega

theorem sum_box (c : Z2) (l : ℕ) (f : Z2 → ℝ) : (∑ᶠ x ∈ boxAt (toC c) l, f x) = ∑ x ∈ sq c l, f x := by
  rw [← coe_sq, finsum_mem_coe_finset]

theorem avg_box (c : Z2) (l : ℕ) (f : Z2 → ℝ) : boxAv l f c = (∑ x ∈ sq c l, f x) / (l * l : ℕ) := by
  unfold boxAv avgOn
  rw [sum_box, ← coe_sq, Set.ncard_coe_finset, card_sq]

theorem mem_shift {c y : Z2} {l : ℕ} {i : Fin 2} : y + unitStep i ∈ sq (c + unitStep i) l ↔ y ∈ sq c l := by
  simp only [mem_sq, Pi.add_apply]
  refine forall_congr' fun k => ?_
  omega

theorem sum_shift (c : Z2) (l : ℕ) (i : Fin 2) (D : Z2 → ℝ) :
    ∑ y ∈ sq c l, D (y + unitStep i) = ∑ y ∈ sq (c + unitStep i) l, D y := by
  refine Finset.sum_nbij' (· + unitStep i) (· - unitStep i) (fun y hy => mem_shift.2 hy) (fun y hy => ?_)
    (fun y _ => add_sub_cancel_right _ _) (fun y _ => sub_add_cancel _ _) (fun y _ => rfl)
  rw [← mem_shift (i := i), sub_add_cancel]
  exact hy

end CenStrip

open CenStrip in
theorem cen_strip_holds : cen_strip := by
  intro D B c l hl hD i
  have inbig : ∀ y ∈ sq c l, |D y| ≤ B ∧ |D (y + unitStep i)| ≤ B := by
    intro y hy
    rw [← Finset.mem_coe, coe_sq] at hy
    exact ⟨hD y (Cen.box_mono (by linarith) hy), hD _ (Cen.box_mono (by linarith) (Cen.box_step i hy))⟩
  have l0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hne : (sq c l).Nonempty := by
    rw [← Finset.card_pos, card_sq]
    exact Nat.mul_pos hl hl
  have B0 : 0 ≤ B := by
    obtain ⟨y, hy⟩ := hne
    exact le_trans (abs_nonneg _) (inbig y hy).1
  set t := sq (c + unitStep i) l with ht
  have key : |∑ y ∈ sq c l, (D (y + unitStep i) - D y)| ≤ 2 * B * l := by
    rw [Finset.sum_sub_distrib, sum_shift, ← ht, ← Finset.sum_sdiff_sub_sum_sdiff]
    have a : |∑ y ∈ t \ sq c l, D y| ≤ l * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ B fun y hy => ?_).trans_eq ?_
      · have h := (Finset.mem_sdiff.1 hy).1
        have h' : y - unitStep i ∈ sq c l := by
          rw [← mem_shift (i := i), sub_add_cancel]
          exact h
        have := (inbig _ h').2
        rwa [sub_add_cancel] at this
      · rw [card_shift, nsmul_eq_mul]
    have b : |∑ y ∈ sq c l \ t, D y| ≤ l * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ B fun y hy => (inbig y (Finset.mem_sdiff.1 hy).1).1).trans_eq ?_
      rw [card_shift', nsmul_eq_mul]
    exact (abs_sub _ _).trans (by linarith)
  rw [avg_box, abs_div, Nat.abs_cast, Nat.cast_mul, div_le_div_iff₀ (mul_pos l0 l0) l0]
  exact (mul_le_mul_of_nonneg_right key l0.le).trans_eq (by ring)

end FinalRotors

#print axioms FinalRotors.cen_strip_holds
