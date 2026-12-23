import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.DeriveFintype

/-!
# A periodic undirected sandpile with a spherical limit
Lattice geometry in rank four. Directions are signed coordinate vectors.
The Laplacian used in these files is the sum of increments, without division by 8.
-/

set_option autoImplicit false
noncomputable section
open Finset

namespace Sphere

abbrev X := Fin 4 → ℤ
abbrev I := Fin 4 × Bool

def idx (i : I) : ℕ := 2*i.1.val + (if i.2 then 1 else 0)

theorem idx_lt (i : I) : idx i < 8 := by unfold idx; split <;> omega

def opp (i : I) : I := (i.1, !i.2)

@[simp] lemma opp_opp (i : I) : opp (opp i) = i := by simp [opp]

def dir (i : I) : X := fun j => if j = i.1 then (if i.2 then -1 else 1) else 0

@[simp] lemma dir_opp (i : I) : dir (opp i) = -dir i := by
  obtain ⟨i,b⟩ := i
  funext j
  cases b <;> by_cases h : j = i <;> simp [dir, opp, h]

@[simp] lemma dir_ne_zero (i : I) : dir i ≠ 0 := by
  intro h
  have := congrFun h i.1
  simp [dir] at this
  split at this <;> omega

lemma dir_inj : Function.Injective dir := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have e := congrFun h i
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp_all [dir]
  · cases b <;> simp [dir, hij] at e

@[simp] lemma card_I : Fintype.card I = 8 := by decide

def lap {A : Type} [AddCommGroup A] (f : X → A) (x : X) : A :=
  ∑ i : I, (f (x + dir i) - f x)

theorem lap_eq {A : Type} [AddCommGroup A] (f : X → A) (x : X) :
    lap f x = (∑ i : I, f (x + dir i)) - 8 • f x := by
  simp [lap, sum_sub_distrib]

lemma lap_pair {A : Type} [AddCommGroup A] (f : X → A) (x : X) :
    lap f x = ∑ j : Fin 4, (f (x+dir (j,true)) + f (x+dir (j,false)) - 2 • f x) := by
  unfold lap
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_bool, two_smul]
  abel

def tax (x : X) : ℤ := ∑ i, |x i|

lemma tax_nn (x : X) : 0 ≤ tax x := sum_nonneg fun _ _ => abs_nonneg _

lemma tax_coord (x : X) (j : Fin 4) : |x j| ≤ tax x :=
  single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ j)

lemma tax_step (x : X) (i : I) :
    tax (x+dir i) = tax x + (|x i.1 + (if i.2 then -1 else 1)| - |x i.1|) := by
  apply sub_eq_iff_eq_add'.mp
  unfold tax
  rw [← sum_sub_distrib]
  rw [sum_eq_single i.1]
  · simp [dir]
  · intro j _ h
    simp [dir, h]
  · simp

lemma tax_ind (P : X → Prop) (base : P 0)
    (step : ∀ x i, P x → P (x+dir i)) (x : X) : P x := by
  suffices aux : ∀ n : ℕ, ∀ z, tax z ≤ n → P z from aux (tax x).toNat x (by omega)
  intro n
  induction n with
  | zero =>
    intro z hz
    have h : z = 0 := by
      funext j
      have h := tax_coord z j
      have hj := abs_le.mp (show |z j| ≤ (0:ℤ) by omega)
      change z j = 0
      omega
    rwa [h]
  | succ n ih =>
    intro z hz
    by_cases he : z = 0
    · rwa [he]
    obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra! h
      exact he (funext h)
    let i : I := (j, decide (0 < z j))
    have hl : tax (z+dir i) ≤ n := by
      rw [tax_step]
      by_cases h : 0 < z j
      · simp only [i, decide_eq_true h, if_true]
        rw [abs_of_nonneg (show 0 ≤ z j + (-1) by omega), abs_of_pos h]
        omega
      · simp only [i, decide_eq_false h, Bool.false_eq_true, if_false]
        rw [abs_of_nonpos (show z j + 1 ≤ 0 by omega), abs_of_nonpos (by omega : z j ≤ 0)]
        omega
    simpa using step (z + dir i) (opp i) (ih _ hl)

def sq (x : X) : ℝ := ∑ i, (x i : ℝ)^2
def rad (x : X) : ℝ := √(sq x)

lemma sq_nn (x : X) : 0 ≤ sq x := sum_nonneg fun _ _ => sq_nonneg _
lemma rad_nn (x : X) : 0 ≤ rad x := Real.sqrt_nonneg _
@[simp] lemma rad_sq (x : X) : rad x ^ 2 = sq x := Real.sq_sqrt (sq_nn x)
@[simp] lemma sq_zero : sq 0 = 0 := by simp [sq]
@[simp] lemma rad_zero : rad 0 = 0 := by simp [rad]
@[simp] lemma sq_neg (x : X) : sq (-x) = sq x := by simp [sq]
@[simp] lemma rad_neg (x : X) : rad (-x) = rad x := by simp [rad]

lemma coord_sq_le (x : X) (j : Fin 4) : (x j : ℝ)^2 ≤ sq x :=
  single_le_sum (f := fun i => (x i : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ j)

lemma coord_le (x : X) (j : Fin 4) : |(x j : ℝ)| ≤ rad x := by
  exact Real.le_sqrt_of_sq_le (by simpa using coord_sq_le x j)

lemma sq_step (x : X) (i : I) :
    sq (x+dir i) = sq x + (1 + (if i.2 then -2 else 2) * (x i.1 : ℝ)) := by
  apply sub_eq_iff_eq_add'.mp
  unfold sq
  rw [← sum_sub_distrib, sum_eq_single i.1]
  · obtain ⟨j,b⟩ := i
    cases b <;> simp [dir] <;> ring
  · intro j _ h
    simp [dir, h]
  · simp

lemma rad_step (x : X) (i : I) : rad (x+dir i) ≤ rad x + 1 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith [rad_nn x], ?_⟩
  rw [sq_step]
  have h := abs_le.mp (coord_le x i.1)
  split <;> nlinarith [rad_sq x]

lemma rad_step' (x : X) (i : I) : rad x ≤ rad (x+dir i) + 1 := by
  simpa using rad_step (x+dir i) (opp i)

lemma lap_sq (x : X) : lap sq x = 8 := by
  rw [lap_pair]
  calc
    _ = ∑ _j : Fin 4, (2:ℝ) := by
      apply sum_congr rfl
      intro j _
      rw [sq_step, sq_step]
      norm_num
      ring
    _ = 8 := by norm_num

def cube (t : ℕ) : Finset X :=
  Fintype.piFinset (fun _ : Fin 4 => Icc (-(t:ℤ)) (t:ℤ))

lemma mem_cube {x : X} {t : ℕ} : x ∈ cube t ↔ ∀ i, |x i| ≤ t := by
  simp [cube, Fintype.mem_piFinset, abs_le]

@[simp] lemma card_cube (t : ℕ) : (cube t).card = (2*t+1)^4 := by
  have c : (Icc (-(t:ℤ)) (t:ℤ)).card = 2*t+1 := by rw [Int.card_Icc]; omega
  simp [cube, Fintype.card_piFinset, c]

def ball (t : ℕ) := (cube t).filter (fun x => rad x ≤ t)

lemma coords_of_rad {x : X} {t : ℕ} (h : rad x ≤ t) (j : Fin 4) : |x j| ≤ t := by
  have hh := (coord_le x j).trans h
  exact_mod_cast hh

@[simp] lemma mem_ball {x : X} {t : ℕ} : x ∈ ball t ↔ rad x ≤ t := by
  rw [ball, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_cube.mpr (coords_of_rad h), h⟩⟩

@[simp] lemma zero_mem (t : ℕ) : (0:X) ∈ ball t := mem_ball.mpr (by simp)

lemma cube_ball (t : ℕ) : cube t ⊆ ball (2*t) := by
  intro x h
  rw [mem_ball, rad]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    sq x ≤ ∑ _j : Fin 4, (t:ℝ)^2 := by
      apply sum_le_sum
      intro j _
      have hh : |(x j : ℝ)| ≤ (t:ℝ) := by exact_mod_cast (mem_cube.mp h j)
      exact sq_le_sq.mpr (by simpa using hh)
    _ = ((↑(2*t) : ℝ))^2 := by simp; ring

lemma finite_ball (R : ℝ) : {x | rad x < R}.Finite := by
  obtain ⟨t, ht⟩ := exists_nat_gt R
  exact (ball t).finite_toSet.subset (fun x h => mem_ball.mpr (le_trans (le_of_lt h) ht.le))

end Sphere
