/-
Elementary facts on the binary tree used for the frontier of the stopping lemma: the ball of
genealogical radius `m`, and the dependence of positions on the marks of the ancestors.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.TailJ
import HighDimSeeded.Proofs.VStep

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace ArwHighDim.Seeded

lemma Close_gen_mono {i j : ℕ} (hij : i ≤ j) : gen i ≤ gen j := by
  unfold gen
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right (by omega)

lemma Close_mem_genSet (k n : ℕ) : k ∈ genSet n ↔ gen k = n := by
  unfold genSet
  rw [Finset.mem_Ico]
  have h1 := VStep.gen_bounds k
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h3 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  constructor
  · intro h
    exact VStep.gen_eq k n (by omega) (by omega)
  · rintro rfl
    omega

lemma Close_card_genSet (n : ℕ) : (genSet n).card = 2 ^ n := by
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h3 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  unfold genSet
  rw [Nat.card_Ico]
  omega

lemma Close_gen_parent {k : ℕ} (hk : k ≠ 0) : gen (parent k) + 1 = gen k := by
  obtain ⟨p, c, hc, he, hp, -⟩ := VStep.eq_child k hk
  rw [hp, he, VStep.gen_child p c hc]

/-! ## The ball in the tree -/

def Close_nbrs (w : ℕ) : Finset ℕ := {parent w, 2 * w + 1, 2 * w + 2}

def Close_sph (v : ℕ) : ℕ → Finset ℕ
  | 0 => {v}
  | j + 1 => (Close_sph v j).biUnion Close_nbrs

def Close_ball (m v : ℕ) : Finset ℕ := (Finset.range (m + 1)).biUnion (Close_sph v)

lemma Close_card_sph (v j : ℕ) : (Close_sph v j).card ≤ 3 ^ j := by
  induction j with
  | zero => simp [Close_sph]
  | succ j ih =>
    rw [Close_sph, pow_succ]
    exact (Finset.card_biUnion_le_card_mul _ _ 3 fun _ _ => Finset.card_le_three).trans
      (Nat.mul_le_mul_right 3 ih)

lemma Close_card_ball (m v : ℕ) : (Close_ball m v).card ≤ ∑ j ∈ Finset.range (m + 1), 3 ^ j :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => Close_card_sph v j)

lemma Close_mem_nbrs_parent (u : ℕ) : u ∈ Close_nbrs (parent u) := by
  unfold Close_nbrs
  simp only [Finset.mem_insert, Finset.mem_singleton]
  unfold parent
  omega

lemma Close_up (v q : ℕ) : parent^[q] v ∈ Close_sph v q := by
  induction q with
  | zero => simp [Close_sph]
  | succ q ih =>
    rw [Close_sph, Finset.mem_biUnion, Function.iterate_succ_apply']
    exact ⟨_, ih, by simp [Close_nbrs]⟩

lemma Close_down (v q : ℕ) :
    ∀ p u : ℕ, parent^[p] u ∈ Close_sph v q → u ∈ Close_sph v (q + p) := by
  intro p
  induction p with
  | zero => intro u hu; simpa using hu
  | succ p ih =>
    intro u hu
    rw [Function.iterate_succ_apply] at hu
    rw [← add_assoc, Close_sph, Finset.mem_biUnion]
    exact ⟨_, ih _ hu, Close_mem_nbrs_parent u⟩

lemma Close_mem_ball {m u v : ℕ} (h : Close m u v) : u ∈ Close_ball m v := by
  obtain ⟨a, ⟨_, h2⟩, ⟨_, h4⟩, h5⟩ := h
  rw [Close_ball, Finset.mem_biUnion]
  refine ⟨(gen v - gen a) + (gen u - gen a), Finset.mem_range.2 (by omega), ?_⟩
  refine Close_down v _ _ u ?_
  have h6 := Close_up v (gen v - gen a)
  rw [h4] at h6
  rwa [h2]

/-! ## Positions depend on the ancestors -/

variable {d : ℕ}

lemma Close_pos_succ (ω : Marks d) {v : ℕ} (hv : v ≠ 0) :
    pos ω v = pos ω (parent v) + (ω v).1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
  rw [pos]

lemma Close_pos_agree (ω ω' : Marks d) :
    ∀ u : ℕ, (∀ i, gen i < gen u ∨ i = u → ω i = ω' i) → pos ω u = pos ω' u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro h
    by_cases hu : u = 0
    · subst hu
      simp [pos]
    have hp : parent u < u := by unfold parent; omega
    have hg := Close_gen_parent hu
    rw [Close_pos_succ ω hu, Close_pos_succ ω' hu, h u (Or.inr rfl), ih _ hp fun i hi => ?_]
    refine h i (Or.inl ?_)
    rcases hi with hi | rfl <;> omega

end ArwHighDim.Seeded
