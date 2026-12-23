import Sphere.Rotor

/-!
# Averaging over a lattice ball
Each coordinate line contributes at most one unit of error per direction.
-/

set_option autoImplicit false
noncomputable section
open Finset

namespace Sphere

private def cut (j : Fin 4) (x : X) := Function.update x j 0
private def along (i : I) (x : X) : ℤ := if i.2 then -x i.1 else x i.1

private lemma cut_sq (i : I) (x : X) :
    sq x = sq (cut i.1 x) + (along i x : ℝ)^2 := by
  apply sub_eq_iff_eq_add'.mp
  unfold sq
  rw [← sum_sub_distrib, sum_eq_single i.1]
  · unfold along
    split <;> simp [cut]
  · intro j _ h
    simp [cut,h]
  · simp

private lemma cut_step (i : I) (x : X) :
    sq (x+dir i) = sq (cut i.1 x) + ((along i x : ℝ)+1)^2 := by
  rw [sq_step, cut_sq i x]
  unfold along
  cases i.2 <;> norm_num <;> ring

private lemma ball_sq (t : ℕ) (x : X) : x ∈ ball t ↔ sq x ≤ (t:ℝ)^2 := by
  rw [mem_ball, rad, Real.sqrt_le_iff]
  simp

private lemma end_line {x y : X} {i : I} {t : ℕ}
    (hx : x ∈ ball t) (ho : x + dir i ∉ ball t) (hy : y ∈ ball t)
    (eq : cut i.1 x = cut i.1 y) : along i y ≤ along i x := by
  by_contra! h
  have h' : (along i x : ℝ)+1 ≤ (along i y : ℝ) := by exact_mod_cast h
  apply ho
  rw [ball_sq, cut_step]
  rw [ball_sq, cut_sq i x] at hx
  rw [ball_sq, cut_sq i y, ← eq] at hy
  by_cases e : 0 ≤ (along i x : ℝ)+1
  · exact le_trans (add_le_add_right (pow_le_pow_left₀ e h' 2) _) hy
  · nlinarith

private lemma exits (t : ℕ) (i : I) :
    ((ball t).filter (fun z => z + dir i ∉ ball t)).card ≤ (2*t+1)^3 := by
  let wall (j : Fin 4) : Finset X := Fintype.piFinset (fun k : Fin 4 =>
    if k = j then {0} else Icc (-(t:ℤ)) (t:ℤ))
  have card (j : Fin 4) : (wall j).card = (2*t+1)^3 := by
    have c : (Icc (-(t:ℤ)) (t:ℤ)).card = 2*t+1 := by rw [Int.card_Icc]; omega
    fin_cases j <;> simp [wall, Fintype.card_piFinset, Fin.prod_univ_four, c] <;> ring
  rw [← card i.1]
  apply card_le_card_of_injOn (cut i.1)
  · intro z hz
    have h := (mem_filter.mp hz).1
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hj : j = i.1
    · simp [cut, hj]
    · simpa [cut, hj] using abs_le.mp (coords_of_rad (mem_ball.mp h) j)
  · intro x hx y hy eq
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨c,d⟩ := mem_filter.mp hy
    have e := le_antisymm (end_line c d a eq.symm) (end_line a b c eq)
    funext j
    by_cases h : j = i.1
    · subst j
      unfold along at e
      by_cases he : i.2 = true <;> simpa [he] using e
    · simpa [cut, h] using congrFun eq j

private lemma sum_shift (t : ℕ) (i : I) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∑ z ∈ ball t, (f z - f (z-dir i))) ≤ (2*(t:ℝ)+1)^3 := by
  let u := (ball t).filter (fun z => z+dir i ∈ ball t)
  let v := (ball t).filter (fun z => z+dir i ∉ ball t)
  have ineq : ∑ z ∈ u, f z ≤ ∑ z ∈ ball t, f (z-dir i) := by
    have hs : u.image (fun z => z + dir i) ⊆ ball t := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hy).2
    have h := sum_le_sum_of_subset_of_nonneg (f := fun z => f (z-dir i)) hs
      (fun _ _ _ => (hf _).1)
    rw [sum_image (by intro x _ y _ he; exact add_right_cancel he)] at h
    simpa using h
  have split_sum : ∑ z ∈ u, f z + ∑ z ∈ v, f z = ∑ z ∈ ball t, f z :=
    sum_filter_add_sum_filter_not _ (fun z => z+dir i ∈ ball t) _
  have bd : ∑ z ∈ v, f z ≤ (2*(t:ℝ)+1)^3 := calc
    _ ≤ ∑ _z ∈ v, (1:ℝ) := sum_le_sum fun z _ => (hf z).2
    _ = v.card := by simp
    _ ≤ _ := by exact_mod_cast exits t i
  rw [sum_sub_distrib]
  linarith

def loss (t : ℕ) : ℝ := 8 * (2*(t:ℝ)+1)^3
def budget (t : ℕ) : ℝ := 200 * (ball t).card
def source (n t : ℕ) (x : X) : ℝ := if rad x ≤ t then n else 0

lemma loss_pos (t : ℕ) : 0 < loss t := by unfold loss; positivity

lemma flux (t : ℕ) (F : Counts) (x : X) :
    -(loss t) ≤ (∑ z ∈ ball t, (err F (x+z) : ℝ)) ∧
      (∑ z ∈ ball t, (err F (x+z) : ℝ)) ≤ loss t := by
  let b (i : I) (z : X) : ℝ := bit (F (x+z)) i
  let term (i : I) := ∑ z ∈ ball t, (b i z - b i (z-dir i))
  let m := (2*(t:ℝ)+1)^3
  have r (i : I) : -m ≤ term i ∧ term i ≤ m := by
    have h (z : X) : 0 ≤ b i z ∧ b i z ≤ 1 := by
      unfold b
      exact_mod_cast bit_bounds (F (x+z)) i
    refine ⟨?_, sum_shift t i (b i) h⟩
    have a := sum_shift t i (fun z => 1-b i z) (fun z => by
      have := h z
      constructor <;> linarith)
    have e : ∀ z, 1-b i z - (1-b i (z-dir i)) = -(b i z - b i (z-dir i)) :=
      fun z => by ring
    simp only [e, sum_neg_distrib] at a
    exact neg_le.mp a
  have fe : (∑ z ∈ ball t, (err F (x+z) : ℝ)) = ∑ i : I, term i := by
    simp only [err, Int.cast_sum, Int.cast_sub, term, b, ← add_sub_assoc]
    rw [sum_comm]
  rw [fe]
  have a : (∑ _i : I, -m) ≤ (∑ i, term i) := sum_le_sum fun i _ => (r i).1
  have c : (∑ i, term i) ≤ ∑ _i : I, m := sum_le_sum fun i _ => (r i).2
  simpa [m, loss] using And.intro a c

def W (t : ℕ) (F : Counts) (x : X) : ℝ :=
  8 * ∑ z ∈ ball t, (turns F (x+z) : ℝ)

def full (t : ℕ) (F : Counts) (x : X) : Prop :=
  ∀ z ∈ ball t, 0 < turns F (x+z)

lemma source_sum (n t : ℕ) (x : X) :
    (∑ z ∈ ball t, (input n (x+z) : ℝ)) = source n t x := by
  have eq (z : X) : x+z = 0 ↔ z = -x := by rw [add_comm, eq_neg_iff_add_eq_zero]
  simp [input, eq, source]

lemma W_lap (n t : ℕ) (F : Counts) (x : X) :
    lap (W t F) x = 8 * ((∑ z ∈ ball t, (height n F (x+z) : ℝ)) - source n t x +
      ∑ z ∈ ball t, (err F (x+z) : ℝ)) := by
  calc
    _ = 8 * ∑ z ∈ ball t, ((lap (turns F) (x+z) : ℤ) : ℝ) := by
      unfold W lap
      simp only [Int.cast_sum, Int.cast_sub, ← mul_sub, ← sum_sub_distrib, ← mul_sum]
      rw [sum_comm]
      simp only [add_right_comm x]
    _ = _ := by
      simp only [rotor_identity n, Int.cast_add, Int.cast_sub, sum_add_distrib, sum_sub_distrib,
        source_sum]

variable {n : ℕ} {F : Counts}

lemma Done.W_le (d : Done n F) (t : ℕ) (x : X) :
    lap (W t F) x < 8 * (budget t + 2 * loss t - source n t x) := by
  rw [W_lap n]
  have h : (∑ z ∈ ball t, (height n F (x+z) : ℝ)) ≤ budget t :=
    calc
      _ ≤ ∑ _z ∈ ball t, (200:ℝ) := sum_le_sum fun z _ => by exact_mod_cast d.stop (x+z)
      _ = _ := by simp [budget, mul_comm]
  linarith [(flux t F x).2, loss_pos t]

lemma Done.W_ge (d : Done n F) (t : ℕ) (x : X) (h : full t F x) :
    8 * (budget t - 2 * loss t - source n t x) < lap (W t F) x := by
  rw [W_lap n]
  have eq : (∑ z ∈ ball t, (height n F (x+z) : ℝ)) = budget t := by
    calc
      _ = ∑ _z ∈ ball t, (200:ℝ) := by
        apply sum_congr rfl
        intro z hz
        have := h z hz
        unfold turns at this
        rw [d.retained (x+z) (by omega)]
        norm_num
      _ = _ := by simp [budget, mul_comm]
  linarith [(flux t F x).1, loss_pos t]

lemma Done.W_nn (d : Done n F) (t : ℕ) (x : X) : 0 ≤ W t F x := by
  exact mul_nonneg (by norm_num)
    (sum_nonneg fun z _ => Int.cast_nonneg (d.run.turns_nn (x+z)))

lemma Done.turns_le (d : Done n F) (t : ℕ) (x : X) : (turns F x : ℝ) ≤ W t F x := by
  have h := single_le_sum (f := fun z => (turns F (x+z) : ℝ))
    (fun z _ => Int.cast_nonneg (d.run.turns_nn (x+z))) (zero_mem t)
  rw [add_zero] at h
  unfold W
  linarith [Int.cast_nonneg (R := ℝ) (d.run.turns_nn x)]

lemma Done.step_le (d : Done n F) (x : X) (i : I) :
    turns F (x+dir i) ≤ 8 * turns F x + 208 := by
  have le := single_le_sum (f := fun j => turns F (x+dir j))
    (fun j _ => d.run.turns_nn (x+dir j)) (mem_univ i)
  have hu := d.lap_le x
  rw [lap_eq, nsmul_eq_mul] at hu
  norm_num at hu
  omega

private lemma zero_control (z : X) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n F, Done n F → ∀ x,
      turns F x = 0 → (turns F (x+z) : ℝ) ≤ c := by
  induction z using tax_ind with
  | base => exact ⟨0, le_rfl, fun n F _ x h => by simp [h]⟩
  | step z i ih =>
    obtain ⟨c,hc,bd⟩ := ih
    refine ⟨8*c+208,by positivity,?_⟩
    intro n F d x h
    specialize bd n F d x h
    rw [← add_assoc]
    have he : (turns F (x+z+dir i) : ℝ) ≤ 8 * (turns F (x+z) : ℝ) + 208 :=
      by exact_mod_cast d.step_le (x+z) i
    linarith

lemma small_window (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n F, Done n F → ∀ x, ¬full t F x → W t F x ≤ C := by
  choose c hc bd using zero_control
  refine ⟨8 * ∑ z ∈ ball t, ∑ y ∈ ball t, c (z-y), ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hc _)
  intro n F d x h
  unfold full at h
  push Not at h
  obtain ⟨y,hy,he⟩ := h
  have h0 := he.antisymm (d.run.turns_nn _)
  unfold W
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro z _
  have a := bd (z-y) n F d (x+y) h0
  rw [show x+y+(z-y) = x+z by abel] at a
  exact a.trans (single_le_sum (f := fun y => c (z-y)) (fun _ _ => hc _) hy)

lemma full_finite (d : Done n F) (t : ℕ) : {x | full t F x}.Finite := by
  apply d.run.finite.subset
  intro x hx
  have h := hx 0 (zero_mem t)
  simp only [turns, add_zero] at h
  change 0 < F x
  omega

end Sphere
