/-
Poincaré inequality for third differences on lattice cubes: on a cube of side `M` in `ℤ^d`, every
real function differs from some polynomial of degree at most two by an amount whose squared sum is
at most `d^3 M^6` times the sum of the squares of its third differences inside the cube.
-/
import ArwStacks.GoodScaleCut
import Mathlib.Algebra.Order.Chebyshev

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

namespace GsThirdDiffPoincare

open GoodScaleCut

variable {d : ℕ}

/-- The box of lattice points `x` with `lo ≤ x < hi` in every coordinate. -/
def box (lo hi : Site d) : Finset (Site d) := Fintype.piFinset fun k => Finset.Ico (lo k) (hi k)

theorem mem_box {lo hi x : Site d} : x ∈ box lo hi ↔ ∀ k, lo k ≤ x k ∧ x k < hi k := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico]

/-- The sum of the squares of the first differences of `h` whose two points lie in `B`. -/
noncomputable def energy1 (B : Finset (Site d)) (h : Site d → ℝ) : ℝ :=
  ∑ c : Fin d, ∑ x ∈ B.filter (fun x => x + Pi.single c 1 ∈ B), (h (x + Pi.single c 1) - h x) ^ 2

theorem energy1_nonneg (B : Finset (Site d)) (h : Site d → ℝ) : 0 ≤ energy1 B h :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem single_nonneg (a k : Fin d) : 0 ≤ (Pi.single a (1 : ℤ) : Fin d → ℤ) k := by
  rw [Pi.single_apply]; split_ifs <;> norm_num

/-- On a segment of length at most `M`, a squared difference is at most `M` times the squared steps. -/
theorem seg_bound (φ : ℤ → ℝ) (lo hi : ℤ) (M : ℕ) (hM : hi ≤ lo + M) (t : ℤ) (n : ℕ)
    (ht : lo ≤ t) (htn : t + n < hi) :
    (φ (t + n) - φ t) ^ 2 ≤
      M * ∑ s ∈ Finset.Ico lo hi, if s + 1 < hi then (φ (s + 1) - φ s) ^ 2 else 0 := by
  have htel : φ (t + n) - φ t = ∑ i ∈ Finset.range n, (φ (t + i + 1) - φ (t + i)) := by
    have h := Finset.sum_range_sub (fun i : ℕ => φ (t + i)) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at h
    exact h.symm
  have hnn : ∀ s : ℤ, 0 ≤ if s + 1 < hi then (φ (s + 1) - φ s) ^ 2 else 0 := fun s => by
    split_ifs <;> positivity
  have hsum : ∑ i ∈ Finset.range n, (φ (t + i + 1) - φ (t + i)) ^ 2 ≤
      ∑ s ∈ Finset.Ico lo hi, if s + 1 < hi then (φ (s + 1) - φ s) ^ 2 else 0 := by
    calc ∑ i ∈ Finset.range n, (φ (t + i + 1) - φ (t + i)) ^ 2
        = ∑ s ∈ (Finset.range n).image (fun i : ℕ => t + i),
            if s + 1 < hi then (φ (s + 1) - φ s) ^ 2 else 0 := by
          rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
          refine Finset.sum_congr rfl fun i hi' => ?_
          rw [Finset.mem_range] at hi'; rw [ite_eq_left (by omega)]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => hnn s
          simp only [Finset.mem_image, Finset.mem_range] at hs
          obtain ⟨i, hi', rfl⟩ := hs; rw [Finset.mem_Ico]; omega
  rw [htel]; refine sq_sum_le_card_mul_sum_sq.trans ?_; rw [Finset.card_range]
  exact mul_le_mul (by exact_mod_cast (by omega : n ≤ M)) hsum
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- The segment bound for any two points of the segment. -/
theorem line_bound (φ : ℤ → ℝ) (lo hi : ℤ) (M : ℕ) (hM : hi ≤ lo + M) (t t' : ℤ)
    (ht : t ∈ Finset.Ico lo hi) (ht' : t' ∈ Finset.Ico lo hi) :
    (φ t - φ t') ^ 2 ≤
      M * ∑ s ∈ Finset.Ico lo hi, if s + 1 < hi then (φ (s + 1) - φ s) ^ 2 else 0 := by
  rw [Finset.mem_Ico] at ht ht'
  rcases le_total t t' with h | h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t' = t + n := ⟨(t' - t).toNat, by omega⟩
    rw [← neg_sub, neg_sq]
    exact seg_bound φ lo hi M hM t n ht.1 ht'.2
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = t' + n := ⟨(t - t').toNat, by omega⟩
    exact seg_bound φ lo hi M hM t' n ht'.1 ht.2

/-- Summing over a box and over all values of one coordinate counts each point that many times. -/
theorem sum_update (lo hi : Site d) (k : Fin d) (F : Site d → ℝ) :
    ∑ u ∈ box lo hi, ∑ s ∈ Finset.Ico (lo k) (hi k), F (Function.update u k s) =
      ((Finset.Ico (lo k) (hi k)).card : ℝ) * ∑ u ∈ box lo hi, F u := by
  have hmem : ∀ p ∈ box lo hi ×ˢ Finset.Ico (lo k) (hi k),
      (Function.update p.1 k p.2, p.1 k) ∈ box lo hi ×ˢ Finset.Ico (lo k) (hi k) := by
    intro p hp; simp only [Finset.mem_product, mem_box, Finset.mem_Ico] at hp ⊢
    refine ⟨fun j => ?_, hp.1 k⟩
    rcases eq_or_ne j k with rfl | hj
    · rw [Function.update_self]; exact hp.2
    · rw [Function.update_of_ne hj]; exact hp.1 j
  calc ∑ u ∈ box lo hi, ∑ s ∈ Finset.Ico (lo k) (hi k), F (Function.update u k s)
      = ∑ p ∈ box lo hi ×ˢ Finset.Ico (lo k) (hi k), F (Function.update p.1 k p.2) :=
        (Finset.sum_product' _ _ _).symm
    _ = ∑ p ∈ box lo hi ×ˢ Finset.Ico (lo k) (hi k), F p.1 := by
        refine Finset.sum_nbij' (fun p => (Function.update p.1 k p.2, p.1 k))
          (fun p => (Function.update p.1 k p.2, p.1 k)) hmem hmem ?_ ?_ ?_ <;> intro p _ <;> simp
    _ = ∑ u ∈ box lo hi, ∑ _s ∈ Finset.Ico (lo k) (hi k), F u :=
        Finset.sum_product' _ _ (fun u _ => F u)
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, nsmul_eq_mul]

/-- The hybrid point taking the coordinates below `k` from `y` and the others from `x`. -/
def hyb (k : ℕ) (x y : Site d) : Site d := fun j => if (j : ℕ) < k then y j else x j

theorem hyb_zero (x y : Site d) : hyb 0 x y = x := by funext j; simp [hyb]

theorem hyb_full (x y : Site d) : hyb d x y = y := by funext j; simp [hyb, j.isLt]

theorem hyb_succ (k : Fin d) (x y : Site d) :
    hyb ((k : ℕ) + 1) x y = Function.update (hyb k x y) k (y k) := by
  funext j
  rcases eq_or_ne j k with rfl | hj
  · simp [hyb]
  · rw [Function.update_of_ne hj]; simp only [hyb]
    have : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    split_ifs <;> first | rfl | omega

theorem hyb_invol (k : ℕ) (x y : Site d) : hyb k (hyb k x y) (hyb k y x) = x := by
  funext j; by_cases h : (j : ℕ) < k <;> simp [hyb, h]

theorem hyb_apply_self (k : Fin d) (x y : Site d) : hyb k x y k = x k := by
  simp [hyb]

theorem hyb_mem {lo hi x y : Site d} (k : ℕ) (hx : x ∈ box lo hi) (hy : y ∈ box lo hi) :
    hyb k x y ∈ box lo hi := by
  rw [mem_box] at hx hy ⊢
  intro j; simp only [hyb]; split_ifs; exacts [hy j, hx j]

/-- Exchanging the coordinates below `k` of two points is an involution of the square of a box, so
summing a function of the first hybrid point over pairs is summing it over points, `#B` times. -/
theorem sum_hyb (lo hi : Site d) (k : ℕ) (F : Site d → ℝ) :
    ∑ x ∈ box lo hi, ∑ y ∈ box lo hi, F (hyb k x y) =
      ((box lo hi).card : ℝ) * ∑ x ∈ box lo hi, F x := by
  have hmem : ∀ p ∈ box lo hi ×ˢ box lo hi,
      (hyb k p.1 p.2, hyb k p.2 p.1) ∈ box lo hi ×ˢ box lo hi := by
    intro p hp; simp only [Finset.mem_product] at hp ⊢
    exact ⟨hyb_mem k hp.1 hp.2, hyb_mem k hp.2 hp.1⟩
  calc ∑ x ∈ box lo hi, ∑ y ∈ box lo hi, F (hyb k x y)
      = ∑ p ∈ box lo hi ×ˢ box lo hi, F (hyb k p.1 p.2) := (Finset.sum_product' _ _ _).symm
    _ = ∑ p ∈ box lo hi ×ˢ box lo hi, F p.1 := by
        refine Finset.sum_nbij' (fun p => (hyb k p.1 p.2, hyb k p.2 p.1))
          (fun p => (hyb k p.1 p.2, hyb k p.2 p.1)) hmem hmem ?_ ?_ ?_ <;> intro p _ <;>
          simp [hyb_invol]
    _ = ∑ x ∈ box lo hi, ∑ _y ∈ box lo hi, F x := Finset.sum_product' _ _ (fun x _ => F x)
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, nsmul_eq_mul]

/-- The difference of `f` between two points is the sum of its changes along the hybrid points. -/
theorem hyb_telescope (f : Site d → ℝ) (x y : Site d) :
    f x - f y = ∑ k : Fin d, (f (hyb k x y) - f (Function.update (hyb k x y) k (y k))) := by
  have h := Finset.sum_range_sub' (fun i => f (hyb i x y)) d
  rw [hyb_zero, hyb_full, Finset.sum_range] at h
  rw [← h]; exact Finset.sum_congr rfl fun k _ => by rw [hyb_succ]

/-- The squared deviations from the mean sum to at most all squared differences over `#B`. -/
theorem mean_sq_le (B : Finset (Site d)) (hB : B.Nonempty) (f : Site d → ℝ) :
    ∑ x ∈ B, (f x - (∑ y ∈ B, f y) / B.card) ^ 2 ≤
      (∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2) / B.card := by
  have hN : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  refine le_of_le_of_eq (Finset.sum_le_sum fun x _ => ?_) (Finset.sum_div ..).symm
  show (f x - _) ^ 2 ≤ (∑ y ∈ B, (f x - f y) ^ 2) / B.card
  have h1 : f x - (∑ y ∈ B, f y) / B.card = (∑ y ∈ B, (f x - f y)) / B.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, eq_div_iff hN.ne', sub_mul,
      div_mul_cancel₀ _ hN.ne']
    ring
  rw [h1, div_pow, div_le_div_iff₀ (pow_pos hN 2) hN]
  have := sq_sum_le_card_mul_sum_sq (s := B) (f := fun y => f x - f y)
  calc (∑ y ∈ B, (f x - f y)) ^ 2 * B.card ≤ (B.card * ∑ y ∈ B, (f x - f y) ^ 2) * B.card :=
        mul_le_mul_of_nonneg_right this hN.le
    _ = _ := by ring

theorem update_succ (u : Site d) (k : Fin d) (s : ℤ) :
    Function.update u k (s + 1) = Function.update u k s + Pi.single k 1 := by
  funext j; rcases eq_or_ne j k with rfl | hj
  · simp
  · simp [hj]

theorem add_single_mem {lo hi u : Site d} (k : Fin d) (hu : u ∈ box lo hi) :
    u + Pi.single k 1 ∈ box lo hi ↔ u k + 1 < hi k := by
  rw [mem_box] at hu ⊢
  constructor
  · intro h; simpa using (h k).2
  · intro h j
    rcases eq_or_ne j k with rfl | hj
    · simp only [Pi.add_apply, Pi.single_eq_same]; exact ⟨by linarith [(hu j).1], h⟩
    · simp only [Pi.add_apply, Pi.single_apply, ite_eq_right hj, add_zero]; exact hu j

/-- The squared forward step of `f` at `z` in direction `k`, kept only if it stays below `hi`. -/
noncomputable def stepSq (hi : Site d) (f : Site d → ℝ) (k : Fin d) (z : Site d) : ℝ :=
  if z k + 1 < hi k then (f (z + Pi.single k 1) - f z) ^ 2 else 0

theorem stepSq_nonneg (hi : Site d) (f : Site d → ℝ) (k : Fin d) (z : Site d) :
    0 ≤ stepSq hi f k z := by
  unfold stepSq; split_ifs <;> positivity

/-- The sum of the kept squared steps along the line through `u` in direction `k`. -/
noncomputable def lineSq (lo hi : Site d) (f : Site d → ℝ) (k : Fin d) (u : Site d) : ℝ :=
  ∑ s ∈ Finset.Ico (lo k) (hi k), stepSq hi f k (Function.update u k s)

theorem line_step (M : ℕ) (lo hi : Site d) (hM : ∀ k, hi k ≤ lo k + M) (f : Site d → ℝ)
    {x y : Site d} (hx : x ∈ box lo hi) (hy : y ∈ box lo hi) (k : Fin d) :
    (f (hyb k x y) - f (Function.update (hyb k x y) k (y k))) ^ 2 ≤
      M * lineSq lo hi f k (hyb k x y) := by
  have h1 := line_bound (fun s => f (Function.update (hyb k x y) k s)) (lo k) (hi k) M (hM k)
    (x k) (y k) (Finset.mem_Ico.mpr (mem_box.mp hx k)) (Finset.mem_Ico.mpr (mem_box.mp hy k))
  have h2 : f (hyb k x y) = f (Function.update (hyb k x y) k (x k)) := by
    rw [← hyb_apply_self k x y, Function.update_eq_self]
  rw [h2]; refine h1.trans_eq ?_; congr 1; unfold lineSq
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [stepSq, Function.update_self, update_succ]

/-- Poincaré inequality for first differences on a box whose sides are at most `M`: some constant
is within `d M^2` times the first-difference energy of `f`, in squared sum. -/
theorem poincare1 (M : ℕ) (lo hi : Site d) (hM : ∀ k, hi k ≤ lo k + M) (f : Site d → ℝ) :
    ∃ c : ℝ, ∑ x ∈ box lo hi, (f x - c) ^ 2 ≤ d * M ^ 2 * energy1 (box lo hi) f := by
  rcases (box lo hi).eq_empty_or_nonempty with hB | hB
  · exact ⟨0, by rw [hB, Finset.sum_empty]; exact mul_nonneg (by positivity) (energy1_nonneg _ _)⟩
  have hN : (0 : ℝ) < (box lo hi).card := by exact_mod_cast hB.card_pos
  have hC : ∀ x ∈ box lo hi, ∀ y ∈ box lo hi,
      (f x - f y) ^ 2 ≤ ∑ k : Fin d, (d * M) * lineSq lo hi f k (hyb k x y) := by
    intro x hx y hy
    rw [hyb_telescope f x y]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (line_step M lo hi hM f hx hy k) (Nat.cast_nonneg _)
  have hE : ∀ k : Fin d, ∑ x ∈ box lo hi, lineSq lo hi f k x ≤
      M * ∑ x ∈ (box lo hi).filter (fun x => x + Pi.single k 1 ∈ box lo hi),
        (f (x + Pi.single k 1) - f x) ^ 2 := by
    intro k; rw [show ∑ x ∈ box lo hi, lineSq lo hi f k x = ((Finset.Ico (lo k) (hi k)).card : ℝ) *
      ∑ x ∈ box lo hi, stepSq hi f k x from sum_update lo hi k (stepSq hi f k)]
    rw [Finset.sum_filter]
    have hcard : ((Finset.Ico (lo k) (hi k)).card : ℝ) ≤ M := by
      rw [Int.card_Ico]; have := hM k; exact_mod_cast (by omega : (hi k - lo k).toNat ≤ M)
    refine mul_le_mul hcard (le_of_eq (Finset.sum_congr rfl fun x hx => ?_))
      (Finset.sum_nonneg fun x _ => stepSq_nonneg _ _ _ _) (Nat.cast_nonneg _)
    simp only [stepSq, add_single_mem k hx]
  refine ⟨(∑ y ∈ box lo hi, f y) / (box lo hi).card, (mean_sq_le _ hB f).trans ?_⟩
  rw [div_le_iff₀ hN]
  calc ∑ x ∈ box lo hi, ∑ y ∈ box lo hi, (f x - f y) ^ 2
      ≤ ∑ x ∈ box lo hi, ∑ y ∈ box lo hi, ∑ k : Fin d, (d * M) * lineSq lo hi f k (hyb k x y) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hC x hx y hy
    _ = ∑ x ∈ box lo hi, ∑ k : Fin d, ∑ y ∈ box lo hi, (d * M) * lineSq lo hi f k (hyb k x y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ k : Fin d, ∑ x ∈ box lo hi, ∑ y ∈ box lo hi, (d * M) * lineSq lo hi f k (hyb k x y) :=
        Finset.sum_comm
    _ = ∑ k : Fin d, (d * M) * ((box lo hi).card * ∑ x ∈ box lo hi, lineSq lo hi f k x) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← sum_hyb lo hi k (lineSq lo hi f k), Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ ≤ ∑ k : Fin d, (d * M) * ((box lo hi).card * (M * ∑ x ∈ (box lo hi).filter
          (fun x => x + Pi.single k 1 ∈ box lo hi), (f (x + Pi.single k 1) - f x) ^ 2)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE k) hN.le) (by positivity)
    _ = d * M ^ 2 * energy1 (box lo hi) f * (box lo hi).card := by
        simp only [energy1, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
        ring

/-- A linear function with coefficients `w`. -/
noncomputable def lin (w : Fin d → ℝ) (x : Site d) : ℝ := ∑ i, w i * (x i : ℝ)

/-- A quadratic form with coefficients `t`. -/
noncomputable def quad (t : Fin d → Fin d → ℝ) (x : Site d) : ℝ :=
  ∑ i, ∑ j, t i j * (x i : ℝ) * (x j : ℝ)

theorem cast_add_single (x : Site d) (a i : Fin d) :
    (((x + Pi.single a 1 : Site d) i : ℤ) : ℝ) = (x i : ℝ) + if i = a then 1 else 0 := by
  rw [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp

theorem lin_add_single (w : Fin d → ℝ) (x : Site d) (a : Fin d) :
    lin w (x + Pi.single a 1) - lin w x = w a := by
  simp only [lin, cast_add_single, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem quad_add_single (t : Fin d → Fin d → ℝ) (x : Site d) (a : Fin d) :
    quad t (x + Pi.single a 1) - quad t x = lin (fun j => t a j + t j a) x + t a a := by
  have h : ∀ i j : Fin d, t i j * (((x + Pi.single a 1 : Site d) i : ℤ) : ℝ) *
      (((x + Pi.single a 1 : Site d) j : ℤ) : ℝ) =
      t i j * x i * x j + (if i = a then t a j * x j else 0) + (if j = a then t i a * x i else 0)
        + (if i = a then (if j = a then t a a else 0) else 0) := by
    intro i j; rw [cast_add_single, cast_add_single]; split_ifs <;> subst_vars <;> ring
  simp only [quad, lin, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, add_mul]
  ring

theorem fdiff_one (a : Fin d) (g : Site d → ℝ) (x : Site d) :
    fdiff [a] g x = g (x + Pi.single a 1) - g x := rfl

theorem fdiff_two (a b : Fin d) (g : Site d → ℝ) (x : Site d) :
    fdiff [a, b] g x = fdiff [a] g (x + Pi.single b 1) - fdiff [a] g x := rfl

theorem fdiff_sub2 (a b : Fin d) (g p : Site d → ℝ) (x : Site d) :
    fdiff [a, b] (fun y => g y - p y) x = fdiff [a, b] g x - fdiff [a, b] p x := by
  simp only [fdiff_two, fdiff_one]; ring

theorem fdiff_comm (a b : Fin d) (g : Site d → ℝ) (x : Site d) :
    fdiff [a, b] g x = fdiff [b, a] g x := by
  simp only [fdiff_two, fdiff_one]; rw [add_right_comm x (Pi.single a 1) (Pi.single b 1)]; ring

theorem fdiff_quad (t : Fin d → Fin d → ℝ) (a b : Fin d) (x : Site d) :
    fdiff [a, b] (quad t) x = t a b + t b a := by
  rw [fdiff_two, fdiff_one, fdiff_one, quad_add_single, quad_add_single]
  have := lin_add_single (fun j => t a j + t j a) x b
  linarith

theorem stencilTop_three (a b c : Fin d) :
    (stencilTop [a, b, c] : Site d) = Pi.single a 1 + Pi.single b 1 + Pi.single c 1 := by
  funext k
  simp only [stencilTop, List.count_cons, List.count_nil, beq_iff_eq, Pi.add_apply,
    Pi.single_apply, @eq_comm _ a k, @eq_comm _ b k, @eq_comm _ c k]
  push_cast; ring

/-- The upper corner of the cube of side `M` at `x0`. -/
def hiM (x0 : Site d) (M : ℕ) : Site d := fun k => x0 k + M

/-- The upper corner of the points whose step in direction `a` stays in the cube. -/
def hi1 (x0 : Site d) (M : ℕ) (a : Fin d) : Site d :=
  fun k => x0 k + M - (Pi.single a (1 : ℤ) : Fin d → ℤ) k

/-- The upper corner of the points whose steps in directions `a` and `b` stay in the cube. -/
def hi2 (x0 : Site d) (M : ℕ) (a b : Fin d) : Site d :=
  fun k => x0 k + M - (Pi.single a (1 : ℤ) : Fin d → ℤ) k - (Pi.single b (1 : ℤ) : Fin d → ℤ) k

theorem hi2_comm (x0 : Site d) (M : ℕ) (a b : Fin d) : hi2 x0 M a b = hi2 x0 M b a := by
  funext k; exact sub_right_comm _ _ _

theorem incl0 {x0 x : Site d} {M : ℕ} {a : Fin d}
    (h : x ∈ (box x0 (hiM x0 M)).filter (fun x => x + Pi.single a 1 ∈ box x0 (hiM x0 M))) :
    x ∈ box x0 (hi1 x0 M a) := by
  simp only [Finset.mem_filter, mem_box, Pi.add_apply, hiM, hi1] at h ⊢
  intro k; have := h.1 k; have := h.2 k; have := single_nonneg a k; omega

theorem incl1 {x0 x : Site d} {M : ℕ} {a b : Fin d}
    (h : x ∈ (box x0 (hi1 x0 M a)).filter (fun x => x + Pi.single b 1 ∈ box x0 (hi1 x0 M a))) :
    x ∈ box x0 (hi2 x0 M a b) := by
  simp only [Finset.mem_filter, mem_box, Pi.add_apply, hi1, hi2] at h ⊢
  intro k; have := h.1 k; have := h.2 k; have := single_nonneg a k; have := single_nonneg b k
  omega

theorem incl2 {x0 x : Site d} {M : ℕ} {a b c : Fin d}
    (h : x ∈ (box x0 (hi2 x0 M a b)).filter
      (fun x => x + Pi.single c 1 ∈ box x0 (hi2 x0 M a b))) :
    x ∈ (box x0 (hiM x0 M)).filter (fun x => x + stencilTop [a, b, c] ∈ box x0 (hiM x0 M)) := by
  simp only [Finset.mem_filter, mem_box, stencilTop_three, Pi.add_apply, hiM, hi2] at h ⊢
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> have := h.1 k <;> have := h.2 k <;>
    have := single_nonneg a k <;> have := single_nonneg b k <;> have := single_nonneg c k <;> omega

/-- The part of the third-difference energy in the directions `a`, `b`, `c`. -/
noncomputable def tPart (U : Finset (Site d)) (g : Site d → ℝ) (a b c : Fin d) : ℝ :=
  ∑ x ∈ U.filter (fun x => x + stencilTop [a, b, c] ∈ U), fdiff [a, b, c] g x ^ 2

theorem sum_sym_half (X : Fin d → Fin d → ℝ) :
    ∑ a, ∑ b, (X a b + X b a) / 2 = ∑ a, ∑ b, X a b := by
  have h : ∑ a : Fin d, ∑ b : Fin d, X b a = ∑ a, ∑ b, X a b := Finset.sum_comm
  have h2 : ∑ a : Fin d, ∑ b : Fin d, (X a b + X b a) / 2 =
      (∑ a, ∑ b, X a b + ∑ a, ∑ b, X b a) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  rw [h2, h]; ring

/-- A constant plus a linear function plus a quadratic form is a polynomial of degree at most 2. -/
theorem exists_poly (c0 : ℝ) (l : Fin d → ℝ) (t : Fin d → Fin d → ℝ) :
    ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ 2 ∧
      ∀ x, peval q x = c0 + lin l x + quad t x := by
  refine ⟨MvPolynomial.C c0 + ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i +
      ∑ i, ∑ j, MvPolynomial.C (t i j) * MvPolynomial.X i * MvPolynomial.X j, ?_, fun x => ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [MvPolynomial.totalDegree_C]; all_goals omega
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
        (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; all_goals omega
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
        MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  · simp only [peval, lin, quad, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]

/-- The inequality on the box form of the cube: fit the quadratic part to the second differences,
the linear part to the first differences, then the constant; each step costs a factor `d M^2`. -/
theorem main_bound (M : ℕ) (x0 : Site d) (g : Site d → ℝ) :
    ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ 2 ∧
      ∑ x ∈ box x0 (hiM x0 M), (g x - peval q x) ^ 2 ≤
        (d : ℝ) ^ 3 * (M : ℝ) ^ 6 * thirdEnergy (box x0 (hiM x0 M)) g := by
  set B0 := box x0 (hiM x0 M) with hB0
  have hs2 : ∀ a b : Fin d, ∀ k, hi2 x0 M a b k ≤ x0 k + M := fun a b k => by
    simp only [hi2]; have := single_nonneg a k; have := single_nonneg b k; omega
  have hs1 : ∀ a : Fin d, ∀ k, hi1 x0 M a k ≤ x0 k + M := fun a k => by
    simp only [hi1]; have := single_nonneg a k; omega
  -- Second differences are close to constants.
  choose c hc using fun a b => poincare1 M x0 (hi2 x0 M a b) (hs2 a b) (fdiff [a, b] g)
  have hE2 : ∀ a b : Fin d,
      energy1 (box x0 (hi2 x0 M a b)) (fdiff [a, b] g) ≤ ∑ e : Fin d, tPart B0 g a b e := by
    intro a b; unfold energy1; refine Finset.sum_le_sum fun e _ => ?_
    show ∑ x ∈ _, fdiff [a, b, e] g x ^ 2 ≤ _
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => incl2 hx) (fun _ _ _ => sq_nonneg _)
  have hc2 : ∀ a b : Fin d, ∑ x ∈ box x0 (hi2 x0 M a b), (fdiff [a, b] g x - c a b) ^ 2 ≤
      d * M ^ 2 * ∑ e : Fin d, tPart B0 g a b e := fun a b =>
    (hc a b).trans (mul_le_mul_of_nonneg_left (hE2 a b) (by positivity))
  -- Remove the symmetrized quadratic form.
  obtain ⟨t, ht⟩ : ∃ t : Fin d → Fin d → ℝ, ∀ i j, t i j = (c i j + c j i) / 4 :=
    ⟨_, fun _ _ => rfl⟩
  have hstep2 : ∀ a b : Fin d,
      ∑ x ∈ box x0 (hi2 x0 M a b), fdiff [a, b] (fun y => g y - quad t y) x ^ 2 ≤
        d * M ^ 2 * ((∑ e, tPart B0 g a b e + ∑ e, tPart B0 g b a e) / 2) := by
    intro a b; have h1 := hc2 a b; have h2 := hc2 b a; rw [hi2_comm] at h2
    have h3 : ∑ x ∈ box x0 (hi2 x0 M a b), fdiff [a, b] (fun y => g y - quad t y) x ^ 2 ≤
        (∑ x ∈ box x0 (hi2 x0 M a b), (fdiff [a, b] g x - c a b) ^ 2 +
          ∑ x ∈ box x0 (hi2 x0 M a b), (fdiff [b, a] g x - c b a) ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_le_sum fun x _ => ?_
      rw [fdiff_sub2, fdiff_quad, ht a b, ht b a, fdiff_comm b a]
      have key : ((fdiff [a, b] g x - c a b) ^ 2 + (fdiff [a, b] g x - c b a) ^ 2) / 2 -
          (fdiff [a, b] g x - ((c a b + c b a) / 4 + (c b a + c a b) / 4)) ^ 2 =
            (c a b - c b a) ^ 2 / 4 := by ring
      nlinarith [key, sq_nonneg (c a b - c b a)]
    linarith
  -- First differences of the remainder are close to constants.
  choose l hl using fun a =>
    poincare1 M x0 (hi1 x0 M a) (hs1 a) (fdiff [a] (fun y => g y - quad t y))
  have hE1 : ∀ a : Fin d, energy1 (box x0 (hi1 x0 M a)) (fdiff [a] (fun y => g y - quad t y)) ≤
      ∑ b : Fin d, ∑ x ∈ box x0 (hi2 x0 M a b), fdiff [a, b] (fun y => g y - quad t y) x ^ 2 := by
    intro a; unfold energy1; refine Finset.sum_le_sum fun b _ => ?_
    show ∑ x ∈ _, fdiff [a, b] (fun y => g y - quad t y) x ^ 2 ≤ _
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => incl1 hx) (fun _ _ _ => sq_nonneg _)
  have hstep3 : ∀ a : Fin d,
      ∑ x ∈ box x0 (hi1 x0 M a), (fdiff [a] (fun y => g y - quad t y) x - l a) ^ 2 ≤ d * M ^ 2 *
        ∑ b : Fin d, d * M ^ 2 * ((∑ e, tPart B0 g a b e + ∑ e, tPart B0 g b a e) / 2) := fun a =>
    (hl a).trans (mul_le_mul_of_nonneg_left
      ((hE1 a).trans (Finset.sum_le_sum fun b _ => hstep2 a b)) (by positivity))
  -- The final remainder is close to a constant.
  obtain ⟨c0, hc0⟩ := poincare1 M x0 (hiM x0 M) (fun k => le_of_eq rfl)
    (fun y => g y - quad t y - lin l y)
  have hE0 : energy1 B0 (fun y => g y - quad t y - lin l y) ≤
      ∑ a : Fin d, ∑ x ∈ box x0 (hi1 x0 M a), (fdiff [a] (fun y => g y - quad t y) x - l a) ^ 2 := by
    simp only [energy1]; refine Finset.sum_le_sum fun a _ => ?_
    have heq : ∀ x, g (x + Pi.single a 1) - quad t (x + Pi.single a 1) -
        lin l (x + Pi.single a 1) - (g x - quad t x - lin l x) =
          fdiff [a] (fun y => g y - quad t y) x - l a := by
      intro x; rw [fdiff_one, ← lin_add_single l x a]; ring
    calc _ = ∑ x ∈ B0.filter (fun x => x + Pi.single a 1 ∈ B0),
          (fdiff [a] (fun y => g y - quad t y) x - l a) ^ 2 :=
          Finset.sum_congr rfl fun x _ => by rw [← heq x]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => incl0 hx)
          (fun _ _ _ => sq_nonneg _)
  obtain ⟨q, hqdeg, hqev⟩ := exists_poly c0 l t
  refine ⟨q, hqdeg, ?_⟩
  have hthird : thirdEnergy B0 g = ∑ a, ∑ b, ∑ e, tPart B0 g a b e := rfl
  calc ∑ x ∈ B0, (g x - peval q x) ^ 2 = ∑ x ∈ B0, (g x - quad t x - lin l x - c0) ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [hqev x]; ring
    _ ≤ d * M ^ 2 * energy1 B0 (fun y => g y - quad t y - lin l y) := hc0
    _ ≤ (d : ℝ) * (M : ℝ) ^ 2 * ∑ a : Fin d, (d : ℝ) * (M : ℝ) ^ 2 * ∑ b : Fin d,
          (d : ℝ) * (M : ℝ) ^ 2 * ((∑ e, tPart B0 g a b e + ∑ e, tPart B0 g b a e) / 2) :=
        mul_le_mul_of_nonneg_left (hE0.trans (Finset.sum_le_sum fun a _ => hstep3 a))
          (by positivity)
    _ = _ := by
        rw [hthird, ← sum_sym_half (fun a b => ∑ e, tPart B0 g a b e)]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The translated cube is the box between its lower corner and its upper corner. -/
theorem shift_cube_eq (x0 : Site d) (M : ℕ) :
    ArwDensity.shift d x0 (cube d M) = box x0 (hiM x0 M) := by
  ext y; exact (mem_shift_cube x0 M y).trans mem_box.symm

end GsThirdDiffPoincare

/-- Poincaré inequality for third differences: on a lattice cube of side `M`, a function is within
`C M^6` times its third-difference energy, in squared sum, of a polynomial of degree at most two. -/
theorem ThirdDiffPoincare_of : ThirdDiffPoincare := by
  intro d hd
  refine ⟨(d : ℝ) ^ 3, pow_pos (by exact_mod_cast (show 0 < d by omega)) 3, fun M _ x0 g => ?_⟩
  rw [GsThirdDiffPoincare.shift_cube_eq]; exact GsThirdDiffPoincare.main_bound M x0 g

end ArwStacks
