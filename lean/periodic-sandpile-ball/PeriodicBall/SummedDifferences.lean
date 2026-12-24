import PeriodicBall.Root
import LaplacianGrowth.Sandpile.ParallelLemmas

/-!
# Row 23: the summed first differences of the killed Green function

Log lines 12-16 and 40-47 (AI-generated text, unverified): the identity for a cut-off function, the
Cauchy-Schwarz inequality on dyadic shells `s ≤ |y - x| < 2s`, and the sum over the scales. The
pointwise bounds (row 22) and the equation of the killed Green function (row 21) are hypotheses.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

open Digraph

noncomputable section

namespace SummedDiff

variable {d : ℕ}

/-! ## Distances and steps -/

/-- The distance of the cells `x` and `y`. -/
def rad (x y : Cell d) : ℝ := ‖cellPoint (y - x)‖

theorem cellPoint_add (x y : Cell d) : cellPoint (x + y) = cellPoint x + cellPoint y := by
  ext j
  simp [cellPoint]

theorem cellPoint_sub (x y : Cell d) : cellPoint (x - y) = cellPoint x - cellPoint y := by
  ext j
  simp [cellPoint]

theorem step_true (j : Fin d) : step (j, true) = -step (j, false) := by
  ext k
  by_cases h : k = j
  · subst h
    simp [step]
  · simp [step, h]

theorem norm_step (i : Dir d) : ‖cellPoint (step i)‖ = 1 := by
  obtain ⟨j, b⟩ := i
  have h : cellPoint (step (j, b)) = EuclideanSpace.single j (if b then (-1 : ℝ) else 1) := by
    ext k
    by_cases hk : k = j
    · subst hk
      cases b <;> simp [cellPoint, step]
    · cases b <;> simp [cellPoint, step, hk]
  rw [h, PiLp.norm_single]
  cases b <;> simp

theorem rad_nonneg (x y : Cell d) : 0 ≤ rad x y := norm_nonneg _

theorem rad_self (x : Cell d) : rad x x = 0 := by
  have h : cellPoint (x - x) = 0 := by rw [cellPoint_sub, sub_self]
  rw [rad, h, norm_zero]

theorem rad_step (x y : Cell d) (i : Dir d) : |rad x (y + step i) - rad x y| ≤ 1 := by
  have h : cellPoint (y + step i - x) = cellPoint (y - x) + cellPoint (step i) := by
    rw [← cellPoint_add]
    congr 1
    abel
  have h1 := abs_norm_sub_norm_le (cellPoint (y - x) + cellPoint (step i)) (cellPoint (y - x))
  rw [add_sub_cancel_left, norm_step] at h1
  unfold rad
  rw [h]
  exact h1

theorem laplacian_eq (f : Cell d → ℝ) (y : Cell d) :
    (zd d).laplacian f y = ∑ i : Dir d, (f (y + step i) - f y) := by
  have h : (zd d).laplacian f y =
      ∑ j : Fin d, ((f (y + Pi.single j 1) - f y) + (f (y - Pi.single j 1) - f y)) :=
    zd_sum_head (fun w => f w - f y) y
  have h0 : ∀ j : Fin d, step (j, false) = Pi.single j 1 := fun j => by simp [step]
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, step_true, h0, ← sub_eq_add_neg, add_comm]

theorem sum_opp (g : Cell d → ℝ) (y : Cell d) :
    ∑ i : Dir d, g (y - step i) = ∑ i : Dir d, g (y + step i) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, step_true, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

theorem card_dir : (Finset.univ : Finset (Dir d)).card = d * 2 := by
  simp [Dir, Fintype.card_prod]

/-! ## Boxes -/

/-- The cells with coordinates within `m` of those of `x`. -/
def box (x : Cell d) (m : ℕ) : Finset (Cell d) :=
  Finset.Icc (x - fun _ => (m : ℤ)) (x + fun _ => (m : ℤ))

theorem card_box (x : Cell d) (m : ℕ) : (box x m).card = (2 * m + 1) ^ d := by
  have h : ∀ i : Fin d, (Finset.Icc ((x - fun _ => (m : ℤ) : Cell d) i)
      ((x + fun _ => (m : ℤ) : Cell d) i)).card = 2 * m + 1 := by
    intro i
    rw [Int.card_Icc]
    simp only [Pi.sub_apply, Pi.add_apply]
    omega
  unfold box
  rw [Pi.card_Icc, Finset.prod_congr rfl fun i _ => h i]
  simp

theorem mem_box {x y : Cell d} {m : ℕ} (h : rad x y ≤ m) : y ∈ box x m := by
  have hj : ∀ j, |y j - x j| ≤ (m : ℤ) := by
    intro j
    have h1 : ‖cellPoint (y - x) j‖ ≤ ‖cellPoint (y - x)‖ := PiLp.norm_apply_le _ j
    have h2 : ‖cellPoint (y - x) j‖ = ((|y j - x j| : ℤ) : ℝ) := by
      simp [cellPoint, Real.norm_eq_abs]
    have h3 : ((|y j - x j| : ℤ) : ℝ) ≤ (m : ℝ) := by
      rw [← h2]
      exact h1.trans h
    exact_mod_cast h3
  unfold box
  rw [Finset.mem_Icc, Pi.le_def, Pi.le_def]
  constructor
  · intro j
    have := (abs_le.1 (hj j)).1
    simp only [Pi.sub_apply]
    omega
  · intro j
    have := (abs_le.1 (hj j)).2
    simp only [Pi.add_apply]
    omega

/-! ## The identity for a cut-off function -/

theorem finite_support {G f : Cell d → ℝ} (hG : (Function.support G).Finite)
    (h : ∀ y, G y = 0 → (∀ i : Dir d, G (y + step i) = 0) → (∀ i : Dir d, G (y - step i) = 0) →
      f y = 0) : (Function.support f).Finite := by
  have h1 : (⋃ i : Dir d, (fun y => y + step i) ⁻¹' Function.support G).Finite :=
    Set.finite_iUnion fun i => hG.preimage fun a _ b _ hab => add_right_cancel hab
  have h2 : (⋃ i : Dir d, (fun y => y - step i) ⁻¹' Function.support G).Finite :=
    Set.finite_iUnion fun i => hG.preimage fun a _ b _ hab => sub_left_injective hab
  refine (hG.union (h1.union h2)).subset fun y hy => ?_
  by_contra hn
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Function.mem_support, not_or,
    not_exists, not_not] at hn
  exact hy (h y hn.1 hn.2.1 hn.2.2)

theorem finsum_shift (F : Cell d → Dir d → ℝ)
    (hF : ∀ i, (Function.support fun y => F y i).Finite) :
    ∑ᶠ y, ∑ i, F (y + step i) i = ∑ᶠ y, ∑ i, F y i := by
  have hF' : ∀ i, (Function.support fun y => F (y + step i) i).Finite := fun i =>
    (hF i).preimage fun a _ b _ hab => add_right_cancel hab
  rw [finsum_sum_comm Finset.univ (fun y i => F (y + step i) i) fun i _ => hF' i,
    finsum_sum_comm Finset.univ (fun y i => F y i) fun i _ => hF i]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact finsum_comp_equiv (Equiv.addRight (step i)) (f := fun y => F y i)

/-- Log lines 40-43, over ordered pairs: the energy of `χ G` is that of `χ` with the weight
`G(y) G(z)`, if `χ² G ΔG = 0`. -/
theorem energy_eq (G χ : Cell d → ℝ) (hG : (Function.support G).Finite)
    (h0 : ∀ y, χ y ^ 2 * G y * ∑ i : Dir d, (G (y + step i) - G y) = 0) :
    ∑ᶠ y, ∑ i : Dir d, (χ (y + step i) * G (y + step i) - χ y * G y) ^ 2 =
      ∑ᶠ y, ∑ i : Dir d, (χ (y + step i) - χ y) ^ 2 * (G y * G (y + step i)) := by
  set F : Cell d → Dir d → ℝ := fun y i => χ y ^ 2 * G y * (G y - G (y - step i)) with hFdef
  have hF : ∀ i, (Function.support fun y => F y i).Finite := fun i =>
    finite_support hG fun y h _ _ => by simp [hFdef, h]
  have hpt : ∀ y, ∑ i : Dir d, (χ (y + step i) * G (y + step i) - χ y * G y) ^ 2 =
      ∑ i : Dir d, (χ (y + step i) - χ y) ^ 2 * (G y * G (y + step i)) +
        ∑ i : Dir d, F (y + step i) i := by
    intro y
    have h1 : ∀ i : Dir d, (χ (y + step i) * G (y + step i) - χ y * G y) ^ 2 =
        ((χ (y + step i) - χ y) ^ 2 * (G y * G (y + step i)) + F (y + step i) i) -
          χ y ^ 2 * G y * (G (y + step i) - G y) := by
      intro i
      simp only [hFdef, add_sub_cancel_right]
      ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum, h0 y,
      sub_zero, Finset.sum_add_distrib]
  have hA : (Function.support fun y =>
      ∑ i : Dir d, (χ (y + step i) - χ y) ^ 2 * (G y * G (y + step i))).Finite :=
    finite_support hG fun y h _ _ => by simp [h]
  have hB : (Function.support fun y => ∑ i : Dir d, F (y + step i) i).Finite :=
    finite_support hG fun y _ h _ => Finset.sum_eq_zero fun i _ => by simp [hFdef, h i]
  have hzero : ∑ᶠ y, ∑ i, F y i = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    have h2 : ∑ i, F y i = -(χ y ^ 2 * G y * ∑ i : Dir d, (G (y + step i) - G y)) := by
      simp only [hFdef]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_opp G y]
      ring
    rw [h2, h0 y, neg_zero]
  rw [finsum_congr hpt, finsum_add_distrib hA hB, finsum_shift F hF, hzero, add_zero]

/-! ## The cut-off function -/

/-- One for `3s/4 ≤ ρ ≤ 3s`, zero outside `[s/2, 4s]`, Lipschitz with constant `4/s`. -/
def cut (s ρ : ℝ) : ℝ := max 0 (min 1 (min ((ρ - s / 2) * (4 / s)) (4 - ρ / s)))

theorem cut_one {s ρ : ℝ} (hs : 0 < s) (h1 : 3 / 4 * s ≤ ρ) (h2 : ρ ≤ 3 * s) : cut s ρ = 1 := by
  have a : 1 ≤ (ρ - s / 2) * (4 / s) := by
    rw [← mul_div_assoc, le_div_iff₀ hs]
    linarith
  have b : 1 ≤ 4 - ρ / s := by
    have : ρ / s ≤ 3 := (div_le_iff₀ hs).2 h2
    linarith
  unfold cut
  rw [min_eq_left (le_min a b), max_eq_right zero_le_one]

theorem cut_zero_low {s ρ : ℝ} (hs : 0 < s) (h : ρ ≤ s / 2) : cut s ρ = 0 := by
  have a : (ρ - s / 2) * (4 / s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  unfold cut
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans a))

theorem cut_zero_high {s ρ : ℝ} (hs : 0 < s) (h : 4 * s ≤ ρ) : cut s ρ = 0 := by
  have a : 4 - ρ / s ≤ 0 := by
    have : 4 ≤ ρ / s := (le_div_iff₀ hs).2 h
    linarith
  unfold cut
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans a))

theorem cut_lip {s a b : ℝ} (hs : 0 < s) (h : |a - b| ≤ 1) : |cut s a - cut s b| ≤ 4 / s := by
  have h4 : 0 ≤ 4 / s := by positivity
  have h1 : |(a - s / 2) * (4 / s) - (b - s / 2) * (4 / s)| ≤ 4 / s := by
    rw [← sub_mul, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg h4]
    exact mul_le_of_le_one_left h4 h
  have h2 : |4 - a / s - (4 - b / s)| ≤ 4 / s := by
    have e : 4 - a / s - (4 - b / s) = -((a - b) / s) := by ring
    rw [e, abs_neg, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  unfold cut
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using h4) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using h4) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2)

/-! ## One shell -/

/-- Log lines 40-45: the differences on `s ≤ |y - x| < 2s`, if `G ≤ M` on `s/4 ≤ |y - x| ≤ 5s`. -/
theorem shell_le (x : Cell d) (G : Cell d → ℝ) (hG : (Function.support G).Finite)
    (hpos : ∀ y, 0 ≤ G y) (hL : ∀ y, y ≠ x → G y * ∑ i : Dir d, (G (y + step i) - G y) = 0)
    (s : ℕ) (hs : 8 ≤ s) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ y, (s : ℝ) / 4 ≤ rad x y → rad x y ≤ 5 * s → G y ≤ M)
    (S : Finset (Cell d)) (hS : ∀ y ∈ S, (s : ℝ) ≤ rad x y ∧ rad x y < 2 * s) :
    ∑ y ∈ S, ∑ i : Dir d, |G (y + step i) - G y| ≤
      (11 * (s : ℝ)) ^ d * (2 * d) * (4 / s) * M := by
  have hs8 : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  set χ : Cell d → ℝ := fun y => cut s (rad x y) with hχ
  set B : Finset (Cell d) := box x (5 * s) with hB
  set N : ℝ := (B.card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hNle : N ≤ (11 * (s : ℝ)) ^ d := by
    rw [hN, hB, card_box]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hSB : S ⊆ B := fun y hy => mem_box (by
    push_cast
    linarith [(hS y hy).2])
  have hSN : (S.card : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast Finset.card_le_card hSB
  have h0 : ∀ y, χ y ^ 2 * G y * ∑ i : Dir d, (G (y + step i) - G y) = 0 := by
    intro y
    by_cases hy : y = x
    · have : χ y = 0 := by
        simp only [hχ, hy, rad_self]
        exact cut_zero_low hs0 (by positivity)
      rw [this]
      ring
    · rw [mul_assoc, hL y hy, mul_zero]
  have hE := energy_eq G χ hG h0
  -- the right side of the identity
  have hterm : ∀ (y : Cell d) (i : Dir d),
      (χ (y + step i) - χ y) ^ 2 * (G y * G (y + step i)) ≤ (4 / s) ^ 2 * M ^ 2 := by
    intro y i
    have hr := abs_le.1 (rad_step x y i)
    have hlip : |χ (y + step i) - χ y| ≤ 4 / s := cut_lip hs0 (rad_step x y i)
    have hnn : (0 : ℝ) ≤ (4 / s) ^ 2 * M ^ 2 := by positivity
    by_cases hlow : rad x y < (s : ℝ) / 4 + 1
    · have e1 : χ y = 0 := cut_zero_low hs0 (by linarith)
      have e2 : χ (y + step i) = 0 := cut_zero_low hs0 (by linarith [hr.2])
      rw [e1, e2]
      simpa using hnn
    by_cases hhigh : 4 * (s : ℝ) + 1 < rad x y
    · have e1 : χ y = 0 := cut_zero_high hs0 (by linarith)
      have e2 : χ (y + step i) = 0 := cut_zero_high hs0 (by linarith [hr.1])
      rw [e1, e2]
      simpa using hnn
    have a1 : G y ≤ M := hM y (by linarith) (by linarith)
    have a2 : G (y + step i) ≤ M := hM _ (by linarith [hr.1]) (by linarith [hr.2])
    have b1 : (χ (y + step i) - χ y) ^ 2 ≤ (4 / s) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    have b2 : G y * G (y + step i) ≤ M ^ 2 := by
      rw [sq]
      exact mul_le_mul a1 a2 (hpos _) hM0
    exact mul_le_mul b1 b2 (mul_nonneg (hpos _) (hpos _)) (by positivity)
  have hsupp : (Function.support fun y =>
      ∑ i : Dir d, (χ (y + step i) - χ y) ^ 2 * (G y * G (y + step i))) ⊆ (B : Set (Cell d)) := by
    intro y hy
    by_contra hn
    have hfar : 5 * (s : ℝ) < rad x y := by
      by_contra hle
      refine hn (Finset.mem_coe.2 (mem_box ?_))
      push_cast
      exact not_lt.1 hle
    refine hy (Finset.sum_eq_zero fun i _ => ?_)
    have hr := abs_le.1 (rad_step x y i)
    have e1 : χ y = 0 := cut_zero_high hs0 (by linarith)
    have e2 : χ (y + step i) = 0 := cut_zero_high hs0 (by linarith [hr.1])
    rw [e1, e2]
    ring
  have hR : ∑ᶠ y, ∑ i : Dir d, (χ (y + step i) - χ y) ^ 2 * (G y * G (y + step i)) ≤
      N * (2 * d * ((4 / s) ^ 2 * M ^ 2)) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    calc ∑ y ∈ B, ∑ i : Dir d, (χ (y + step i) - χ y) ^ 2 * (G y * G (y + step i))
        ≤ ∑ _y ∈ B, 2 * d * ((4 / s) ^ 2 * M ^ 2) := by
          refine Finset.sum_le_sum fun y _ => ?_
          calc ∑ i : Dir d, (χ (y + step i) - χ y) ^ 2 * (G y * G (y + step i))
              ≤ ∑ _i : Dir d, (4 / (s : ℝ)) ^ 2 * M ^ 2 := Finset.sum_le_sum fun i _ => hterm y i
            _ = 2 * d * ((4 / s) ^ 2 * M ^ 2) := by
              rw [Finset.sum_const, card_dir, nsmul_eq_mul]
              push_cast
              ring
      _ = N * (2 * d * ((4 / s) ^ 2 * M ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- the left side of the identity
  have hfin : (Function.support fun y =>
      ∑ i : Dir d, (χ (y + step i) * G (y + step i) - χ y * G y) ^ 2).Finite :=
    finite_support hG fun y h h' _ => Finset.sum_eq_zero fun i _ => by simp [h, h' i]
  have hLeft : ∑ y ∈ S, ∑ i : Dir d, (G (y + step i) - G y) ^ 2 ≤
      ∑ᶠ y, ∑ i : Dir d, (χ (y + step i) * G (y + step i) - χ y * G y) ^ 2 := by
    classical
    have hsub : (Function.support fun y =>
        ∑ i : Dir d, (χ (y + step i) * G (y + step i) - χ y * G y) ^ 2) ⊆
          ((hfin.toFinset ∪ S : Finset (Cell d)) : Set (Cell d)) := by
      intro y hy
      exact Finset.mem_coe.2 (Finset.mem_union_left _ (hfin.mem_toFinset.2 hy))
    rw [finsum_eq_sum_of_support_subset _ hsub]
    calc ∑ y ∈ S, ∑ i : Dir d, (G (y + step i) - G y) ^ 2
        = ∑ y ∈ S, ∑ i : Dir d, (χ (y + step i) * G (y + step i) - χ y * G y) ^ 2 := by
          refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun i _ => ?_
          have hr := abs_le.1 (rad_step x y i)
          have hy' := hS y hy
          have e1 : χ y = 1 := cut_one hs0 (by linarith [hy'.1]) (by linarith [hy'.2])
          have e2 : χ (y + step i) = 1 :=
            cut_one hs0 (by linarith [hy'.1, hr.1]) (by linarith [hy'.2, hr.2])
          rw [e1, e2, one_mul, one_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun y _ _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  -- Cauchy-Schwarz
  have hCS : (∑ y ∈ S, ∑ i : Dir d, |G (y + step i) - G y|) ^ 2 ≤
      (S.card * (d * 2) : ℝ) * ∑ y ∈ S, ∑ i : Dir d, (G (y + step i) - G y) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S ×ˢ (Finset.univ : Finset (Dir d)))
      (f := fun q => |G (q.1 + step q.2) - G q.1|)
    rw [Finset.sum_product, Finset.sum_product, Finset.card_product, card_dir] at h
    simp only [sq_abs] at h
    push_cast at h
    exact h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hNle (by positivity)) (by positivity)) hM0)
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsum := (hLeft.trans_eq hE).trans hR
  calc (∑ y ∈ S, ∑ i : Dir d, |G (y + step i) - G y|) ^ 2
      ≤ (S.card * (d * 2) : ℝ) * ∑ y ∈ S, ∑ i : Dir d, (G (y + step i) - G y) ^ 2 := hCS
    _ ≤ (N * (d * 2)) * (N * (2 * d * ((4 / s) ^ 2 * M ^ 2))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hSN (by positivity)) hsum ?_ (by positivity)
        exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    _ = (N * (2 * d) * (4 / s) * M) ^ 2 := by ring

/-! ## The pointwise bounds on a shell -/

/-- Log lines 46-47: on the shell of size `s` the three bounds of row 22 give
`s^(1-d) min(√(s t), t)`, up to a constant. -/
theorem point_bound (hd : 2 ≤ d) {C g r t s : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (ht : 1 ≤ t)
    (h1 : s / 4 ≤ r) (h2 : r ≤ 5 * s)
    (b1 : t ≤ r → g ≤ C * t * r ^ (1 - (d : ℝ)))
    (b2 : r < t → 3 ≤ d → g ≤ C * (1 + r) ^ (2 - (d : ℝ)))
    (b3 : r < t → d = 2 → g ≤ C * (1 + Real.log (2 * t / (1 + r)))) :
    g ≤ 3 * C * 4 ^ d * (s / s ^ d) * min √(s * t) t := by
  have ht0 : 0 < t := by linarith
  have hr : 0 < r := by linarith
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set w : ℝ := √(s * t) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hww : w ^ 2 = s * t := Real.sq_sqrt (by positivity)
  set P : ℝ := 4 ^ d * (s / s ^ d) with hP
  have hP0 : 0 < P := by positivity
  have hrP : r ^ (1 - (d : ℝ)) ≤ P := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans ?_
    rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_natCast, div_pow, hP]
    have hsd : 0 < s ^ d := by positivity
    have e : s / 4 / (s ^ d / 4 ^ d) = 1 / 4 * (4 ^ d * (s / s ^ d)) := by
      field_simp
    rw [e]
    have : 0 < 4 ^ d * (s / s ^ d) := by positivity
    linarith
  -- a number `q ≤ t` with `q² ≤ 5 s t` is at most three times the minimum
  have key : ∀ q : ℝ, 0 ≤ q → q ≤ t → q ≤ 5 * s → q ≤ 3 * min w t := by
    intro q hq hqt hqs
    have hq2 : q ^ 2 ≤ (3 * w) ^ 2 := by
      have : q * q ≤ (5 * s) * t := mul_le_mul hqs hqt hq (by positivity)
      nlinarith [mul_pos hs ht0]
    have hq3 : q ≤ 3 * w := le_of_sq_le_sq hq2 (by positivity)
    rcases le_total w t with h | h
    · rw [min_eq_left h]
      exact hq3
    · rw [min_eq_right h]
      linarith
  have fin : ∀ q : ℝ, q ≤ 3 * min w t → g ≤ C * (q * P) →
      g ≤ 3 * C * 4 ^ d * (s / s ^ d) * min w t := by
    intro q hq hg
    have h3 : C * (q * P) ≤ C * (3 * min w t * P) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hP0.le) hC
    refine (hg.trans h3).trans_eq ?_
    rw [hP]
    ring
  rcases le_or_gt t r with h | h
  · refine fin t (key t ht0.le le_rfl (h.trans h2)) ((b1 h).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrP ht0.le) hC
  · rcases Nat.lt_or_ge 2 d with h3 | h3
    · refine fin r (key r hr.le h.le h2) ((b2 h h3).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ hC
      have h3' : (3 : ℝ) ≤ d := by exact_mod_cast h3
      calc (1 + r) ^ (2 - (d : ℝ)) ≤ r ^ (2 - (d : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith)
        _ = r * r ^ (1 - (d : ℝ)) := by
            rw [show (2 : ℝ) - d = 1 + (1 - d) by ring, Real.rpow_add hr, Real.rpow_one]
        _ ≤ r * P := mul_le_mul_of_nonneg_left hrP hr.le
    · have hd2 : d = 2 := le_antisymm h3 hd
      refine fin (3 * min w t) le_rfl ((b3 h hd2).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ hC
      have hP2 : P = 16 / s := by
        rw [hP, hd2]
        field_simp
        norm_num
      have hst : s < 4 * t := by linarith
      have hwt : w ≤ 2 * t := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [hww]
        nlinarith
      have hm : w / 2 ≤ min w t := le_min (by linarith) (by linarith)
      have hlog : Real.log (2 * t / (1 + r)) ≤ 2 * (3 * (w / s) - 1) := by
        have hq : 0 < 3 * (w / s) := by positivity
        have a1 : 2 * t / (1 + r) ≤ (3 * (w / s)) ^ 2 := by
          have e : (3 * (w / s)) ^ 2 = 9 * t / s := by
            rw [mul_pow, div_pow, hww]
            field_simp
            norm_num
          rw [e, div_le_div_iff₀ (by linarith) hs]
          nlinarith
        calc Real.log (2 * t / (1 + r)) ≤ Real.log ((3 * (w / s)) ^ 2) :=
              Real.log_le_log (by positivity) a1
          _ = 2 * Real.log (3 * (w / s)) := by
              rw [Real.log_pow]
              norm_num
          _ ≤ 2 * (3 * (w / s) - 1) :=
              mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) (by norm_num)
      have hlast : 6 * (w / s) ≤ 3 * min w t * P := by
        rw [hP2]
        have e : 3 * min w t * (16 / s) = 48 * min w t / s := by ring
        rw [e, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hs.le
      linarith

/-- The three bounds of row 22 give `C t` everywhere. -/
theorem crude_bound (hd : 2 ≤ d) {C g r t : ℝ} (hC : 0 ≤ C) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (b1 : t ≤ r → g ≤ C * t * r ^ (1 - (d : ℝ)))
    (b2 : r < t → 3 ≤ d → g ≤ C * (1 + r) ^ (2 - (d : ℝ)))
    (b3 : r < t → d = 2 → g ≤ C * (1 + Real.log (2 * t / (1 + r)))) :
    g ≤ 2 * C * t := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hCt : 0 ≤ C * t := mul_nonneg hC (by linarith)
  rcases le_or_gt t r with h | h
  · refine (b1 h).trans ?_
    have := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (ht.trans h) (by linarith : 1 - (d : ℝ) ≤ 0)) hCt
    linarith
  · rcases Nat.lt_or_ge 2 d with h3 | h3
    · refine (b2 h h3).trans ?_
      have h3' : (3 : ℝ) ≤ d := by exact_mod_cast h3
      have := mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith : 1 ≤ 1 + r) (by linarith : 2 - (d : ℝ) ≤ 0)) hC
      have h5 : C * 1 ≤ C * t := mul_le_mul_of_nonneg_left ht hC
      linarith
    · refine (b3 h (le_antisymm h3 hd)).trans ?_
      have a1 : 0 < 2 * t / (1 + r) := by positivity
      have a2 := Real.log_le_sub_one_of_pos a1
      have a3 : 2 * t / (1 + r) ≤ 2 * t := div_le_self (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_left
        (by linarith : 1 + Real.log (2 * t / (1 + r)) ≤ 2 * t) hC
      linarith

/-! ## The sum over the scales -/

theorem scale_step {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    min √(s * t) t ≤ 8 * t * (Real.log (1 + √(2 * s / t)) - Real.log (1 + √(s / t))) := by
  set v : ℝ := √(s / t) with hv
  have hv0 : 0 < v := Real.sqrt_pos.2 (by positivity)
  have hvv : v ^ 2 = s / t := Real.sq_sqrt (by positivity)
  have h1 : √(s * t) = t * v := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have : t * v * (t * v) = t ^ 2 * v ^ 2 := by ring
    rw [this, hvv]
    field_simp
  have h2 : 1.4 * v ≤ √(2 * s / t) := by
    rw [Real.le_sqrt' (by positivity), mul_pow, hvv]
    have e : 2 * s / t = 2 * (s / t) := by ring
    have : 0 < s / t := by positivity
    rw [e]
    linarith
  have h3 : 0.4 * v / (1 + 1.4 * v) ≤ Real.log (1 + √(2 * s / t)) - Real.log (1 + v) := by
    have a1 : Real.log (1 + 1.4 * v) ≤ Real.log (1 + √(2 * s / t)) :=
      Real.log_le_log (by positivity) (by linarith)
    have a2 := Real.one_sub_inv_le_log_of_pos (x := (1 + 1.4 * v) / (1 + v)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at a2
    have e : 0.4 * v / (1 + 1.4 * v) = 1 - (1 + v) / (1 + 1.4 * v) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity)]
      ring
    rw [e]
    linarith
  have h4 : min v 1 ≤ 8 * (0.4 * v / (1 + 1.4 * v)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    rcases le_total v 1 with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      linarith
  have h5 : min (t * v) t = t * min v 1 := by
    rw [mul_min_of_nonneg _ _ ht.le, mul_one]
  rw [h1, h5]
  calc t * min v 1 ≤ t * (8 * (Real.log (1 + √(2 * s / t)) - Real.log (1 + v))) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
    _ = _ := by ring

theorem scale_sum {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ∑ k ∈ Finset.range K, min √(8 * 2 ^ k * t) t ≤
      8 * t * Real.log (1 + √(8 * 2 ^ K / t)) := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero]
    exact mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [Real.sqrt_nonneg ((8 : ℝ) * 2 ^ 0 / t)]))
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have h := scale_step (s := 8 * 2 ^ K) (t := t) (by positivity) ht
    have e : (2 : ℝ) * (8 * 2 ^ K) = 8 * 2 ^ (K + 1) := by ring
    rw [e] at h
    linarith

/-- The shells and the inner cells cover. -/
theorem dyadic_split (T : Finset (Cell d)) (D ρ : Cell d → ℝ) (hD : ∀ y, 0 ≤ D y) (K : ℕ) :
    ∑ y ∈ T.filter (fun y => ρ y < 8 * 2 ^ K), D y ≤
      ∑ y ∈ T.filter (fun y => ρ y < 8), D y + ∑ k ∈ Finset.range K,
        ∑ y ∈ T.filter (fun y => 8 * 2 ^ k ≤ ρ y ∧ ρ y < 2 * (8 * 2 ^ k)), D y := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    refine le_trans ?_ (add_le_add ih le_rfl)
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have h0 := hD y
    have e : (8 : ℝ) * 2 ^ (K + 1) = 2 * (8 * 2 ^ K) := by ring
    rw [e]
    by_cases a : ρ y < 8 * 2 ^ K
    · rw [if_pos a]
      split_ifs <;> linarith
    · by_cases b : ρ y < 2 * (8 * 2 ^ K)
      · rw [if_neg a, if_pos b, if_pos ⟨not_lt.1 a, b⟩]
        linarith
      · rw [if_neg a, if_neg b, if_neg fun h => b h.2]
        linarith

/-- The last scale: `log (1 + √(40 L / t))` is at most `6 log (2 + L / t)`. -/
theorem log_last {z u : ℝ} (hz : 0 ≤ z) (hu : u ≤ 40 * z) :
    Real.log (1 + √u) ≤ 6 * Real.log (2 + z) := by
  have h1 : √u ≤ 20 * z + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg z]
  have h2 : 1 + √u ≤ (2 + z) ^ 6 := by
    have a : (2 : ℝ) ^ 5 ≤ (2 + z) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    have b : (2 + z) ^ 6 = (2 + z) ^ 5 * (2 + z) := by ring
    have c : (2 : ℝ) ^ 5 * (2 + z) ≤ (2 + z) ^ 5 * (2 + z) :=
      mul_le_mul_of_nonneg_right a (by linarith)
    rw [b]
    linarith
  calc Real.log (1 + √u) ≤ Real.log ((2 + z) ^ 6) :=
        Real.log_le_log (by linarith [Real.sqrt_nonneg u]) h2
    _ = 6 * Real.log (2 + z) := by
        rw [Real.log_pow]
        norm_num

/-! ## The sum of all differences -/

/-- The bound (1) for a function with the properties of rows 21 and 22. -/
theorem summed (hd : 2 ≤ d) {C L t : ℝ} (hC : 0 ≤ C) (hL : 2 ≤ L) (ht : 1 ≤ t) (x : Cell d)
    (G : Cell d → ℝ) (hG : (Function.support G).Finite) (hpos : ∀ y, 0 ≤ G y)
    (hfar : ∀ y, G y ≠ 0 → rad x y ≤ 2 * L)
    (hLap : ∀ y, y ≠ x → G y * ∑ i : Dir d, (G (y + step i) - G y) = 0)
    (b1 : ∀ y, t ≤ rad x y → G y ≤ C * t * rad x y ^ (1 - (d : ℝ)))
    (b2 : ∀ y, rad x y < t → 3 ≤ d → G y ≤ C * (1 + rad x y) ^ (2 - (d : ℝ)))
    (b3 : ∀ y, rad x y < t → d = 2 → G y ≤ C * (1 + Real.log (2 * t / (1 + rad x y)))) :
    ∑ᶠ y, ∑ i : Dir d, |G (y + step i) - G y| ≤
      (17 ^ d * (2 * d) * (2 * C) * 2 + 24 * d * 11 ^ d * 4 ^ d * C * 48) * t *
        Real.log (2 + L / t) := by
  have ht0 : 0 < t := by linarith
  have hz : 0 ≤ L / t := by positivity
  set D : Cell d → ℝ := fun y => ∑ i : Dir d, |G (y + step i) - G y| with hD
  have hD0 : ∀ y, 0 ≤ D y := fun y => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hfin : (Function.support D).Finite :=
    finite_support hG fun y h h' _ => Finset.sum_eq_zero fun i _ => by simp [h, h' i]
  have hG2 : ∀ y, G y ≤ 2 * C * t := fun y =>
    crude_bound hd hC ht (rad_nonneg x y) (b1 y) (b2 y) (b3 y)
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ 2 * L + 1)
    (by norm_num : (1 : ℝ) < 2)
  set T : Finset (Cell d) := hfin.toFinset with hT
  have hTrad : ∀ y ∈ T, rad x y < 8 * 2 ^ (n + 1) := by
    intro y hy
    have hy' : D y ≠ 0 := hfin.mem_toFinset.1 hy
    have hle : rad x y ≤ 2 * L + 1 := by
      by_contra hcon
      have hcon' := not_le.1 hcon
      refine hy' (Finset.sum_eq_zero fun i _ => ?_)
      have e1 : G y = 0 := by
        by_contra hne
        linarith [hfar y hne]
      have e2 : G (y + step i) = 0 := by
        by_contra hne
        linarith [hfar _ hne, (abs_le.1 (rad_step x y i)).1]
      rw [e1, e2]
      simp
    have : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    linarith
  have hsum : ∑ᶠ y, D y = ∑ y ∈ T.filter (fun y => rad x y < 8 * 2 ^ (n + 1)), D y := by
    rw [finsum_eq_sum_of_support_subset D (s := T) (by rw [hT, hfin.coe_toFinset]),
      Finset.filter_true_of_mem hTrad]
  -- the inner cells
  have hinner : ∑ y ∈ T.filter (fun y => rad x y < 8), D y ≤
      17 ^ d * (2 * d) * (2 * C) * t := by
    have hsub : T.filter (fun y => rad x y < 8) ⊆ box x 8 := fun y hy =>
      mem_box (by exact_mod_cast (Finset.mem_filter.1 hy).2.le)
    have hDy : ∀ y, D y ≤ 2 * d * (2 * C * t) := by
      intro y
      calc D y ≤ ∑ _i : Dir d, 2 * C * t := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_le]
            constructor <;> linarith [hpos y, hpos (y + step i), hG2 y, hG2 (y + step i)]
        _ = 2 * d * (2 * C * t) := by
            rw [Finset.sum_const, card_dir, nsmul_eq_mul]
            push_cast
            ring
    calc ∑ y ∈ T.filter (fun y => rad x y < 8), D y ≤ ∑ y ∈ box x 8, D y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hD0 y
      _ ≤ ∑ _y ∈ box x 8, 2 * d * (2 * C * t) := Finset.sum_le_sum fun y _ => hDy y
      _ = 17 ^ d * (2 * d) * (2 * C) * t := by
          rw [Finset.sum_const, card_box, nsmul_eq_mul]
          push_cast
          ring
  -- the shells
  have hshell : ∀ k : ℕ, ∑ y ∈ T.filter
      (fun y => 8 * 2 ^ k ≤ rad x y ∧ rad x y < 2 * (8 * 2 ^ k)), D y ≤
        24 * d * 11 ^ d * 4 ^ d * C * min √(8 * 2 ^ k * t) t := by
    intro k
    have hc : ((8 * 2 ^ k : ℕ) : ℝ) = 8 * 2 ^ k := by push_cast; ring
    have hs8 : 8 ≤ 8 * 2 ^ k := Nat.le_mul_of_pos_right 8 (by positivity)
    have hs0 : (0 : ℝ) < 8 * 2 ^ k := by positivity
    have hmin : 0 ≤ min √(8 * 2 ^ k * t) t := le_min (Real.sqrt_nonneg _) ht0.le
    have h := shell_le x G hG hpos hLap (8 * 2 ^ k) hs8
      (3 * C * 4 ^ d * ((8 * 2 ^ k) / (8 * 2 ^ k) ^ d) * min √(8 * 2 ^ k * t) t) (by positivity)
      (fun y h1 h2 => by
        rw [hc] at h1 h2
        exact point_bound hd hC hs0 ht h1 h2 (b1 y) (b2 y) (b3 y))
      (T.filter (fun y => 8 * 2 ^ k ≤ rad x y ∧ rad x y < 2 * (8 * 2 ^ k)))
      (fun y hy => by
        rw [hc]
        exact (Finset.mem_filter.1 hy).2)
    rw [hc] at h
    refine h.trans_eq ?_
    generalize min √(8 * 2 ^ k * t) t = m
    generalize (8 : ℝ) * 2 ^ k = s at hs0
    have hsd : s ^ d ≠ 0 := by positivity
    have hs1 : s ≠ 0 := hs0.ne'
    rw [mul_pow]
    field_simp
    ring
  -- all scales
  have hlog1 : 1 / 2 ≤ Real.log (2 + L / t) := by
    have a := Real.log_two_gt_d9
    have b : Real.log 2 ≤ Real.log (2 + L / t) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hall : ∑ k ∈ Finset.range (n + 1), ∑ y ∈ T.filter
      (fun y => 8 * 2 ^ k ≤ rad x y ∧ rad x y < 2 * (8 * 2 ^ k)), D y ≤
        24 * d * 11 ^ d * 4 ^ d * C * (8 * t * (6 * Real.log (2 + L / t))) := by
    refine (Finset.sum_le_sum fun k _ => hshell k).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((scale_sum ht0 (n + 1)).trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_left (log_last hz ?_) (by positivity)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ ht0.le
    have e : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [e]
    linarith
  rw [hsum]
  refine (dyadic_split T D (rad x) hD0 (n + 1)).trans ((add_le_add hinner hall).trans ?_)
  have hI : 17 ^ d * (2 * d) * (2 * C) * t ≤
      17 ^ d * (2 * d) * (2 * C) * t * (2 * Real.log (2 + L / t)) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  refine (add_le_add hI le_rfl).trans_eq ?_
  ring

end SummedDiff

open SummedDiff in
/-- Row 23 from rows 21 and 22. -/
theorem row23_of (h21 : Row21) (h22 : Row22) : Row23 := by
  intro d hd
  obtain ⟨C₀, h⟩ := h22 d hd
  set C : ℝ := max C₀ 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hC₀ : C₀ ≤ C := le_max_left _ _
  refine ⟨17 ^ d * (2 * d) * (2 * C) * 2 + 24 * d * 11 ^ d * 4 ^ d * C * 48, ?_⟩
  intro L hL A hA hAL x hx t
  have hxL : ‖cellPoint x‖ < L := hAL x hx
  have ht : 1 ≤ t := by
    change 1 ≤ 1 + L - ‖cellPoint x‖
    linarith
  obtain ⟨-, hoff, hlap⟩ := h21 d hd A hA
  have hsupp : ∀ y, gkill d A x y ≠ 0 → y ∈ A := fun y hy => by
    by_contra hn
    exact hy (hoff x y hn)
  refine summed hd hC hL ht x (gkill d A x) (hA.subset fun y hy => hsupp y hy) ?_ ?_ ?_ ?_ ?_ ?_
  · intro y
    unfold gkill
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  · intro y hy
    have h1 := hAL y (hsupp y hy)
    have h2 := norm_sub_le (cellPoint y) (cellPoint x)
    unfold rad
    rw [cellPoint_sub]
    linarith
  · intro y hyx
    by_cases hy : y ∈ A
    · have h1 := hlap x hx y hy
      rw [laplacian_eq, if_neg hyx, neg_zero] at h1
      rw [h1, mul_zero]
    · rw [hoff x y hy, zero_mul]
  · intro y hy
    obtain ⟨b1, -, -⟩ := h L hL A hA hAL x hx y
    refine (b1 hy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀ (by linarith))
      (Real.rpow_nonneg (rad_nonneg x y) _)
  · intro y hy hd3
    obtain ⟨-, b2, -⟩ := h L hL A hA hAL x hx y
    refine (b2 hy hd3).trans ?_
    have h0 : 0 ≤ 1 + rad x y := by linarith [rad_nonneg x y]
    exact mul_le_mul_of_nonneg_right hC₀ (Real.rpow_nonneg h0 _)
  · intro y hy hd2
    obtain ⟨-, -, b3⟩ := h L hL A hA hAL x hx y
    refine (b3 hy hd2).trans (mul_le_mul_of_nonneg_right hC₀ ?_)
    have h0 := rad_nonneg x y
    have : 0 ≤ Real.log (2 * t / (1 + rad x y)) :=
      Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
    change 0 ≤ 1 + Real.log (2 * t / (1 + rad x y))
    linarith

end

end LaplacianGrowth.PeriodicBall

#print axioms LaplacianGrowth.PeriodicBall.row23_of
