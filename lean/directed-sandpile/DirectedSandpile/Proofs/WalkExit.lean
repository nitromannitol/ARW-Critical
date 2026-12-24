/-
The second moment of the walk grows at most linearly, `E|S_k|² ≤ k`, and the walk started at
`x0` and removed when it leaves the ball of radius `ρ` has lost at most the mass `k / ρ²` after
`k` steps. Both bounds come from the fact that one step of the walk raises the expected squared
distance from the start by at most one.

Proves walk_second_moment, walk_exit.
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.WalkBasics

open LatticeProb (Site unit)

variable {d : ℕ}

namespace DirectedSandpile

/-- One step of the lazy walk applied to a function on the lattice: the average of the value
at the site and at its `2d` neighbours. -/
private noncomputable def walkStep (g : Site d → ℝ) (y : Site d) : ℝ :=
  (g y + nbr g y) / (2 * (d : ℝ) + 1)

private lemma walk_succ_eq (k : ℕ) : walk d (k + 1) = walkStep (walk d k) := by
  funext y
  rfl

private lemma killed_succ_eq (x0 : Site d) (ρ : ℝ) (k : ℕ) (y : Site d) :
    killed d x0 ρ (k + 1) y =
      if ‖toRd (y - x0)‖ ≤ ρ then walkStep (killed d x0 ρ k) y else 0 :=
  rfl

/-- One step keeps a function nonnegative. -/
private lemma walkStep_nonneg {g : Site d → ℝ} (hg : ∀ y, 0 ≤ g y) (y : Site d) :
    0 ≤ walkStep g y :=
  div_nonneg (add_nonneg (hg y) (Finset.sum_nonneg fun i _ => add_nonneg (hg _) (hg _)))
    (by positivity)

/-- One step keeps the support finite: it lies in the old support and its translates by the
unit vectors. -/
private lemma walkStep_support_finite {g : Site d → ℝ} (hg : (Function.support g).Finite) :
    (Function.support (walkStep g)).Finite := by
  refine (hg.union (Set.finite_iUnion fun i : Fin d =>
    (hg.preimage (f := fun x => x + unit i) (fun a _ b _ h => add_right_cancel h)).union
      (hg.preimage (f := fun x => x - unit i) (fun a _ b _ h => sub_left_inj.mp h)))).subset ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra h
  apply hx
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Function.mem_support] at h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  simp [walkStep, nbr, h0, h1]

/-- One step fixes the constants. -/
private lemma walkStep_const (c : ℝ) (y : Site d) : walkStep (fun _ => c) y = c := by
  have hd : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  simp only [walkStep, nbr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_iff hd]
  ring

private lemma summable_mul_of_finite {g : Site d → ℝ} (hg : (Function.support g).Finite)
    (h : Site d → ℝ) : Summable fun y => g y * h y :=
  summable_of_hasFiniteSupport (hg.subset (Function.support_mul_subset_left _ _))

/-- The one-step operator is symmetric: against a function of finite support it may be moved
from one factor to the other. -/
private lemma tsum_walkStep_mul (g h : Site d → ℝ) (hg : (Function.support g).Finite) :
    ∑' y, walkStep g y * h y = ∑' y, g y * walkStep h y := by
  have hfa : ∀ a : Site d, (Function.support fun y => g (y + a)).Finite := fun a =>
    hg.preimage (f := fun y => y + a) (fun u _ v _ huv => add_right_cancel huv)
  have hfs : ∀ a : Site d, (Function.support fun y => g (y - a)).Finite := fun a =>
    hg.preimage (f := fun y => y - a) (fun u _ v _ huv => sub_left_inj.mp huv)
  have kp : ∀ a : Site d, ∑' y, g (y + a) * h y = ∑' y, g y * h (y - a) := fun a => by
    have := (Equiv.subRight a).tsum_eq (fun y => g (y + a) * h y)
    simp only [Equiv.subRight_apply, sub_add_cancel] at this
    exact this.symm
  have km : ∀ a : Site d, ∑' y, g (y - a) * h y = ∑' y, g y * h (y + a) := fun a => by
    have := (Equiv.addRight a).tsum_eq (fun y => g (y - a) * h y)
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at this
    exact this.symm
  have h0 : Summable fun y => g y * h y := summable_mul_of_finite hg h
  have sp : ∀ a : Site d, Summable fun y => g (y + a) * h y := fun a =>
    summable_mul_of_finite (hfa a) h
  have sm : ∀ a : Site d, Summable fun y => g (y - a) * h y := fun a =>
    summable_mul_of_finite (hfs a) h
  have tp : ∀ a : Site d, Summable fun y => g y * h (y + a) := fun a =>
    summable_mul_of_finite hg _
  have tm : ∀ a : Site d, Summable fun y => g y * h (y - a) := fun a =>
    summable_mul_of_finite hg _
  have e1 : ∀ y, walkStep g y * h y =
      (g y * h y + ∑ i : Fin d, (g (y + unit i) * h y + g (y - unit i) * h y)) /
        (2 * (d : ℝ) + 1) := fun y => by
    simp only [walkStep, nbr, div_mul_eq_mul_div, add_mul, Finset.sum_mul]
  have e2 : ∀ y, g y * walkStep h y =
      (g y * h y + ∑ i : Fin d, (g y * h (y + unit i) + g y * h (y - unit i))) /
        (2 * (d : ℝ) + 1) := fun y => by
    simp only [walkStep, nbr, mul_div_assoc', mul_add, Finset.mul_sum]
  have hA : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Summable fun y => g (y + unit i) * h y + g (y - unit i) * h y :=
    fun i _ => (sp _).add (sm _)
  have hB : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Summable fun y => g y * h (y + unit i) + g y * h (y - unit i) :=
    fun i _ => (tp _).add (tm _)
  rw [tsum_congr e1, tsum_congr e2, tsum_div_const, tsum_div_const,
    h0.tsum_add (summable_sum hA), h0.tsum_add (summable_sum hB),
    Summable.tsum_finsetSum hA, Summable.tsum_finsetSum hB]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(sp _).tsum_add (sm _), (tp _).tsum_add (tm _), kp, km, add_comm]

/-- The squared Euclidean norm of a lattice point is the sum of the squares of its
coordinates. -/
private lemma normSq_toRd (x : Site d) : ‖toRd x‖ ^ 2 = ∑ i, ((x i : ℤ) : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- The parallelogram identity for a unit vector of the lattice. -/
private lemma normSq_pair (v : Site d) (i : Fin d) :
    ‖toRd (v + unit i)‖ ^ 2 + ‖toRd (v - unit i)‖ ^ 2 = 2 * ‖toRd v‖ ^ 2 + 2 := by
  have hu : ∑ j, (((unit i : Site d) j : ℤ) : ℝ) ^ 2 = 1 := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [unit, hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp [unit]
  rw [normSq_toRd, normSq_toRd, normSq_toRd, ← Finset.sum_add_distrib]
  calc _ = ∑ j, (2 * ((v j : ℤ) : ℝ) ^ 2 + 2 * (((unit i : Site d) j : ℤ) : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by
          simp only [Pi.add_apply, Pi.sub_apply]
          push_cast
          ring
    _ = 2 * ∑ j, ((v j : ℤ) : ℝ) ^ 2 + 2 * ∑ j, (((unit i : Site d) j : ℤ) : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by rw [hu, mul_one]

/-- One step raises the squared distance from `x0` by at most one. -/
private lemma walkStep_pot (x0 : Site d) (c : ℝ) (y : Site d) :
    walkStep (fun z => ‖toRd (z - x0)‖ ^ 2 - c) y ≤ (‖toRd (y - x0)‖ ^ 2 - c) + 1 := by
  have h : ∀ i, (‖toRd (y + unit i - x0)‖ ^ 2 - c) + (‖toRd (y - unit i - x0)‖ ^ 2 - c) =
      2 * (‖toRd (y - x0)‖ ^ 2 - c) + 2 := fun i => by
    have := normSq_pair (y - x0) i
    rw [show y + unit i - x0 = y - x0 + unit i by abel,
      show y - unit i - x0 = y - x0 - unit i by abel]
    linarith
  simp only [walkStep, nbr, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The killed walk is nonnegative and has finite support. -/
private lemma killed_nonneg_finite (x0 : Site d) (ρ : ℝ) (k : ℕ) :
    (∀ y, 0 ≤ killed d x0 ρ k y) ∧ (Function.support (killed d x0 ρ k)).Finite := by
  induction k with
  | zero =>
    refine ⟨fun y => ?_, (Set.finite_singleton x0).subset fun y hy => ?_⟩
    · simp only [killed]
      split_ifs <;> norm_num
    · rw [Function.mem_support] at hy
      by_contra h
      rw [Set.mem_singleton_iff] at h
      exact hy (by simp [killed, h])
  | succ k ih =>
    refine ⟨fun y => ?_, (walkStep_support_finite ih.2).subset fun y hy => ?_⟩
    · rw [killed_succ_eq]
      split_ifs
      · exact walkStep_nonneg ih.1 y
      · exact le_rfl
    · rw [Function.mem_support, killed_succ_eq] at hy
      rw [Function.mem_support]
      split_ifs at hy
      · exact hy
      · exact absurd rfl hy

/-- The killed walk has total mass at most one. -/
private lemma killed_mass (x0 : Site d) (ρ : ℝ) (k : ℕ) : ∑' y, killed d x0 ρ k y ≤ 1 := by
  induction k with
  | zero =>
    rw [tsum_eq_single x0]
    · simp [killed]
    · intro b hb
      simp [killed, hb]
  | succ k ih =>
    obtain ⟨hn, hf⟩ := killed_nonneg_finite x0 ρ k
    obtain ⟨-, hf'⟩ := killed_nonneg_finite x0 ρ (k + 1)
    calc ∑' y, killed d x0 ρ (k + 1) y ≤ ∑' y, walkStep (killed d x0 ρ k) y * 1 := by
          refine Summable.tsum_le_tsum (fun y => ?_) (summable_of_hasFiniteSupport hf')
            (summable_mul_of_finite (walkStep_support_finite hf) _)
          rw [mul_one, killed_succ_eq]
          split_ifs
          · exact le_rfl
          · exact walkStep_nonneg hn y
      _ = ∑' y, killed d x0 ρ k y * walkStep (fun _ => (1 : ℝ)) y :=
          tsum_walkStep_mul _ _ hf
      _ = ∑' y, killed d x0 ρ k y := by simp only [walkStep_const, mul_one]
      _ ≤ 1 := ih

/-- The potential of the killed walk: the expected value of `|S - x0|² - ρ²` over the walkers
which are still alive grows by at most one per step. Walkers are removed only where this
quantity is positive, so removing them can only lower it. -/
private lemma killed_pot (x0 : Site d) (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) :
    ∑' y, killed d x0 ρ k y * (‖toRd (y - x0)‖ ^ 2 - ρ ^ 2) ≤ k - ρ ^ 2 := by
  induction k with
  | zero =>
    rw [tsum_eq_single x0]
    · simp [killed, normSq_toRd]
    · intro b hb
      simp [killed, hb]
  | succ k ih =>
    obtain ⟨hn, hf⟩ := killed_nonneg_finite x0 ρ k
    obtain ⟨-, hf'⟩ := killed_nonneg_finite x0 ρ (k + 1)
    calc ∑' y, killed d x0 ρ (k + 1) y * (‖toRd (y - x0)‖ ^ 2 - ρ ^ 2)
        ≤ ∑' y, walkStep (killed d x0 ρ k) y * (‖toRd (y - x0)‖ ^ 2 - ρ ^ 2) := by
          refine Summable.tsum_le_tsum (fun y => ?_) (summable_mul_of_finite hf' _)
            (summable_mul_of_finite (walkStep_support_finite hf) _)
          rw [killed_succ_eq]
          split_ifs with hB
          · exact le_rfl
          · rw [zero_mul]
            have hlt : ρ < ‖toRd (y - x0)‖ := not_le.mp hB
            exact mul_nonneg (walkStep_nonneg hn y)
              (sub_nonneg.mpr (pow_le_pow_left₀ hρ hlt.le 2))
      _ = ∑' y, killed d x0 ρ k y * walkStep (fun z => ‖toRd (z - x0)‖ ^ 2 - ρ ^ 2) y :=
          tsum_walkStep_mul _ _ hf
      _ ≤ ∑' y, (killed d x0 ρ k y * (‖toRd (y - x0)‖ ^ 2 - ρ ^ 2) + killed d x0 ρ k y) := by
          refine Summable.tsum_le_tsum (fun y => ?_) (summable_mul_of_finite hf _)
            ((summable_mul_of_finite hf _).add (summable_of_hasFiniteSupport hf))
          exact (mul_le_mul_of_nonneg_left (walkStep_pot x0 (ρ ^ 2) y) (hn y)).trans_eq
            (by ring)
      _ = ∑' y, killed d x0 ρ k y * (‖toRd (y - x0)‖ ^ 2 - ρ ^ 2) +
            ∑' y, killed d x0 ρ k y :=
          (summable_mul_of_finite hf _).tsum_add (summable_of_hasFiniteSupport hf)
      _ ≤ (k - ρ ^ 2) + 1 := add_le_add ih (killed_mass x0 ρ k)
      _ = ((k + 1 : ℕ) : ℝ) - ρ ^ 2 := by push_cast; ring

/-- The second moment of the walk after `k` steps is at most `k`: one step raises the expected
squared norm by at most one. -/
theorem walk_second_moment (k : ℕ) : ∑' x : Site d, walk d k x * ‖toRd x‖ ^ 2 ≤ k := by
  induction k with
  | zero =>
    rw [tsum_eq_single 0]
    · simp [walk, normSq_toRd]
    · intro b hb
      simp [walk, hb]
  | succ k ih =>
    obtain ⟨hn, hf, h1⟩ := DirectedSandpile.walk_basic (d := d) k
    calc ∑' y, walk d (k + 1) y * ‖toRd y‖ ^ 2
        = ∑' y, walkStep (walk d k) y * (‖toRd (y - 0)‖ ^ 2 - 0) := by
          simp only [walk_succ_eq, sub_zero]
      _ = ∑' y, walk d k y * walkStep (fun z => ‖toRd (z - 0)‖ ^ 2 - 0) y :=
          tsum_walkStep_mul _ _ hf
      _ ≤ ∑' y, (walk d k y * ‖toRd y‖ ^ 2 + walk d k y) := by
          refine Summable.tsum_le_tsum (fun y => ?_) (summable_mul_of_finite hf _)
            ((summable_mul_of_finite hf _).add (summable_of_hasFiniteSupport hf))
          exact (mul_le_mul_of_nonneg_left (walkStep_pot 0 0 y) (hn y)).trans_eq
            (by simp only [sub_zero]; ring)
      _ = ∑' y, walk d k y * ‖toRd y‖ ^ 2 + ∑' y, walk d k y :=
          (summable_mul_of_finite hf _).tsum_add (summable_of_hasFiniteSupport hf)
      _ ≤ k + 1 := by rw [h1]; linarith
      _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring

/-- After `k` steps the walk from `x0` which is removed when it leaves the ball of radius `ρ`
has lost at most the mass `k / ρ²`. -/
theorem walk_exit (x0 : Site d) (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) :
    ∑' y : Site d, (walk d k (y - x0) - killed d x0 ρ k y) ≤ k / ρ ^ 2 := by
  obtain ⟨hn, hf⟩ := killed_nonneg_finite x0 ρ k
  obtain ⟨-, hwf, hw1⟩ := DirectedSandpile.walk_basic (d := d) k
  have hpot := killed_pot x0 ρ hρ.le k
  have hw : Summable fun y => walk d k (y - x0) :=
    (Equiv.subRight x0).summable_iff.mpr (summable_of_hasFiniteSupport hwf)
  have hwt : ∑' y, walk d k (y - x0) = ∑' y, walk d k y := (Equiv.subRight x0).tsum_eq (walk d k)
  have hs : Summable (killed d x0 ρ k) := summable_of_hasFiniteSupport hf
  have hsf : Summable fun y => killed d x0 ρ k y * ‖toRd (y - x0)‖ ^ 2 :=
    summable_mul_of_finite hf _
  have e : ∑' y, killed d x0 ρ k y * (‖toRd (y - x0)‖ ^ 2 - ρ ^ 2) =
      ∑' y, killed d x0 ρ k y * ‖toRd (y - x0)‖ ^ 2 - ρ ^ 2 * ∑' y, killed d x0 ρ k y := by
    rw [← tsum_mul_left, ← hsf.tsum_sub (hs.mul_left (ρ ^ 2))]
    congr 1
    funext y
    ring
  have hnn : 0 ≤ ∑' y, killed d x0 ρ k y * ‖toRd (y - x0)‖ ^ 2 :=
    tsum_nonneg fun y => mul_nonneg (hn y) (by positivity)
  rw [e] at hpot
  rw [hw.tsum_sub hs, hwt, hw1, le_div_iff₀ (by positivity)]
  nlinarith

end DirectedSandpile
