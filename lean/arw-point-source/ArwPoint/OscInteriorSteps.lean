/-
Steps of the oscillation bounds for the odometer: a bound for one step inside a box of the lattice,
one step of a harmonic function in the middle half of a cube, the potential of a bounded function,
and the potential of the noise on a cube.
-/
import ArwPoint.PiecesB
import ArwStacks.NetExt

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-- A bound for one step inside a box gives the bound times the `l¹` distance. -/
lemma box_path (f : Site d → ℝ) (lo hi : Site d) (L : ℝ)
    (h : ∀ w : Site d, ∀ k : Fin d, (∀ i, lo i ≤ w i ∧ w i ≤ hi i) → w k + 1 ≤ hi k →
      |f (w + Pi.single k 1) - f w| ≤ L)
    (x y : Site d) (hx : ∀ i, lo i ≤ x i ∧ x i ≤ hi i) (hy : ∀ i, lo i ≤ y i ∧ y i ≤ hi i) :
    |f x - f y| ≤ L * ∑ i, ((x i - y i).natAbs : ℝ) := by
  rw [← Nat.cast_sum]
  induction hn : ∑ i, (x i - y i).natAbs generalizing x with
  | zero =>
    have : x = y := funext fun i => by
      have := (Finset.sum_eq_zero_iff.1 hn) i (Finset.mem_univ i)
      omega
    subst this
    simp
  | succ n ih =>
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra h0
      push Not at h0
      rw [Finset.sum_eq_zero fun i _ => by rw [h0 i]; simp] at hn
      omega
    set x' : Site d := Function.update x k (x k + if x k < y k then 1 else -1) with hx'
    have hbox : ∀ i, lo i ≤ x' i ∧ x' i ≤ hi i := by
      intro i
      by_cases hik : i = k
      · subst hik
        rw [hx', Function.update_self]
        have := hx i
        have := hy i
        split_ifs <;> omega
      · rw [hx', Function.update_of_ne hik]
        exact hx i
    have hsum : ∑ i, (x' i - y i).natAbs = n := by
      have h1 : ∑ i ∈ Finset.univ.erase k, (x' i - y i).natAbs
          = ∑ i ∈ Finset.univ.erase k, (x i - y i).natAbs :=
        Finset.sum_congr rfl fun i hi' => by
          rw [hx', Function.update_of_ne (Finset.ne_of_mem_erase hi')]
      have h2 : (x' k - y k).natAbs + 1 = (x k - y k).natAbs := by
        rw [hx', Function.update_self]
        split_ifs <;> omega
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at hn ⊢
      omega
    have hstep : |f x - f x'| ≤ L := by
      by_cases hlt : x k < y k
      · have he : x' = x + Pi.single k 1 := by
          funext i
          by_cases hik : i = k
          · subst hik
            simp [hx', hlt]
          · simp [hx', hik]
        rw [abs_sub_comm, he]
        refine h x k hx ?_
        have := (hy k).2
        omega
      · have he : x = x' + Pi.single k 1 := by
          funext i
          by_cases hik : i = k
          · subst hik
            simp [hx', hlt]
          · simp [hx', hik]
        have hle : x' k + 1 ≤ hi k := by
          have h3 := congrFun he k
          rw [Pi.add_apply, Pi.single_eq_same] at h3
          rw [← h3]
          exact (hx k).2
        have h4 := h x' k hbox hle
        rwa [← he] at h4
    have h5 := ih x' hbox hsum
    have h6 := abs_sub_le (f x) (f x') (f y)
    push_cast
    linarith

/-- One step of a function which is harmonic on a cube of side `a`, in the middle half of the
cube: `HarmDiff` on a cube of side `a / 2` around the step. -/
lemma harm_step (CH : ℝ) (hCH0 : 0 ≤ CH)
    (hCH : ∀ s : ℕ, 4 * 2 ^ (1 - 1) ≤ s → ∀ (x0 : Site d) (H : ℝ), 0 ≤ H → ∀ f : Site d → ℝ,
      (∀ x ∈ ArwDensity.shift d x0 (cube d s), f x = nbrAvg f x) →
      (∀ x ∈ ArwDensity.shift d x0 (cube d s), |f x| ≤ H ∧ ∀ p, |f (nbr x p)| ≤ H) →
      ∀ ks : List (Fin d), ks.length = 1 → ∀ x ∈ innerCube x0 s 1,
        (x + fun k => (ks.count k : ℤ)) ∈ innerCube x0 s 1 →
          |fdiff ks f x| ≤ CH * H / (s : ℝ) ^ 1)
    (a : ℕ) (ha : 12 ≤ a) (z : Site d) (H : ℝ) (hH : 0 ≤ H) (f : Site d → ℝ)
    (hf : ∀ x ∈ ArwDensity.shift d z (cube d a), f x = nbrAvg f x)
    (hb : ∀ x ∈ ArwDensity.shift d z (cube d a), |f x| ≤ H ∧ ∀ p, |f (nbr x p)| ≤ H)
    (w : Site d) (k : Fin d) (hw : ∀ i, (a : ℤ) ≤ 4 * (w i - z i) ∧ 4 * (w i - z i) ≤ 3 * a) :
    |f (w + Pi.single k 1) - f w| ≤ 3 * CH * H / a := by
  set s : ℕ := a / 2 with hs
  set x0 : Site d := fun i => w i - (s / 2 : ℕ) with hx0
  have hsub : ∀ x ∈ ArwDensity.shift d x0 (cube d s), x ∈ ArwDensity.shift d z (cube d a) := by
    intro x hx
    rw [NetExt.mem_V] at hx ⊢
    intro i
    have h1 := hx i
    have h2 := hw i
    simp only [hx0] at h1
    omega
  have hin : ∀ u : Site d, (∀ i, u i = w i ∨ u i = w i + 1) → u ∈ innerCube x0 s 1 := by
    intro u hu
    refine ⟨NetExt.mem_V.2 fun i => ?_, fun i => ?_⟩
    · have := hu i
      simp only [hx0]
      omega
    · have := hu i
      simp only [hx0, pow_one]
      rcases abs_cases (2 * (u i - (w i - ((s / 2 : ℕ) : ℤ))) - ((s : ℤ) - 1)) with h | h <;>
        omega
  have hcount : (w + fun j => (([k] : List (Fin d)).count j : ℤ)) = w + Pi.single k 1 := by
    funext j
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  have h1 := hCH s (by omega) x0 H hH f (fun x hx => hf x (hsub x hx))
    (fun x hx => hb x (hsub x hx)) [k] rfl w (hin w fun i => Or.inl rfl) (by
      rw [hcount]
      refine hin _ fun i => ?_
      by_cases hik : i = k
      · subst hik
        simp
      · simp [hik])
  rw [pow_one] at h1
  refine h1.trans ?_
  have hs0 : (0 : ℝ) < s := by
    have : 0 < s := by omega
    exact_mod_cast this
  have ha0 : (0 : ℝ) < a := by
    have : 0 < a := by omega
    exact_mod_cast this
  have has : (a : ℝ) ≤ 3 * s := by
    have : a ≤ 3 * s := by omega
    exact_mod_cast this
  rw [div_le_div_iff₀ hs0 ha0]
  have := mul_le_mul_of_nonneg_left has (mul_nonneg hCH0 hH)
  linarith

/-- The potential of a function bounded by `c` is at most `c` times the potential of one. -/
lemma abs_pot_le (V : Finset (Site d)) (v : V → ℝ) (c : ℝ) (hv : ∀ x, |v x| ≤ c)
    (hG : ∀ i j, 0 ≤ greenMat d V i j) (i : V) :
    |pot d V v i| ≤ c * pot d V (fun _ => 1) i := by
  unfold pot
  simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hG i j), mul_comm c]
  exact mul_le_mul_of_nonneg_left (hv j) (hG i j)

/-- The potential of the noise on a cube of side `a ≤ a0 R` inside the box: the part of the
initial state by `Restriction` and (T2), the part of the arrows by a bound on its potential. -/
lemma noise_le [NeZero d] (hRestr : Restriction) (arr : Site d → ℕ → Fin d × Bool)
    (u ν0 : Site d → ℕ) (N R a : ℕ) (p δ' a0 CD : ℝ) (hδ' : 0 ≤ δ') (ha0 : 0 ≤ a0) (hR : 1 ≤ R)
    (ha : 1 ≤ a) (haR : (a : ℝ) ≤ a0 * R) (hCD : 0 ≤ CD) (z : Site d)
    (hQn : ArwDensity.shift d z (cube d a) ⊆ nbox (0 : Site d) N)
    (hdir : ∀ x : ArwDensity.shift d z (cube d a),
      |pot d (ArwDensity.shift d z (cube d a)) (fun i => divE arr u i) x|
        ≤ CD * (R : ℝ) ^ ((3 : ℝ) / 2) * (a : ℝ) ^ ((1 : ℝ) / 2))
    (h2 : T2 N R p δ' ν0) (w : Site d) :
    |ext0 (ArwDensity.shift d z (cube d a))
        (pot d (ArwDensity.shift d z (cube d a)) fun i => (ν0 i : ℝ) - p + divE arr u i) w|
      ≤ (CD * Real.sqrt a0 + 2 * δ') * (R : ℝ) ^ 2 := by
  set Q := ArwDensity.shift d z (cube d a) with hQ
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have ha00 : (0 : ℝ) < a := by exact_mod_cast ha
  by_cases hw : w ∈ Q
  swap
  · rw [ext0, dite_eq_right hw, abs_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg hCD (Real.sqrt_nonneg _)) (by linarith))
      (sq_nonneg _)
  have hsplit : pot d Q (fun i => (ν0 i : ℝ) - p + divE arr u i)
      = pot d Q (fun i => (ν0 i : ℝ) - p) + pot d Q (fun i => divE arr u i) := by
    unfold pot
    rw [← Matrix.mulVec_add]
    rfl
  have hnu : |pot d Q (fun i => (ν0 i : ℝ) - p) ⟨w, hw⟩| ≤ 2 * (δ' * (R : ℝ) ^ 2) := by
    refine (hRestr d hd (nbox (0 : Site d) N) Q hQn
      (fun i => (ν0 i : ℝ) - p)).2.2 _ (fun x => ?_) ⟨w, hw⟩
    unfold ext0
    split_ifs with hx
    · exact h2 ⟨x, hx⟩
    · rw [abs_zero]
      positivity
  have hdiv : |pot d Q (fun i => divE arr u i) ⟨w, hw⟩| ≤ CD * Real.sqrt a0 * (R : ℝ) ^ 2 := by
    refine (hdir ⟨w, hw⟩).trans ?_
    have h4 : (a : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt a0 * (R : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.mul_rpow ha0 hR0.le]
      exact Real.rpow_le_rpow ha00.le haR (by norm_num)
    have h5 : (R : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 2) = (R : ℝ) ^ 2 := by
      rw [← Real.rpow_add hR0, ← Real.rpow_two]
      norm_num
    calc CD * (R : ℝ) ^ ((3 : ℝ) / 2) * (a : ℝ) ^ ((1 : ℝ) / 2)
        ≤ CD * (R : ℝ) ^ ((3 : ℝ) / 2) * (Real.sqrt a0 * (R : ℝ) ^ ((1 : ℝ) / 2)) := by
          gcongr
      _ = CD * Real.sqrt a0 * (R : ℝ) ^ 2 := by
          rw [← h5]
          ring
  rw [ext0, dite_eq_left hw, hsplit, Pi.add_apply]
  refine (abs_add_le _ _).trans ?_
  linarith

end ArwPoint
