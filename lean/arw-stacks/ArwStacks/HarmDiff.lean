/-
`l:harm_diff`: finite differences of order `j` of a function which is harmonic on a cube.

For `j = 1` the text expands in sines.  Here the first difference is the estimate of the lattice
library on a Euclidean ball.  As in the text it is iterated on `j` nested cubes, and small cubes
need only the trivial bound.
-/
import ArwStacks.Green
import ArwStacks.HarmFirst

open ArwMonotonicity ArwDensity

namespace ArwStacks

namespace Harm

variable {d : ℕ}

/-- The trivial bound: a difference of order `j` is at most `2 ^ j` times the values. -/
lemma fdiff_le_two_pow (ks : List (Fin d)) : ∀ (f : Site d → ℝ) (x : Site d) (H : ℝ),
    (∀ v : Site d, (∀ k, 0 ≤ v k ∧ v k ≤ (ks.count k : ℤ)) → |f (x + v)| ≤ H) →
      |fdiff ks f x| ≤ 2 ^ ks.length * H := by
  induction ks with
  | nil =>
    intro f x H h
    have h0 := h 0 fun k => ⟨le_rfl, Int.natCast_nonneg _⟩
    rw [add_zero] at h0
    simpa [fdiff] using h0
  | cons k ks ih =>
    intro f x H h
    have hcount : ∀ l, (ks.count l : ℤ) ≤ ((k :: ks).count l : ℤ) := fun l => by
      exact_mod_cast (List.sublist_cons_self k ks).count_le l
    have h1 := ih (fun y => f (y + Pi.single k 1) - f y) x (2 * H) fun v hv => by
      have a : |f (x + v)| ≤ H := h v fun l => ⟨(hv l).1, (hv l).2.trans (hcount l)⟩
      have b : |f (x + v + Pi.single k 1)| ≤ H := by
        rw [add_assoc]
        refine h _ fun l => ?_
        have := hv l
        rw [Pi.add_apply, Pi.single_apply]
        by_cases hl : l = k
        · subst hl
          rw [ite_eq_left rfl, List.count_cons_self]
          push_cast
          omega
        · rw [ite_eq_right hl, add_zero]
          exact ⟨this.1, this.2.trans (hcount l)⟩
      calc |f (x + v + Pi.single k 1) - f (x + v)|
          ≤ |f (x + v + Pi.single k 1)| + |f (x + v)| := abs_sub _ _
        _ ≤ 2 * H := by linarith
    change |fdiff ks (fun y => f (y + Pi.single k 1) - f y) x| ≤ _
    rw [List.length_cons, pow_succ, mul_assoc]
    exact h1

/-- The first difference iterated on nested cubes. -/
lemma iterate_diff {C : ℝ} (hC : 0 < C) {n : ℕ}
    (hfirst : ∀ (f : Site d → ℝ) (y : Site d) (H : ℝ),
      (∀ z, Near y n z → f z = nbrAvg f z ∧ |f z| ≤ H ∧ ∀ p, |f (nbr z p)| ≤ H) →
        ∀ k : Fin d, |f (y + Pi.single k 1) - f y| ≤ C * H / n)
    (ks : List (Fin d)) : ∀ (f : Site d → ℝ) (x : Site d) (H : ℝ), 0 ≤ H →
      (∀ y, Near x (ks.length * (n + 1)) y →
        f y = nbrAvg f y ∧ |f y| ≤ H ∧ ∀ p, |f (nbr y p)| ≤ H) →
      |fdiff ks f x| ≤ (C / n) ^ ks.length * H := by
  induction ks with
  | nil =>
    intro f x H _ h
    have := (h x (near_refl x (by simp))).2.1
    simpa [fdiff] using this
  | cons k ks ih =>
    intro f x H hH h
    have hlen : (((k :: ks).length : ℤ)) * (n + 1) = ks.length * (n + 1) + 1 + n := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hlen] at h
    have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have hstep : ∀ y, Near x (ks.length * (n + 1) + 1) y →
        |f (y + Pi.single k 1) - f y| ≤ C * H / n :=
      fun y hy => hfirst f y H (fun z hz => h z (hy.add hz)) k
    have h1 := ih (fun y => f (y + Pi.single k 1) - f y) x (C * H / n)
      (div_nonneg (mul_nonneg hC.le hH) (Nat.cast_nonneg n)) fun y hy => by
      have hy1 : Near x (ks.length * (n + 1) + 1) y := by
        have := hy.add (near_refl y zero_le_one)
        exact this
      refine ⟨?_, hstep y hy1, fun p => hstep _ (hy.add (near_nbr y p))⟩
      have a : f y = nbrAvg f y := by
        refine (h y ?_).1
        have := hy1.add (near_refl y hn0)
        exact this
      have b : f (y + Pi.single k 1) = nbrAvg f (y + Pi.single k 1) := by
        refine (h _ ?_).1
        have := (hy.add (near_unit y k)).add (near_refl (y + Pi.single k 1) hn0)
        exact this
      have e : ∀ p, nbr y p + Pi.single k 1 = nbr (y + Pi.single k 1) p := by
        intro p
        funext l
        obtain ⟨m, s⟩ := p
        by_cases hl : l = m
        · subst hl
          simp only [nbr, Pi.add_apply, Function.update_self]
          ring
        · simp [nbr, Function.update_of_ne hl]
      change f (y + Pi.single k 1) - f y = nbrAvg (fun z => f (z + Pi.single k 1) - f z) y
      rw [a, b]
      unfold nbrAvg
      simp only [e, Finset.sum_sub_distrib, sub_div]
    change |fdiff ks (fun y => f (y + Pi.single k 1) - f y) x| ≤ _
    refine h1.trans_eq ?_
    rw [List.length_cons, pow_succ]
    ring

end Harm

open Harm in
theorem HarmDiff_holds : HarmDiff := by
  intro d hd j hj
  obtain ⟨C, hC, hfirst⟩ := first_diff hd
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  let K : ℝ := 16 * j * (C + 2)
  have hK : 0 < K := by positivity
  refine ⟨K ^ j, pow_pos hK j, fun s hs x0 H hH f hharm hbound ks hks x hx hxc => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
  have hin : ∀ y : Site d, y ∈ shift d x0 (cube d s) ↔
      ∀ k, x0 k ≤ y k ∧ y k < x0 k + s := by
    intro y
    unfold shift cube
    rw [Finset.mem_map_equiv, Fintype.mem_piFinset]
    refine forall_congr' fun k => ?_
    change y k + -x0 k ∈ Finset.Ico (0 : ℤ) s ↔ _
    rw [Finset.mem_Ico]
    omega
  have hgoal : K ^ j * H / (s : ℝ) ^ j = (K / s) ^ j * H := by
    rw [div_pow]
    ring
  rw [hgoal, ← hks]
  rcases Nat.lt_or_ge s (16 * j) with hsmall | hbig
  · have h1 := fdiff_le_two_pow ks f x H fun v hv => by
      refine (hbound _ ((hin _).2 fun k => ?_)).1
      have a := ((hin x).1 hx.1 k).1
      have b := ((hin _).1 hxc.1 k).2
      have c := hv k
      simp only [Pi.add_apply] at b ⊢
      omega
    refine h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ?_ _) hH)
    have h2 : (s : ℝ) ≤ 16 * j := by exact_mod_cast hsmall.le
    rw [le_div_iff₀ hsr]
    simp only [K]
    nlinarith [mul_nonneg hj0.le hC.le]
  · let n := s / (8 * j)
    have h8 : 0 < 8 * j := by omega
    have hn2 : 2 ≤ n := (Nat.le_div_iff_mul_le h8).2 (by omega)
    have hdiv : 8 * j * n ≤ s := Nat.mul_div_le s (8 * j)
    have hdiv' : s < 8 * j * (n + 1) := Nat.lt_mul_div_succ s h8
    have h1 := iterate_diff hC (n := n)
      (fun f y H hf k => hfirst n (by omega) f y H hf k) ks f x H hH fun y hy => by
      have hyQ : y ∈ shift d x0 (cube d s) := by
        refine (hin y).2 fun k => ?_
        have a := hx.2 k
        have b := hy k
        rw [hks] at b
        have c : 2 * |2 * (x k - x0 k) - ((s : ℤ) - 1)| ≤ (s : ℤ) := by
          refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) a
          calc (2 : ℤ) = 2 ^ 1 := (pow_one _).symm
            _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
        have e1 : 8 * ((j : ℤ) * n) ≤ s := by
          have : 8 * (j * n) ≤ s := by rwa [← mul_assoc]
          exact_mod_cast this
        have e2 : 16 * (j : ℤ) ≤ s := by exact_mod_cast hbig
        have e3 : (j : ℤ) * ((n : ℤ) + 1) = (j : ℤ) * n + j := by ring
        rw [e3] at b
        have c1 := le_abs_self (2 * (x k - x0 k) - ((s : ℤ) - 1))
        have c2 := neg_abs_le (2 * (x k - x0 k) - ((s : ℤ) - 1))
        have b1 := le_abs_self (y k - x k)
        have b2 := neg_abs_le (y k - x k)
        have e4 : (1 : ℤ) ≤ j := by exact_mod_cast hj
        constructor <;> omega
      exact ⟨hharm y hyQ, hbound y hyQ⟩
    refine h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hC.le (Nat.cast_nonneg n)) ?_ _) hH)
    have hnr : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    rw [div_le_div_iff₀ hnr hsr]
    have h2 : (s : ℝ) ≤ 16 * j * n := by
      have h3 : s ≤ 16 * j * n := by
        refine hdiv'.le.trans ?_
        calc 8 * j * (n + 1) ≤ 8 * j * (2 * n) := Nat.mul_le_mul_left _ (by omega)
          _ = 16 * j * n := by ring
      exact_mod_cast h3
    calc C * (s : ℝ) ≤ C * (16 * j * n) := mul_le_mul_of_nonneg_left h2 hC.le
      _ ≤ K * n := by
        simp only [K]
        nlinarith [mul_nonneg hj0.le hnr.le]

end ArwStacks
