/-
The potential of the constant one on a set inside a cube of side `m` is at most `d m ^ 2`.

The text compares `|X_k - x| ^ 2 - k` with the exit time.  Here the comparison is with the
function `d (t + 1) (m - t)` of the first coordinate, by the maximum principle.
-/
import ArwStacks.Green
import ArwStacks.Restriction

open ArwMonotonicity ArwDensity
open scoped Matrix

namespace ArwStacks

namespace GreenBound

variable {d : ℕ}

lemma mem_shift_cube {z x : Site d} {m : ℕ} (h : x ∈ ArwDensity.shift d z (cube d m)) (k : Fin d) :
    0 ≤ x k - z k ∧ x k - z k < m := by
  unfold ArwDensity.shift cube at h
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h
  have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hy k)
  simp only [Equiv.toEmbedding_apply, Equiv.coe_addRight, Pi.add_apply, add_sub_cancel_right]
  exact this

/-- The quadratic function of the coordinate `k`. -/
def barrier (z : Site d) (m : ℕ) (k : Fin d) (x : Site d) : ℝ :=
  (d : ℝ) * (((x k - z k : ℤ) : ℝ) + 1) * ((m : ℝ) - ((x k - z k : ℤ) : ℝ))

lemma barrier_nonneg {z x : Site d} {m : ℕ} {k : Fin d} (h1 : -1 ≤ x k - z k)
    (h2 : x k - z k ≤ m) : 0 ≤ barrier z m k x := by
  have a : (-1 : ℝ) ≤ ((x k - z k : ℤ) : ℝ) := by exact_mod_cast h1
  have b : ((x k - z k : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2
  unfold barrier
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (by linarith)) (by linarith)

/-- The average of the barrier over the neighbours is the barrier minus one. -/
lemma nbrAvg_barrier (hd : 1 ≤ d) (z x : Site d) (m : ℕ) (k : Fin d) :
    nbrAvg (barrier z m k) x = barrier z m k x - 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : 0 < d := hd
    positivity
  have hpair : ∀ l : Fin d, ∑ s : Bool, barrier z m k (nbr x (l, s))
      = 2 * barrier z m k x - (if l = k then 2 * (d : ℝ) else 0) := by
    intro l
    rw [Fintype.sum_bool]
    by_cases hl : l = k
    · subst hl
      rw [ite_eq_left rfl]
      unfold barrier nbr
      simp only [Function.update_self, ite_true, Bool.false_eq_true, ite_false]
      push_cast
      ring
    · rw [ite_eq_right hl]
      have h : ∀ s, barrier z m k (nbr x (l, s)) = barrier z m k x := by
        intro s
        unfold barrier nbr
        simp only [Function.update_of_ne (Ne.symm hl)]
      rw [h, h]
      ring
  unfold nbrAvg
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun l _ => hpair l, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end GreenBound

open GreenBound in
/-- The first bound of `l:green_basic`. -/
theorem GreenPot_holds (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
    ∀ (z : Site d) (V : Finset (Site d)), V ⊆ ArwDensity.shift d z (cube d m) →
      ∀ i : V, pot d V (fun _ => 1) i ≤ C * (m : ℝ) ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hdr : (0 : ℝ) < d := by
    have : 0 < d := by omega
    positivity
  refine ⟨d, hdr, fun m hm z V hV i => ?_⟩
  let k : Fin d := ⟨0, by omega⟩
  let w : V → ℝ := fun j => barrier z m k j
  have hin : ∀ j : V, 0 ≤ (j : Site d) k - z k ∧ (j : Site d) k - z k < m :=
    fun j => mem_shift_cube (hV j.2) k
  have hstep : ∀ j : V, (walk d V *ᵥ w) j + 1 ≤ w j := by
    intro j
    let f : Site d → ℝ := fun x => if x ∈ V then barrier z m k x else 0
    have hwf : w = fun l : V => f l := funext fun l => (ite_eq_left l.2).symm
    have h1 : (walk d V *ᵥ w) j = nbrAvg f j := by
      rw [hwf]
      exact Restrict.walk_mulVec V f (fun x hx => ite_eq_right hx) j
    have h2 : nbrAvg f j ≤ nbrAvg (barrier z m k) j := by
      unfold nbrAvg
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (by positivity)
      by_cases hx : nbr (j : Site d) p ∈ V
      · exact (ite_eq_left hx).le
      · refine (ite_eq_right hx).le.trans (barrier_nonneg ?_ ?_)
        all_goals
          obtain ⟨l, s⟩ := p
          have h := hin j
          by_cases hl : l = k
          · subst hl
            cases s <;> simp [nbr] <;> omega
          · simp only [nbr, Function.update_of_ne (Ne.symm hl)]
            omega
    rw [h1]
    rw [nbrAvg_barrier (by omega)] at h2
    have : w j = barrier z m k j := rfl
    linarith
  have hle : ∀ j : V, 0 ≤ (w - pot d V (fun _ => 1)) j := by
    refine Restrict.nonneg_of_super V _ fun j => ?_
    have h1 := Restrict.pot_eq V (fun _ => (1 : ℝ)) j
    have h2 := hstep j
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply]
    linarith
  have h := hle i
  rw [Pi.sub_apply] at h
  have hw : w i ≤ (d : ℝ) * (m : ℝ) ^ 2 := by
    have a : (0 : ℝ) ≤ (((i : Site d) k - z k : ℤ) : ℝ) := by exact_mod_cast (hin i).1
    have b : (((i : Site d) k - z k : ℤ) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.2 (hin i).2
    change (d : ℝ) * ((((i : Site d) k - z k : ℤ) : ℝ) + 1)
      * ((m : ℝ) - (((i : Site d) k - z k : ℤ) : ℝ)) ≤ _
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul b (by linarith) (by linarith) (by positivity))
      hdr.le
  linarith

end ArwStacks
