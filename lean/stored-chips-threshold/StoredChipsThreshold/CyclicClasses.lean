import StoredChipsThreshold.MatrixPowers

/-!
`CyclicClasses`, the estimate (cyclic). The classes are the heights modulo the period. Some
power of the matrix is positive inside every class, so it contracts the total variation there, and
the law after `t` steps comes close to the invariant law on the class of `t` at an exponential rate.
-/

open StoredChips (Rule)
open StoredChips.MatrixPeriod
open scoped ENNReal Classical

namespace HeightStacks.Threshold

open Cyclic

/-! ### The contraction -/

private lemma contract {R : Rule} {Q : Matrix (Fin (R.B + 1)) (Fin (R.B + 1)) ℝ} {e : ℝ} {r : ℕ}
    (h1 : ∀ h, ∑ k, Q h k = 1) (h0 : ∀ h k, 0 ≤ Q h k) (he0 : 0 ≤ e)
    (he : ∀ h k : Fin (R.B + 1), (h : ℕ) % period R = (k : ℕ) % period R → e ≤ Q h k)
    {v : Fin (R.B + 1) → ℝ} (hv : ∀ h, v h ≠ 0 → (h : ℕ) % period R = r) (hv0 : ∑ h, v h = 0) :
    ∑ k, |Matrix.vecMul v Q k| ≤ (1 - e) * ∑ h, |v h| := by
  set c : Fin (R.B + 1) → ℝ := fun k => if (k : ℕ) % period R = r then e else 0 with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => by simp only [hc]; split_ifs <;> simp [he0]
  have hsub : ∀ k, Matrix.vecMul v Q k = ∑ h, v h * (Q h k - c k) := by
    intro k
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv0, zero_mul, sub_zero]
    rfl
  calc ∑ k, |Matrix.vecMul v Q k| ≤ ∑ k, ∑ h, |v h| * (Q h k - c k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hsub]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
        rw [abs_mul]
        by_cases hh : v h = 0
        · simp [hh]
        · have : 0 ≤ Q h k - c k := by
            simp only [hc]
            split_ifs with hk
            · linarith [he h k ((hv h hh).trans hk.symm)]
            · linarith [h0 h k]
          rw [abs_of_nonneg this]
    _ = ∑ h, |v h| * (1 - ∑ k, c k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, h1]
    _ ≤ ∑ h, |v h| * (1 - e) := by
        refine Finset.sum_le_sum fun h _ => ?_
        by_cases hh : v h = 0
        · simp [hh]
        · have h2 : c h ≤ ∑ k, c k := Finset.single_le_sum (fun k _ => hc0 k) (Finset.mem_univ h)
          have h3 : c h = e := ite_eq_left (hv h hh)
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = (1 - e) * ∑ h, |v h| := by rw [← Finset.sum_mul, mul_comm]

/-! ### The invariant law on one class -/

/-- The invariant law on the class of `t`, with total mass `1`. -/
private noncomputable def cls (R : Rule) (mu : PMF (Fin (R.B + 1))) (t : ℕ) :
    Fin (R.B + 1) → ℝ :=
  fun j => if (j : ℕ) % period R = t % period R then (period R : ℝ) * (mu j).toReal else 0

private lemma cls_step {R : Rule} {mu : PMF (Fin (R.B + 1))} (hmu : mu.bind R.K = mu) (t : ℕ) :
    Matrix.vecMul (cls R mu t) (mat R) = cls R mu (t + 1) := by
  funext k
  change ∑ h, cls R mu t h * mat R h k = _
  have inv : ∑ h, (mu h).toReal * mat R h k = (mu k).toReal := by
    conv_rhs => rw [← hmu, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum fun l _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun l _ => ENNReal.toReal_mul.symm
  have h1 : ∀ h, cls R mu t h * mat R h k =
      (if (k : ℕ) % period R = (t + 1) % period R then (period R : ℝ) else 0) *
        ((mu h).toReal * mat R h k) := by
    intro h
    by_cases hM : R.K h k = 0
    · simp [mat, hM]
    · have hiff : (h : ℕ) % period R = t % period R ↔
          (k : ℕ) % period R = (t + 1) % period R := by
        rw [mod_period_of_ne_zero hM]
        exact ⟨fun e => Nat.ModEq.add_right 1 e, fun e => Nat.ModEq.add_right_cancel' 1 e⟩
      simp only [cls, hiff]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl fun h _ => h1 h, ← Finset.mul_sum, inv]
  simp only [cls, ite_mul, zero_mul]

private lemma cls_pow {R : Rule} {mu : PMF (Fin (R.B + 1))} (hmu : mu.bind R.K = mu) (t n : ℕ) :
    Matrix.vecMul (cls R mu t) (mat R ^ n) = cls R mu (t + n) := by
  induction n with
  | zero => rw [pow_zero, Matrix.vecMul_one, add_zero]
  | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, cls_step hmu, add_assoc]

private lemma cls_nonneg (R : Rule) (mu : PMF (Fin (R.B + 1))) (t : ℕ) (j : Fin (R.B + 1)) :
    0 ≤ cls R mu t j := by
  unfold cls
  split_ifs
  · positivity
  · exact le_rfl

private lemma cls_sum {R : Rule} {mu : PMF (Fin (R.B + 1))} (hmu : mu.bind R.K = mu) (t : ℕ) :
    ∑ j, cls R mu t j = 1 := by
  have h := congrArg ENNReal.toReal (classMass_eq hmu (Nat.mod_lt t (period_pos (R := R))))
  unfold classMass at h
  rw [ENNReal.toReal_sum fun _ _ => mu.apply_ne_top _, ENNReal.toReal_inv,
    ENNReal.toReal_natCast] at h
  unfold cls
  rw [← Finset.sum_filter, ← Finset.mul_sum, h]
  exact mul_inv_cancel₀ (by exact_mod_cast (period_pos (R := R)).ne')

/-! ### The distance to the invariant law -/

/-- The law after `t` steps from `0`, minus the invariant law on the class of `t`. -/
private noncomputable def dev (R : Rule) (mu : PMF (Fin (R.B + 1))) (t : ℕ) :
    Fin (R.B + 1) → ℝ :=
  (mat R ^ t) 0 - cls R mu t

private lemma pow_zero_row_eq_zero {R : Rule} {t : ℕ} {j : Fin (R.B + 1)}
    (hj : (j : ℕ) % period R ≠ t % period R) : (mat R ^ t) 0 j = 0 := by
  by_contra h0
  have h := (walk_of_ne h0).mod_period
  rw [Fin.val_zero, zero_add] at h
  exact hj h

private lemma dev_pow {R : Rule} {mu : PMF (Fin (R.B + 1))} (hmu : mu.bind R.K = mu) (t n : ℕ) :
    Matrix.vecMul (dev R mu t) (mat R ^ n) = dev R mu (t + n) := by
  unfold dev
  rw [Matrix.sub_vecMul, cls_pow hmu, pow_add]
  rfl

private lemma dev_sum {R : Rule} {mu : PMF (Fin (R.B + 1))} (hmu : mu.bind R.K = mu) (t : ℕ) :
    ∑ j, dev R mu t j = 0 := by
  simp only [dev, Pi.sub_apply, Finset.sum_sub_distrib]
  rw [pow_row_sum, cls_sum hmu, sub_self]

private lemma dev_support {R : Rule} {mu : PMF (Fin (R.B + 1))} (t : ℕ) (j : Fin (R.B + 1))
    (h : dev R mu t j ≠ 0) : (j : ℕ) % period R = t % period R := by
  by_contra hj
  refine h ?_
  simp only [dev, Pi.sub_apply, pow_zero_row_eq_zero hj, cls]
  rw [ite_eq_right hj, sub_zero]

private lemma dev_le_two {R : Rule} {mu : PMF (Fin (R.B + 1))} (hmu : mu.bind R.K = mu) (t : ℕ) :
    ∑ j, |dev R mu t j| ≤ 2 := by
  calc ∑ j, |dev R mu t j| ≤ ∑ j, ((mat R ^ t) 0 j + cls R mu t j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := pow_entry_nonneg R t 0 j
        have h2 := cls_nonneg R mu t j
        simp only [dev, Pi.sub_apply]
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = 2 := by
        rw [Finset.sum_add_distrib, pow_row_sum, cls_sum hmu]
        norm_num

private lemma dev_decay {R : Rule} {mu : PMF (Fin (R.B + 1))} (hmu : mu.bind R.K = mu) {T : ℕ}
    {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hQ : ∀ h k : Fin (R.B + 1),
      (h : ℕ) % period R = (k : ℕ) % period R → e ≤ (mat R ^ T) h k) (r q : ℕ) :
    ∑ j, |dev R mu (r + T * q) j| ≤ (1 - e) ^ q * 2 := by
  induction q with
  | zero => simpa using dev_le_two hmu r
  | succ q ih =>
    have h := contract (pow_row_sum R T) (pow_entry_nonneg R T) he hQ
      (dev_support (mu := mu) (r + T * q)) (dev_sum hmu _)
    rw [dev_pow hmu, add_assoc, ← Nat.mul_succ] at h
    refine h.trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by linarith)

/-! ### The claim -/

theorem cyclicClasses_holds : CyclicClasses := by
  intro R
  obtain ⟨T, hT, hpT, e, he, he2, hQ⟩ := exists_pow_pos R
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨period R, fun h => ((h : ℕ) : ZMod (period R)), 2 / e * Real.exp e, e / T, period_pos,
    by positivity, by positivity, by simp, ?_, ?_⟩
  · intro h k hk
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).2 (mod_period_of_ne_zero hk)
    rwa [Nat.cast_add, Nat.cast_one] at this
  intro mu hmu t j
  rw [kPow_toReal]
  split_ifs with hc
  · have hj : (j : ℕ) % period R = t % period R := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hc
    set x : ℝ := (period R : ℝ) * (mu j).toReal with hx
    have hcls : cls R mu t j = x := ite_eq_left hj
    -- The invariant law on the class is at least `e`, since a positive power keeps it.
    have hex : e ≤ x := by
      have h1 : cls R mu (t + T) j = x := by
        unfold cls
        rw [ite_eq_left]
        rw [hj, Nat.add_mod, Nat.mod_eq_zero_of_dvd hpT, add_zero, Nat.mod_mod]
      rw [← h1, ← cls_pow hmu]
      change e ≤ ∑ h, cls R mu t h * (mat R ^ T) h j
      calc e = ∑ h, cls R mu t h * e := by rw [← Finset.sum_mul, cls_sum hmu, one_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun h _ => ?_
          by_cases hh : (h : ℕ) % period R = t % period R
          · exact mul_le_mul_of_nonneg_left (hQ h j (hh.trans hj.symm)) (cls_nonneg R mu t h)
          · have : cls R mu t h = 0 := ite_eq_right hh
            rw [this, zero_mul, zero_mul]
    -- The distance after `t` steps.
    have hdev : (mat R ^ t) 0 j - x ≤ (1 - e) ^ (t / T) * 2 := by
      have h1 := dev_decay hmu he.le (by linarith) hQ (t % T) (t / T)
      rw [Nat.mod_add_div] at h1
      have h2 : |dev R mu t j| ≤ ∑ j, |dev R mu t j| :=
        Finset.single_le_sum (f := fun j => |dev R mu t j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      have h3 : dev R mu t j = (mat R ^ t) 0 j - x := by rw [← hcls]; rfl
      rw [← h3]
      exact (le_abs_self _).trans (h2.trans h1)
    -- The power is exponentially small in `t`.
    have hexp : (1 - e) ^ (t / T) ≤ Real.exp e * Real.exp (-(e / T * t)) := by
      have h1 : 1 - e ≤ Real.exp (-e) := by linarith [Real.add_one_le_exp (-e)]
      refine (pow_le_pow_left₀ (by linarith) h1 _).trans ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have h2 : (t : ℝ) < T * (((t / T : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ t hT
      have h3 : e / T * t ≤ e * (((t / T : ℕ) : ℝ) + 1) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hT0]
        nlinarith
      linarith
    have hE : 0 ≤ Real.exp e * Real.exp (-(e / T * t)) := by positivity
    have h4 : 2 * (Real.exp e * Real.exp (-(e / T * t))) ≤
        2 / e * (Real.exp e * Real.exp (-(e / T * t))) * x := by
      rw [show 2 / e * (Real.exp e * Real.exp (-(e / T * t))) * x =
        2 * (Real.exp e * Real.exp (-(e / T * t))) * (x / e) by ring]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div he).2 hex)
    calc (mat R ^ t) 0 j ≤ x + 2 / e * (Real.exp e * Real.exp (-(e / T * t))) * x := by linarith
      _ = _ := by rw [hx]; ring
  · refine (pow_zero_row_eq_zero fun hj => hc ?_).le
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 hj

end HeightStacks.Threshold
