import StoredChipsShape.Claims
import StoredChips.InvariantProbability
import ArwPoint.CapBarrier

/-!
# The bound (cap) for the frozen process (S l.407-411)

The mean numbers of jumps satisfy `(1 + c / k) m ≤ P^2 m` away from the inner boundary, and the
barrier makes such a function exponentially small at the centre.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

private lemma cap_nbr_add (x z : Site d) (p : Fin d × Bool) : nbr (x + z) p = x + nbr z p := by
  funext j
  unfold nbr
  by_cases h : j = p.1
  · subst h
    simp only [Pi.add_apply, Function.update_self]
    ring
  · simp only [Pi.add_apply, Function.update_of_ne h]

private lemma cap_nbrAvg_add (g : Site d → ℝ) (x : Site d) :
    nbrAvg (fun w => g (x + w)) = fun z => nbrAvg g (x + z) := by
  funext z
  unfold nbrAvg
  simp only [cap_nbr_add]

/-- **`FrozenDecay`.** -/
theorem frozenDecay_holds : FrozenProcessFacts → FrozenMeanInequality → FrozenDecay := by
  intro h11 h13 R d _
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  set c : ℝ := (R.K 0 1).toReal / (2 * (d : ℝ)) with hcdef
  have hK : 0 < (R.K 0 1).toReal := by
    refine ENNReal.toReal_pos (up_ne_zero R 0 1 ?_) (PMF.apply_ne_top _ _)
    have := R.one_le
    rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < R.B + 1 by omega)]
    simp
  have hc : 0 < c := div_pos hK (mul_pos two_pos hd0)
  obtain ⟨C0, c1, hc1, hbar⟩ := ArwPoint.CapBarrier_holds d c hc
  set c' : ℝ := c1 / 2 with hc'
  have hc'0 : 0 < c' := half_pos hc1
  set C : ℝ := max (2 * |C0|) (Real.exp (3 * c')) with hCdef
  have hC : 0 < C := lt_max_of_lt_right (Real.exp_pos _)
  refine ⟨C, c', hC, hc'0, ?_⟩
  intro k hk x L _ t ht
  have hprob : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by
    have h2 : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
    have h3 : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
      unfold chainLaw; infer_instance
    have h4 : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
      unfold heightLaw; infer_instance
    unfold stackLaw
    infer_instance
  obtain ⟨hfix, -, hmeas⟩ := h11 R d k
  set V : Finset (Site d) := centred x L with hV
  set m : Site d → ℝ := meanJumps R d k V t with hm
  have hle : ∀ (ω : DirSt d × HtSt R d) (y : Site d), frozenMade k V t ω y ≤ k := by
    intro ω y
    have h := (hfix V t ω.1 ω.2).2.2.1 y
    exact ENat.toNat_le_of_le_natCast h
  have hleR : ∀ (ω : DirSt d × HtSt R d) (y : Site d), (frozenMade k V t ω y : ℝ) ≤ k :=
    fun ω y => Nat.cast_le.2 (hle ω y)
  have hm0 : ∀ y, 0 ≤ m y := fun y => integral_nonneg fun _ => Nat.cast_nonneg _
  have hmk : ∀ y, m y ≤ k := by
    intro y
    have h := integral_mono_of_nonneg (μ := stackLaw R d fun _ => 0)
      (f := fun ω => (frozenMade k V t ω y : ℝ)) (g := fun _ => (k : ℝ))
      (ae_of_all _ fun _ => Nat.cast_nonneg _) (integrable_const _)
      (ae_of_all _ fun ω => hleR ω y)
    rw [integral_const, probReal_univ, one_smul] at h
    exact h
  -- the probability of a jump is at most the mean
  have hP : (stackLaw R d fun _ => 0).real {ω | 0 < frozenMade k V t ω x} ≤ m x := by
    have hmz : Measurable fun ω : DirSt d × HtSt R d => (frozenMade k V t ω x : ℝ) := by
      have h1 : Measurable fun ω : DirSt d × HtSt R d => frozenMade k V t ω x :=
        (measurable_of_countable ENat.toNat).comp ((hmeas V t).1 x)
      exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp h1
    have hi : Integrable (fun ω : DirSt d × HtSt R d => (frozenMade k V t ω x : ℝ))
        (stackLaw R d fun _ => 0) := by
      refine Integrable.of_bound hmz.aestronglyMeasurable k (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact hleR ω x
    have h := mul_meas_ge_le_integral_of_nonneg (μ := stackLaw R d fun _ => 0)
      (f := fun ω => (frozenMade k V t ω x : ℝ))
      (ae_of_all _ fun ω => Nat.cast_nonneg (frozenMade k V t ω x)) hi 1
    rw [one_mul] at h
    have e : {ω : DirSt d × HtSt R d | (1 : ℝ) ≤ (frozenMade k V t ω x : ℝ)}
        = {ω | 0 < frozenMade k V t ω x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Nat.one_le_cast]
      exact Nat.one_le_iff_ne_zero.trans Nat.pos_iff_ne_zero.symm
    rw [e] at h
    exact h
  suffices hmain : m x ≤ C * k * Real.exp (-(c' * L / Real.sqrt k)) from
    ⟨hmain, hP.trans hmain⟩
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hsk : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk1
  have hCk : 0 ≤ C * k := mul_nonneg hC.le (Nat.cast_nonneg _)
  rcases Nat.lt_or_ge L 4 with hL4 | hL4
  · -- small cubes
    have hL3 : (L : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 hL4
    have h1 : c' * L / Real.sqrt k ≤ 3 * c' := by
      refine (div_le_self (mul_nonneg hc'0.le (Nat.cast_nonneg _)) hsk).trans ?_
      rw [mul_comm 3]
      exact mul_le_mul_of_nonneg_left hL3 hc'0.le
    have h2 : 1 ≤ C * Real.exp (-(c' * L / Real.sqrt k)) := by
      calc (1 : ℝ) = Real.exp (3 * c') * Real.exp (-(3 * c')) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ C * Real.exp (-(c' * L / Real.sqrt k)) :=
            mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (neg_le_neg h1))
              (Real.exp_pos _).le hC.le
    refine (hmk x).trans ?_
    calc (k : ℝ) = 1 * k := (one_mul _).symm
      _ ≤ C * Real.exp (-(c' * L / Real.sqrt k)) * k :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = C * k * Real.exp (-(c' * L / Real.sqrt k)) := by ring
  -- the barrier
  set f : Site d → ℝ := fun z => m (x + z) with hf
  have hf0 : f 0 = m x := by simp [hf]
  have hsub : ∀ z ∈ ArwPoint.nbox (0 : Site d) (L - 3),
      (1 + c / k) * f z ≤ nbrAvg (nbrAvg f) z := by
    intro z hz
    have hz' : supNorm (x + z - x) + 3 ≤ L := by
      rw [add_sub_cancel_left]
      have h : supNorm z ≤ L - 3 := by
        unfold supNorm
        refine Finset.sup_le fun i _ => ?_
        have hi := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz i)
        simp only [Pi.zero_apply, zero_sub, zero_add] at hi
        omega
      omega
    have h := (h13 R d k hk x L t ht).2 (x + z) hz'
    rw [hf, cap_nbrAvg_add m x, cap_nbrAvg_add (nbrAvg m) x]
    exact h
  have hexp : ∀ a : ℝ, c' * L / Real.sqrt k ≤ a →
      Real.exp (-a) ≤ Real.exp (-(c' * L / Real.sqrt k)) :=
    fun a h => Real.exp_le_exp.2 (neg_le_neg h)
  rw [← hf0]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · -- `k = 1`: the barrier at the level `2`
    obtain rfl : k = 1 := by omega
    have h := hbar 2 le_rfl L hL4 f
      (fun z => ⟨hm0 _, (hmk _).trans (by norm_num)⟩)
      (fun z hz => by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ f z from hm0 _)) (hsub z hz)
        rw [Nat.cast_one, div_one, Nat.cast_ofNat]
        linarith [half_le_self hc.le])
    rw [Nat.cast_ofNat, neg_mul, neg_div] at h
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      norm_num
    have h1 : c' * L / Real.sqrt (1 : ℕ) ≤ c1 * L / Real.sqrt 2 := by
      rw [Nat.cast_one, Real.sqrt_one, div_one, hc', div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hc1.le (Nat.cast_nonneg _))
        (Real.sqrt_pos.2 two_pos) hs2
    refine h.trans ?_
    have h2 : C0 * 2 ≤ C * (1 : ℕ) := by
      rw [Nat.cast_one, mul_one]
      refine le_trans ?_ (le_max_left _ _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
    exact mul_le_mul h2 (hexp _ h1) (Real.exp_pos _).le hCk
  · have h := hbar k hk2 L hL4 f (fun z => ⟨hm0 _, hmk _⟩) hsub
    rw [neg_mul, neg_div] at h
    have h1 : c' * L / Real.sqrt k ≤ c1 * L / Real.sqrt k := by
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right (half_le_self hc1.le) (Nat.cast_nonneg _)
    have h2 : C0 * k ≤ C * k := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine (le_abs_self _).trans (le_trans ?_ (le_max_left _ _))
      linarith [abs_nonneg C0]
    exact h.trans (mul_le_mul h2 (hexp _ h1) (Real.exp_pos _).le hCk)

end HeightStacks.Shape
