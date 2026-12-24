/-
The probability that the truncated stabilization of a box, fed from its boundary, makes a jump at
the centre, for the woven lists of the sandpile. The mean number of jumps grows by a definite factor
under two neighbour averages, so the barrier bounds it at the centre. The proof follows the
file ArwPoint/DKProb.lean (commit ad3ed2e), with the law of the woven lists in place of the law
of the instructions and the constant `1 / (2 d)` in the pair lemma.
-/
import SandpilePoint.Pieces
import ArwPoint.CapStab

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

variable {d : ℕ}

/-- The neighbour of a translated site is the translated neighbour. -/
private lemma nbr_add (x z : Site d) (p : Fin d × Bool) : nbr (x + z) p = x + nbr z p := by
  funext k
  simp only [nbr, Function.update_apply, Pi.add_apply]
  split_ifs with h h2
  · subst h
    ring
  · subst h
    ring
  · rfl

/-- A neighbour is at most one step further in every coordinate. -/
private lemma abs_nbr_le (z : Site d) (p : Fin d × Bool) (k : Fin d) :
    |nbr z p k| ≤ |z k| + 1 := by
  simp only [nbr, Function.update_apply]
  split_ifs with h h2
  · subst h
    exact abs_add_le _ _
  · subst h
    exact (abs_add_le _ _).trans (by simp)
  · omega

/-- A site at distance at most `L - 2` from `x` is in the box and receives no boundary input. -/
private lemma inner_site {K : ℕ} (hK : 2 ≤ K) (x w : Site d)
    (hw : ∀ k, |w k| ≤ (K ^ 2 - 2 : ℕ)) :
    x + w ∈ nbox x (K ^ 2) ∧ dkInput d K x (x + w) = 0 := by
  have h4 : 4 ≤ K ^ 2 := by nlinarith
  constructor
  · unfold nbox
    refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
    have := abs_le.1 (hw k)
    simp only [Pi.add_apply]
    omega
  · unfold dkInput
    refine ite_eq_right fun h => ?_
    have : supNorm (x + w - x) ≤ K ^ 2 - 2 := by
      rw [add_sub_cancel_left]
      refine Finset.sup_le fun k _ => ?_
      have := hw k
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    omega

/-- The probability that the truncated stabilization of the box of side `K ^ 2` about `x`, fed with
`2 d K` particles at every boundary site, makes a jump at `x` decays like `exp (-c K ^ (3/2))`. -/
theorem DKProbPiece_holds : DKProbPiece := by
  intro hstab hfacts hbal hpair hbar d _ hd2
  have := (hfacts d).1
  have hae := (hfacts d).2
  have hinf : ∀ᵐ ins ∂wovenMeasure d, ∀ y : Site d, {j | ins y j ≠ none}.Infinite := by
    filter_upwards [hae] with ins hins
    exact hins.2
  set c : ℝ := 1 / (2 * d) with hcdef
  have hc : 0 < c := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  obtain ⟨C, c1, hc1, H⟩ := hbar d c hc
  refine ⟨C, c1, hc1, fun K hK x => ?_⟩
  set V := nbox x (K ^ 2) with hV
  set h := dkInput d K x with hh
  set m : Site d → ℝ := fun y => capMW d V K h y with hm
  set r : Site d → ℝ := fun y => capRW d V K h y with hr
  have hjK : ∀ y, ∀ᵐ ins ∂wovenMeasure d, (capJumps d V K (h, ins) y : ℝ) ≤ K := fun y => by
    filter_upwards [hinf] with ins hins
    exact_mod_cast ((hstab d V K h ins hins).1 y).2
  have hint : ∀ y, Integrable (fun ins => (capJumps d V K (h, ins) y : ℝ))
      (wovenMeasure d) := fun y => by
    refine Integrable.of_bound ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_capJumps V K h y)).aestronglyMeasurable (K : ℝ) ?_
    filter_upwards [hjK y] with ins hins
    simpa using hins
  have hm0 : ∀ y, 0 ≤ m y := fun y => integral_nonneg fun ins => Nat.cast_nonneg _
  have hmK : ∀ y, m y ≤ K := fun y => by
    have := integral_mono_ae (hint y) (integrable_const (K : ℝ)) (hjK y)
    simpa [hm, capMW] using this
  have hsupp : ∀ y ∉ V, h y = 0 := fun y hy => ite_eq_right fun h' => hy h'.1
  -- the balance at a site without input
  have havg : ∀ w : Site d, (∀ k, |w k| ≤ (K ^ 2 - 2 : ℕ)) →
      ArwStacks.nbrAvg m (x + w) = m (x + w) + r (x + w) := by
    intro w hw
    obtain ⟨hmem, h0⟩ := inner_site hK x w hw
    have := hbal d hd2 V K h hsupp (x + w) hmem
    rw [show h (x + w) = 0 from h0, Nat.cast_zero, zero_add] at this
    change r (x + w) = ArwStacks.nbrAvg m (x + w) - m (x + w) at this
    linarith
  have hdom : ∀ z ∈ nbox (0 : Site d) (K ^ 2 - 3),
      (1 + c / K) * m (x + z) ≤ ArwStacks.nbrAvg (ArwStacks.nbrAvg fun w => m (x + w)) z := by
    intro z hz
    have h4 : 4 ≤ K ^ 2 := by nlinarith
    have hz' : ∀ k, |z k| ≤ (K ^ 2 - 3 : ℕ) := fun k => by
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz k)
      simp only [Pi.zero_apply] at this
      exact abs_le.2 ⟨by omega, by omega⟩
    have hz2 : ∀ k, |z k| ≤ (K ^ 2 - 2 : ℕ) := fun k => (hz' k).trans (by omega)
    have hp : ∀ p k, |nbr z p k| ≤ (K ^ 2 - 2 : ℕ) := fun p k => by
      have := (abs_nbr_le z p k).trans (add_le_add_left (hz' k) 1)
      omega
    have htwo : ArwStacks.nbrAvg (ArwStacks.nbrAvg fun w => m (x + w)) z
        = (∑ p, (m (nbr (x + z) p) + r (nbr (x + z) p))) / (2 * d) := by
      have hin : ∀ p, ArwStacks.nbrAvg (fun w => m (x + w)) (nbr z p)
          = m (nbr (x + z) p) + r (nbr (x + z) p) := fun p => by
        rw [nbr_add, ← havg _ (hp p)]
        unfold ArwStacks.nbrAvg
        simp only [nbr_add]
      unfold ArwStacks.nbrAvg at hin ⊢
      simp only [hin]
    have h2d : (0 : ℝ) < 2 * d := by
      have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      positivity
    have h1 := havg z hz2
    unfold ArwStacks.nbrAvg at h1
    rw [div_eq_iff h2d.ne'] at h1
    have hmem := (inner_site hK x z hz2).1
    have hsum : ∑ _p : Fin d × Bool, c / K * m (x + z)
        ≤ ∑ p, (r (x + z) + r (nbr (x + z) p)) := by
      refine Finset.sum_le_sum fun p _ => ?_
      refine hpair d hd2 V K (by omega) h (x + z) p hmem ?_
      rw [nbr_add]
      exact (inner_site hK x _ (hp p)).1
    have hcard : ((Finset.univ : Finset (Fin d × Bool)).card : ℝ) = 2 * d := by
      simp [mul_comm]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, hcard] at hsum
    rw [htwo, le_div_iff₀ h2d, Finset.sum_add_distrib, h1]
    linarith
  have hbarrier := H K hK (K ^ 2) (by nlinarith) (fun w => m (x + w))
    (fun w => ⟨hm0 _, hmK _⟩) hdom
  have hpow : ((K ^ 2 : ℕ) : ℝ) / Real.sqrt K = (K : ℝ) ^ ((3 : ℝ) / 2) := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hKpos]
    norm_num
  rw [mul_div_assoc, hpow, add_zero] at hbarrier
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := wovenMeasure d)
    (ae_of_all _ fun ins => Nat.cast_nonneg (capJumps d V K (h, ins) x)) (hint x) 1
  rw [one_mul] at hmarkov
  have hset : DKEvent d K x = {ins | (1 : ℝ) ≤ (capJumps d V K (h, ins) x : ℝ)} := by
    ext ins
    exact (Nat.one_le_cast (α := ℝ)).symm
  rw [hset, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (hmarkov.trans hbarrier)

end SandpilePoint
