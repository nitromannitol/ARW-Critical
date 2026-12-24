/-
The global bound of the odometer of a box: off an exponentially small set the jumps are at most
`2 n G (0, x) + R ^ 2`, for every number `n < (R + 1) ^ d` of particles.
-/
import ArwPoint.PiecesB
import ArwPoint.CapStab
import ArwPoint.GreenBox

open Filter MeasureTheory ArwMonotonicity ArwDensity ArwStacks Matrix
open scoped ENNReal Topology

namespace ArwPoint

variable {d : ℕ}

/-- The killed Green matrix is symmetric. -/
lemma greenMat_transpose (V : Finset (Site d)) : (greenMat d V)ᵀ = greenMat d V := by
  have hsym : (walk d V)ᵀ = walk d V := by
    ext i j
    have h : Adj (j : Site d) (i : Site d) ↔ Adj (i : Site d) (j : Site d) := by
      unfold Adj
      rw [Finset.sum_congr rfl fun k _ => show ((j : Site d) k - (i : Site d) k).natAbs
        = ((i : Site d) k - (j : Site d) k).natAbs by omega]
    simp only [Matrix.transpose_apply, walk, Matrix.of_apply, h]
  rw [greenMat, Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one, hsym]

/-- The mean number of visits of `n` walks started at the origin. -/
private lemma meanVisits_single {V : Finset (Site d)} (h0 : (0 : Site d) ∈ V) (n : ℕ) (x : V) :
    meanVisits d V (Pi.single 0 n) x = (n : ℝ) * greenAt d V 0 x := by
  have hs : greenMat d V x ⟨0, h0⟩ = greenMat d V ⟨0, h0⟩ x := by
    conv_lhs => rw [← greenMat_transpose V]
    rfl
  rw [greenAt, dite_eq_left ⟨h0, x.2⟩, meanVisits, pot, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (⟨0, h0⟩ : V)]
  · simp only [Pi.single_eq_same]
    rw [mul_comm, hs]
  · intro i _ hi
    rw [Pi.single_eq_of_ne fun h => hi (Subtype.ext h), Nat.cast_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem GlobalBound_holds : GlobalBound := by
  intro hg hwc hdom hpush d _ hd lam hlam K hK
  obtain ⟨c, hc, hW⟩ := hwc d (by omega)
  simp only [gBound_of_two_le hd] at hW
  obtain ⟨hm, hmap⟩ := hpush d lam hlam
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set a := c / (12 * K) with ha
  have ha0 : 0 < a := div_pos hc (by linarith)
  refine ⟨a / 2, half_pos ha0, 2 * (6 * K) ^ d * ((2 * d).factorial * (2 / a) ^ (2 * d)),
    fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hKR : (1 : ℝ) ≤ (K : ℝ) * R := one_le_mul_of_one_le_of_one_le hK1 hR1
  set L := K * R with hL
  set V := nbox (0 : Site d) L with hV
  have h0 : (0 : Site d) ∈ V := by
    rw [hV, mem_nbox_zero]
    exact fun i => by simp
  have hVQ : V = ArwDensity.shift d (fun _ => -(L : ℤ)) (cube d (2 * L + 1)) := nbox_eq_shift L
  have hG0 : ∀ x, 0 ≤ greenAt d V 0 x := fun x => by
    rw [hV, nbox_eq_box]
    exact greenAt_nonneg_box hg hd _ _ _
  -- one point and one number of particles
  have hone : ∀ n : ℕ, ∀ x ∈ V, instrMeasure d lam {ins |
      ¬ (arwModel d lam).jumps V (Pi.single 0 n) ins x
        ≤ (⌊2 * (n : ℝ) * greenAt d V 0 x + (R : ℝ) ^ 2⌋₊ : ℕ∞)}
      ≤ ENNReal.ofReal (2 * Real.exp (-a * R)) := by
    intro n x hx
    set F := ⌊2 * (n : ℝ) * greenAt d V 0 x + (R : ℝ) ^ 2⌋₊ with hF
    set B : Set (Site d → ℕ → Fin d × Bool) :=
      {b | ¬ walkOdo d V (Pi.single 0 n) b x ≤ (F : ℕ∞)} with hB
    have h1 : instrMeasure d lam {ins | ¬ (arwModel d lam).jumps V (Pi.single 0 n) ins x
        ≤ (F : ℕ∞)} ≤ arrowMeasure d B := by
      rw [← hmap]
      refine (measure_mono_ae ?_).trans (Measure.le_map_apply hm.aemeasurable B)
      filter_upwards [ae_infinite_jumps (le_trans one_le_two hd) hlam] with ins hinf h
      exact fun h' => h ((hdom d lam V (Pi.single 0 n) ins (fun y _ => hinf y) x).trans h')
    refine h1.trans ?_
    set w := (n : ℝ) * greenAt d V 0 x with hw
    have hw0 : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (hG0 x)
    set t := w + (R : ℝ) ^ 2 with ht
    have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1
    have ht0 : 0 < t := by linarith
    have hQ : ∀ Q : Finset (Site d), Q = ArwDensity.shift d (fun _ => -(L : ℤ)) (cube d (2 * L + 1)) →
        ∀ j : Q, arrowMeasure d {a | ∀ k : ℕ, walkOdo d Q (Pi.single 0 n) a j = (k : ℕ∞) →
            t ≤ |(k : ℝ) - meanVisits d Q (Pi.single 0 n) j|}
          ≤ ENNReal.ofReal (2 * Real.exp (-c * t ^ 2
            / (Real.log (2 * ((2 * L + 1 : ℕ) : ℝ)) * (meanVisits d Q (Pi.single 0 n) j + t)))) := by
      intro Q hQ j
      subst hQ
      exact hW (2 * L + 1) (by omega) (fun _ => -(L : ℤ)) (Pi.single 0 n) j t ht0
    have h2 := hQ V hVQ ⟨x, hx⟩
    rw [meanVisits_single h0 n ⟨x, hx⟩] at h2
    refine (measure_mono ?_).trans (h2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)))
    · intro b hb k hk
      have hk' : F < k := by
        rw [hB, Set.mem_ofPred_eq, hk, Nat.cast_le, not_le] at hb
        exact hb
      have h3 := Nat.lt_floor_add_one (2 * (n : ℝ) * greenAt d V 0 x + (R : ℝ) ^ 2)
      have h4 : ((F : ℝ) + 1) ≤ k := by exact_mod_cast hk'
      rw [← hF] at h3
      refine le_trans ?_ (le_abs_self _)
      rw [ht, hw]
      linarith
    · set ℓ := Real.log (2 * ((2 * L + 1 : ℕ) : ℝ)) with hℓ
      have hLr : (L : ℝ) = K * R := by rw [hL, Nat.cast_mul]
      have h6 : (2 : ℝ) * ((2 * L + 1 : ℕ) : ℝ) = 4 * (K * R) + 2 := by
        push_cast [hLr]
        ring
      have hℓ0 : 0 < ℓ := Real.log_pos (by rw [h6]; linarith)
      have hℓ1 : ℓ ≤ 6 * (K * R) := by
        refine (Real.log_le_self (by positivity)).trans ?_
        rw [h6]
        linarith
      have hwt : 0 < w + t := by linarith
      rw [neg_mul, neg_mul, neg_div, neg_le_neg_iff, ha, div_mul_eq_mul_div,
        div_le_div_iff₀ (by linarith) (mul_pos hℓ0 hwt)]
      have h7 : (R : ℝ) ^ 2 * (w + t) ≤ 2 * t ^ 2 := by
        have h8 : (R : ℝ) ^ 2 ≤ t := by linarith
        have h9 : w + t ≤ 2 * t := by linarith
        refine (mul_le_mul h8 h9 hwt.le ht0.le).trans (le_of_eq ?_)
        ring
      have h10 : (R : ℝ) * (ℓ * (w + t)) ≤ 12 * K * t ^ 2 := by
        have h11 := mul_le_mul_of_nonneg_right hℓ1 (mul_nonneg (Nat.cast_nonneg R) hwt.le)
        have h12 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 6 * K)
        linarith
      have h13 := mul_le_mul_of_nonneg_left h10 hc.le
      linarith
  -- all points and all numbers
  have hsub : {ins | ∃ n : ℕ, n < (R + 1) ^ d ∧ ∃ x ∈ V,
      ¬ (arwModel d lam).jumps V (Pi.single 0 n) ins x
        ≤ (⌊2 * (n : ℝ) * greenAt d V 0 x + (R : ℝ) ^ 2⌋₊ : ℕ∞)}
      ⊆ ⋃ n ∈ Finset.range ((R + 1) ^ d), ⋃ x ∈ V, {ins |
        ¬ (arwModel d lam).jumps V (Pi.single 0 n) ins x
          ≤ (⌊2 * (n : ℝ) * greenAt d V 0 x + (R : ℝ) ^ 2⌋₊ : ℕ∞)} := by
    rintro ins ⟨n, hn, x, hx, h⟩
    exact Set.mem_biUnion (Finset.mem_range.2 hn) (Set.mem_biUnion hx h)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun n _ => (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum (hone n))).trans ?_))
  have hcard : V.card = (2 * L + 1) ^ d := by
    rw [hV, nbox_eq_box, card_box]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, hcard, ← mul_nsmul', nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (((R + 1) ^ d * (2 * L + 1) ^ d : ℕ) : ℝ) ≤ (6 * K) ^ d * (R : ℝ) ^ (2 * d) := by
    rw [← mul_pow, pow_mul, ← mul_pow, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    have h2 : ((R : ℝ) + 1) * (2 * (K * R) + 1) ≤ 2 * R * (3 * (K * R)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    rw [hL]
    push_cast
    linarith
  have h3 : (R : ℝ) ^ (2 * d)
      ≤ (2 * d).factorial * (2 / a) ^ (2 * d) * Real.exp (a / 2 * R) := by
    have h4 := Real.pow_div_factorial_le_exp (a / 2 * R) (by positivity) (2 * d)
    rw [div_le_iff₀ (by positivity), mul_pow] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (2 / a) ^ (2 * d))
    rw [← mul_assoc, ← mul_pow, show 2 / a * (a / 2) = 1 by field_simp, one_pow, one_mul] at h5
    exact h5.trans (le_of_eq (by ring))
  have h6 : Real.exp (a / 2 * R) * Real.exp (-a * R) = Real.exp (-(a / 2) * R) := by
    rw [← Real.exp_add]
    ring_nf
  have h7 := h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (6 * K) ^ d))
  refine (mul_le_mul_of_nonneg_right h7 (by positivity)).trans (le_of_eq ?_)
  rw [← h6]
  ring

end ArwPoint
