/-
One scale of `e:local` (l.644-655 of `localization.tex`): translation, the moments of `u(x)`, and
the mean increase of the number of jumps from the box of radius `2R` to the box of radius `4R`.
-/
import Localization.LocalTools
import Localization.LocalSeries
import ArwDensity.StackProb
import ArwDensity.OdoShift

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity Filter
open scoped NNReal ENNReal Classical Topology

namespace ArwLocalization.Local

variable {d : ℕ}

lemma measurePreserving_shiftStacks (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) (p : ℝ≥0)
    (z : Site d) :
    MeasurePreserving (shiftStacks z) (stackMeasure d lam p) (stackMeasure d lam p) :=
  ArwSpread.ShiftCov_holds.2 d lam p z hd hlam

lemma jumpsInf_shift (z : Site d) (ω : Stacks d) (x : Site d) :
    ArwSpread.jumpsInf d (shiftStacks z ω) x = ArwSpread.jumpsInf d ω (x + z) := by
  unfold ArwSpread.jumpsInf
  rw [odoShift_holds d z ω x]
  rfl

lemma uInf_eq (ω : Stacks d) (x : Site d) :
    uInf d ω x = uInf d (shiftStacks x ω) 0 := by
  unfold uInf
  rw [jumpsInf_shift, zero_add]

lemma uBox_eq (R : ℕ) (ω : Stacks d) (x : Site d) :
    uBox d R ω x = uV d (box d R) (shiftStacks x ω) 0 := by
  have h := ArwSpread.ShiftCov_holds.1 d (ArwDensity.shift d x (box d R)) ω x 0
  have e : ArwDensity.shift d (-x) (ArwDensity.shift d x (box d R)) = box d R := by
    ext y
    simp [ArwDensity.shift, Finset.mem_map_equiv]
  rw [e, zero_add] at h
  unfold uBox uV
  rw [h]

/-- `u(x)` is finite, and has a finite fourth moment. -/
lemma moments (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) (p : ℝ≥0) (hp : p < rhoC d lam)
    (hmom : ArwSpread.OdometerMoments d lam) :
    (∀ᵐ ω ∂stackMeasure d lam p, ∀ x, ArwSpread.jumpsInf d ω x ≠ ⊤) ∧
      (∀ x, MemLp (fun ω => uInf d ω x) 4 (stackMeasure d lam p)) ∧
      ∫⁻ ω, ENNReal.ofReal (uInf d ω 0) ^ 4 ∂stackMeasure d lam p < ⊤ := by
  have hm : Measurable fun ω : Stacks d => ENat.toENNReal (ArwSpread.jumpsInf d ω 0) :=
    (measurable_from_top (f := ENat.toENNReal)).comp (measurable_jumpsInf 0)
  have h0 : ∀ᵐ ω ∂stackMeasure d lam p, ArwSpread.jumpsInf d ω 0 ≠ ⊤ := by
    have h1 := hmom p hp 1
    simp only [pow_one] at h1
    filter_upwards [ae_lt_top hm h1.ne] with ω hω htop
    simp [htop] at hω
  have h4 : ∫⁻ ω, ENNReal.ofReal (uInf d ω 0) ^ 4 ∂stackMeasure d lam p < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => pow_le_pow_left' ?_ 4) (hmom p hp 4)
    unfold uInf
    rw [ENNReal.ofReal_natCast]
    rcases eq_or_ne (ArwSpread.jumpsInf d ω 0) ⊤ with h | h
    · simp [h]
    · conv_rhs => rw [← ENat.natCast_toNat h]
      simp
  have hL : MemLp (fun ω => uInf d ω 0) 4 (stackMeasure d lam p) := by
    change eLpNorm (fun ω => uInf d ω 0) 4 (stackMeasure d lam p) < ⊤
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (measurable_uInf 0).aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) h4
    rw [Real.enorm_eq_ofReal (show 0 ≤ uInf d ω 0 from Nat.cast_nonneg _), ENNReal.toReal_ofNat,
      ← ENNReal.rpow_natCast]
    norm_num
  refine ⟨ae_all_iff.2 fun x => ?_, fun x => ?_, h4⟩
  · filter_upwards [(measurePreserving_shiftStacks hd hlam p x).quasiMeasurePreserving.ae h0]
      with ω hω
    rwa [jumpsInf_shift, zero_add] at hω
  · have e : (fun ω => uInf d ω x) = (fun ω => uInf d ω 0) ∘ shiftStacks x :=
      funext fun ω => uInf_eq ω x
    rw [e]
    exact hL.comp_measurePreserving (measurePreserving_shiftStacks hd hlam p x)

lemma card_box (n : ℕ) : (box d n).card = (2 * n + 1) ^ d := by
  rw [box, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

lemma box_mono {m n : ℕ} (h : m ≤ n) : box d m ⊆ box d n := by
  intro x hx
  refine Fintype.mem_piFinset.2 fun k => ?_
  have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx k)
  exact Finset.mem_Icc.2 (by omega)

/-- One scale: going from the box of radius `2R` to the box of radius `4R`. -/
lemma one_scale (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) (p : ℝ≥0) (hp : p < rhoC d lam)
    {β C1 c1 : ℝ} (hβ : 0 < β) (hc1 : 0 < c1)
    (hdecay : ∀ (N : ℕ), 1 ≤ N → ∀ q : box d N → ℝ≥0, (∀ v, q v ≤ p) →
      ∀ i x : box d N, (∃ k, (N : ℤ) ≤ 8 * |(i : Site d) k - (x : Site d) k|) →
        hJumps d lam (box d N) i x (muP d lam (box d N) q) ≤ C1 * Real.exp (-c1 * (N : ℝ) ^ β))
    (hder : Derivative) (hbal : Balance) (hvis : Visits) (hpc : PoissonCone)
    (hconf : ArwSpread.Confinement d lam) (hmom : ArwSpread.OdometerMoments d lam) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
      ∫ ω, (uV d (box d (4 * R)) ω 0 - uV d (box d (2 * R)) ω 0) ∂stackMeasure d lam p
        ≤ C * Real.exp (-c * (R : ℝ) ^ min β 1) := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_instrLaw d lam hd1 hlam
  set μ := stackMeasure d lam p with hμ
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    unfold stackMeasure
    infer_instance
  obtain ⟨C2, c2, hc2, hconf⟩ := hconf p hp
  obtain ⟨hfin, hL4, -⟩ := moments hd1 hlam p hp hmom
  obtain ⟨K, hK0, hK⟩ := pow_le_exp d hβ hc1
  set u : Stacks d → ℝ := fun ω => uInf d ω 0 with hu
  have hum : Measurable u := measurable_uInf 0
  have hu0 : ∀ ω, 0 ≤ u ω := fun ω => Nat.cast_nonneg _
  have hu2 : MemLp u 2 μ := (hL4 0).mono_exponent (by norm_num)
  have hui : Integrable u μ := hu2.integrable one_le_two
  set m2 := Real.sqrt (∫ ω, u ω ^ 2 ∂μ) with hm2
  set C1' := max C1 0 with hC1'
  set C2' := max C2 0 with hC2'
  have hC1'0 : 0 ≤ C1' := le_max_right _ _
  set A := (p : ℝ) * 9 ^ d * C1' * K with hA
  set B := m2 * Real.sqrt C2' with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨A + B, min (c1 / 2) (c2 / 2), add_nonneg hA0 hB0,
    lt_min (by positivity) (by positivity), fun R hR => ?_⟩
  set V := box d (4 * R) with hV
  set W := box d R with hW
  set U := box d (2 * R) with hU
  have hUV : U ⊆ V := box_mono (by omega)
  set x : V := origin d (4 * R) with hx
  have hx0 : (x : Site d) = 0 := rfl
  set M := C1' * Real.exp (-c1 * ((4 * R : ℕ) : ℝ) ^ β) with hM
  have hM0 : 0 ≤ M := mul_nonneg hC1'0 (Real.exp_pos _).le
  have hD := hder hbal hvis hpc d lam hd1 hlam V W p x M hM0 (by
    intro t ht i hi
    have hfar : ∃ k, ((4 * R : ℕ) : ℤ) ≤ 8 * |(i : Site d) k - (x : Site d) k| := by
      by_contra h
      refine hi (Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_)
      have h1 := not_exists.1 h k
      rw [hx0, Pi.zero_apply, sub_zero, not_le] at h1
      have h2 := abs_le.1 (show |(i : Site d) k| ≤ (R : ℤ) by push_cast at h1; omega)
      exact h2
    refine (hdecay (4 * R) (by omega) _ (fun v => ?_) i x hfar).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    split_ifs
    · exact le_rfl
    · exact ht)
  have hcut : ∀ Z : Finset (Site d), ∫ ω, uV d V ω x ∂stackP d lam (fun y => if y ∈ Z then p else 0)
      = ∫ ω, uV d V (cut Z ω) 0 ∂μ := by
    intro Z
    rw [← map_cut lam p Z, integral_map (measurable_cut Z).aemeasurable
      (measurable_uV V _).aestronglyMeasurable, hx0]
  rw [hcut V, hcut W] at hD
  simp only [uV_cut V] at hD
  set f1 : Stacks d → ℝ := fun ω => uV d V ω 0 with hf1
  set f2 : Stacks d → ℝ := fun ω => uV d V (cut W ω) 0 with hf2
  set g : Stacks d → ℝ := fun ω => uV d U ω 0 with hg
  set Bad : Set (Stacks d) := {ω | ∃ y ∉ U, odometer d (cut W ω) y ≠ 0} with hBad
  have hBadm : MeasurableSet Bad := by
    have e : Bad = ⋃ (y : Site d) (_ : y ∉ U), {ω | odometer d (cut W ω) y ≠ 0} := by
      ext ω
      simp [hBad]
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ =>
      (((measurable_odometer y).comp (measurable_cut W)) (measurableSet_singleton 0)).compl
  -- the bounds by `u`
  have hb : ∀ᵐ ω ∂μ, f1 ω ≤ u ω ∧ f2 ω ≤ u ω ∧ g ω ≤ u ω ∧
      uV d U (cut W ω) 0 ≤ g ω ∧ f2 ω - g ω ≤ Bad.indicator u ω + 0 := by
    filter_upwards [hfin] with ω hω
    have h2 : f2 ω ≤ u ω := (uV_mono Finset.Subset.rfl (cut W ω).1 ω.1 ω.2
      (fun y _ => by simp only [cut]; split_ifs <;> omega) (hω 0)).trans (uV_le_uInf V (hω 0))
    have h3 : uV d U (cut W ω) 0 ≤ g ω := uV_mono Finset.Subset.rfl (cut W ω).1 ω.1 ω.2
      (fun y _ => by simp only [cut]; split_ifs <;> omega) (hω 0)
    refine ⟨uV_le_uInf V (hω 0), h2, uV_le_uInf U (hω 0), h3, ?_⟩
    rw [add_zero]
    by_cases hB : ω ∈ Bad
    · rw [Set.indicator_of_mem hB]
      have : 0 ≤ g ω := Nat.cast_nonneg _
      linarith
    · rw [Set.indicator_of_notMem hB]
      have hvan : ∀ y ∉ U, odometer d (cut W ω) y = 0 := fun y hy => by
        by_contra h
        exact hB ⟨y, hy, h⟩
      have e : odoV d V (cut W ω) 0 = odoV d U (cut W ω) 0 :=
        le_antisymm (odoV_le_of_vanish V U _ hvan 0)
          (ArwSpread.JumpsMono_holds d U V _ _ _ hUV (fun _ _ => le_rfl) 0).1
      have e' : f2 ω = uV d U (cut W ω) 0 := by
        simp only [hf2, uV, ArwSpread.jumpsV, e]
      linarith
  have hint : ∀ f : Stacks d → ℝ, Measurable f → (∀ ω, 0 ≤ f ω) → (∀ᵐ ω ∂μ, f ω ≤ u ω) →
      Integrable f μ := by
    intro f hf h0 hle
    refine hui.mono' hf.aestronglyMeasurable (hle.mono fun ω hω => ?_)
    rwa [Real.norm_of_nonneg (h0 ω)]
  have i1 : Integrable f1 μ := hint f1 (measurable_uV V 0) (fun _ => Nat.cast_nonneg _)
    (hb.mono fun _ h => h.1)
  have i2 : Integrable f2 μ := hint f2 ((measurable_uV V 0).comp (measurable_cut W))
    (fun _ => Nat.cast_nonneg _) (hb.mono fun _ h => h.2.1)
  have ig : Integrable g μ := hint g (measurable_uV U 0) (fun _ => Nat.cast_nonneg _)
    (hb.mono fun _ h => h.2.2.1)
  have hsecond : ∫ ω, (f2 ω - g ω) ∂μ ≤ m2 * Real.sqrt (μ.real Bad) := by
    refine le_trans ?_ (integral_indicator_le μ u hu0 hu2 Bad hBadm)
    refine integral_mono_ae (i2.sub ig) (hui.indicator hBadm) (hb.mono fun ω h => ?_)
    simpa using h.2.2.2.2
  have hbadp : μ.real Bad ≤ C2' * Real.exp (-c2 * R) := by
    have h : μ Bad ≤ ENNReal.ofReal (C2 * Real.exp (-c2 * R)) := hconf R hR
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
      (h.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  -- the exponents
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set c := min (c1 / 2) (c2 / 2) with hc
  set t := (R : ℝ) ^ min β 1 with ht
  have htβ : t ≤ (R : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hR1 (min_le_left _ _)
  have ht1 : t ≤ R := by
    refine (Real.rpow_le_rpow_of_exponent_le hR1 (min_le_right _ _)).trans ?_
    rw [Real.rpow_one]
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have hfirst : (p : ℝ) * V.card * M ≤ A * Real.exp (-c * t) := by
    have hcard : (V.card : ℝ) ≤ 9 ^ d * (R : ℝ) ^ d := by
      rw [hV, card_box, ← mul_pow]
      exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * (4 * R) + 1 ≤ 9 * R) d
    have hM' : M ≤ C1' * Real.exp (-c1 * (R : ℝ) ^ β) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC1'0
      have : (R : ℝ) ^ β ≤ ((4 * R : ℕ) : ℝ) ^ β :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : R ≤ 4 * R)) hβ.le
      nlinarith
    have hexp : Real.exp (-(c1 / 2) * (R : ℝ) ^ β) ≤ Real.exp (-c * t) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul (min_le_left (c1 / 2) (c2 / 2)) htβ ht0 (by positivity)
      linarith
    calc (p : ℝ) * V.card * M
        ≤ p * (9 ^ d * (R : ℝ) ^ d) * (C1' * Real.exp (-c1 * (R : ℝ) ^ β)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcard p.2) hM' hM0 (by positivity)
      _ = p * 9 ^ d * C1' * ((R : ℝ) ^ d * Real.exp (-c1 * (R : ℝ) ^ β)) := by ring
      _ ≤ p * 9 ^ d * C1' * (K * Real.exp (-c * t)) :=
          mul_le_mul_of_nonneg_left ((hK R hR1).trans (mul_le_mul_of_nonneg_left hexp hK0))
            (by positivity)
      _ = A * Real.exp (-c * t) := by rw [hA]; ring
  have hsqrt : m2 * Real.sqrt (μ.real Bad) ≤ B * Real.exp (-c * t) := by
    have h1 : Real.sqrt (μ.real Bad) ≤ Real.sqrt C2' * Real.exp (-c * t) := by
      refine (Real.sqrt_le_sqrt hbadp).trans ?_
      rw [Real.sqrt_mul (le_max_right _ _), ← Real.exp_half]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
      have := mul_le_mul (min_le_right (c1 / 2) (c2 / 2)) ht1 ht0 (by positivity)
      linarith
    rw [hB, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have e : ∫ ω, (f1 ω - g ω) ∂μ = (∫ ω, f1 ω ∂μ - ∫ ω, f2 ω ∂μ) + ∫ ω, (f2 ω - g ω) ∂μ := by
    rw [integral_sub i1 ig, integral_sub i2 ig]
    ring
  change ∫ ω, (f1 ω - g ω) ∂μ ≤ (A + B) * Real.exp (-c * t)
  rw [e, add_mul]
  exact add_le_add (hD.trans hfirst) (hsecond.trans hsqrt)

end ArwLocalization.Local
