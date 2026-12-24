import PairedD1.Gaps.WalkGapCoupling

/-
Lines 1074 and 1078: the gaps between left jumps at one site are independent with one law, the
law `2 ^ (-r)` on `r ≥ 1`, so `(-1) ^ D` has the mean `-1/3`, and the positions of the left jumps
are the sums of the gaps. A gap is the length of a block of the coupling for activated random walk, whose blocks are
independent (`GapCouplingPiece_law_enc`).
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwHyper
open scoped Topology ENNReal NNReal

namespace ArwPaired

open ArwHyper.Paths LeastAE

local instance GapLawPiece_ms : MeasurableSpace (List Bool) := ⊤

local instance GapLawPiece_dms : DiscreteMeasurableSpace (List Bool) := ⟨fun _ => trivial⟩

theorem GapLawPiece_holds : GapLawPiece := by
  have hmg : ∀ m, Measurable fun a : ℤ → Bool => gapLen a m := fun m =>
    (measurable_of_countable Int.toNat).comp
      ((GapCouplingPiece_meas_leftIdx (m + 1)).sub (GapCouplingPiece_meas_leftIdx m))
  have hG : Measurable fun (a : ℤ → Bool) (m : ℤ) => gapLen a m := measurable_pi_iff.2 hmg
  have hlen : Measurable (List.length : List Bool → ℕ) := measurable_from_top
  -- the arrows are the first coordinate of the stacks with fair bits
  have harr : arrowLaw = (GapCouplingPiece_site 1).map Prod.fst := by
    unfold GapCouplingPiece_site
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  have hone : gapLaw = (GapCouplingPiece_blk 1).map List.length := by
    unfold gapLaw GapCouplingPiece_blk
    rw [harr, Measure.map_map (hmg 0) measurable_fst,
      Measure.map_map hlen (GapCouplingPiece_meas_enc 0)]
    refine congrArg (fun f => Measure.map f (GapCouplingPiece_site 1)) (funext fun e => ?_)
    exact (List.length_ofFn ..).symm
  have hall : arrowLaw.map (fun (a : ℤ → Bool) (m : ℤ) => gapLen a m)
      = Measure.infinitePi fun _ : ℤ => gapLaw := by
    have hpi : Measurable fun (g : ℤ → List Bool) (m : ℤ) => (g m).length :=
      measurable_pi_iff.2 fun m => hlen.comp (measurable_pi_apply m)
    have hE : Measurable fun (e : GapCouplingPiece_X) (m : ℤ) => GapCouplingPiece_enc e m :=
      measurable_pi_iff.2 GapCouplingPiece_meas_enc
    have e1 : (fun (a : ℤ → Bool) (m : ℤ) => gapLen a m) ∘ Prod.fst
        = (fun (g : ℤ → List Bool) (m : ℤ) => (g m).length) ∘
            fun (e : GapCouplingPiece_X) (m : ℤ) => GapCouplingPiece_enc e m :=
      funext fun e => funext fun m => (List.length_ofFn ..).symm
    rw [harr, Measure.map_map hG measurable_fst, e1, ← Measure.map_map hpi hE,
      GapCouplingPiece_law_enc, Measure.infinitePi_map_pi _ fun _ => hlen, hone]
  have hsingle : ∀ r : ℕ, gapLaw {r} = if r = 0 then 0 else 2⁻¹ ^ r := by
    intro r
    have hset : (List.length : List Bool → ℕ) ⁻¹' {r}
        = ↑(Finset.univ.image fun v : Fin r → Bool => List.ofFn v) := by
      ext l
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_range]
      constructor
      · rintro rfl
        exact ⟨fun i => l[i], List.ofFn_getElem ..⟩
      · rintro ⟨v, rfl⟩
        exact List.length_ofFn ..
    rw [hone, Measure.map_apply hlen (measurableSet_singleton r), hset, ← sum_measure_singleton,
      Finset.sum_image fun v _ w _ h => List.ofFn_injective h]
    split_ifs with h
    · subst h
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [List.ofFn_zero, GapCouplingPiece_blk_nil]
    · have hv : ∀ v : Fin r → Bool,
          GapCouplingPiece_blk 1 {List.ofFn v} = (2⁻¹ * 2⁻¹) ^ r := by
        intro v
        rw [GapCouplingPiece_blk_wt 1 _ (by simpa [List.ofFn_eq_nil_iff] using h)]
        unfold GapCouplingPiece_wt
        have hw : (fun x : Bool => (2⁻¹ : ℝ≥0∞) * (coin (1 / (1 + 1))).toMeasure {x})
            = fun _ => 2⁻¹ * 2⁻¹ := by
          funext x
          rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, GapCouplingPiece_half]
        rw [hw, List.map_const', List.prod_replicate, List.length_ofFn]
      rw [Finset.sum_congr rfl fun v _ => hv v, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [← mul_pow, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
        one_mul]
  have hint : ∫ d, (-1 : ℝ) ^ d ∂gapLaw = -(1 / 3) := by
    have hprob : IsProbabilityMeasure gapLaw := by
      rw [hone]
      exact (Measure.isProbabilityMeasure_map_iff hlen.aemeasurable).2 inferInstance
    have hi : Integrable (fun d : ℕ => (-1 : ℝ) ^ d) gapLaw :=
      Integrable.of_bound (measurable_from_top).aestronglyMeasurable 1
        (ae_of_all _ fun d => by simp)
    have hf : ∀ d : ℕ, gapLaw.real {d} • (-1 : ℝ) ^ d
        = if d = 0 then 0 else (-(1 / 2)) ^ d := by
      intro d
      rw [measureReal_def, hsingle]
      split_ifs
      · simp
      · rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, ← mul_pow]
        congr 1
        norm_num
    rw [integral_countable hi, tsum_congr hf]
    have hs : Summable fun d : ℕ => (-(1 / 2) : ℝ) ^ d :=
      summable_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_pos] <;> norm_num)
    have h1 : ∀ n : ℕ, (if n + 1 = 0 then (0 : ℝ) else (-(1 / 2)) ^ (n + 1))
        = (-(1 / 2)) ^ n * (-(1 / 2)) := fun n => by rw [ite_eq_right n.succ_ne_zero, pow_succ]
    have hf1 : Summable fun n : ℕ => if n + 1 = 0 then (0 : ℝ) else (-(1 / 2)) ^ (n + 1) :=
      (hs.mul_right _).congr fun n => (h1 n).symm
    have hf0 : Summable fun d : ℕ => if d = 0 then (0 : ℝ) else (-(1 / 2)) ^ d :=
      (summable_nat_add_iff (f := fun d : ℕ => if d = 0 then (0 : ℝ) else (-(1 / 2)) ^ d) 1).1 hf1
    rw [hf0.tsum_eq_zero_add, ite_eq_left rfl, zero_add, tsum_congr h1, tsum_mul_right,
      tsum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_pos] <;> norm_num)]
    norm_num
  have hpos : ∀ᵐ a ∂arrowLaw, ∀ m : ℤ, leftIdx a m = gapPos (gapLen a) m := by
    have h : arrowLaw = pinSite := rfl
    rw [h]
    filter_upwards [P1_Pinned.ae_site] with a ha m
    have he : GapCouplingPiece_Good (a, a) := ha
    have h1 := (GapCouplingPiece_dec_shift he 0).1 m
    simp only [zero_add] at h1
    rw [GapCouplingPiece_zero he, sub_zero] at h1
    have e : (fun t => (GapCouplingPiece_enc (a, a) t).length) = gapLen a :=
      funext fun t => List.length_ofFn ..
    rw [← h1, ← e]
    rfl
  exact ⟨hall, hint, hpos⟩

end ArwPaired

#print axioms ArwPaired.GapLawPiece_holds
