import StoredChipsThreshold.StageReadings
import StoredChipsThreshold.ArrivalResidues
import StoredChipsThreshold.LargeJumpConstants

/-!
The weight of what was read together with the heights `y` after the two stages: given
the directions the heights are independent, each nearly the invariant law on its class, and the
residues of the arrivals are nearly equidistributed.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule State Heights)

namespace HeightStacks.Threshold.LargeJumps

variable {d : ℕ}

lemma weight_le (h2 : ResidueMixing) (secondStageVisits : SecondStageVisits)
    (stageHeightsIndependent : StageHeightsIndependent) (h10 : VisitDeviation) (h9 : CyclicClasses)
    (R : Rule)
    (d : ℕ) [NeZero d] {mu : PMF (Fin (R.B + 1))} (hmu : mu.bind R.K = mu) :
    ∃ C0 K : ℝ, 0 < C0 ∧ 0 < K ∧ ∀ m : ℕ, 1 ≤ m → ∀ z : Site d,
      let Q := shift d z (cube d m)
      ∀ (h : Site d → ℕ) (k : ℝ), C0 * (gBound d m * (m : ℝ) ^ d) ≤ k → Q.card = m ^ d →
        (∀ x ∈ Q, k / 4 ≤ gpot Q (fun y => (((h y + 1) / 2 : ℕ) : ℝ)) x) →
        ∀ y : Q → Fin (R.B + 1),
          stackLaw R d (fun _ => 0) (readHt Q h k y)
            ≤ ENNReal.ofReal K * ∏ i, mu (y i) := by
  obtain ⟨a, cl, C9, c9, ha, hC9, hc9, -, -, H9⟩ := h9 R
  obtain ⟨c2, hc2, H2⟩ := residues_le h2 secondStageVisits h10 d a ha
  have haz : NeZero a := ⟨by omega⟩
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hlog : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA : 0 ≤ 4 * Real.log a / c2 := div_nonneg (by linarith) hc2.le
  have hB : 0 < 16 / (c9 * Real.log 2) := div_pos (by norm_num) (mul_pos hc9 hl2)
  refine ⟨4 * Real.log a / c2 + 16 / (c9 * Real.log 2), ((a : ℝ) + 1) * Real.exp C9,
    by linarith, by positivity, fun m hm z => ?_⟩
  intro Q h k hk hcard hmean y
  have hg : 0 < gBound d m := gBound_pos hm
  have hn : (0 : ℝ) ≤ gBound d m * (m : ℝ) ^ d := by positivity
  have hcast : ((Q.card : ℕ) : ℝ) = (m : ℝ) ^ d := by
    rw [hcard]
    push_cast
    rfl
  have hk1 : 4 * Real.log a / c2 * (gBound d m * (Q.card : ℕ)) ≤ k := by
    rw [hcast]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hn) hk
  have hk2 : (4 * Real.log a / c2 + 16 / (c9 * Real.log 2)) * (gBound d m * (Q.card : ℕ)) ≤ k := by
    rw [hcast]
    exact hk
  set x := Real.exp (-(c9 * k / 16)) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hnx : (Q.card : ℕ) * x ≤ 1 :=
    card_mul_exp_le_one hc9 (log_two_le_gBound hm) (le_add_of_nonneg_left hA) hk2
  set K1 : ℝ := (1 + C9 * x) * a with hK1
  have hK10 : 0 ≤ K1 := by positivity
  -- one site
  have hsite : ∀ (t : ℕ) (j : Fin (R.B + 1)), k / 16 ≤ (t : ℝ) →
      kPow R t 0 j ≤ if cl j = (t : ZMod a) then ENNReal.ofReal K1 * mu j else 0 := by
    intro t j ht
    have h1 := H9 mu hmu t j
    have htop : kPow R t 0 j ≠ ⊤ := PMF.apply_ne_top _ _
    split_ifs with hcl
    · rw [ite_eq_left hcl] at h1
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_toReal (PMF.apply_ne_top mu j),
        ← ENNReal.ofReal_mul hK10]
      refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
      have hexp : Real.exp (-(c9 * t)) ≤ x := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ht hc9.le
      rw [hK1]
      gcongr
    · rw [ite_eq_right hcl] at h1
      have h2 : (kPow R t 0 j).toReal = 0 := le_antisymm h1 ENNReal.toReal_nonneg
      rcases (ENNReal.toReal_eq_zero_iff _).1 h2 with h3 | h3
      · exact h3.le
      · exact absurd h3 htop
  -- the set of the residues
  set β : Site d → ZMod a := fun x => cl (extend y 0 x) - (R.B : ZMod a) with hβ
  set T : Set (DirSt d) := {e | ∀ x ∈ Q,
      ((firstJ R.B Q h e x + (secondVisits R.B Q h e x).toNat : ℕ) : ZMod a) = β x} with hT
  have hTm : MeasurableSet T := by
    have hrw : T = ⋂ x ∈ Q, (fun e => ((firstJ R.B Q h e x
        + (secondVisits R.B Q h e x).toNat : ℕ) : ZMod a)) ⁻¹' {β x} := by
      ext e
      simp only [hT, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [hrw]
    refine MeasurableSet.biInter Q.countable_toSet fun x _ => ?_
    exact (measurable_of_countable fun n : ℕ => (n : ZMod a)).comp
      (((measurable_pi_apply x).comp (measurable_firstJ R.B Q h)).add
        ((measurable_pi_apply x).comp (measurable_secondN R.B Q h))) (measurableSet_singleton _)
  have hres : dirLaw d T ≤ ENNReal.ofReal (((a : ℝ) + 1) / (a : ℝ) ^ Q.card) :=
    H2 R.B m hm z h (k / 4) hmean
      (pow_mul_exp_le_one hc2 hg ha le_rfl hk1) β
  set P : ℝ≥0∞ := ∏ x ∈ Q, ENNReal.ofReal K1 * mu (extend y 0 x) with hP
  have hint : stackLaw R d (fun _ => 0) (readHt Q h k y)
      ≤ ∫⁻ e, T.indicator (fun _ => P) e ∂dirLaw d := by
    have h1 := stageHeightsIndependent R d Q h (readEv R.B Q h k) (measurableSet_readEv _ _ _ _)
      (extend y 0)
    refine h1.le.trans ?_
    rw [← lintegral_indicator (measurableSet_readEv _ _ _ _)]
    refine lintegral_mono fun e => ?_
    refine Set.indicator_le' (fun e he => ?_) (fun _ _ => zero_le) e
    by_cases hcl : ∀ x ∈ Q, cl (extend y 0 x) = (bothA R.B Q h e x : ZMod a)
    · have heT : e ∈ T := by
        intro x hx
        rw [hβ]
        dsimp only
        rw [hcl x hx, (of_mem_readEv he hx).1, Nat.cast_add (firstJ R.B Q h e x + _) R.B,
          add_sub_cancel_right]
      rw [Set.indicator_of_mem heT, hP]
      refine Finset.prod_le_prod fun x hx => ?_
      have h1 := of_mem_readEv he hx
      refine (hsite _ _ (le_trans h1.2 ?_)).trans (by rw [ite_eq_left (hcl x hx)])
      exact_mod_cast (show (secondVisits R.B Q h e x).toNat ≤ bothA R.B Q h e x by omega)
    · push Not at hcl
      obtain ⟨x, hx, hne⟩ := hcl
      have h1 := of_mem_readEv he hx
      have h2 : kPow R (bothA R.B Q h e x) 0 (extend y 0 x) = 0 := by
        have h3 := hsite (bothA R.B Q h e x) (extend y 0 x) (le_trans h1.2 (by
          exact_mod_cast (show (secondVisits R.B Q h e x).toNat ≤ bothA R.B Q h e x by omega)))
        rw [ite_eq_right hne] at h3
        exact le_antisymm h3 zero_le
      rw [Finset.prod_eq_zero hx h2]
      exact zero_le
  rw [lintegral_indicator_const hTm] at hint
  have hprod : ∏ x ∈ Q, mu (extend y 0 x) = ∏ i, mu (y i) := by
    rw [← Finset.prod_coe_sort Q fun x => mu (extend y 0 x)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [extend, dite_eq_left i.2]
  refine hint.trans ((mul_le_mul_right hres P).trans ?_)
  rw [hP, Finset.prod_mul_distrib, Finset.prod_const, hprod, ← ENNReal.ofReal_pow hK10,
    mul_right_comm, ← ENNReal.ofReal_mul (pow_nonneg hK10 _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : K1 ^ Q.card * (((a : ℝ) + 1) / (a : ℝ) ^ Q.card)
      = ((a : ℝ) + 1) * (1 + C9 * x) ^ Q.card := by
    have h2 : (a : ℝ) ^ Q.card ≠ 0 := pow_ne_zero _ ha0.ne'
    rw [hK1, mul_pow]
    field_simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left (one_add_pow_le hC9.le hx0 hnx) (by positivity)

end HeightStacks.Threshold.LargeJumps
