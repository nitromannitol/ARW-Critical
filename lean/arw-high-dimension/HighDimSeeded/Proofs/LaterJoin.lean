import HighDimSeeded.Proofs.Shared.HeldRet
import HighDimSeeded.Proofs.Shared.RunK
import ArwDensity.StackProb

/-!
The later returns (`d4:lem:expansion`, l.266): the second release comes back with probability of
order `1/D²` mainly through two two-step returns in a row, and the further releases add `O(1/D³)`.
-/

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

namespace LaterJoin

/-- A sequence which contracts by `q ≤ 1/2` at every step has the sum of its terms from the third
on at most `2 q³` times the first. -/
private lemma tail_bound {a : ℕ → ℝ} {q : ℝ} (ha : ∀ j, 0 ≤ a j) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (h : ∀ j, a (j + 1) ≤ q * a j) :
    Summable a ∧ (∑' j, a (j + 3)) ≤ 2 * q ^ 3 * a 0 := by
  have hg : ∀ j, a j ≤ q ^ j * a 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      refine (h j).trans ((mul_le_mul_of_nonneg_left ih hq0).trans_eq ?_)
      ring
  have hq1 : q < 1 := by linarith
  have hgs : Summable fun j => q ^ j * a 0 := (summable_geometric_of_lt_one hq0 hq1).mul_right _
  have hs : Summable a := Summable.of_nonneg_of_le ha hg hgs
  refine ⟨hs, ?_⟩
  have h3 : ∀ j, a (j + 3) ≤ q ^ j * (q ^ 3 * a 0) := by
    intro j
    refine (hg (j + 3)).trans_eq ?_
    ring
  have hgs3 : Summable fun j => q ^ j * (q ^ 3 * a 0) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_right _
  refine (((summable_nat_add_iff 3).2 hs).tsum_le_tsum h3 hgs3).trans ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
  have h2 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have h0 : 0 ≤ q ^ 3 * a 0 := mul_nonneg (pow_nonneg hq0 3) (ha 0)
  exact (mul_le_mul_of_nonneg_right h2 h0).trans_eq (by ring)

end LaterJoin

open HeldRet LaterJoin in
theorem LaterJoinStmt_holds : LaterJoinStmt := by
  intro hcons hfin least _ rm hone hnon hsq lam hlam p hp0 hp8
  obtain ⟨C0, ρ0, d0, hρ0, h0⟩ := hcons lam hlam p hp0 hp8
  obtain ⟨C1, ρ1, d1, hρ1, h1⟩ := hone lam hlam p hp0 hp8
  obtain ⟨C2, ρ2, d2, hρ2, h2⟩ := hnon lam hlam p hp0 hp8
  obtain ⟨C3, ρ3, d3, hρ3, h3⟩ := hsq lam hlam p hp0 hp8
  obtain ⟨_, hF⟩ := hfin lam hlam p hp0 hp8 0
  set s := sOf lam with hs
  have hs0 : 0 < s := by rw [hs]; unfold sOf; positivity
  have hs1 : s < 1 := by
    rw [hs]; unfold sOf; rw [div_lt_one (by linarith)]; linarith
  set K1 := max C1 0 with hK1
  set K2 := max C2 0 with hK2
  have K10 : 0 ≤ K1 := le_max_right _ _
  have K20 : 0 ≤ K2 := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_nat_ge K1
  set ρ := min (min s (1 - s)) (min ρ0 (min ρ1 (min ρ2 ρ3))) with hρ
  set D := max (n + 1) (max d0 (max d1 (max d2 d3))) with hD
  refine ⟨2 * K1 * K2 + 2 * K1 ^ 3 + max C3 0, ρ, D, ?_, fun d hd r hr => ?_⟩
  · exact lt_min (lt_min hs0 (by linarith)) (lt_min hρ0 (lt_min hρ1 (lt_min hρ2 hρ3)))
  have hρ' : ρ ≤ s ∧ ρ ≤ 1 - s ∧ ρ ≤ ρ0 ∧ ρ ≤ ρ1 ∧ ρ ≤ ρ2 ∧ ρ ≤ ρ3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hρ, min_le_iff]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hρ'
  have hd' : n + 1 ≤ d ∧ d0 ≤ d ∧ d1 ≤ d ∧ d2 ≤ d ∧ d3 ≤ d := by
    simp only [hD, max_le_iff] at hd
    exact hd
  obtain ⟨e1, e2, e3, e4, e5⟩ := hd'
  have hdpos : 0 < d := by omega
  have hrabs := abs_le.1 hr
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hrabs.1], by linarith [hrabs.2]⟩
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  obtain ⟨hsum, hTm, hT1, -⟩ := h0 d e2 r (hr.trans r3)
  have ONE := h1 d e3 r (hr.trans r4)
  have NON := h2 d e4 r (hr.trans r5)
  have SQ := h3 d e5 r (hr.trans r6)
  have WB := (hF d r hdpos hr01).1
  have hI : IsProbabilityMeasure (instrLaw d lam) :=
    isProbabilityMeasure_instrLaw d lam hdpos hlam
  have hA : IsProbabilityMeasure (coin r) := RunK.isProb_coin hr01
  have hprob : IsProbabilityMeasure (lawK d lam r p) := RunK.isProb_lawKV hdpos hlam hr01
  have RM := fun v => rm d lam r p hdpos hlam hr01 hp01 WB v
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  have hτ0 : 0 < tauOf d := by unfold tauOf; positivity
  set τ := tauOf d with hτ
  set q := K1 * τ with hq
  have hq0 : 0 ≤ q := mul_nonneg K10 hτ0.le
  have hqh : q ≤ 1 / 2 := by
    have hnd : K1 ≤ d := hn.trans (by exact_mod_cast (by omega : n ≤ d))
    rw [hq, hτ]
    unfold tauOf
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have pnn : ∀ v j, 0 ≤ pRel d lam r p v j := fun _ _ => measureReal_nonneg
  have step : ∀ v j, pRel d lam r p v (j + 1) ≤ q * pRel d lam r p v j := fun v j =>
    (ONE v j).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ0.le) (pnn v j))
  -- one site
  have site : ∀ v : Site d,
      Summable (fun j => pRel d lam r p v (j + 2)) ∧
      |(∑' j, pRel d lam r p v (j + 2))
          - (lawK d lam r p).real {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ}|
        ≤ (2 * K1 * K2 + 2 * K1 ^ 3) * τ ^ 3 * pRel d lam r p v 0 := by
    intro v
    obtain ⟨hs', ht⟩ := tail_bound (pnn v) hq0 hqh (step v)
    have hs2 : Summable fun j => pRel d lam r p v (j + 2) := (summable_nat_add_iff 2).2 hs'
    refine ⟨hs2, ?_⟩
    have hsplit : (∑' j, pRel d lam r p v (j + 2))
        = pRel d lam r p v 2 + ∑' j, pRel d lam r p v (j + 3) :=
      hs2.tsum_eq_zero_add
    have a1 := split_real (lawK d lam r p) (fun κ => Held v 2 κ) (fun κ => TwoRet v 0 κ)
      ((RM v).1 0).2
    have a2 := split_real (lawK d lam r p) (fun κ => Held v 2 κ ∧ TwoRet v 0 κ)
      (fun κ => TwoRet v 1 κ) ((RM v).1 1).2
    have c1 : (lawK d lam r p).real {κ | (Held v 2 κ ∧ TwoRet v 0 κ) ∧ TwoRet v 1 κ}
        = (lawK d lam r p).real {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ} := by
      refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [WB] with κ hκ
      refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
      obtain ⟨hh, e, he⟩ := h.2
      exact held_next least hκ hh he
    have b1 : (lawK d lam r p).real {κ | (Held v 2 κ ∧ TwoRet v 0 κ) ∧ ¬TwoRet v 1 κ}
        ≤ K2 * τ ^ 2 * (q * pRel d lam r p v 0) := by
      have sub : {κ : KEnv d | (Held v 2 κ ∧ TwoRet v 0 κ) ∧ ¬TwoRet v 1 κ}
          ⊆ {κ | Held v (1 + 1) κ ∧ ¬TwoRet v 1 κ} := fun κ h => ⟨h.1.1, h.2⟩
      refine (measureReal_mono sub).trans ((NON v 1).trans ?_)
      refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (step v 0) (pnn v 1) (mul_nonneg K20 (sq_nonneg _))
    have b2 : (lawK d lam r p).real {κ | Held v 2 κ ∧ ¬TwoRet v 0 κ}
        ≤ q * (K2 * τ ^ 2 * pRel d lam r p v 0) := by
      refine ((ONE v 1).2 le_rfl).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ0.le) ?_
        measureReal_nonneg hq0
      refine (NON v 0).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (pnn v 0)
    have h2eq : pRel d lam r p v 2
        = (lawK d lam r p).real {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ}
          + (lawK d lam r p).real {κ | (Held v 2 κ ∧ TwoRet v 0 κ) ∧ ¬TwoRet v 1 κ}
          + (lawK d lam r p).real {κ | Held v 2 κ ∧ ¬TwoRet v 0 κ} := by
      unfold pRel
      rw [a1, a2, c1]
    have htail0 : 0 ≤ ∑' j, pRel d lam r p v (j + 3) := tsum_nonneg fun j => pnn v (j + 3)
    have n1 : 0 ≤ (lawK d lam r p).real
        {κ | (Held v 2 κ ∧ TwoRet v 0 κ) ∧ ¬TwoRet v 1 κ} := measureReal_nonneg
    have n2 : 0 ≤ (lawK d lam r p).real {κ | Held v 2 κ ∧ ¬TwoRet v 0 κ} := measureReal_nonneg
    have eq : (2 * K1 * K2 + 2 * K1 ^ 3) * τ ^ 3 * pRel d lam r p v 0
        = K2 * τ ^ 2 * (q * pRel d lam r p v 0) + q * (K2 * τ ^ 2 * pRel d lam r p v 0)
          + 2 * q ^ 3 * pRel d lam r p v 0 := by
      rw [hq]; ring
    rw [hsplit, h2eq, eq, abs_le]
    have nn : 0 ≤ (2 * q ^ 3 * pRel d lam r p v 0) :=
      mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hq0 3)) (pnn v 0)
    have nn1 : 0 ≤ K2 * τ ^ 2 * (q * pRel d lam r p v 0) := n1.trans b1
    have nn2 : 0 ≤ q * (K2 * τ ^ 2 * pRel d lam r p v 0) := n2.trans b2
    exact ⟨by linarith, by linarith⟩
  -- the sum over the sites
  set f : Site d → ℝ := fun v => ∑' j, pRel d lam r p v (j + 2) with hf
  set g : Site d → ℝ := fun v =>
    (lawK d lam r p).real {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ} with hg
  set K := 2 * K1 * K2 + 2 * K1 ^ 3 with hK
  have K0 : 0 ≤ K :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two K10) K20)
      (mul_nonneg zero_le_two (pow_nonneg K10 3))
  have gs : Summable g := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
    (fun v => measureReal_mono (fun κ h => h.1.1)) hsum
  have es : Summable fun v => K * τ ^ 3 * pRel d lam r p v 0 := hsum.mul_left _
  have ds : Summable fun v => f v - g v :=
    Summable.of_norm_bounded es fun v => by
      rw [Real.norm_eq_abs]
      exact (site v).2
  have fs : Summable f := (ds.add gs).congr fun v => sub_add_cancel _ _
  have prodsum : Summable fun z : Site d × ℕ => pRel d lam r p z.1 (z.2 + 2) :=
    (summable_prod_of_nonneg fun z => pnn z.1 (z.2 + 2)).2 ⟨fun v => (site v).1, fs⟩
  have total : (∑' z : Site d × ℕ, pRel d lam r p z.1 (z.2 + 2)) = ∑' v, f v :=
    prodsum.tsum_prod' fun v => (site v).1
  set T := Tm d lam r p with hTdef
  have hT0 : 0 < T := by linarith
  have diff : |(∑' v, f v) - ∑' v, g v| ≤ K * τ ^ 3 * T := by
    rw [← fs.tsum_sub gs, ← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded (es.hasSum) fun v => ?_).trans_eq ?_
    · rw [Real.norm_eq_abs]
      exact (site v).2
    · rw [tsum_mul_left, ← hTm]
  dsimp only
  set M := uOf lam ^ 2 * p ^ 4 * (uOf lam + r) ^ 2 * τ ^ 2 with hM
  have SQ' : |(∑' v, g v) - M * T| ≤ max C3 0 * τ ^ 3 * T := by
    refine (show |(∑' v, g v) - M * T| ≤ C3 * τ ^ 3 from SQ).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_max_left C3 0) (pow_nonneg hτ0.le 3)).trans ?_
    exact le_mul_of_one_le_right (mul_nonneg (le_max_right _ _) (pow_nonneg hτ0.le 3)) hT1
  have main : |(∑' v, f v) - M * T| ≤ (K + max C3 0) * τ ^ 3 * T := by
    refine (abs_sub_le _ (∑' v, g v) _).trans ((add_le_add diff SQ').trans_eq ?_)
    ring
  have : (∑' v, f v) / T - M = ((∑' v, f v) - M * T) / T := by
    field_simp
  rw [total, this, abs_div, abs_of_pos hT0, div_le_iff₀ hT0]
  exact main

end ArwHighDim.Seeded
