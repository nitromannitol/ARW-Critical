/-
The incompressibility theorem from the steps of `Pieces.lean` and from statements of `ArwStacks`.
-/
import Incompressibility.Pieces
import ArwDensity.DensityExists

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d : ℕ}

private lemma shift_one (d L : ℕ) : ArwDensity.shift d 1 (cube d L) = pcube d L := by
  ext x
  simp only [ArwDensity.shift, cube, pcube, Finset.mem_map_equiv, Equiv.addRight_symm,
    Equiv.coe_addRight, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_Icc, Pi.add_apply,
    Pi.neg_apply, Pi.one_apply]
  exact forall_congr' fun i => by omega

private lemma occ_pcube (d L : ℕ) (ω : Site d → Bool) :
    occ (pcube d L) (fun i => ω (i - 1)) = occ (cube d L) ω := by
  rw [← shift_one]
  unfold occ ArwDensity.shift
  rw [Finset.filter_map, Finset.card_map]
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  simp

private lemma occ_mono (B : Finset (Site d)) {ω ω' : Site d → Bool} (h : ω ≤ ω') :
    occ B ω ≤ occ B ω' := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have h1 := h i
  rw [hi.2] at h1
  exact le_antisymm (Bool.le_true _) h1

private lemma occ_local (B : Finset (Site d)) {ω ω' : Site d → Bool}
    (h : ∀ i ∈ B, ω i = ω' i) : occ B ω = occ B ω' :=
  congrArg Finset.card (Finset.filter_congr fun i hi => by rw [h i hi])

private lemma upper_local (d L : ℕ) (a : ℝ) : LocalTo (pcube d L) (upperEv d L a) := by
  intro ω ω' h
  simp only [upperEv, Set.mem_ofPred_eq, occ_local _ h]

private lemma lower_local (d L : ℕ) (a : ℝ) : LocalTo (pcube d L) (lowerEv d L a) := by
  intro ω ω' h
  simp only [lowerEv, Set.mem_ofPred_eq, occ_local _ h]

private lemma upper_up (d L : ℕ) (a : ℝ) : IsUpperSet (upperEv d L a) := by
  intro ω ω' h hω
  simp only [upperEv, Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (Nat.cast_le.2 (occ_mono _ h))

private lemma lower_down (d L : ℕ) (a : ℝ) : IsLowerSet (lowerEv d L a) := by
  intro ω ω' h hω
  simp only [lowerEv, Set.mem_ofPred_eq] at hω ⊢
  exact le_trans (Nat.cast_le.2 (occ_mono _ h)) hω

/-- The last step (l.388-389): small cubes, all domains, and both tails together. -/
private lemma assemble (hfacts : LimitFacts) (hup : UpperLarge) (hlow : CubeLower) :
    Incompressibility := by
  intro d lam hd hlam
  have hd1 : 1 ≤ d := by omega
  obtain ⟨μ0, hμ0, -⟩ := density_exists d lam hd1 hlam
  refine ⟨⟨μ0, hμ0⟩, fun μ hμ δ hδ => ?_⟩
  obtain ⟨c1, hc1, L1, hU⟩ := hup d lam hd hlam μ hμ δ hδ
  obtain ⟨c2, hc2, L2, hL⟩ := hlow d lam hd hlam μ hμ δ hδ
  obtain ⟨htr, hlim⟩ := hfacts d lam hd1 hlam
  obtain ⟨hloc, hmarkov⟩ := hlim μ hμ
  have hρ : 0 ≤ dens d μ := measureReal_nonneg
  set q : ℝ := max (dens d μ / (dens d μ + δ)) (1 / 2) with hq
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq1 : q < 1 := max_lt ((div_lt_one (by linarith)).2 (by linarith)) (by norm_num)
  have hlog : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hN : (0 : ℝ) < ((L1 : ℝ) + 1) ^ d := by positivity
  set c3 : ℝ := -Real.log q / ((L1 : ℝ) + 1) ^ d with hc3
  have hc30 : 0 < c3 := div_pos hlog hN
  refine ⟨min c1 (min c2 c3), lt_min hc1 (lt_min hc2 hc30), max L2 1, le_max_right _ _,
    ?_, ?_⟩
  · intro L hL1
    have hmu : μ.real (upperEv d L (dens d μ + δ)) ≤
        Real.exp (-(min c1 (min c2 c3) * (L : ℝ) ^ d)) := by
      have hLd : (0 : ℝ) ≤ (L : ℝ) ^ d := by positivity
      by_cases h : L1 ≤ L
      · refine (hU L h).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) hLd
      · have h3 : min c1 (min c2 c3) * (L : ℝ) ^ d ≤ -Real.log q := by
          have hpow : (L : ℝ) ^ d ≤ ((L1 : ℝ) + 1) ^ d := by
            have : (L : ℝ) ≤ (L1 : ℝ) + 1 := by exact_mod_cast (by omega : L ≤ L1 + 1)
            exact pow_le_pow_left₀ (by positivity) this d
          calc min c1 (min c2 c3) * (L : ℝ) ^ d
              ≤ c3 * ((L1 : ℝ) + 1) ^ d :=
                mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) hpow hLd hc30.le
            _ = -Real.log q := by rw [hc3, div_mul_cancel₀ _ hN.ne']
        calc μ.real (upperEv d L (dens d μ + δ))
            ≤ dens d μ / (dens d μ + δ) := hmarkov δ hδ L hL1
          _ ≤ q := le_max_left _ _
          _ = Real.exp (Real.log q) := (Real.exp_log hq0).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    refine ⟨hmu, fun U hsub => le_trans ?_ hmu⟩
    exact (hloc _ _ (upper_local d L _)).2.1 (upper_up d L _) U hsub
  · intro L hL0
    have hbase : wiredPr lam (pcube d L) (lowerEv d L (dens d μ - δ)) ≤
        Real.exp (-(min c1 (min c2 c3) * (L : ℝ) ^ d)) := by
      have h1 : wiredPr lam (pcube d L) (lowerEv d L (dens d μ - δ)) =
          wiredPr lam (cube d L)
            {ω | (occ (cube d L) ω : ℝ) ≤ (dens d μ - δ) * (L : ℝ) ^ d} := by
        rw [← shift_one, htr]
        congr 1
        ext ω
        simp only [lowerEv, Set.mem_ofPred_eq, occ_pcube]
      rw [h1]
      refine (hL L ((le_max_left _ _).trans hL0)).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (by positivity)
    have h2 := (hloc _ _ (lower_local d L (dens d μ - δ))).2.2 (lower_down d L _)
    exact ⟨(h2 (pcube d L) (pcube d L) subset_rfl subset_rfl).2.trans hbase,
      fun U hsub => (h2 U (pcube d L) subset_rfl hsub).1.trans hbase⟩

/-- `Incompressibility` and the four intermediate claims from the sixteen steps and the nine
statements of `ArwStacks`. -/
theorem incompressibility_of_pieces
    -- statements of `ArwStacks`
    (rNet : GridNetWalk)
    (rTerm : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), TerminalLawARW (gridNet d V))
    (rThermo : ThermoARW)
    (rDel : Th.Delete)
    (rRatio : Th.DetRatio)
    (rGrid : Th.GridFacts)
    (rTrans : GridTransient)
    (rCof : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), Cofactor (gridNet d V))
    (rDiag : DiagDist)
    -- steps
    (p1 : GridNetWalk →
      (∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), TerminalLawARW (gridNet d V)) →
      Th.Delete → WiredStack)
    (p2 : LimitFacts)
    (p3 : BlockProduct)
    (p4 : Th.GridFacts → BlockProduct → CubeDensity)
    (p5 : CubeDensity → ModeLimit)
    (p6 : SineBasis)
    (p7 : SineEigen)
    (p8 : SineBasis → SineEigen → PotBound)
    (p9 : PotBound → ModeLimit → WeakLimit)
    (p10 : ThermoARW → WiredStack → WeakLimit → BoxTail)
    (p11 : Th.GridFacts → BlockProduct → CubeLower)
    (p12 : ShellFacts)
    (p13 : GridNetWalk → GridTransient →
      (∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), Cofactor (gridNet d V)) → DiagDist →
      CornerCost)
    (p14 : PackBound)
    (p15 : WiredStack → LimitFacts → BlockProduct → ShellFacts → CornerCost → Th.DetRatio →
      PackBound → ManyDense)
    (p16 : ManyDense → BoxTail → LimitFacts → UpperLarge) :
    Incompressibility ∧ BlockDomination ∧ ModeLimit ∧ WeakLimit ∧ BoxTail := by
  have hstack : WiredStack := p1 rNet rTerm rDel
  have hmode : ModeLimit := p5 (p4 rGrid p3)
  have hweak : WeakLimit := p9 (p8 p6 p7) hmode
  have hbox : BoxTail := p10 rThermo hstack hweak
  have hcost : CornerCost := p13 rNet rTrans rCof rDiag
  have hmany : ManyDense := p15 hstack p2 p3 p12 hcost rRatio p14
  have hup : UpperLarge := p16 hmany hbox p2
  exact ⟨assemble p2 hup (p11 rGrid p3), p3.2, hmode, hweak, hbox⟩

end ArwIncompressibility
