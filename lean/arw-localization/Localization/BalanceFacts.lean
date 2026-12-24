/-
For the mass balance in expectation: a Green function identity, the balance of particles at a site for one stack, and the
mean number of jumps between neighbours, by monotone convergence from the truncated
stabilization.
-/
import ArwPoint.CapBalance
import ArwPoint.CapStab
import ArwPoint.TupleBalance
import Spread.P2
import ArwDensity.GreenBox
import Localization.StackLaw

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwLocalization

variable {d : ℕ} {lam : ℝ}

/-- For a symmetric network, a function is the Green function applied to `(1 - P) u`. -/
lemma eq_sum_green {V : Type} [Fintype V] [DecidableEq V] {N : Data V} (hN : Admissible N)
    (hsym : ∀ i j, N.P i j = N.P j i) (u : V → ℝ) (x : V) :
    u x = ∑ y, (∑' n : ℕ, (N.P ^ n) y x) * (u y - ∑ z, N.P y z * u z) := by
  obtain ⟨g, -, hg⟩ := GreenBoxAux.exists_isGreen hN x
  have h1 : g = Pi.single x 1 + N.P.mulVec g := by
    funext z
    have := hg z
    rw [Pi.add_apply, Pi.single_apply]
    change g z = _ + ∑ y, N.P z y * g y
    linarith
  have h2 : ∀ n, g = (∑ j ∈ Finset.range n, (N.P ^ j).mulVec (Pi.single x 1))
      + (N.P ^ n).mulVec g := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      conv_lhs => rw [ih]
      rw [Finset.sum_range_succ, add_assoc]
      congr 1
      conv_lhs => rw [h1]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ]
  have hsum : ∀ y, HasSum (fun n => (N.P ^ n) y x) (g y) := by
    intro y
    rw [hasSum_iff_tendsto_nat_of_nonneg fun n => GreenBoxAux.pow_entry_nonneg hN n y x]
    have e : ∀ n, ∑ j ∈ Finset.range n, (N.P ^ j) y x = g y - (N.P ^ n).mulVec g y := by
      intro n
      have := congrFun (h2 n) y
      rw [Pi.add_apply, Finset.sum_apply] at this
      simp only [Matrix.mulVec_single_one, Matrix.col_apply] at this
      linarith
    simp only [e]
    simpa using (GreenBoxAux.tendsto_pow_mulVec hN g y).const_sub (g y)
  simp only [fun y => (hsum y).tsum_eq]
  have h3 : ∑ z, g z * (u z - ∑ y, N.P z y * u y)
      = ∑ z, (g z - ∑ y, N.P z y * g y) * u z := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hsym y z]
    ring
  rw [h3]
  simp only [hg, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp

/-- One step of the walk of the box, for a function which vanishes outside. -/
lemma sum_grid_P_mul (V : Finset (Site d)) (y : V) (u : Site d → ℝ) (hu : ∀ z ∉ V, u z = 0) :
    ∑ z : V, (grid d lam V).P y z * u z = (∑ p, u (nbr (y : Site d) p)) / (2 * d) := by
  set f : Site d → ℝ := fun z => if Adj (y : Site d) z then u z / (2 * d) else 0 with hf
  have e : ∑ z : V, (grid d lam V).P y z * u z = ∑ z ∈ V, f z := by
    rw [← Finset.sum_coe_sort V f]
    refine Finset.sum_congr rfl fun z _ => ?_
    change (if Adj (y : Site d) z then (1 : ℝ) / (2 * d) else 0) * u z = _
    simp only [hf]
    split <;> ring
  set W := Finset.univ.image (nbr (y : Site d)) with hW
  have h1 : ∑ z ∈ V, f z = ∑ z ∈ V ∪ W, f z :=
    Finset.sum_subset Finset.subset_union_left fun z _ hz => by simp [hf, hu z hz]
  have h2 : ∑ z ∈ W, f z = ∑ z ∈ V ∪ W, f z :=
    Finset.sum_subset Finset.subset_union_right fun z _ hz => ite_eq_right fun ha => hz (by
      obtain ⟨p, hp⟩ := exists_nbr_of_adj ha
      exact Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp.symm⟩)
  rw [e, h1, ← h2, hW, Finset.sum_image fun a _ b _ h => ArwStacks.Trap.nbr_inj _ h,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun p _ => ite_eq_left (GreenBoxAux.adj_nbr _ _)

/-- The jumps from `z` when `V` is stabilized. -/
noncomputable def stJumps (V : Finset (Site d)) (ω : Stacks d) (z : Site d) : ℕ :=
  jumpsOut d ω z (odoV d V ω z).toNat

/-- The jumps from `y` to `z` when `V` is stabilized. -/
noncomputable def stJumpsTo (V : Finset (Site d)) (ω : Stacks d) (y z : Site d) : ℕ :=
  jumpsTo d ω y z (odoV d V ω y).toNat

/-- The truncated stabilization eventually is the stabilization. -/
lemma eventually_capCount (V : Finset (Site d)) (ω : Stacks d)
    (hfin : ∀ x, odoV d V ω x ≠ ⊤) : ∀ᶠ K in atTop, ∀ x, capCount d V K ω x = odoV d V ω x := by
  obtain ⟨l, hl, hs⟩ := exists_stable_list V ω hfin
  filter_upwards [eventually_gt_atTop (∑ y ∈ V, stJumps V ω y)] with K hK x
  refine le_antisymm (iSup₂_le fun l' hl' => le_iSup₂_of_le l' hl'.1 le_rfl) ?_
  have hcap : CapLegal d V K ω l := by
    refine ⟨hl, fun k hk => lt_of_le_of_lt ?_ hK⟩
    refine le_trans ?_ (Finset.single_le_sum (f := stJumps V ω)
      (fun _ _ => Nat.zero_le _) (hl k hk).1)
    unfold stJumps jumpsOut
    rw [odoV_eq_count V ω l hl hs, ENat.toNat_natCast]
    exact Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_mono ((List.take_sublist k l).count_le _)))
  rw [odoV_eq_count V ω l hl hs x]
  exact le_iSup₂_of_le l hcap le_rfl

/-- The balance of particles at a site of `V` for one stack. -/
lemma occ_add_jumps (V : Finset (Site d)) (ω : Stacks d) (hfin : ∀ x, odoV d V ω x ≠ ⊤)
    (z : V) : occAt d V z (finalConf d V ω) + stJumps V ω z
      = ω.1 z + ∑ p, (stJumpsTo V ω (nbr (z : Site d) p) z : ℝ) := by
  obtain ⟨l, hl, hs⟩ := exists_stable_list V ω hfin
  have hu : ∀ y, (odoV d V ω y).toNat = l.count y := fun y => by
    rw [odoV_eq_count V ω l hl hs, ENat.toNat_natCast]
  have hbal := count_add_jumpsOut V ω l hl z
  have hp : partCount d ω (fun y => (odoV d V ω y).toNat) z = ArwMonotonicity.count ((runList d ω l).1 z) := by
    simp only [partCount, hu]
    omega
  rw [Finset.sum_image fun a _ b _ e => ArwStacks.Trap.nbr_inj _ e] at hbal
  have hocc : occAt d V z (finalConf d V ω) = (ArwMonotonicity.count ((runList d ω l).1 z) : ℝ) := by
    have h0 := hs z z.2
    have hfo : finalOcc d V ω z = decide (ArwMonotonicity.count ((runList d ω l).1 z) = 1) := by
      unfold finalOcc
      rw [hp]
      simp
    unfold occAt finalConf
    rw [hfo]
    cases h : (runList d ω l).1 z with
    | none => simp [ArwMonotonicity.count]
    | some k =>
      rw [h] at h0
      obtain rfl : k = 0 := h0
      simp [ArwMonotonicity.count]
  have h : ArwMonotonicity.count ((runList d ω l).1 z) + stJumps V ω z
      = ω.1 z + ∑ p, stJumpsTo V ω (nbr (z : Site d) p) z := by
    simpa only [stJumps, stJumpsTo, hu] using hbal
  rw [hocc]
  exact_mod_cast h

lemma stJumps_eq_zero (V : Finset (Site d)) (ω : Stacks d) {z : Site d} (hz : z ∉ V) :
    stJumps V ω z = 0 := by
  simp [stJumps, odoV_eq_zero_of_notMem ω hz, jumpsOut]

/-- The mean jumps from `z` of the truncated stabilization, then of the stabilization. -/
lemma mean_stJumps [NeZero d] (hlam : 0 < lam) (V : Finset (Site d)) (H : Site d → ℕ)
    (y : Site d) (p : Fin d × Bool) (B : ℝ) (hB : ∀ K, capM d lam V K H y ≤ B) :
    (Integrable (fun ins => (stJumps V (H, ins) y : ℝ)) (instrMeasure d lam)) ∧
    (Integrable (fun ins => (stJumpsTo V (H, ins) y (nbr y p) : ℝ)) (instrMeasure d lam)) ∧
    ∫ ins, (stJumpsTo V (H, ins) y (nbr y p) : ℝ) ∂instrMeasure d lam
      = (∫ ins, (stJumps V (H, ins) y : ℝ) ∂instrMeasure d lam) / (2 * d) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  set μ := instrMeasure d lam with hμ
  set c : ℕ → (Site d → ℕ → Instr d) → ℕ := fun K ins => (capCount d V K (H, ins) y).toNat with hc
  have hcm : ∀ K, Measurable (c K) := fun K =>
    (measurable_of_countable ENat.toNat).comp (measurable_capCount V K H y)
  set A : ℕ → (Site d → ℕ → Instr d) → ℕ := fun K ins => capJumps d V K (H, ins) y with hA
  set T : ℕ → (Site d → ℕ → Instr d) → ℕ :=
    fun K ins => jumpsTo d (H, ins) y (nbr y p) (c K ins) with hT
  have hAm : ∀ K, Measurable (A K) := fun K => measurable_capJumps V K H y
  have hTm : ∀ K, Measurable (T K) := by
    intro K
    have h2 : Measurable fun q : ℕ × (Site d → ℕ → Instr d) =>
        jumpsTo d (H, q.2) y (nbr y p) q.1 :=
      measurable_from_prod_countable_right fun n => measurable_jumpsTo H y (nbr y p) n
    exact h2.comp ((hcm K).prodMk measurable_id)
  have hTA : ∀ K ins, T K ins ≤ A K ins := by
    intro K ins
    change jumpsTo d (H, ins) y (nbr y p) (c K ins) ≤ capJumps d V K (H, ins) y
    unfold capJumps jumpsTo jumpsOut
    simp only [hc]
    refine Finset.card_le_card fun j hj => ?_
    rw [Finset.mem_filter] at hj ⊢
    obtain ⟨q, hq, -⟩ := hj.2
    exact ⟨hj.1, by rw [hq]; exact Option.some_ne_none q⟩
  have hAK : ∀ K, ∀ᵐ ins ∂μ, A K ins ≤ K := fun K => by
    filter_upwards [ae_infinite_jumps hd hlam] with ins hins
    exact ((CapStab_holds d V K H ins hins).1 y).2
  have hcast : ∀ f : (Site d → ℕ → Instr d) → ℕ, Measurable f →
      Measurable fun ins => (f ins : ℝ≥0∞) := fun f hf =>
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp hf
  have hint : ∀ (K : ℕ) (f : (Site d → ℕ → Instr d) → ℕ), Measurable f →
      (∀ ins, f ins ≤ A K ins) → Integrable (fun ins => (f ins : ℝ)) μ ∧
        ∫⁻ ins, (f ins : ℝ≥0∞) ∂μ = ENNReal.ofReal (∫ ins, (f ins : ℝ) ∂μ) := by
    intro K f hf hle
    have h : Integrable (fun ins => (f ins : ℝ)) μ := by
      refine Integrable.of_bound
        ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hf).aestronglyMeasurable (K : ℝ) ?_
      filter_upwards [hAK K] with ins hins
      simpa using (hle ins).trans hins
    refine ⟨h, ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal h (.of_forall fun _ => Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  have h2d : (0 : ℝ) < 2 * d := by positivity
  have hK : ∀ K, ∫⁻ ins, (T K ins : ℝ≥0∞) ∂μ
      = (∫⁻ ins, (A K ins : ℝ≥0∞) ∂μ) / ENNReal.ofReal (2 * d) := by
    intro K
    rw [(hint K (T K) (hTm K) (hTA K)).2, (hint K (A K) (hAm K) fun _ => le_rfl).2,
      ← ENNReal.ofReal_div_of_pos h2d]
    exact congrArg _ (integral_jumpsTo hd hlam V K H y p)
  -- monotone convergence
  have hmono : ∀ᵐ ins ∂μ, (Monotone fun K => (A K ins : ℝ≥0∞)) ∧
      (Monotone fun K => (T K ins : ℝ≥0∞)) ∧
      ⨆ K, (A K ins : ℝ≥0∞) = (stJumps V (H, ins) y : ℝ≥0∞) ∧
      ⨆ K, (T K ins : ℝ≥0∞) = (stJumpsTo V (H, ins) y (nbr y p) : ℝ≥0∞) := by
    filter_upwards [ArwSpread.TameAE_holds d lam hd hlam] with ins hins
    have hfin : ∀ x, odoV d V (H, ins) x ≠ ⊤ := hins.2 V H
    have hcc : Monotone fun K => c K ins := by
      intro K K' hKK
      have hle : ∀ K, capCount d V K (H, ins) y ≤ odoV d V (H, ins) y := fun K =>
        iSup₂_le fun l hl => le_iSup₂_of_le l hl.1 le_rfl
      refine ENat.toNat_le_toNat (iSup₂_le fun l hl => le_iSup₂_of_le l
        ⟨hl.1, fun k hk => (hl.2 k hk).trans_le hKK⟩ le_rfl) ?_
      exact ne_top_of_le_ne_top (hfin y) (hle K')
    have hAmono : Monotone fun K => A K ins := fun K K' h => by
      change jumpsOut d (H, ins) y (c K ins) ≤ jumpsOut d (H, ins) y (c K' ins)
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (hcc h)))
    have hTmono : Monotone fun K => T K ins := fun K K' h => by
      change jumpsTo d (H, ins) y (nbr y p) (c K ins)
        ≤ jumpsTo d (H, ins) y (nbr y p) (c K' ins)
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (hcc h)))
    have hlim : ∀ (f : ℕ → ℕ) (a : ℕ), Monotone f → (∀ᶠ K in atTop, f K = a) →
        ⨆ K, (f K : ℝ≥0∞) = (a : ℝ≥0∞) := by
      intro f a hf he
      exact iSup_eq_of_tendsto (Nat.mono_cast.comp hf)
        (tendsto_const_nhds.congr' (he.mono fun K hK => by simp only [hK]))
    refine ⟨Nat.mono_cast.comp hAmono, Nat.mono_cast.comp hTmono,
      hlim _ _ hAmono ?_, hlim _ _ hTmono ?_⟩
    · filter_upwards [eventually_capCount V (H, ins) hfin] with K hK
      simp only [hA, capJumps, stJumps, hK]
    · filter_upwards [eventually_capCount V (H, ins) hfin] with K hK
      simp only [hT, hc, stJumpsTo, hK]
  have hsup : ∀ (f : ℕ → (Site d → ℕ → Instr d) → ℕ) (g : (Site d → ℕ → Instr d) → ℕ),
      (∀ K, Measurable (f K)) → (∀ᵐ ins ∂μ, Monotone fun K => (f K ins : ℝ≥0∞)) →
      (∀ᵐ ins ∂μ, ⨆ K, (f K ins : ℝ≥0∞) = g ins) →
      AEMeasurable (fun ins => (g ins : ℝ≥0∞)) μ ∧
        ∫⁻ ins, (g ins : ℝ≥0∞) ∂μ = ⨆ K, ∫⁻ ins, (f K ins : ℝ≥0∞) ∂μ := by
    intro f g hf hm hg
    refine ⟨(Measurable.iSup fun K => hcast _ (hf K)).aemeasurable.congr hg, ?_⟩
    rw [← lintegral_iSup' (fun K => (hcast _ (hf K)).aemeasurable) hm]
    exact lintegral_congr_ae (hg.mono fun ins h => h.symm)
  obtain ⟨hUm, hUl⟩ := hsup A (fun ins => stJumps V (H, ins) y) hAm (hmono.mono fun _ h => h.1)
    (hmono.mono fun _ h => h.2.2.1)
  obtain ⟨hJm, hJl⟩ := hsup T (fun ins => stJumpsTo V (H, ins) y (nbr y p)) hTm
    (hmono.mono fun _ h => h.2.1) (hmono.mono fun _ h => h.2.2.2)
  have hUfin : ∫⁻ ins, (stJumps V (H, ins) y : ℝ≥0∞) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
    rw [hUl]
    refine iSup_le fun K => ?_
    rw [(hint K (A K) (hAm K) fun _ => le_rfl).2]
    exact ENNReal.ofReal_le_ofReal (hB K)
  have hJ : ∫⁻ ins, (stJumpsTo V (H, ins) y (nbr y p) : ℝ≥0∞) ∂μ
      = (∫⁻ ins, (stJumps V (H, ins) y : ℝ≥0∞) ∂μ) / ENNReal.ofReal (2 * d) := by
    rw [hJl, hUl, ENNReal.iSup_div]
    exact iSup_congr hK
  have hJfin : ∫⁻ ins, (stJumpsTo V (H, ins) y (nbr y p) : ℝ≥0∞) ∂μ ≠ ⊤ := by
    rw [hJ]
    exact ENNReal.div_ne_top hUfin (ENNReal.ofReal_pos.2 h2d).ne'
  have htoR : ∀ g : (Site d → ℕ → Instr d) → ℕ, AEMeasurable (fun ins => (g ins : ℝ≥0∞)) μ →
      ∫⁻ ins, (g ins : ℝ≥0∞) ∂μ ≠ ⊤ → Integrable (fun ins => (g ins : ℝ)) μ ∧
        ∫ ins, (g ins : ℝ) ∂μ = (∫⁻ ins, (g ins : ℝ≥0∞) ∂μ).toReal := by
    intro g hg hfin
    have e : (fun ins => (g ins : ℝ)) = fun ins => (g ins : ℝ≥0∞).toReal :=
      funext fun _ => (ENNReal.toReal_natCast _).symm
    rw [e]
    exact ⟨integrable_toReal_of_lintegral_ne_top hg hfin,
      integral_toReal hg (.of_forall fun _ => ENNReal.natCast_lt_top _)⟩
  obtain ⟨hUi, hUe⟩ := htoR _ hUm hUfin
  obtain ⟨hJi, hJe⟩ := htoR _ hJm hJfin
  refine ⟨hUi, hJi, ?_⟩
  rw [hJe, hUe, hJ, ENNReal.toReal_div, ENNReal.toReal_ofReal h2d.le]

end ArwLocalization
