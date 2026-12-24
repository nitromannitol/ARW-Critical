/-
`NearHitStmt`: few endpoints of one tree have a relative in the first generations on a used
site. The ancestor of the endpoint and the relative are among boundedly many vertices. The
relative stands on a used site with probability `O(1/d)`, and the descendant bound counts the
endpoints below the ancestor, whatever happened up to its generation.
-/
import HighDimSeeded.UpperTrials
import HighDimSeeded.Proofs.VStep
import HighDimSeeded.Proofs.NearEnd

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

open NearEndProof FarProof

private lemma near_hit_gen_pos (a : ℕ) (ha : a ≠ 0) : 0 < gen a := by
  rcases Nat.eq_zero_or_pos (gen a) with h | h
  · have h2 := (VStep.gen_bounds a).2
    rw [h] at h2
    norm_num at h2
    exact absurd h2 ha
  · exact h

/-- A vertex other than the root is at a given position with probability at most `1/(2d)`. -/
private lemma near_hit_pos {d : ℕ} (hd : 0 < d) (lam r : ℝ) (a : ℕ) (ha : a ≠ 0)
    (z : Site d) :
    marksLaw d lam r 1 {ω | pos ω a = z} ≤ ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hinj : Function.Injective fun t : Fin (gen a) => parent^[t.val] a := by
    intro s t hst
    have h := congrArg gen hst
    simp only [gen_iterate] at h
    exact Fin.ext (by omega)
  have hpos : ∀ ω : Marks d, pos ω a = ∑ t : Fin (gen a), (ω (parent^[t.val] a)).1 := by
    intro ω
    have h := pos_sum ω a (gen a) le_rfl
    rw [iter_gen, show pos ω 0 = 0 by simp [pos], zero_add] at h
    rw [h, Fin.sum_univ_eq_sum_range (fun t => (ω (parent^[t] a)).1)]
  set T : Set (Fin (gen a) → Site d) := {s | ∑ t, s t = z} with hTdef
  have hm : Measurable fun (ω : Marks d) (t : Fin (gen a)) => (ω (parent^[t.val] a)).1 :=
    Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply _)
  have hT : MeasurableSet T := (Set.to_countable _).measurableSet
  have hset : {ω : Marks d | pos ω a = z}
      = (fun ω (t : Fin (gen a)) => (ω (parent^[t.val] a)).1) ⁻¹' T := by
    ext ω
    show pos ω a = z ↔ (∑ t : Fin (gen a), (ω (parent^[t.val] a)).1) = z
    rw [hpos]
  rw [hset, ← Measure.map_apply hm hT, map_steps lam r _ hinj]
  refine pi_det_le hd ⟨0, near_hit_gen_pos a ha⟩ T fun s s' hss hs hs' => ?_
  have e1 : (∑ t, s t) = z := hs
  have e2 : (∑ t, s' t) = z := hs'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, near_hit_gen_pos a ha⟩)] at e1 e2
  rw [Finset.sum_congr rfl fun i hi => hss i (Finset.ne_of_mem_erase hi)] at e1
  exact add_right_cancel (e1.trans e2.symm)

open scoped Classical in
theorem NearHitStmt_holds : NearHitStmt := by
  intro hD lam hlam h hh
  have hQ : 0 < Qh h := by unfold Qh; omega
  have hQr : (0 : ℝ) < Qh h := by exact_mod_cast hQ
  refine ⟨(((Hh h + 1) * (2 ^ Hh h * 2 ^ Hh h) : ℕ) : ℝ) * 2 ^ (h + 2) * Qh h,
    mul_pos (mul_pos (by positivity) (by positivity)) hQr, ?_⟩
  intro d hd r hr γ V hP hγ F U w x hx hF n _
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  set μ := marksLaw d lam r 1 with hμ
  have hAc : ∀ (a' : ℕ) (ω ω' : Marks d), (∀ k, gen k ≤ gen a' → ω k = ω' k) →
      (x + pos ω a' ∈ F ↔ x + pos ω' a' ∈ F) := by
    intro a' ω ω' H
    have : pos ω a' = pos ω' a' := pos_congr _ fun j hj => H j (gen_mono hj)
    rw [this]
  have hAm : ∀ a' : ℕ, MeasurableSet {ω : Marks d | x + pos ω a' ∈ F} := fun a' =>
    measurableSet_of_congr1 (n := gen a') fun ω ω' H hω => (hAc a' ω ω' H).1 hω
  set cnt : ℕ → Marks d → ℝ≥0∞ := fun a ω =>
    (((genSet n).filter fun k => Below a k ∧ Alive false h ω k).card : ℝ≥0∞) with hcnt
  have hcm : ∀ a, Measurable (cnt a) := by
    intro a
    have hB : ∀ k ∈ genSet n, MeasurableSet {ω : Marks d | Below a k ∧ Alive false h ω k} := by
      intro k hk
      refine measurableSet_of_congr1 (n := n) fun ω ω' H hω => ⟨hω.1, ?_⟩
      have h1 : data false (h : ℕ∞) ω k = data false (h : ℕ∞) ω' k :=
        data_congr _ _ k fun j hj => H j (((mem_genSet n k).1 hk) ▸ gen_mono hj)
      show (data false (h : ℕ∞) ω' k).1 = true
      rw [← h1]
      exact hω.2
    have e : cnt a = fun ω => ∑ k ∈ genSet n,
        {ω : Marks d | Below a k ∧ Alive false h ω k}.indicator 1 ω := by
      funext ω
      simp only [hcnt]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Set.indicator_apply]
      simp
    rw [e]
    exact Finset.measurable_sum _ fun k hk => measurable_one.indicator (hB k hk)
  -- every bad endpoint is counted below its ancestor, next to a relative on a used site
  have hpt : ∀ ω : Marks d,
      (nearN n h (nearHitP h d n F U w (Real.sqrt (n / d)) x) ω : ℝ≥0∞)
        ≤ ∑ j ∈ Finset.range (min (Hh h) n + 1), ∑ a ∈ genSet j, ∑ a' ∈ genSet j,
            {ω : Marks d | x + pos ω a' ∈ F}.indicator (cnt a) ω := by
    intro ω
    set S : ℕ → ℕ → Finset ℕ := fun a a' =>
      if x + pos ω a' ∈ F then (genSet n).filter fun k => Below a k ∧ Alive false h ω k
      else ∅ with hS
    have hsub : ((genSet n).filter fun z => Alive false h ω z ∧
          nearHitP h d n F U w (Real.sqrt (n / d)) x ω z)
        ⊆ (Finset.range (min (Hh h) n + 1)).biUnion fun j =>
            (genSet j).biUnion fun a => (genSet j).biUnion fun a' => S a a' := by
      intro z hz
      obtain ⟨hzn, hza, j, hj, a', ha', _, hF'⟩ := Finset.mem_filter.1 hz
      have hz' : gen z = n := (mem_genSet n z).1 hzn
      have hjn : j ≤ n := hj.trans (min_le_right _ _)
      have hga : gen (parent^[n - j] z) = j := by rw [gen_iterate]; omega
      have hbel : Below (parent^[n - j] z) z := ⟨by omega, by rw [hga, hz']⟩
      refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega),
        Finset.mem_biUnion.2 ⟨_, (mem_genSet j _).2 hga,
          Finset.mem_biUnion.2 ⟨a', (mem_genSet j a').2 ha', ?_⟩⟩⟩
      simp only [hS, ite_eq_left hF']
      exact Finset.mem_filter.2 ⟨hzn, hbel, hza⟩
    unfold nearN
    refine le_trans (Nat.cast_le.2 ((Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ =>
          Finset.card_biUnion_le))))) ?_
    simp only [Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun a' _ => ?_
    by_cases hF' : x + pos ω a' ∈ F
    · rw [Set.indicator_of_mem (show ω ∈ {ω : Marks d | x + pos ω a' ∈ F} from hF')]
      simp only [hS, hcnt, ite_eq_left hF']
      exact le_rfl
    · simp [hS, hF']
  -- a relative stands on a used site with probability `O(1/d)`
  have hprob : ∀ a' : ℕ, gen a' ≤ Hh h →
      μ {ω | x + pos ω a' ∈ F} ≤ (Qh h : ℝ≥0∞) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
    intro a' ha'
    by_cases h0 : a' = 0
    · have : {ω : Marks d | x + pos ω a' ∈ F} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => hx (by simpa [h0, pos] using hω)
      rw [this, measure_empty]
      exact zero_le
    have hfin := (Set.encard_le_coe_iff_finite_ncard_le.1 hF).1
    have hae : {ω : Marks d | x + pos ω a' ∈ F}
        ≤ᵐ[μ] ⋃ y ∈ hfin.toFinset, {ω : Marks d | pos ω a' = y - x} := by
      filter_upwards [ae_unitSteps d lam r 1] with ω hω hmem
      have hdist : dist1 x (x + pos ω a') ≤ Hh h := by
        have h1 := sum_natAbs_pos_le hω a'
        have h2 : dist1 x (x + pos ω a') = ∑ c, (pos ω a' c).natAbs :=
          Finset.sum_congr rfl fun c _ => by rw [Pi.add_apply]; omega
        omega
      refine Set.mem_biUnion (x := x + pos ω a') (hfin.mem_toFinset.2 ⟨hmem, hdist⟩) ?_
      show pos ω a' = x + pos ω a' - x
      rw [add_sub_cancel_left]
    refine (measure_mono_ae hae).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun y _ => near_hit_pos hd0 lam r a' h0 (y - x)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_left (Nat.cast_le.2 ?_) _
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 hF).2
  set B : ℝ≥0∞ := ENNReal.ofReal (2 ^ (h + 2) * γ ^ n)
    * ((Qh h : ℝ≥0∞) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹) with hB
  have hterm : ∀ j ≤ Hh h, j ≤ n → ∀ a ∈ genSet j, ∀ a' ∈ genSet j,
      (∫⁻ ω, {ω : Marks d | x + pos ω a' ∈ F}.indicator (cnt a) ω ∂μ) ≤ B := by
    intro j hj hjn a ha a' ha'
    have hga : gen a = j := (mem_genSet j a).1 ha
    have hga' : gen a' = j := (mem_genSet j a').1 ha'
    rw [lintegral_indicator (hAm a')]
    have h1 := hD lam hlam h (by omega) d hd r hr γ V hP hγ a n (by omega)
      {ω : Marks d | x + pos ω a' ∈ F} (hAm a')
      (fun ω ω' H => hAc a' ω ω' fun k hk => H k (by omega))
    refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hγ (by omega)) (by positivity)
    · exact (measure_mono Set.inter_subset_left).trans (hprob a' (by omega))
  have hsize : ∀ j, (genSet j).card = 2 ^ j := by
    intro j
    have : 0 < 2 ^ j := Nat.two_pow_pos j
    rw [genSet, Nat.card_Ico, pow_succ]
    omega
  have hind : ∀ a a' : ℕ, Measurable ({ω : Marks d | x + pos ω a' ∈ F}.indicator (cnt a)) :=
    fun a a' => (hcm a).indicator (hAm a')
  have hgen : ∀ j ∈ Finset.range (min (Hh h) n + 1),
      (∫⁻ ω, ∑ a ∈ genSet j, ∑ a' ∈ genSet j,
          {ω : Marks d | x + pos ω a' ∈ F}.indicator (cnt a) ω ∂μ)
        ≤ ((2 ^ Hh h * 2 ^ Hh h : ℕ) : ℝ≥0∞) * B := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjH : j ≤ Hh h := by omega
    rw [lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun a' _ => hind a a']
    refine (Finset.sum_le_sum (g := fun _ => ∑ _a' ∈ genSet j, B) fun a ha => ?_).trans ?_
    · rw [lintegral_finsetSum _ fun a' _ => hind a a']
      exact Finset.sum_le_sum fun a' ha' => hterm j hjH (by omega) a ha a' ha'
    · simp only [Finset.sum_const, nsmul_eq_mul, hsize]
      rw [← mul_assoc, ← Nat.cast_mul]
      have h2 : 2 ^ j ≤ 2 ^ Hh h := Nat.pow_le_pow_right two_pos hjH
      exact mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul h2 h2)) _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun a' _ => hind a a']
  refine (Finset.sum_le_sum hgen).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  refine (mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_right _
    (by omega : min (Hh h) n + 1 ≤ Hh h + 1))) _).trans ?_
  generalize (Hh h + 1) * (2 ^ Hh h * 2 ^ Hh h) = N
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hγ0 : 0 ≤ γ := le_trans zero_le_one hγ
  have hc : ((2 * d : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 * d : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [show (2 * d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  rw [hB, hc, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_natCast (Qh h),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (N : ℝ) * (2 ^ (h + 2) * γ ^ n * ((Qh h : ℝ) * (2 * d : ℝ)⁻¹))
      = (N : ℝ) * 2 ^ (h + 2) * Qh h * γ ^ n / (2 * d) by rw [div_eq_mul_inv]; ring]
  gcongr
  linarith

end ArwHighDim.Seeded
