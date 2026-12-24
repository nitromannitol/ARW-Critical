/-
One particle, l.261: under the coupling with the proposal tree, the far pairs and the deferred jumps
are bounded pointwise, and the three moment bounds of the tree give `FarSinglePiece`.
-/
import LongRange.StageBFarCut
import LongRange.Forest.ResidualPiece
import LongRange.Model.TorusDominatePiece

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

namespace FarSingle

/-! ## The functions of the marks are measurable -/

section Meas

variable {G : Type} [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

omit [AddCommGroup G] [Finite G] [MeasurableSingletonClass G] in
lemma measurableSet_present (w : List (Fin 2)) :
    MeasurableSet {m : PropMarks G | PPresent m w} := by
  simp only [PPresent, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    (measurable_fst.comp (measurable_pi_apply _)) (MeasurableSet.singleton true)

lemma measurable_ppos (w : List (Fin 2)) : Measurable fun m : PropMarks G => ppos m w :=
  Finset.measurable_sum _ fun _ _ => measurable_snd.comp (measurable_pi_apply _)

omit [AddCommGroup G] [Finite G] [MeasurableSingletonClass G] in
lemma measurable_propSize : Measurable (propSize : PropMarks G → ℝ≥0∞) := by
  classical
  exact Measurable.tsum fun w =>
    Measurable.ite (measurableSet_present w) measurable_const measurable_const

lemma measurable_propMeet (H : ℕ) : Measurable (propMeet H : PropMarks G → ℝ≥0∞) := by
  classical
  refine Measurable.tsum fun v => Measurable.tsum fun w => Measurable.ite ?_ measurable_const
    measurable_const
  exact (measurableSet_present v).inter ((measurableSet_present w).inter
    ((MeasurableSet.const _).inter (measurableSet_eq_fun (measurable_ppos v) (measurable_ppos w))))

lemma measurable_propFar (L : ℕ) (K : G → ℝ) :
    Measurable (propFar L K : PropMarks G → ℝ≥0∞) := by
  classical
  refine Measurable.tsum fun v => Measurable.tsum fun w => Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_present v).inter
      ((measurableSet_present w).inter (MeasurableSet.const _))
  · exact (measurable_of_countable fun y : G => ENNReal.ofReal (K y)).comp
      ((measurable_ppos v).sub (measurable_ppos w))

end Meas

/-! ## The pointwise bound -/

lemma pointwise {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] (H L : ℕ) (P : G → ℝ)
    (hP0 : ∀ y, 0 ≤ P y) (hP1 : ∀ y, P y ≤ 1) (m : PropMarks G) (σ : PState G)
    (A : Finset (List (Fin 2))) (hpres : ∀ w ∈ A, PPresent m w) (hused : σ.used.card ≤ A.card)
    (hdef : deferredCount σ ≤ A.card)
    (hmeet : deferredCount σ ≠ 0 → ∃ v ∈ A, ∃ w ∈ A, H < wdist v w ∧ ppos m v = ppos m w)
    (hnear : deferredCount σ = 0 → ∀ (L : ℕ) (K : G → ℝ), (∀ y, 0 ≤ K y) →
      farPairs H L K σ
        ≤ ∑ v ∈ A, ∑ w ∈ A, if L < wdist v w then K (ppos m v - ppos m w) else 0)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (farPairs H L P σ + deferredCount σ)
      ≤ propFar L P m
        + (ENNReal.ofReal t * propSize m ^ 4 + ENNReal.ofReal t⁻¹ * propMeet H m) := by
  classical
  by_cases h0 : deferredCount σ = 0
  · rw [h0, add_zero]
    refine (ENNReal.ofReal_le_ofReal (hnear h0 L P hP0)).trans (le_trans ?_ le_self_add)
    have hterm : ∀ v w : List (Fin 2),
        0 ≤ if L < wdist v w then P (ppos m v - ppos m w) else 0 := fun v w => by
      split_ifs
      exacts [hP0 _, le_rfl]
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ => Finset.sum_nonneg fun w _ => hterm v w]
    refine le_trans (Finset.sum_le_sum fun v hv => ?_) (ENNReal.sum_le_tsum A)
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => hterm v w]
    refine le_trans (Finset.sum_le_sum fun w hw => le_of_eq ?_) (ENNReal.sum_le_tsum A)
    by_cases h : L < wdist v w <;> simp [h, hpres v hv, hpres w hw]
  obtain ⟨v, hv, w, hw, hd, hp⟩ := hmeet h0
  have hZ : (A.card : ℝ≥0∞) ≤ propSize m := by
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum A)
    rw [Finset.sum_congr rfl fun w hw => ite_eq_left (hpres w hw), Finset.sum_const, nsmul_one]
  have hM : 1 ≤ propMeet H m := by
    refine le_trans ?_ (ENNReal.le_tsum v)
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum w)
    exact (ite_eq_left ⟨hpres v hv, hpres w hw, hd, hp⟩).symm
  set a : ℝ := (A.card : ℝ) with ha
  have ha1 : 1 ≤ a := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨v, hv⟩)
  have hfp : farPairs H L P σ ≤ a ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum (g := fun _ => (1 : ℝ))
      fun y _ => ?_) ?_
    · split_ifs
      exacts [hP1 _, zero_le_one]
    · simp only [Finset.sum_const, nsmul_eq_mul, mul_one, sq]
      exact mul_le_mul (Nat.cast_le.2 hused) (Nat.cast_le.2 hused) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)
  have hreal : farPairs H L P σ + deferredCount σ ≤ t * a ^ 4 + t⁻¹ := by
    have h2 : 0 ≤ (t * a ^ 2 - 1) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
    have h3 : (t * a ^ 2 - 1) ^ 2 / t = t * a ^ 4 + t⁻¹ - 2 * a ^ 2 := by
      field_simp
      ring
    have h4 : a ≤ a ^ 2 := le_self_pow₀ ha1 two_ne_zero
    linarith
  refine le_trans (ENNReal.ofReal_le_ofReal hreal) (le_trans ?_ le_add_self)
  rw [ENNReal.ofReal_add (by positivity) (inv_nonneg.2 ht.le), ENNReal.ofReal_mul ht.le,
    ENNReal.ofReal_pow (by positivity), ha, ENNReal.ofReal_natCast]
  refine add_le_add (by gcongr) ?_
  exact le_trans (mul_one _).symm.le (by gcongr)

end FarSingle

open FarSingle TorusDominate Residual in
/-- **One particle**: the last assertion of `l:far`. -/
theorem FarSingleAsmPiece_holds : FarSingleAsmPiece := by
  intro single tree step law _ _ meas _ _ d hd lam hlam q L H hq hqL hLH
  obtain ⟨Cw, α₀, _, hα₀, _, hstep⟩ := step d hd (2 * q)
  obtain ⟨C, hC, htree⟩ := tree H L q Cw (by omega) (by omega)
  refine ⟨3 * C + 1, α₀, by positivity, hα₀, fun α hα => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hstep α hα
  refine ⟨N₀, fun N _ hN hodd p hp r hr => ?_⟩
  obtain ⟨hN1, hε, _, _, hOK, _⟩ := hN₀ N hN hodd
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp.1
  have hp1 : p < 1 := lt_of_le_of_lt hp.2 (by norm_num)
  have hok : ModelOK d N lam α r p := ⟨hd, hN1, hlam, hα.1, hr, hp0, hp1⟩
  have hH : 1 ≤ H := by omega
  obtain ⟨μ, hfst, hsnd, hae⟩ := single d N lam α r p hok H hH
  obtain ⟨hν, hprob⟩ := law d N lam α r p hd hN1 hlam hα.1 hr ⟨hp0, hp1.le⟩
  have htree' := htree (Torus d N) (torusStep α) (torusEps d N α) p hOK hε.le ⟨hp0, hp.2⟩
    (torusStepLaw d N α) hν fun x => by
      rw [measureReal_def, torusStepLaw_single, ENNReal.toReal_ofReal (hOK.1 x)]
  obtain ⟨h4, hmeet, hfar⟩ := htree'
  change ∫⁻ m, propSize m ^ 4 ∂propLaw d N α p ≤ _ at h4
  change ∫⁻ m, propMeet H m ∂propLaw d N α p ≤ _ at hmeet
  change ∫⁻ m, propFar L (torusStep α) m ∂propLaw d N α p ≤ _ at hfar
  set ε := torusEps d N α with hεdef
  have hP1 : ∀ y : Torus d N, torusStep α y ≤ 1 := fun y =>
    hOK.2.2.2.1 ▸ Finset.single_le_sum (fun x _ => hOK.1 x) (Finset.mem_univ y)
  set F : PState (Torus d N) → ℝ := fun σ =>
    farPairs H L (torusStep α) σ + deferredCount σ with hF
  have hF0 : ∀ σ, 0 ≤ F σ := fun σ => add_nonneg (farPairs_nonneg H L hOK.1 σ)
    (List.sum_nonneg fun x hx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
      exact Nat.cast_nonneg _)
  have hm := meas d N lam α r p hok H hH (Pi.single 0 1) F
  have hbound : ∫⁻ ω, ENNReal.ofReal (F (proc H (Pi.single 0 1) ω)) ∂torusLaw d N lam α r p
      ≤ ENNReal.ofReal (3 * C * ε ^ q) := by
    rw [← hfst, lintegral_map' (by rw [hfst]; exact hm.aemeasurable.ennreal_ofReal)
      measurable_fst.aemeasurable]
    refine le_trans (lintegral_mono_ae (g := fun x => propFar L (torusStep α) x.2
      + (ENNReal.ofReal (ε ^ q) * propSize x.2 ^ 4
        + ENNReal.ofReal (ε ^ q)⁻¹ * propMeet H x.2)) ?_) ?_
    · filter_upwards [hae] with x hx
      obtain ⟨A, a1, a2, a3, a4, a5⟩ := hx
      exact pointwise H L _ hOK.1 hP1 x.2 _ A a1 a2 a3 a4 a5 (pow_pos hε q)
    have mS : Measurable fun m : PropMarks (Torus d N) => propSize m ^ 4 :=
      measurable_propSize.pow_const 4
    have mF := measurable_propFar (G := Torus d N) L (torusStep α)
    have mM := measurable_propMeet (G := Torus d N) H
    have mg := mF.add ((mS.const_mul (ENNReal.ofReal (ε ^ q))).add
      (mM.const_mul (ENNReal.ofReal (ε ^ q)⁻¹)))
    refine le_of_eq_of_le (lintegral_map mg measurable_snd).symm ?_
    rw [hsnd]
    simp only [Pi.add_apply]
    rw [lintegral_add_left mF, lintegral_add_left (mS.const_mul _), lintegral_const_mul _ mS,
      lintegral_const_mul _ mM]
    refine le_trans (add_le_add hfar (add_le_add (mul_le_mul_right h4 _)
      (mul_le_mul_right hmeet _))) ?_
    have ht : 0 < ε ^ q := pow_pos hε q
    rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [two_mul, pow_add]
    field_simp
    ring
  have hFi : Integrable (fun ω => F (proc H (Pi.single 0 1) ω)) (torusLaw d N lam α r p) :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => hF0 _)).2
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have i1 := integrable_farPairs meas hok hH L (Pi.single 0 1) (torusStep α)
  have i2 : Integrable (fun ω => deferredCount (proc H (Pi.single 0 1) ω))
      (torusLaw d N lam α r p) :=
    (hFi.sub i1).congr (ae_of_all _ fun ω => add_sub_cancel_left _ _)
  have hle : bSum d N lam α r p H L (Pi.single 0 1) (torusStep α)
      + kZero d N lam α r p H (Pi.single 0 1) ≤ 3 * C * ε ^ q := by
    unfold bSum kZero
    rw [← integral_add i1 i2,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => hF0 _) hm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
  -- the particle starts at `0`, so `0` is always reached
  have hreach : 1 ≤ reachMean d N lam α r p (Pi.single 0 1) := by
    have h0 : StageB.reachProb d N lam α r p (Pi.single 0 1) {0} = 1 := by
      have : {ω : TorusEnv d N | ∀ v ∈ ({0} : Finset (Torus d N)),
          v ∈ visitedSites (fun _ => 1) (torusMoves ω) (initConf (Pi.single 0 1) ω.1)}
            = Set.univ := Set.eq_univ_of_forall fun ω v hv => by
        rw [Finset.mem_singleton] at hv
        subst hv
        exact ⟨[], fun k hk => absurd hk (Nat.not_lt_zero _), by simp [mrun, initConf, actives]⟩
      unfold StageB.reachProb
      rw [this]
      exact probReal_univ
    rw [← h0]
    exact Finset.single_le_sum (f := fun v => StageB.reachProb d N lam α r p (Pi.single 0 1) {v})
      (fun _ _ => measureReal_nonneg) (Finset.mem_univ 0)
  refine hle.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hreach))
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hε.le q)

end Forest
end ArwLongrange
