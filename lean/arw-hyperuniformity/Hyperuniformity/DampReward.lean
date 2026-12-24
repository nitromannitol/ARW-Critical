/-
The damped mean reward of one further particle, written through the damped column
(lower.tex, l.601).

The damping factor of the drive is, after the drive, a function of the past alone: it is the reward
of the backward addition which undoes the drive. The drive preserves the law, and the fresh future
is independent of the past, so the further particle may be run over fresh instructions.
-/
import Hyperuniformity.ProjSteps
import Hyperuniformity.ResponseByReward
import Hyperuniformity.RevPast

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys)

/-- The least nonpositive supersolution for the backward addition of `-h`. -/
private noncomputable def backTime (h : S.V → ℕ) (ω : Env S.A) : S.V → ℤ :=
  least {z | z ≤ 0 ∧ -S.int h ≤ S.net.H ω z}

/-- The damping factor read from the backward addition of `-h`. -/
private noncomputable def backDamp (w : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0)
    (ω : Env S.A) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(t : ℝ) * (∑ k, ∑ a, (w k a : ℝ≥0∞)
    * ((-(outCount ω (S.backTime h ω) k a)).toNat : ℝ≥0∞)).toReal))

private lemma measurable_backDamp (w : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0) :
    Measurable (S.backDamp w h t) := by
  have hz : Measurable (S.backTime h) := by
    refine AllMeas.measurable_least (fun (ω : Env S.A) z => z ≤ 0 ∧ -S.int h ≤ S.net.H ω z)
      fun z => ?_
    by_cases h0 : z ≤ 0
    · simp only [h0, true_and]
      exact measurableSet_le_H _ z
    · simp [h0]
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (Measurable.ennreal_toReal ?_)))
  refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun a _ => ?_
  exact ((measurable_of_countable fun n : ℤ => ((-n).toNat : ℝ≥0∞)).comp
    (measurable_outCount_at hz k a)).const_mul _

/-- The environment with every entry of positive index replaced by the entry at index zero. -/
private def cut (ω : Env S.A) : Env S.A :=
  (fun i n => ω.1 i (min n 0), fun i n => ω.2 i (min n 0))

private lemma dL_cut (ω : Env S.A) (z : S.V → ℤ) (hz : z ≤ 0) :
    dL (S.cut ω).2 z = dL ω.2 z := by
  funext k
  have e : min (z k) 0 = z k := min_eq_left (hz k)
  change z k - (if ω.2 k (min (z k) 0) then 1 else 0)
      - (0 - if ω.2 k (min 0 0) then 1 else 0)
    = z k - (if ω.2 k (z k) then 1 else 0) - (0 - if ω.2 k 0 then 1 else 0)
  rw [e, min_self]

private lemma count_cut (ω : Env S.A) (k : S.V) (B : Set (S.A k)) (l : ℤ) (hl : l ≤ 0) :
    ArwStacks.count ((S.cut ω).1 k) B l = ArwStacks.count (ω.1 k) B l := by
  have e : ∀ n : ℤ, n ≤ 0 → (S.cut ω).1 k n = ω.1 k n := fun n hn =>
    congrArg (ω.1 k) (min_eq_left hn)
  unfold ArwStacks.count
  congr 1
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [e n ((Finset.mem_Ioc.1 hn).2.trans hl)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [e n (Finset.mem_Ioc.1 hn).2]

private lemma backDamp_cut (w : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0) (ω : Env S.A) :
    S.backDamp w h t (S.cut ω) = S.backDamp w h t ω := by
  have hd : ∀ z : S.V → ℤ, z ≤ 0 → dL ω.2 z ≤ 0 := fun z hz =>
    sub_nonpos.2 (Compare.dep_mono _ hz)
  have hc : ∀ z : S.V → ℤ, z ≤ 0 → ∀ (k : S.V) (B : Set (S.A k)),
      ArwStacks.count ((S.cut ω).1 k) B (dL (S.cut ω).2 z k)
        = ArwStacks.count (ω.1 k) B (dL ω.2 z k) := by
    intro z hz k B
    rw [S.dL_cut ω z hz, S.count_cut ω k B _ (hd z hz k)]
  have hH : ∀ z : S.V → ℤ, z ≤ 0 → S.net.H (S.cut ω) z = S.net.H ω z := fun z hz =>
    congrArg (z - ·) (funext fun j => Finset.sum_congr rfl fun k _ => hc z hz k _)
  have hb : S.backTime h (S.cut ω) = S.backTime h ω := by
    refine congrArg least (Set.ext fun z => and_congr_right fun hz => ?_)
    rw [hH z hz]
  have h0 : S.backTime h ω ≤ 0 := by
    unfold backTime least
    split_ifs with hex
    · exact hex.choose_spec.1.1
    · exact le_rfl
  have ho : ∀ k a, outCount (S.cut ω) (S.backTime h ω) k a
      = outCount ω (S.backTime h ω) k a := fun k a => hc _ h0 k {a}
  unfold backDamp
  simp only [hb, ho]

/-- After the drive, the damping factor is read from the backward addition. -/
private lemma ae_damp_eq (hShared : SharedUsed) (hRest : RestUsed)
    (w : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0) :
    ∀ᵐ ω ∂S.law, ENNReal.ofReal (S.damp w h t ω) = S.backDamp w h t (S.after h ω) := by
  have hb := (drive_preserving S hShared hRest (S.int h)).quasiMeasurePreserving.ae
    (ae_back_nonpos S hShared hRest h)
  filter_upwards [hb, ae_drive_undone S hShared hRest (S.int h)] with ω hω hu
  set z := S.net.zL ω (S.int h) with hz
  change S.net.zL (S.after h ω) (-S.int h) = -z at hu
  have hback : S.backTime h (S.after h ω) = -z := by
    obtain ⟨h1, h2, h3⟩ := hω
    change S.net.zL (S.after h ω) (-S.int h) ≤ 0 at h1
    change -S.int h ≤ S.net.H (S.after h ω) (S.net.zL (S.after h ω) (-S.int h)) at h2
    change ∀ v : S.V → ℤ, v ≤ 0 → -S.int h ≤ S.net.H (S.after h ω) v →
      S.net.zL (S.after h ω) (-S.int h) ≤ v at h3
    rw [hu] at h1 h2 h3
    have hl : IsLeast {v | v ≤ 0 ∧ -S.int h ≤ S.net.H (S.after h ω) v} (-z) :=
      ⟨⟨h1, h2⟩, fun v hv => h3 v hv.1 hv.2⟩
    have hex : ∃ v, IsLeast {v | v ≤ 0 ∧ -S.int h ≤ S.net.H (S.after h ω) v} v := ⟨_, hl⟩
    unfold backTime least
    rw [dite_eq_left hex]
    exact hex.choose_spec.unique hl
  have ho : ∀ k a, -(outCount (S.after h ω) (-z) k a) = outCount ω z k a := by
    intro k a
    have hd : dL (S.after h ω).2 (-z) k = -(dL ω.2 z k) := by
      change (-z) k - (if ω.2 k (z k + (-z) k) then 1 else 0)
          - (0 - if ω.2 k (z k + 0) then 1 else 0)
        = -(z k - (if ω.2 k (z k) then 1 else 0) - (0 - if ω.2 k 0 then 1 else 0))
      rw [Pi.neg_apply, add_neg_cancel, add_zero]
      ring
    have hc := CountCocycle_holds (ω.1 k) {a} (dL ω.2 z k) (-(dL ω.2 z k))
    have h0 : ArwStacks.count (ω.1 k) {a} 0 = 0 := by simp [ArwStacks.count]
    rw [add_neg_cancel, h0] at hc
    unfold outCount
    rw [hd]
    change -(ArwStacks.count (fun n => ω.1 k (dL ω.2 z k + n)) {a} (-(dL ω.2 z k))) = _
    omega
  unfold backDamp damp Sys.reward Sys.arrivals
  simp only [hback, ho, ← hz]

/-- The fresh future is independent of a weight which reads only the past. -/
private lemma lintegral_past (hF : FreshFutureIID S.net) [IsFiniteMeasure S.law]
    (g : Env S.A → ℝ≥0∞) (hg : Measurable g) (hcut : ∀ ω, g (S.cut ω) = g ω)
    (Φ : (S.V → Bool) × Chain.Fwd S.A → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ ω, g ω * Φ (bits0 ω, Chain.fwd ω) ∂S.law
      = ∫⁻ ω, g ω * ∫⁻ ω', Φ (bits0 ω, Chain.fwd ω') ∂S.net.law (iidBits S.s) ∂S.law := by
  set past : Env S.A → (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) :=
    fun ω => (fun i k => ω.1 i (-(k : ℤ)), fun i k => ω.2 i (-(k : ℤ))) with hpast
  set unpast : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) → Env S.A :=
    fun p => (fun i n => p.1 i (-n).toNat, fun i n => p.2 i (-n).toNat) with hunpast
  obtain ⟨hind, hmap⟩ := hF S.transient S.s
  change IndepFun Chain.fwd past S.law at hind
  change Measure.map Chain.fwd S.law = Measure.map Chain.fwd (S.net.law (iidBits S.s)) at hmap
  have hp : Measurable past := by
    refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
      (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)
  have hu : Measurable unpast := by
    refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
      (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)
  have hf : Measurable (Chain.fwd (A := S.A)) := by
    refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
      (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)
  have hcp : ∀ ω, unpast (past ω) = S.cut ω := by
    intro ω
    have e : ∀ n : ℤ, -(((-n).toNat : ℕ) : ℤ) = min n 0 := fun n => by omega
    exact Prod.ext (funext fun i => funext fun n => congrArg (ω.1 i) (e n))
      (funext fun i => funext fun n => congrArg (ω.2 i) (e n))
  have hgp : ∀ ω, g ω = g (unpast (past ω)) := fun ω => by rw [hcp, hcut]
  set q : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) → (S.V → Bool) := fun p i => p.2 i 0 with hq
  have hqm : Measurable q := Measurable.of_eval fun i =>
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)
  have hbits : ∀ ω : Env S.A, bits0 ω = q (past ω) := fun ω => by
    funext i
    simp [bits0, hq, hpast]
  have hm : Measurable fun p : (((∀ i, ℕ → S.A i) × (S.V → ℕ → Bool)) × Chain.Fwd S.A) =>
      g (unpast p.1) * Φ (q p.1, p.2) :=
    ((hg.comp hu).comp measurable_fst).mul
      (hΦ.comp ((hqm.comp measurable_fst).prodMk measurable_snd))
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hf.aemeasurable).1
    hind.symm
  have : IsFiniteMeasure (Measure.map Chain.fwd (S.net.law (iidBits S.s))) :=
    hmap ▸ inferInstance
  have e : ∀ ω, g ω * Φ (bits0 ω, Chain.fwd ω)
      = g (unpast (past ω)) * Φ (q (past ω), Chain.fwd ω) := fun ω => by
    rw [← hgp, hbits]
  simp only [e]
  rw [← lintegral_map hm (hp.prodMk hf), hjoint, lintegral_prod _ hm.aemeasurable, hmap,
    lintegral_map hm.lintegral_prod_right' hp]
  refine lintegral_congr fun ω => ?_
  have hs : Measurable fun f => Φ (bits0 ω, f) :=
    hΦ.comp ((measurable_const (a := bits0 ω)).prodMk measurable_id)
  dsimp only
  rw [← hgp, ← hbits, lintegral_const_mul _ hs, lintegral_map hs hf]

/-- The damped reward of the further particle over fresh instructions. -/
private lemma lintegral_backDamp (hRest : RestUsed)
    (w v : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0) (x : S.V) [IsProbabilityMeasure S.law] :
    ∫⁻ ω, S.backDamp w h t ω * S.jumpReward v (S.int (S.unit x)) ω ∂S.law
      = ∑ y, S.freshReward v x y * ∫⁻ ω in {ω | bits0 ω = y}, S.backDamp w h t ω ∂S.law := by
  set d := S.int (S.unit x) with hd
  have hg := S.measurable_backDamp w h t
  have hb : Measurable (bits0 : Env S.A → S.V → Bool) := Measurable.of_eval fun i =>
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)
  have hunf : Measurable (unfut (B := S.A)) := by
    refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
      (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)
  have hΦ : Measurable fun p : (S.V → Bool) × Chain.Fwd S.A =>
      S.jumpReward v d (setBits p.1 (unfut p.2)) :=
    measurable_from_prod_countable_right
      (f := fun p : (S.V → Bool) × Chain.Fwd S.A => S.jumpReward v d (setBits p.1 (unfut p.2)))
      fun y => ((S.measurable_jumpReward v d).comp (measurable_setBits y)).comp hunf
  have key := S.lintegral_past (hRest S (iidBits S.s)).1 _ hg (S.backDamp_cut w h t) _ hΦ
  simp only [jumpReward_future, setBits_self] at key
  rw [key]
  change ∫⁻ ω, S.backDamp w h t ω * S.freshReward v x (bits0 ω) ∂S.law = _
  have hm : ∀ y : S.V → Bool, MeasurableSet {ω : Env S.A | bits0 ω = y} := fun y =>
    hb (measurableSet_singleton y)
  have e : ∀ ω, S.backDamp w h t ω * S.freshReward v x (bits0 ω)
      = ∑ y, {ω | bits0 ω = y}.indicator
          (fun ω => S.freshReward v x y * S.backDamp w h t ω) ω := by
    intro ω
    rw [Finset.sum_eq_single (bits0 ω)]
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | bits0 ω' = bits0 ω} from rfl), mul_comm]
    · exact fun y _ hy => Set.indicator_of_notMem
        (show ω ∉ {ω' | bits0 ω' = y} from fun hω => hy (Eq.symm hω)) _
    · exact fun hn => absurd (Finset.mem_univ _) hn
  simp only [e]
  rw [lintegral_finsetSum _ fun y _ => (hg.const_mul _).indicator (hm y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [lintegral_indicator (hm y), lintegral_const_mul _ hg]

end Sys

open Sys

theorem DampReward_holds : SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes →
    WeightFacts → DampReward := by
  intro hShared hRest _ _ _ S w v h t x
  have := S.law_prob
  have hU : MeasurePreserving (S.after h) S.law S.law :=
    drive_preserving S hShared hRest (S.int h)
  set A : Env S.A → ℝ := fun ω => (S.addReward v x ω).toReal with hAdef
  set G : Env S.A → ℝ := fun ω => (S.backDamp w h t ω).toReal with hGdef
  have hgm := S.measurable_backDamp w h t
  have hGm : Measurable G := hgm.ennreal_toReal
  have hg1 : ∀ ω, S.backDamp w h t ω ≤ 1 := fun ω => ENNReal.ofReal_le_one.2
    (Real.exp_le_one_iff.2 (by
      rw [neg_mul]
      exact neg_nonpos.2 (mul_nonneg t.coe_nonneg ENNReal.toReal_nonneg)))
  have hgt : ∀ ω, S.backDamp w h t ω ≠ ⊤ := fun ω => ENNReal.ofReal_ne_top
  have hd0 : ∀ ω, 0 ≤ S.damp w h t ω := fun ω => (Real.exp_pos _).le
  have hd1 : ∀ ω, S.damp w h t ω ≤ 1 := fun ω => Real.exp_le_one_iff.2 (by
    rw [neg_mul]
    exact neg_nonpos.2 (mul_nonneg t.coe_nonneg ENNReal.toReal_nonneg))
  have hdG : ∀ᵐ ω ∂S.law, S.damp w h t ω = G (S.after h ω) := by
    filter_upwards [S.ae_damp_eq hShared hRest w h t] with ω hω
    simp only [hGdef, ← hω, ENNReal.toReal_ofReal (hd0 ω)]
  have hA : Integrable A S.law :=
    (integral_addReward_fixed hShared hRest S v x fun _ => false).1
  have hAU : Integrable (fun ω => A (S.after h ω)) S.law := hU.integrable_comp_of_integrable hA
  have hdm : AEStronglyMeasurable (S.damp w h t) S.law :=
    (hGm.comp hU.measurable).aestronglyMeasurable.congr (hdG.mono fun _ h => h.symm)
  have hint : Integrable (fun ω => S.damp w h t ω * A (S.after h ω)) S.law :=
    hAU.bdd_mul (c := 1) hdm (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hd0 ω)]
      exact hd1 ω)
  have move : ∀ (B : Set (Env S.A)), MeasurableSet B → ∀ f : Env S.A → ℝ,
      AEStronglyMeasurable f S.law →
      ∫ ω in S.after h ⁻¹' B, f (S.after h ω) ∂S.law = ∫ ω in B, f ω ∂S.law := by
    intro B hB f hf
    have hf' : AEStronglyMeasurable f (Measure.map (S.after h) S.law) := by rwa [hU.map_eq]
    rw [← setIntegral_map hB hf' hU.aemeasurable, hU.map_eq]
  have hq : ∫ ω, A ω ∂S.law = S.walkReward v x := S.integral_addReward hShared hRest v x
  refine ⟨hint, ?_, ?_⟩
  · have h1 : ∫ ω, S.damp w h t ω * A (S.after h ω) ∂S.law ≤ S.walkReward v x := by
      have e := move Set.univ MeasurableSet.univ A hA.aestronglyMeasurable
      rw [Set.preimage_univ, Measure.restrict_univ, hq] at e
      rw [← e]
      exact integral_mono hint hAU fun ω =>
        mul_le_of_le_one_left ENNReal.toReal_nonneg (hd1 ω)
    have h2 : 0 ≤ S.walkReward v x * ∫ ω, S.damp w h t ω ∂S.law :=
      mul_nonneg (hq ▸ integral_nonneg fun _ => ENNReal.toReal_nonneg) (integral_nonneg hd0)
    change _ ≤ _ - ∫ ω, S.damp w h t ω * A (S.after h ω) ∂S.law
    linarith
  have hb : Measurable (bits0 : Env S.A → S.V → Bool) := Measurable.of_eval fun i =>
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)
  set B : (S.V → Bool) → Set (Env S.A) := fun y => {ω | bits0 ω = y} with hBdef
  have hBm : ∀ y, MeasurableSet (B y) := fun y => hb (measurableSet_singleton y)
  set I : (S.V → Bool) → ℝ≥0∞ := fun y => ∫⁻ ω in B y, S.backDamp w h t ω ∂S.law with hI
  have hIle : ∀ y, I y ≤ S.law (B y) := fun y =>
    (lintegral_mono fun ω => hg1 ω).trans_eq (setLIntegral_one _)
  have hcol : ∀ y, S.dampCol w h t y = (I y).toReal := by
    intro y
    have e : {ω | S.finalBits h ω = y} = S.after h ⁻¹' B y := by
      ext ω
      have e' : bits0 (S.after h ω) = S.finalBits h ω :=
        funext fun i => congrArg (ω.2 i) (add_zero _)
      change S.finalBits h ω = y ↔ bits0 (S.after h ω) = y
      rw [e']
    unfold dampCol
    rw [e, setIntegral_congr_ae (hU.measurable (hBm y)) (hdG.mono fun ω h _ => h),
      move _ (hBm y) G hGm.aestronglyMeasurable]
    exact integral_toReal hgm.aemeasurable (ae_of_all _ fun ω => (hgt ω).lt_top)
  have hfin : ∀ y, S.freshReward v x y * I y ≠ ⊤ := by
    intro y
    by_cases hy : S.law (B y) = 0
    · have h0 : I y = 0 := nonpos_iff_eq_zero.1 ((hIle y).trans_eq hy)
      rw [h0, mul_zero]
      exact ENNReal.zero_ne_top
    refine ENNReal.mul_ne_top (fun htop => ?_)
      (ne_top_of_le_ne_top (measure_ne_top _ _) (hIle y))
    have h2 : S.freshReward v x y * S.law (B y)
        ≤ ∫⁻ ω, S.freshReward v x (bits0 ω) ∂S.law := by
      rw [← setLIntegral_const]
      refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (B y) _)
      exact setLIntegral_congr_fun (hBm y) fun ω (h : bits0 ω = y) => by simp only [h]
    rw [htop, ENNReal.top_mul hy, S.lintegral_freshReward hShared hRest] at h2
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h2)
  have hAj : ∀ᵐ ω ∂S.law, ENNReal.ofReal (G ω * A ω)
      = S.backDamp w h t ω * S.jumpReward v (S.int (S.unit x)) ω := by
    filter_upwards [S.jumpReward_ae hShared hRest v (S.unit x)] with ω hω
    have hfa : S.addReward v x ω ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.sum_ne_top.2 fun a _ =>
        ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)
    change _ = _ * S.jumpReward v (S.int (S.unit x)) ω
    rw [hω, ← Sys.addReward, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    simp only [hAdef, ENNReal.ofReal_toReal (hgt ω), ENNReal.ofReal_toReal hfa]
  have hGA : AEStronglyMeasurable (fun ω => G ω * A ω) S.law :=
    hGm.aestronglyMeasurable.mul hA.aestronglyMeasurable
  change ∫ ω, S.damp w h t ω * A (S.after h ω) ∂S.law = _
  have e1 : ∫ ω, S.damp w h t ω * A (S.after h ω) ∂S.law = ∫ ω, G ω * A ω ∂S.law := by
    have e := move Set.univ MeasurableSet.univ (fun ω => G ω * A ω) hGA
    rw [Set.preimage_univ, Measure.restrict_univ] at e
    rw [← e]
    exact integral_congr_ae (hdG.mono fun ω h => by simp only [h])
  rw [e1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω =>
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hGA,
    lintegral_congr_ae hAj, S.lintegral_backDamp hRest,
    ENNReal.toReal_sum fun y _ => hfin y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.toReal_mul, hcol, mul_comm]

end ArwLower
