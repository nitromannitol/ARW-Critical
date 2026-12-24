/-
The retention bound: the second order lower bound for the critical density. The release estimate
is summed over a box, the sleeping neighbours are counted with the bound on empty ones, and
conservation turns the result into a bound on the mean number of visited sites which does not
depend on the box.
-/
import Threshold.FirstBound
import Threshold.RetentionSite

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

open SleeperMean FirstBound Retention in
theorem RetentionStep_holds : RetentionStep := by
  classical
  intro hM hLA hBS hG hB hC hSM hEM hRel hDis hNV hGap hF hTr lam hlam
  have hs0 : 0 < sOf lam := by
    unfold sOf
    positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  have hu : 0 < uOf lam := by
    unfold uOf
    linarith
  have hu1 : uOf lam ≤ 1 := by
    unfold uOf
    linarith
  obtain ⟨C, hC0, hCb⟩ := const (uOf lam) hu hu1
  refine ⟨C, hC0, 2, fun d hd2 ρ hρs hρβ => ?_⟩
  have hd : 1 ≤ d := by omega
  set β := sOf lam + sOf lam * uOf lam / (2 * d)
    - C * Real.sqrt (Real.log d) / (d : ℝ) ^ (3 / 2 : ℝ) with hβdef
  have hβ1 : β ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 2 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h2 : sOf lam * uOf lam / (2 * d) ≤ uOf lam :=
      (div_le_self (mul_nonneg hs0.le hu.le) h1).trans (mul_le_of_le_one_left hu.le hs1.le)
    have h3 : 0 ≤ C * Real.sqrt (Real.log d) / (d : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have h4 : sOf lam + uOf lam = 1 := by
      unfold uOf
      ring
    linarith
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le.trans hρs, hρβ.le.trans hβ1⟩
  obtain ⟨hprob, hR, -⟩ := hM d lam ρ hd hlam hρ
  have hgood := hG d lam ρ hd hlam hρ
  have hvis := WeakMeasurablePiece_holds.2.2.1 hM d hd
  have hfin := WeakMeasurablePiece_holds.1 hM hLA d hd
  have hbox : ∀ n : ℕ,
      ∑ x ∈ box d n, (law d lam ρ).real {ω | x ∈ visK (box d n) ω} ≤ 1 / (β - ρ) := by
    intro n
    set K := box d n with hK
    have h0 : (0 : Site d) ∈ K := (origin d n).2
    set E : Site d → Set (Env d) := fun x => {ω | x ∈ visK K ω} with hEdef
    set S : Site d → Set (Env d) := fun x => {ω | ω.1 x = true} with hSdef
    set T : Site d → Set (Env d) := fun x => {ω | final (thr K ∅) ω x = none} with hTdef
    have hE : ∀ x, MeasurableSet (E x) := fun x => hvis K x
    have hS : ∀ x, MeasurableSet (S x) := fun x =>
      measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_fst) measurable_const
    have hT : ∀ x, MeasurableSet (T x) := fun x => hfin _ (Weak.one_le_thr K ∅) x none
    have hint : ∀ (t : Finset (Site d)) (F : Site d → Set (Env d)), (∀ x, MeasurableSet (F x)) →
        Integrable (fun ω => ∑ x ∈ t, (F x).indicator (fun _ => (1 : ℝ)) ω) (law d lam ρ) :=
      fun t F hF => integrable_finsetSum t fun x _ => (integrable_const (1 : ℝ)).indicator (hF x)
    have hsum : ∀ (t : Finset (Site d)) (F : Site d → Set (Env d)), (∀ x, MeasurableSet (F x)) →
        ∫ ω, ∑ x ∈ t, (F x).indicator (fun _ => (1 : ℝ)) ω ∂law d lam ρ
          = ∑ x ∈ t, (law d lam ρ).real (F x) := by
      intro t F hF
      refine (integral_finsetSum t fun x _ => ?_).trans
        (Finset.sum_congr rfl fun x _ => integral_indicator_one (hF x))
      exact (integrable_const (1 : ℝ)).indicator (hF x)
    have hV : ∀ ω, ((visK K ω).card : ℝ) = ∑ x ∈ K, (E x).indicator (fun _ => (1 : ℝ)) ω :=
      fun ω => card_visK K ω
    have hX := hSM hM d lam ρ hd hlam hρ K h0
    simp only [card_sleepers, hV] at hX
    rw [hsum (K.erase 0) (fun x => E x ∩ S x) fun x => (hE x).inter (hS x), hsum K E hE] at hX
    have hsite : ∀ v ∈ K, β * (law d lam ρ).real (E v)
        ≤ (law d lam ρ).real (E v ∩ T v) + ∫ ω, (outK K ω v : ℝ) ∂law d lam ρ := by
      intro v hv
      refine per_site hM hLA hBS hd2 hlam hρ hgood K v ?_ ?_ ?_
      · exact sub_le_sub_left (hCb d hd2) _
      · exact hEM hM hDis hNV hLA hBS hG hGap hF hTr d lam ρ hd hlam ⟨hρs, hρ.2⟩ K v hv
      · exact hRel hM hLA hBS hG hF d lam ρ hd hlam hρ K v hv
    have hout : ∀ v, Integrable (fun ω => (outK K ω v : ℝ)) (law d lam ρ) := by
      intro v
      have hm := WeakMeasurablePiece_holds.2.2.2 hM hLA d hd K v
      refine Integrable.of_bound ((measurable_from_top.comp hm).aestronglyMeasurable)
        (K.card : ℝ) (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_natCast]
      exact_mod_cast Weak.outK_le K ω v
    have hcons : ∫ ω, (∑ x ∈ K, (E x ∩ T x).indicator (fun _ => (1 : ℝ)) ω
          + ∑ v ∈ K, (outK K ω v : ℝ)) ∂law d lam ρ
        = ∫ ω, (1 + ∑ x ∈ K.erase 0, (E x ∩ S x).indicator (fun _ => (1 : ℝ)) ω)
            ∂law d lam ρ := by
      refine integral_congr_ae ?_
      filter_upwards [hgood] with ω hg
      have hc := hC hLA hBS d hd K ω hg h0
      have hZ : ∑ x ∈ K, (E x ∩ T x).indicator (fun _ => (1 : ℝ)) ω
          = (((visK K ω).filter fun x => final (thr K ∅) ω x = none).card : ℝ) := by
        have e : ((visK K ω).filter fun x => final (thr K ∅) ω x = none)
            = K.filter fun x => x ∈ visK K ω ∧ final (thr K ∅) ω x = none := by
          ext x
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨(Finset.mem_filter.1 h.1).1, h⟩, fun h => h.2⟩
        rw [e, Finset.natCast_card_filter]
        exact Finset.sum_congr rfl fun x _ => by simp [hEdef, hTdef, Set.indicator_apply]
      rw [hZ, ← card_sleepers K ω]
      exact_mod_cast hc
    rw [integral_add (hint K (fun x => E x ∩ T x) fun x => (hE x).inter (hT x))
        (integrable_finsetSum K fun v _ => hout v),
      integral_add (integrable_const 1)
        (hint (K.erase 0) (fun x => E x ∩ S x) fun x => (hE x).inter (hS x)),
      integral_finsetSum K fun v _ => hout v,
      hsum K (fun x => E x ∩ T x) fun x => (hE x).inter (hT x),
      hsum (K.erase 0) (fun x => E x ∩ S x) fun x => (hE x).inter (hS x), hX,
      integral_const, probReal_univ, one_smul] at hcons
    have htot := Finset.sum_le_sum hsite
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hcons] at htot
    rw [le_div_iff₀ (sub_pos.2 hρβ)]
    have h1 := hρ.1
    change (∑ x ∈ K, (law d lam ρ).real (E x)) * (β - ρ) ≤ 1
    linarith
  have hc : ∀ ω : Env d,
      (R ω : ℝ≥0∞) = ⨆ n : ℕ, ((visK (box d n) ω).card : ℝ≥0∞) := by
    intro ω
    rw [(hB d ω).2, ENat.toENNReal_iSup]
    simp only [ENat.toENNReal_coe]
  have hmeas : ∀ (K : Finset (Site d)) (x : Site d), Measurable
      (({ω : Env d | x ∈ visK K ω}).indicator (fun _ => (1 : ℝ≥0∞))) :=
    fun K x => measurable_const.indicator (hvis K x)
  have hcard : ∀ K : Finset (Site d), (fun ω : Env d => ((visK K ω).card : ℝ≥0∞))
      = fun ω => ∑ x ∈ K, ({ω' : Env d | x ∈ visK K ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    fun K => funext fun ω => card_visK K ω
  have hlint : ∫⁻ ω, (R ω : ℝ≥0∞) ∂law d lam ρ ≤ ENNReal.ofReal (1 / (β - ρ)) := by
    rw [lintegral_congr hc, lintegral_iSup]
    · refine iSup_le fun n => ?_
      rw [hcard, lintegral_finsetSum _ fun x _ => hmeas _ x]
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hbox n))
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ => measureReal_nonneg]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ofReal_measureReal]
      exact lintegral_indicator_one (hvis _ x)
    · intro n
      rw [hcard]
      exact Finset.measurable_sum _ fun x _ => hmeas _ x
    · intro m n h ω
      exact Nat.cast_le.2 (Finset.card_le_card ((hB d ω).1 h))
  have hfinite := ae_lt_top ((measurable_from_top (f := ENat.toENNReal)).comp hR)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint)
  have hzero : law d lam ρ {ω | R ω = ⊤} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hfinite] with ω h hω
    change R ω = ⊤ at hω
    simp [hω] at h
  unfold theta
  rw [measureReal_def, hzero, ENNReal.toReal_zero]

end ArwThreshold
