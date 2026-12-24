/-
The mean range is finite when the density of sleepers is below `s`: in every box it is at most
`(1 - ρ) / (s - ρ)`.
-/
import Threshold.SleeperVisit

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

namespace FirstBound

open SleeperMean

variable {d : ℕ}

lemma card_visK {M : Type*} [AddCommMonoidWithOne M] (K : Finset (Site d)) (ω : Env d) :
    ((visK K ω).card : M)
      = ∑ x ∈ K, ({ω' : Env d | x ∈ visK K ω'}).indicator (fun _ => (1 : M)) ω := by
  classical
  have e : visK K ω = K.filter fun x => x ∈ visK K ω := by
    ext x
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨(Finset.mem_filter.1 h).1, h⟩, fun h => h.2⟩
  conv_lhs => rw [e, Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun x _ => by simp [Set.indicator_apply]

lemma card_sleepers [DecidablePred fun x : Site d => x ≠ 0] (K : Finset (Site d)) (ω : Env d)
    [DecidablePred fun x : Site d => x ≠ 0 ∧ ω.1 x = true] :
    (((visK K ω).filter fun x => x ≠ 0 ∧ ω.1 x = true).card : ℝ)
      = ∑ x ∈ K.erase 0,
          ({ω' : Env d | x ∈ visK K ω'} ∩ {ω' | ω'.1 x = true}).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  have e : ((visK K ω).filter fun x => x ≠ 0 ∧ ω.1 x = true)
      = (K.erase 0).filter fun x => x ∈ visK K ω ∧ ω.1 x = true := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨⟨h.2.1, (Finset.mem_filter.1 h.1).1⟩, h.1, h.2.2⟩,
      fun h => ⟨h.2.1, h.1.1, h.2.2⟩⟩
  rw [e, Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun x _ => by simp [Set.indicator_apply]

/-- Some stabilizing list leaves a sleeper at `v`. -/
def Asleep (K : Finset (Site d)) (v : Site d) : Set (Env d) :=
  {ω | ∃ l, LegalFor (thr K ∅) ω l ∧ StableFor (thr K ∅) ω l ∧ (runList ω l).1 v = none}

lemma measurableSet_asleep
    (hm : ∀ (l : List (Site d)) (x : Site d) (o : Option ℕ),
      MeasurableSet {ω : Env d | (runList ω l).1 x = o})
    (K : Finset (Site d)) (v : Site d) : MeasurableSet (Asleep K v) := by
  have hp : ∀ (l : List (Site d)) (y : Site d) (Q : ℕ → Prop),
      MeasurableSet {ω : Env d | Q (actives ((runList ω l).1 y))} := by
    intro l y Q
    have e : {ω : Env d | Q (actives ((runList ω l).1 y))}
        = ⋃ o ∈ {o : Option ℕ | Q (actives o)}, {ω : Env d | (runList ω l).1 y = o} := by
      ext ω
      simp
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun o _ => hm l y o
  have e : Asleep K v = ⋃ l : List (Site d),
      (⋂ k, ⋂ h : k < l.length,
        {ω : Env d | thr K ∅ l[k] ≤ (actives ((runList ω (l.take k)).1 l[k]) : ℕ∞)})
        ∩ (⋂ x, {ω : Env d | (actives ((runList ω l).1 x) : ℕ∞) < thr K ∅ x})
        ∩ {ω : Env d | (runList ω l).1 v = none} := by
    ext ω
    simp only [Asleep, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      and_assoc]
    rfl
  rw [e]
  refine MeasurableSet.iUnion fun l => (MeasurableSet.inter ?_ ?_).inter (hm l v none)
  · exact MeasurableSet.iInter fun k => MeasurableSet.iInter
      fun _ => hp _ _ fun n => thr K ∅ l[k] ≤ (n : ℕ∞)
  · exact MeasurableSet.iInter fun x => hp l x fun n => (n : ℕ∞) < thr K ∅ x

/-- On a good environment the final state has a sleeper at `v` iff some stabilizing list
leaves one there. -/
lemma final_eq_none_iff (hLA : LeastActionPiece) (hBS : BoxStablePiece) (hd : 1 ≤ d)
    (K : Finset (Site d)) (v : Site d) (ω : Env d) (hg : Good ω) :
    final (thr K ∅) ω v = none ↔ ω ∈ Asleep K v := by
  classical
  have hex : ∃ l, LegalFor (thr K ∅) ω l ∧ StableFor (thr K ∅) ω l := hBS d hd K ∅ ω hg
  have hs : stabList (thr K ∅) ω = hex.choose := dite_eq_left hex
  have spec : LegalFor (thr K ∅) ω (stabList (thr K ∅) ω)
      ∧ StableFor (thr K ∅) ω (stabList (thr K ∅) ω) := by
    rw [hs]
    exact hex.choose_spec
  refine ⟨fun h => ⟨_, spec.1, spec.2, h⟩, ?_⟩
  rintro ⟨l, hl, hst, hv⟩
  have h := (hLA d (thr K ∅) ω (one_le_thr K ∅) l _ hl spec.1 spec.2).2 hst
  unfold final
  rw [← h]
  exact hv

end FirstBound

open SleeperMean FirstBound in
theorem FirstBoundStep_holds : FirstBoundStep := by
  classical
  intro hM hLA hBS hG hB hC hSM hH hF d lam ρ hd hlam hρ0 hρs
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0, (hρs.trans hs1).le⟩
  obtain ⟨hprob, -, -, hrun, -⟩ := hM d lam ρ hd hlam hρ
  have hgood := hG d lam ρ hd hlam hρ
  have hbox : ∀ n : ℕ,
      ∑ x ∈ box d n, (law d lam ρ).real {ω | x ∈ visK (box d n) ω}
        ≤ (1 - ρ) / (sOf lam - ρ) := by
    intro n
    set K := box d n with hK
    have h0 : (0 : Site d) ∈ K := (origin d n).2
    set E : Site d → Set (Env d) := fun x => {ω | x ∈ visK K ω} with hEdef
    set S : Site d → Set (Env d) := fun x => {ω | ω.1 x = true} with hSdef
    set T : Site d → Set (Env d) := fun x => Asleep K x with hTdef
    have hE : ∀ x, MeasurableSet (E x) := fun x => measurableSet_visK hrun K x
    have hS : ∀ x, MeasurableSet (S x) := fun x =>
      measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_fst) measurable_const
    have hT : ∀ x, MeasurableSet (T x) := fun x => measurableSet_asleep hrun K x
    have hint : ∀ (s : Finset (Site d)) (F : Site d → Set (Env d)), (∀ x, MeasurableSet (F x)) →
        Integrable (fun ω => ∑ x ∈ s, (F x).indicator (fun _ => (1 : ℝ)) ω) (law d lam ρ) :=
      fun s F hF => integrable_finsetSum s fun x _ => (integrable_const (1 : ℝ)).indicator (hF x)
    have hsum : ∀ (s : Finset (Site d)) (F : Site d → Set (Env d)), (∀ x, MeasurableSet (F x)) →
        ∫ ω, ∑ x ∈ s, (F x).indicator (fun _ => (1 : ℝ)) ω ∂law d lam ρ
          = ∑ x ∈ s, (law d lam ρ).real (F x) := by
      intro s F hF
      refine (integral_finsetSum s fun x _ => ?_).trans
        (Finset.sum_congr rfl fun x _ => integral_indicator_one (hF x))
      exact (integrable_const (1 : ℝ)).indicator (hF x)
    have hV : ∀ ω, ((visK K ω).card : ℝ) = ∑ x ∈ K, (E x).indicator (fun _ => (1 : ℝ)) ω :=
      fun ω => card_visK K ω
    have hX := hSM hM d lam ρ hd hlam hρ K h0
    simp only [card_sleepers, hV] at hX
    rw [hsum (K.erase 0) (fun x => E x ∩ S x) fun x => (hE x).inter (hS x), hsum K E hE] at hX
    have hhold : sOf lam * ∑ x ∈ K, (law d lam ρ).real (E x)
        ≤ ∑ x ∈ K, (law d lam ρ).real (E x ∩ T x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      refine (hH hM hLA hBS hG hF d lam ρ hd hlam hρ K v hv).trans (le_of_eq ?_)
      refine measureReal_congr ?_
      filter_upwards [hgood] with ω hg
      exact propext (and_congr_right fun _ => final_eq_none_iff hLA hBS hd K v ω hg)
    have hcons : ∫ ω, ∑ x ∈ K, (E x ∩ T x).indicator (fun _ => (1 : ℝ)) ω ∂law d lam ρ
        ≤ ∫ ω, (1 + ∑ x ∈ K.erase 0, (E x ∩ S x).indicator (fun _ => (1 : ℝ)) ω)
            ∂law d lam ρ := by
      refine integral_mono_ae (hint K (fun x => E x ∩ T x) fun x => (hE x).inter (hT x))
        ((integrable_const 1).add
          (hint (K.erase 0) (fun x => E x ∩ S x) fun x => (hE x).inter (hS x))) ?_
      filter_upwards [hgood] with ω hg
      have hc := hC hLA hBS d hd K ω hg h0
      have hZ : ∑ x ∈ K, (E x ∩ T x).indicator (fun _ => (1 : ℝ)) ω
          = (((visK K ω).filter fun x => final (thr K ∅) ω x = none).card : ℝ) := by
        have e : ((visK K ω).filter fun x => final (thr K ∅) ω x = none)
            = K.filter fun x => x ∈ visK K ω ∧ ω ∈ T x := by
          ext x
          simp only [Finset.mem_filter, hTdef]
          rw [final_eq_none_iff hLA hBS hd K x ω hg]
          exact ⟨fun h => ⟨(Finset.mem_filter.1 h.1).1, h⟩, fun h => h.2⟩
        rw [e, Finset.natCast_card_filter]
        exact Finset.sum_congr rfl fun x _ => by simp [hEdef, Set.indicator_apply]
      rw [hZ, ← card_sleepers K ω]
      exact_mod_cast hc ▸ Nat.le_add_right _ _
    rw [hsum K (fun x => E x ∩ T x) fun x => (hE x).inter (hT x),
      integral_add (integrable_const 1)
        (hint (K.erase 0) (fun x => E x ∩ S x) fun x => (hE x).inter (hS x)),
      hsum (K.erase 0) (fun x => E x ∩ S x) fun x => (hE x).inter (hS x), hX,
      integral_const, probReal_univ, one_smul] at hcons
    rw [le_div_iff₀ (sub_pos.2 hρs)]
    nlinarith [hhold.trans hcons]
  have hc : ∀ ω : Env d,
      (R ω : ℝ≥0∞) = ⨆ n : ℕ, ((visK (box d n) ω).card : ℝ≥0∞) := by
    intro ω
    rw [(hB d ω).2, ENat.toENNReal_iSup]
    simp only [ENat.toENNReal_coe]
  have hmeas : ∀ (K : Finset (Site d)) (x : Site d), Measurable
      (({ω : Env d | x ∈ visK K ω}).indicator (fun _ => (1 : ℝ≥0∞))) :=
    fun K x => measurable_const.indicator (measurableSet_visK hrun K x)
  have hcard : ∀ K : Finset (Site d), (fun ω : Env d => ((visK K ω).card : ℝ≥0∞))
      = fun ω => ∑ x ∈ K, ({ω' : Env d | x ∈ visK K ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    fun K => funext fun ω => card_visK K ω
  rw [lintegral_congr hc, lintegral_iSup]
  · refine iSup_le fun n => ?_
    rw [hcard, lintegral_finsetSum _ fun x _ => hmeas _ x]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hbox n))
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => measureReal_nonneg]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ofReal_measureReal]
    exact lintegral_indicator_one (measurableSet_visK hrun _ x)
  · intro n
    rw [hcard]
    exact Finset.measurable_sum _ fun x _ => hmeas _ x
  · intro m n h ω
    exact Nat.cast_le.2 (Finset.card_le_card ((hB d ω).1 h))

end ArwThreshold
