/-
The release of `j` after the weak stabilization which holds `j`, read as the tree with unread data:
the probability that this release, up to depth `N`, has a property is the integral over `1[I_j]` of
the probability of the property for the run of the tree. The latter depends on the weak
stabilization only through the sleepers which it leaves (o.116-122, o.318, o.323-331).
-/
import HighDimSeeded.Lower.Cuts.Interp
import HighDimSeeded.Lower.Proofs.HeldState
import HighDimSeeded.Lower.Proofs.MeasRel
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw
import HighDimSeeded.Lower.Proofs.Shift
import HighDimSeeded.Lower.Proofs.Shared.OneDelivery

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The states and the pending sites of the depths `≤ N`. -/
abbrev Run (d n N : ℕ) := Fin (N + 1) → Conf (Torus d n) × List (Torus d n)

/-- The probability, over the directions and the data of the addresses of length at most `N + 1`,
of a property of the run of the tree of the release of `j` from `hitState {j} a`. -/
noncomputable def treeP (lam p : ℝ) (N : ℕ) (j : Torus d n) (a : Torus d n → Bool)
    (P : Run d n N → Prop) : ℝ≥0∞ :=
  (∑ σ : Steps d (N + 1),
      (Measure.pi fun _ : Node (N + 1) => TreeLaw.nodeLaw lam p)
        {D | P (runSeen (addrSite tstep σ j) ∅ (extD D) (hitV {j} a) N)})
    / Fintype.card (Steps d (N + 1))

/-- The law of the instructions and of the retention coins. -/
private noncomputable def insLaw (d n : ℕ) (lam p : ℝ) : Measure (Ins d n) :=
  (Measure.infinitePi fun _ : Torus d n =>
      Measure.infinitePi fun _ : ℕ => instrLaw d lam).prod
    (Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => coin01 p)

/-- The sleeper bits are independent of the instructions and coins. -/
private lemma lintegral_bits {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (h : (Torus d n → Bool) → ℝ≥0∞) (G : Ins d n → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ κ, h κ.1.1 * G (κ.1.2, κ.2) ∂lawT d n lam r p
      = (∫⁻ a, h a ∂bitLaw d n r) * ∫⁻ i, G i ∂insLaw d n lam p := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin r) := TreeLaw.isProbabilityMeasure_coin hr
  have : IsProbabilityMeasure (bitLaw d n r) := TreeLaw.isProbabilityMeasure_bitLaw
  have e : (Measure.infinitePi fun _ : Torus d n => coin r) = bitLaw d n r := by
    rw [Measure.infinitePi_eq_pi, bitLaw, TreeLaw.coin_eq_coin01 hr]
  have hh : Measurable h := .of_discrete
  have hG' : Measurable fun q : ((Torus d n → Bool) × (Torus d n → ℕ → Instr d))
      × (Torus d n → ℕ → Bool) => G (q.1.2, q.2) :=
    hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hF : Measurable fun q : ((Torus d n → Bool) × (Torus d n → ℕ → Instr d))
      × (Torus d n → ℕ → Bool) => h q.1.1 * G (q.1.2, q.2) :=
    (hh.comp (measurable_fst.comp measurable_fst)).mul hG'
  unfold lawT lawKV insLaw
  rw [e, lintegral_prod _ hF.aemeasurable,
    lintegral_prod _ hF.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hG.aemeasurable]
  have h3 : ∀ (a : Torus d n → Bool) (ω : Torus d n → ℕ → Instr d),
      ∫⁻ c, h a * G (ω, c) ∂(Measure.infinitePi fun _ : Torus d n =>
          Measure.infinitePi fun _ : ℕ => coin01 p)
        = h a * ∫⁻ c, G (ω, c) ∂(Measure.infinitePi fun _ : Torus d n =>
          Measure.infinitePi fun _ : ℕ => coin01 p) :=
    fun a ω => lintegral_const_mul _ (hG.comp measurable_prodMk_left)
  have h4 : ∀ a : Torus d n → Bool,
      ∫⁻ ω, h a * ∫⁻ c, G (ω, c) ∂(Measure.infinitePi fun _ : Torus d n =>
            Measure.infinitePi fun _ : ℕ => coin01 p)
          ∂(Measure.infinitePi fun _ : Torus d n =>
            Measure.infinitePi fun _ : ℕ => instrLaw d lam)
        = h a * ∫⁻ ω, ∫⁻ c, G (ω, c) ∂(Measure.infinitePi fun _ : Torus d n =>
            Measure.infinitePi fun _ : ℕ => coin01 p)
          ∂(Measure.infinitePi fun _ : Torus d n =>
            Measure.infinitePi fun _ : ℕ => instrLaw d lam) :=
    fun a => lintegral_const_mul _ hG.lintegral_prod_right'
  simp only [h3, h4]
  exact lintegral_mul_const _ hh

/-- The run which the release from `hitState {j} a` makes on the instructions `i`. -/
private noncomputable def runOf (N : ℕ) (j : Torus d n) (a : Torus d n → Bool) (i : Ins d n) :
    Run d n N :=
  fun k => ((relE ((a, i.1), i.2) ∅ j {j} k).1.1, (relE ((a, i.1), i.2) ∅ j {j} k).2)

private lemma measurableSet_runOf (N : ℕ) (j : Torus d n) (a : Torus d n → Bool)
    (P : Run d n N → Prop) : MeasurableSet {i : Ins d n | P (runOf N j a i)} := by
  classical
  have hm : Measurable fun i : Ins d n => (((a, i.1), i.2) : KEnvV (Torus d n) d) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hv : ∀ v, MeasurableSet
      {i : Ins d n | (fun k : Fin (N + 1) => relE ((a, i.1), i.2) ∅ j {j} k) = v} := by
    intro v
    have e : {i : Ins d n | (fun k : Fin (N + 1) => relE ((a, i.1), i.2) ∅ j {j} k) = v}
        = ⋂ k : Fin (N + 1), {i | relE ((a, i.1), i.2) ∅ j {j} k = v k} := by
      ext i
      simp [funext_iff]
    rw [e]
    exact MeasurableSet.iInter fun k => hm (MeasRelStmt_holds d n ∅ j {j} k (v k))
  have h := meas_of_levels (fun i : Ins d n => fun k : Fin (N + 1) =>
      relE ((a, i.1), i.2) ∅ j {j} k) hv
    (fun v => decide (P fun k => ((v k).1.1, (v k).2)))
  unfold runOf
  simpa [Set.preimage] using h (measurableSet_singleton true)

/-- On fresh instructions the run from `hitState {j} a` is the run of the tree. -/
private lemma measure_runOf (held : HeldReadStmt) {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) (j : Torus d n) (a : Torus d n → Bool)
    (P : Run d n N → Prop) :
    insLaw d n lam p {i | P (runOf N j a i)} = treeP lam p N j a P := by
  classical
  have hr : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have : IsProbabilityMeasure (bitLaw d n (1 / 2)) := TreeLaw.isProbabilityMeasure_bitLaw
  have hS := measurableSet_runOf N j a P
  have h0 : bitLaw d n (1 / 2) {a} ≠ 0 := by
    have h1 : coin01 (1 / 2) {true} ≠ 0 ∧ coin01 (1 / 2) {false} ≠ 0 := by
      constructor <;> (rw [← TreeLaw.coin_eq_coin01 hr]; norm_num [coin])
    rw [bitLaw, Measure.pi_singleton]
    refine Finset.prod_ne_zero_iff.2 fun x _ => ?_
    cases a x
    · exact h1.2
    · exact h1.1
  have key := held N d n lam (1 / 2) p hd hlam hr hp ∅ {j} j (Finset.notMem_empty j)
    (Finset.mem_singleton_self j) (by simp)
    (fun a' w => ({a} : Set (Torus d n → Bool)).indicator (1 : (Torus d n → Bool) → ℝ≥0∞) a'
      * {w : Run d n N | P w}.indicator (1 : Run d n N → ℝ≥0∞) w)
  have hL : ∀ κ : KEnvV (Torus d n) d,
      ({a} : Set (Torus d n → Bool)).indicator (1 : (Torus d n → Bool) → ℝ≥0∞) κ.1.1
          * {w : Run d n N | P w}.indicator (1 : Run d n N → ℝ≥0∞)
          (fun k => ((levelW tstep κ ↑(∅ : Finset (Torus d n)) j
              (hitState {j} κ.1.1, fun _ => 0) k).1.1,
            (levelW tstep κ ↑(∅ : Finset (Torus d n)) j
              (hitState {j} κ.1.1, fun _ => 0) k).2))
        = ({a} : Set (Torus d n → Bool)).indicator (1 : (Torus d n → Bool) → ℝ≥0∞) κ.1.1
          * {i | P (runOf N j a i)}.indicator (1 : Ins d n → ℝ≥0∞) (κ.1.2, κ.2) := by
    intro κ
    by_cases h : κ.1.1 = a
    · subst h
      rfl
    · simp [h]
  rw [lintegral_congr hL, lintegral_bits hd hlam hr _ _ (measurable_one.indicator hS),
    lintegral_indicator_one (measurableSet_singleton a), lintegral_indicator_one hS] at key
  have hR : ∀ σ : Steps d (N + 1),
      (∫⁻ a', ∫⁻ D, ({a} : Set (Torus d n → Bool)).indicator (1 : (Torus d n → Bool) → ℝ≥0∞) a'
          * {w : Run d n N | P w}.indicator (1 : Run d n N → ℝ≥0∞)
            (runSeen (addrSite tstep σ j) ∅ (extD D) (hitV {j} a') N)
          ∂(Measure.pi fun _ : Node (N + 1) => TreeLaw.nodeLaw lam p) ∂bitLaw d n (1 / 2))
        = bitLaw d n (1 / 2) {a} * (Measure.pi fun _ : Node (N + 1) => TreeLaw.nodeLaw lam p)
            {D | P (runSeen (addrSite tstep σ j) ∅ (extD D) (hitV {j} a) N)} := by
    intro σ
    rw [lintegral_fintype, Finset.sum_eq_single a]
    · rw [Set.indicator_of_mem (Set.mem_singleton a), mul_comm]
      congr 1
      simp only [Pi.one_apply, one_mul]
      exact lintegral_indicator_one (MeasurableSet.of_discrete (s :=
        {D | P (runSeen (addrSite tstep σ j) ∅ (extD D) (hitV {j} a) N)}))
    · intro b _ hb
      simp [hb]
    · simp
  rw [Finset.sum_congr rfl fun σ _ => hR σ, ← Finset.mul_sum, mul_div_assoc] at key
  exact (ENNReal.mul_right_inj h0 (measure_ne_top _ _)).1 key

/-- The release of `j` after the weak stabilization which holds `j`, up to depth `N`, is the run
of the tree from the sleepers which the weak stabilization leaves, on `I_j`. -/
theorem late_read (least : LeastStmt) (meas : MeasStmt) (fresh : FreshStmt) (held : HeldReadStmt)
    {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (α : Torus d n →₀ ℕ) (j : Torus d n) (N : ℕ)
    (P : Run d n N → Prop) :
    lawT d n lam r p {κ | κ ∈ visT α {j} j ∧
        P (fun k => ((relT α ∅ j κ k).1.1, (relT α ∅ j κ k).2))}
      = ∫⁻ κ, (visT α {j} j).indicator (fun κ => treeP lam p N j (sleepB α {j} κ) P) κ
          ∂lawT d n lam r p := by
  classical
  let m : KEnvV (Torus d n) d → Torus d n → ℕ := fun κ => (holdT α {j} κ).2
  have hae : ({κ | κ ∈ visT α {j} j ∧
        P (fun k => ((relT α ∅ j κ k).1.1, (relT α ∅ j κ k).2))} : Set _)
      =ᵐ[lawT d n lam r p]
        ({κ | κ ∈ visT α {j} j ∧ P (runOf N j (sleepB α {j} κ) (shiftK κ (m κ)))} : Set _) := by
    filter_upwards [HeldStateStmt_holds least d n lam r p hd hlam hr hp α {j}] with κ hκ
    refine propext (and_congr_right fun hv => ?_)
    have hE : hitE α {j} κ = {j} := by
      ext i
      rw [mem_hitE, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hv⟩⟩
    have hrel := relT_eq ShiftStmt_holds α ∅ j κ (by rw [insert_empty_eq]; exact hκ)
    simp only [insert_empty_eq, hE] at hrel
    have e : (fun k : Fin (N + 1) => ((relT α ∅ j κ k).1.1, (relT α ∅ j κ k).2))
        = runOf N j (sleepB α {j} κ) (shiftK κ (m κ)) := by
      funext k
      rw [(hrel k).1, (hrel k).2]
      rfl
    rw [e]
  let vis : KEnvV (Torus d n) d → Torus d n → Bool := fun κ x => decide (κ ∈ visT α {j} x)
  let f : Conf (Torus d n) → (Torus d n → Bool) → Ins d n → ℝ≥0∞ := fun c v i =>
    if v j = true then {i | P (runOf N j (fun y => decide (c y = none)) i)}.indicator 1 i else 0
  have hf : ∀ c v, Measurable fun i => f c v i := by
    intro c v
    by_cases hv : v j = true
    · simp only [f, ite_eq_left hv]
      exact measurable_one.indicator (measurableSet_runOf N j _ P)
    · simp only [f, ite_eq_right hv]
      exact measurable_const
  have key := fresh d n lam r p hd hlam hr hp α {j} f hf vis (fun κ x => by simp [vis])
  have hvm : MeasurableSet (visT α {j} j : Set (KEnvV (Torus d n) d)) :=
    (meas d n α 0 {j} j j).1
  have hmeas : MeasurableSet
      {κ | κ ∈ visT α {j} j ∧ P (runOf N j (sleepB α {j} κ) (shiftK κ (m κ)))} := by
    have e : {κ | κ ∈ visT α {j} j ∧ P (runOf N j (sleepB α {j} κ) (shiftK κ (m κ)))}
        = visT α {j} j ∩ ⋃ q : Conf (Torus d n) × (Torus d n → ℕ),
            {κ | holdT α {j} κ = q} ∩
              (fun κ => shiftK κ q.2) ⁻¹'
                {i | P (runOf N j (fun y => decide (q.1 y = none)) i)} := by
      ext κ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
      refine and_congr_right fun _ => ⟨fun h => ⟨_, rfl, h⟩, ?_⟩
      rintro ⟨q, rfl, h⟩
      exact h
    rw [e]
    refine hvm.inter (MeasurableSet.iUnion fun q => ?_)
    exact ((meas d n α 0 {j} j j).2.2.2.2.2 q.1 q.2).inter
      (measurable_shiftK q.2 (measurableSet_runOf N j _ P))
  rw [measure_congr hae, ← lintegral_indicator_one hmeas]
  refine Eq.trans (lintegral_congr fun κ => ?_) (key.trans (lintegral_congr fun κ => ?_))
  · by_cases hv : κ ∈ visT α {j} j
    · have hv' : vis κ j = true := by simpa [vis] using hv
      simp only [f, ite_eq_left hv', Set.indicator_apply, Set.mem_ofPred_eq, hv, true_and,
        Pi.one_apply]
      rfl
    · have hv' : ¬ vis κ j = true := by simpa [vis] using hv
      simp only [f, ite_eq_right hv', Set.indicator_apply, Set.mem_ofPred_eq, hv,
        false_and, ite_false]
  · by_cases hv : κ ∈ visT α {j} j
    · have hv' : vis κ j = true := by simpa [vis] using hv
      rw [Set.indicator_of_mem hv, ← measure_runOf held hd hlam hp]
      simp only [f, ite_eq_left hv']
      have hS := measurableSet_runOf N j (sleepB α {j} κ) P
      have h := lintegral_bits (r := r) (p := p) hd hlam hr (fun _ => 1) _
        (measurable_one.indicator hS)
      have : IsProbabilityMeasure (bitLaw d n r) := TreeLaw.isProbabilityMeasure_bitLaw
      simp only [one_mul, lintegral_one, measure_univ] at h
      rw [← lintegral_indicator_one hS, ← h]
      rfl
    · have hv' : ¬ vis κ j = true := by simpa [vis] using hv
      rw [Set.indicator_of_notMem hv]
      simp only [f, ite_eq_right hv', lintegral_zero]

end ArwHighDim.Seeded.Lower.LowerCut
