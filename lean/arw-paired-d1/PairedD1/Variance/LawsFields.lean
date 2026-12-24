import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Steps
import PairedD1.Variance.Analytic

/-!
The facts on the laws of the maps of intervals.

The properties that hold for all real inputs at once are carried from the probability space to the
law through `Lib_Analytic_ae_map`: their failure is witnessed by a point of a standard Borel space
in a measurable set of pairs. The cut rule is carried through a measurable choice of the cut.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

private lemma LawsFieldsPiece_ev (hE : EvMeasurableStmt) {α : Type*} [MeasurableSpace α]
    {f : α → MapData} {g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => (f x).ev (g x) (h x) :=
  Measurable.comp (g := fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2)
    (f := fun x => (f x, (g x, h x))) hE (hf.prodMk (hg.prodMk hh))

private lemma LawsFieldsPiece_forall {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {p : ι → α → Prop} (h : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∀ i, p i x} := by
  have e : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by
    ext
    simp
  rw [e]
  exact MeasurableSet.iInter h

/-- Upper semicontinuity passes to the law. -/
private lemma LawsFieldsPiece_usc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → MapData} (hg : AEMeasurable g P) {φ : MapData → ℝ × ℝ → ℝ}
    (hφ : Measurable fun z : MapData × (ℝ × ℝ) => φ z.1 z.2)
    (h : ∀ᵐ ω ∂P, UpperSemicontinuous (φ (g ω))) :
    ∀ᵐ d ∂P.map g, UpperSemicontinuous (φ d) := by
  set B : Set (MapData × ((ℝ × ℝ) × (ℕ → ℝ × ℝ) × ℚ)) :=
    {z | φ z.1 z.2.1 < (z.2.2.2 : ℝ) ∧ ∀ n : ℕ,
      dist (z.2.2.1 n) z.2.1 < 1 / ((n : ℝ) + 1) ∧ (z.2.2.2 : ℝ) ≤ φ z.1 (z.2.2.1 n)} with hBdef
  have hq : Measurable fun z : MapData × ((ℝ × ℝ) × (ℕ → ℝ × ℝ) × ℚ) => (z.2.2.2 : ℝ) :=
    (measurable_of_countable fun q : ℚ => (q : ℝ)).comp measurable_snd.snd.snd
  have hs : ∀ n : ℕ, Measurable fun z : MapData × ((ℝ × ℝ) × (ℕ → ℝ × ℝ) × ℚ) => z.2.2.1 n :=
    fun n => (measurable_pi_apply n).comp measurable_snd.snd.fst
  have hB : MeasurableSet B := by
    refine MeasurableSet.inter (measurableSet_lt
      (hφ.comp (measurable_fst.prodMk measurable_snd.fst)) hq) ?_
    refine LawsFieldsPiece_forall fun n => MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt ((hs n).dist measurable_snd.fst) measurable_const
    · exact measurableSet_le hq (hφ.comp (measurable_fst.prodMk (hs n)))
  have hbad : ∀ᵐ ω ∂P, ∀ w, (g ω, w) ∉ B := by
    filter_upwards [h] with ω hω
    rintro ⟨p, s, q⟩ ⟨h1, h2⟩
    have hs : Tendsto s atTop (𝓝 p) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (h2 n).1.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n, hn⟩ := (hs.eventually (hω p (q : ℝ) h1)).exists
    exact (h2 n).2.not_gt hn
  filter_upwards [Lib_Analytic_ae_map hg hB hbad] with d hd
  intro p y hy
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hy
  by_contra hcon
  have hfreq : ∀ n : ℕ, ∃ p' : ℝ × ℝ, dist p' p < 1 / ((n : ℝ) + 1) ∧ (q : ℝ) ≤ φ d p' := by
    intro n
    by_contra hn
    push Not at hn
    refine hcon ?_
    filter_upwards [Metric.ball_mem_nhds p (Nat.one_div_pos_of_nat (α := ℝ) (n := n))] with p' hp'
    exact (hn p' hp').trans hq2
  choose s hs using hfreq
  exact hd (p, s, q) ⟨hq1, hs⟩

/-- Convergence towards the value at a point, from a side given by a measurable relation, at all
points at once, passes to the law. -/
private lemma LawsFieldsPiece_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → MapData} (hg : AEMeasurable g P)
    {T X : Type*} [MeasurableSpace T] [StandardBorelSpace T] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {φ : MapData → X → ℝ × ℝ} (hφ : Measurable fun z : MapData × X => φ z.1 z.2)
    {base : T → X} (hbase : Measurable base) {S : Set (T × X)} (hS : MeasurableSet S)
    (h : ∀ᵐ ω ∂P, ∀ t, Tendsto (φ (g ω)) (𝓝[{x | (t, x) ∈ S}] (base t))
      (𝓝 (φ (g ω) (base t)))) :
    ∀ᵐ d ∂P.map g, ∀ t, Tendsto (φ d) (𝓝[{x | (t, x) ∈ S}] (base t)) (𝓝 (φ d (base t))) := by
  set B : Set (MapData × (T × (ℕ → X) × ℚ)) :=
    {z | 0 < (z.2.2.2 : ℝ) ∧ ∀ n : ℕ, (z.2.1, z.2.2.1 n) ∈ S ∧
      dist (z.2.2.1 n) (base z.2.1) < 1 / ((n : ℝ) + 1) ∧
      (z.2.2.2 : ℝ) ≤ dist (φ z.1 (z.2.2.1 n)) (φ z.1 (base z.2.1))} with hBdef
  have hq : Measurable fun z : MapData × (T × (ℕ → X) × ℚ) => (z.2.2.2 : ℝ) :=
    (measurable_of_countable fun q : ℚ => (q : ℝ)).comp measurable_snd.snd.snd
  have hs : ∀ n : ℕ, Measurable fun z : MapData × (T × (ℕ → X) × ℚ) => z.2.2.1 n :=
    fun n => (measurable_pi_apply n).comp measurable_snd.snd.fst
  have ht : Measurable fun z : MapData × (T × (ℕ → X) × ℚ) => base z.2.1 :=
    hbase.comp measurable_snd.fst
  have hB : MeasurableSet B := by
    refine MeasurableSet.inter (measurableSet_lt measurable_const hq) ?_
    refine LawsFieldsPiece_forall fun n => MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact hS.preimage (measurable_snd.fst.prodMk (hs n))
    · exact measurableSet_lt ((hs n).dist ht) measurable_const
    · exact measurableSet_le hq ((hφ.comp (measurable_fst.prodMk (hs n))).dist
        (hφ.comp (measurable_fst.prodMk ht)))
  have hbad : ∀ᵐ ω ∂P, ∀ w, (g ω, w) ∉ B := by
    filter_upwards [h] with ω hω
    rintro ⟨t, s, q⟩ ⟨h1, h2⟩
    have hs : Tendsto s atTop (𝓝[{x | (t, x) ∈ S}] (base t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (h2 n).1⟩
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (h2 n).2.1.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 ((hω t).comp hs) q h1).exists
    exact (h2 n).2.2.not_gt hn
  filter_upwards [Lib_Analytic_ae_map hg hB hbad] with d hd
  intro t
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hε
  by_contra hcon
  have hfreq : ∀ n : ℕ, ∃ x : X, (t, x) ∈ S ∧ dist x (base t) < 1 / ((n : ℝ) + 1) ∧
      (q : ℝ) ≤ dist (φ d x) (φ d (base t)) := by
    intro n
    by_contra hn
    push Not at hn
    exact hcon ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun x hx hxd =>
      (hn x hx hxd).trans hq2⟩
  choose s hs using hfreq
  exact hd (t, s, q) ⟨hq1, hs⟩

/-! ### A measurable choice of the first crossing -/

/-- Rationals to the left of which, in a bounded window, the function comes arbitrarily close to
being nonnegative. -/
private def LawsFieldsPiece_crossed (σ : ℝ → ℝ) : Set ℚ :=
  {q | ∃ N : ℕ, ∀ n : ℕ, ∃ s : ℚ, -(N : ℚ) ≤ s ∧ s ≤ q ∧ -(1 / ((n : ℝ) + 1)) < σ s}

open Classical in
private noncomputable def LawsFieldsPiece_first (σ : ℝ → ℝ) : EReal :=
  ⨅ q : ℚ, if q ∈ LawsFieldsPiece_crossed σ then ((q : ℝ) : EReal) else ⊤

private lemma LawsFieldsPiece_first_measurable {α : Type*} [MeasurableSpace α] {σ : α → ℝ → ℝ}
    (hσ : ∀ s : ℝ, Measurable fun x => σ x s) :
    Measurable fun x => LawsFieldsPiece_first (σ x) := by
  classical
  refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
  have h : Measurable fun x => ∃ N : ℕ, ∀ n : ℕ, ∃ s : ℚ,
      -(N : ℚ) ≤ s ∧ s ≤ q ∧ -(1 / ((n : ℝ) + 1)) < σ x s :=
    Measurable.exists fun N => Measurable.forall fun n => Measurable.exists fun s =>
      measurable_const.and (measurable_const.and
        (measurable_const.lt (hσ s)))
  exact measurableSet_setOfPred.2 h

/-- A point where the function is nonnegative is at least the first crossing. -/
private lemma LawsFieldsPiece_first_le {σ : ℝ → ℝ}
    (hl : ∀ s, Tendsto σ (𝓝[<] s) (𝓝 (σ s))) {s : ℝ} (hs : 0 ≤ σ s) :
    LawsFieldsPiece_first σ ≤ (s : EReal) := by
  have key : ∀ q : ℚ, s < q → LawsFieldsPiece_first σ ≤ ((q : ℝ) : EReal) := by
    intro q hq
    obtain ⟨N, hN⟩ := exists_nat_gt (1 - s)
    have hmem : q ∈ LawsFieldsPiece_crossed σ := by
      refine ⟨N, fun n => ?_⟩
      have h1 : ∀ᶠ t in 𝓝[<] s, -(1 / ((n : ℝ) + 1)) < σ t :=
        (hl s).eventually (eventually_gt_nhds
          (lt_of_lt_of_le (neg_lt_zero.2 Nat.one_div_pos_of_nat) hs))
      have h2 : ∀ᶠ t in 𝓝[<] s, t ∈ Ioo (s - 1) s :=
        Ioo_mem_nhdsLT (by linarith)
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (h1.and h2)
      obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show u < s from hu)
      have ht := hsub ⟨ht1, ht2⟩
      refine ⟨t, ?_, ?_, ht.1⟩
      · have : (-(N : ℚ) : ℝ) ≤ (t : ℝ) := by
          push_cast
          linarith [ht.2.1]
        exact_mod_cast this
      · exact_mod_cast (ht2.trans hq).le
    refine iInf_le_of_le q ?_
    rw [ite_eq_left hmem]
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 hy
  exact (key q (by exact_mod_cast hq1)).trans hq2.le

private lemma LawsFieldsPiece_first_eq {σ : ℝ → ℝ} (hl : ∀ s, Tendsto σ (𝓝[<] s) (𝓝 (σ s)))
    (hu : UpperSemicontinuous σ) {r : ℝ} (hr : IsGLB {s | 0 ≤ σ s} r) (h0 : 0 ≤ σ r) :
    LawsFieldsPiece_first σ = (r : EReal) := by
  refine le_antisymm (LawsFieldsPiece_first_le hl h0) (le_iInf fun q => ?_)
  split_ifs with hq
  swap
  · exact le_top
  obtain ⟨N, hN⟩ := hq
  choose s hs1 hs2 hs3 using hN
  have hmem : ∀ n, (s n : ℝ) ∈ Icc (-(N : ℝ)) (q : ℝ) := fun n =>
    ⟨by exact_mod_cast hs1 n, by exact_mod_cast hs2 n⟩
  obtain ⟨t, ht, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have h1 : 0 ≤ σ t := by
    by_contra hneg
    push Not at hneg
    have h2 : ∀ᶠ j in atTop, σ (s (φ j)) < σ t / 2 :=
      hlim.eventually (hu t (σ t / 2) (by linarith))
    have h3 : ∀ᶠ j : ℕ in atTop, 1 / ((φ j : ℝ) + 1) < -(σ t / 2) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
        (eventually_lt_nhds (by linarith))
    obtain ⟨j, hj2, hj3⟩ := (h2.and h3).exists
    have := hs3 (φ j)
    linarith
  exact_mod_cast (hr.1 h1).trans ht.2

/-! ### The fields -/

theorem LawsFieldsPiece_holds : LawsFieldsPiece := by
  intro hB hE hGM hD hG hPL hGL Ω _ P _ F G hfam
  have hM : MapFamily P F G := hfam.toMapFamily
  have hmeas : ∀ x y : ℚ, x < y → Measurable (dataOf F G x y) :=
    fun x y h => (hD Ω P F G hM x y h).1
  have hae : ∀ x y : ℚ, x < y → ∀ᵐ ω ∂P, ∀ a c : ℝ,
      (dataOf F G x y ω).ev a c = (F x y a c ω, G x y a c ω) :=
    fun x y h => (hD Ω P F G hM x y h).2
  have hprob : ∀ l : ℚ, 0 < l → IsProbabilityMeasure (mapLaw P F G l) := by
    intro l hl
    refine ⟨?_⟩
    rw [mapLaw, Measure.map_apply (hmeas 0 l hl) MeasurableSet.univ, preimage_univ, measure_univ]
  have hev : Measurable fun z : MapData × (ℝ × ℝ) => z.1.ev z.2.1 z.2.2 := hE
  -- upper semicontinuity
  have husc : ∀ l : ℚ, 0 < l → ∀ᵐ d ∂mapLaw P F G l,
      UpperSemicontinuous (fun p : ℝ × ℝ => (d.ev p.1 p.2).1) ∧
      UpperSemicontinuous (fun p : ℝ × ℝ => (d.ev p.1 p.2).2) := by
    intro l hl
    have h1 := LawsFieldsPiece_usc (P := P) (hmeas 0 l hl).aemeasurable
      (φ := fun d p => (d.ev p.1 p.2).1) hev.fst (by
        filter_upwards [hae 0 l hl, hM.usc 0 l hl] with ω h hu
        simp only [h]
        exact hu.1)
    have h2 := LawsFieldsPiece_usc (P := P) (hmeas 0 l hl).aemeasurable
      (φ := fun d p => (d.ev p.1 p.2).2) hev.snd (by
        filter_upwards [hae 0 l hl, hM.usc 0 l hl] with ω h hu
        simp only [h]
        exact hu.2)
    exact h1.and h2
  -- the two lines
  have hleft : ∀ l : ℚ, 0 < l → ∀ a : ℝ, ∀ᵐ d ∂mapLaw P F G l, ∀ c : ℝ,
      Tendsto (fun c' => d.ev a c') (𝓝[<] c) (𝓝 (d.ev a c)) := by
    intro l hl a
    exact LawsFieldsPiece_tendsto (P := P) (hmeas 0 l hl).aemeasurable (T := ℝ) (X := ℝ)
      (φ := fun d c => d.ev a c)
      (LawsFieldsPiece_ev hE measurable_fst measurable_const measurable_snd)
      (base := id) measurable_id (S := {z : ℝ × ℝ | z.2 < z.1})
      (measurableSet_lt measurable_snd measurable_fst) (by
        filter_upwards [hae 0 l hl, hM.lineLeft 0 l hl a] with ω h hc c
        simp only [h]
        exact hc c)
  have hright : ∀ l : ℚ, 0 < l → ∀ c : ℝ, ∀ᵐ d ∂mapLaw P F G l, ∀ a : ℝ,
      Tendsto (fun a' => d.ev a' c) (𝓝[<] a) (𝓝 (d.ev a c)) := by
    intro l hl c
    exact LawsFieldsPiece_tendsto (P := P) (hmeas 0 l hl).aemeasurable (T := ℝ) (X := ℝ)
      (φ := fun d a => d.ev a c)
      (LawsFieldsPiece_ev hE measurable_fst measurable_snd measurable_const)
      (base := id) measurable_id (S := {z : ℝ × ℝ | z.2 < z.1})
      (measurableSet_lt measurable_snd measurable_fst) (by
        filter_upwards [hae 0 l hl, hM.lineRight 0 l hl c] with ω h ha a
        simp only [h]
        exact ha a)
  -- the laws of successive pieces
  have hlaw2 : ∀ l l' : ℚ, 0 < l → 0 < l' →
      (mapLaw P F G l).prod (mapLaw P F G l')
        = P.map (fun ω => (dataOf F G 0 l ω, dataOf F G l (l + l') ω)) := by
    intro l l' hl hl'
    set p : Fin 3 → ℚ := ![0, l, l + l'] with hp
    have hmono : StrictMono p := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i <;> simp [hp] <;> linarith
    have h := hPL Ω P F G hM 2 p hmono
    set ν : Fin 2 → Measure MapData := fun i => mapLaw P F G (p i.succ - p i.castSucc) with hν
    have h0 : ν 0 = mapLaw P F G l := by simp [hν, hp]
    have h1 : ν 1 = mapLaw P F G l' := by simp [hν, hp]
    have : ∀ i, IsProbabilityMeasure (ν i) := by
      intro i
      fin_cases i
      · exact h0 ▸ hprob l hl
      · exact h1 ▸ hprob l' hl'
    have e := (measurePreserving_piFinTwo ν).map_eq
    rw [← h0, ← h1, ← e, ← h, Measure.map_map (MeasurableEquiv.measurable _)]
    · rfl
    · exact Measurable.of_eval fun i => hmeas _ _ (hmono i.castSucc_lt_succ)
  have hlaw3 : ∀ l l' l'' : ℚ, 0 < l → 0 < l' → 0 < l'' →
      (mapLaw P F G l).prod ((mapLaw P F G l').prod (mapLaw P F G l''))
        = P.map (fun ω => (dataOf F G 0 l ω, dataOf F G l (l + l') ω,
            dataOf F G (l + l') (l + l' + l'') ω)) := by
    intro l l' l'' hl hl' hl''
    set p : Fin 4 → ℚ := ![0, l, l + l', l + l' + l''] with hp
    have hmono : StrictMono p := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i <;> simp [hp] <;> linarith
    have h := hPL Ω P F G hM 3 p hmono
    set ν : Fin 3 → Measure MapData := fun i => mapLaw P F G (p i.succ - p i.castSucc) with hν
    have h0 : ν 0 = mapLaw P F G l := by simp [hν, hp]
    have h1 : ν 1 = mapLaw P F G l' := by simp [hν, hp]
    have h2 : ν 2 = mapLaw P F G l'' := by simp [hν, hp]
    have : ∀ i, IsProbabilityMeasure (ν i) := by
      intro i
      fin_cases i
      · exact h0 ▸ hprob l hl
      · exact h1 ▸ hprob l' hl'
      · exact h2 ▸ hprob l'' hl''
    have e1 := measurePreserving_piFinSuccAbove ν 0
    have e2 := measurePreserving_piFinTwo (fun i : Fin 2 => ν (Fin.succAbove 0 i))
    have e := (((MeasurePreserving.id (ν 0)).prod e2).comp e1).map_eq
    have hs0 : Fin.succAbove (0 : Fin 3) 0 = 1 := rfl
    have hs1 : Fin.succAbove (0 : Fin 3) 1 = 2 := rfl
    rw [hs0, hs1] at e
    rw [← h0, ← h1, ← h2, ← e, ← h, Measure.map_map]
    · rfl
    · exact (((MeasurePreserving.id (ν 0)).prod e2).comp e1).measurable
    · exact Measurable.of_eval fun i => hmeas _ _ (hmono i.castSucc_lt_succ)
  refine
    { prob := hprob
      version := ?_
      usc := husc
      fromBelow := ?_
      lineLeft := hleft
      lineRight := hright
      opposite := ?_
      contAt := ?_
      invariant := ?_
      glued := fun l l' hl hl' => hGL Ω P F G hM l l' hl hl'
      assoc := ?_
      cut := ?_
      moments := ?_ }
  · intro l hl
    have hs : MeasurableSet {d : MapData | ∀ a c : ℚ, d.ev a c = d (a, c)} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun c => measurableSet_eq_fun
        (LawsFieldsPiece_ev hE measurable_id measurable_const measurable_const)
        (measurable_pi_apply (a, c))
    refine (ae_map_iff (hmeas 0 l hl).aemeasurable hs).2 ?_
    filter_upwards [hae 0 l hl] with ω h a c
    exact h a c
  · intro l hl
    have h := LawsFieldsPiece_tendsto (P := P) (hmeas 0 l hl).aemeasurable (T := ℝ × ℝ)
      (X := ℝ × ℝ) (φ := fun d p => d.ev p.1 p.2) hev
      (base := id) measurable_id
      (S := {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.1 < z.1.1 ∧ z.2.2 < z.1.2})
      (MeasurableSet.inter (measurableSet_lt measurable_snd.fst measurable_fst.fst)
        (measurableSet_lt measurable_snd.snd measurable_fst.snd)) (by
        filter_upwards [hae 0 l hl, hM.fromBelow 0 l hl] with ω h hb t
        simp only [h]
        exact hb t.1 t.2)
    filter_upwards [h] with d hd a c
    exact hd (a, c)
  · intro l hl
    have hm : ∀ a c : ℝ × ℝ × ℝ → ℝ, Measurable a → Measurable c →
        Measurable fun z : MapData × (ℝ × ℝ × ℝ) => z.1.ev (a z.2) (c z.2) := fun a c ha hc =>
      LawsFieldsPiece_ev hE measurable_fst (ha.comp measurable_snd) (hc.comp measurable_snd)
    have m1 : Measurable fun w : ℝ × ℝ × ℝ => w.1 := measurable_fst
    have m2 : Measurable fun w : ℝ × ℝ × ℝ => w.2.1 := measurable_snd.fst
    have m3 : Measurable fun w : ℝ × ℝ × ℝ => w.2.2 := measurable_snd.snd
    have m4 : Measurable fun z : MapData × (ℝ × ℝ × ℝ) => z.2.2.1 := measurable_snd.snd.fst
    have m5 : Measurable fun z : MapData × (ℝ × ℝ × ℝ) => z.2.2.2 := measurable_snd.snd.snd
    have h1 := Lib_Analytic_ae_map (P := P) (hmeas 0 l hl).aemeasurable
      (B := {z : MapData × (ℝ × ℝ × ℝ) | z.2.2.1 ≤ z.2.2.2 ∧
        (z.1.ev z.2.1 z.2.2.1).1 < (z.1.ev z.2.1 z.2.2.2).1})
      (MeasurableSet.inter (measurableSet_le m4 m5)
        (measurableSet_lt (hm _ _ m1 m2).fst (hm _ _ m1 m3).fst)) (by
        filter_upwards [hae 0 l hl, hfam.opposite 0 l hl] with ω h ho
        rintro ⟨a, c, c'⟩ ⟨hcc, hlt⟩
        simp only [h] at hlt
        exact hlt.not_ge (ho.1 a hcc))
    have h2 := Lib_Analytic_ae_map (P := P) (hmeas 0 l hl).aemeasurable
      (B := {z : MapData × (ℝ × ℝ × ℝ) | z.2.2.1 ≤ z.2.2.2 ∧
        (z.1.ev z.2.2.1 z.2.1).2 < (z.1.ev z.2.2.2 z.2.1).2})
      (MeasurableSet.inter (measurableSet_le m4 m5)
        (measurableSet_lt (hm _ _ m2 m1).snd (hm _ _ m3 m1).snd)) (by
        filter_upwards [hae 0 l hl, hfam.opposite 0 l hl] with ω h ho
        rintro ⟨c, a, a'⟩ ⟨haa, hlt⟩
        simp only [h] at hlt
        exact hlt.not_ge (ho.2 c haa))
    filter_upwards [h1, h2] with d hd1 hd2
    exact ⟨fun a c c' hcc => not_lt.1 fun hlt => hd1 (a, c, c') ⟨hcc, hlt⟩,
      fun c a a' haa => not_lt.1 fun hlt => hd2 (c, a, a') ⟨haa, hlt⟩⟩
  · intro l hl a c
    have h := LawsFieldsPiece_tendsto (P := P) (hmeas 0 l hl).aemeasurable (T := Unit)
      (X := ℝ × ℝ) (φ := fun d p => d.ev p.1 p.2) hev
      (base := fun _ => (a, c)) measurable_const (S := univ) MeasurableSet.univ (by
        filter_upwards [hae 0 l hl, hM.usc 0 l hl, hfam.contAt 0 l hl a c] with ω h _ hc _
        simp only [h, mem_univ, ofPred_true, nhdsWithin_univ]
        exact hc)
    filter_upwards [h] with d hd
    have := hd ()
    simp only [mem_univ, ofPred_true, nhdsWithin_univ] at this
    exact this
  · intro l hl α γ
    have hr : ∀ a c : ℝ, Measurable fun d : MapData => residD l d a c := by
      intro a c
      have h := LawsFieldsPiece_ev hE (f := fun d : MapData => d) (g := fun _ => a)
        (h := fun _ => c) measurable_id measurable_const measurable_const
      exact (h.fst.sub_const _).prodMk (h.snd.sub_const _)
    have hR : ∀ a c : ℝ, Measurable fun ω => resid F G 0 l a c ω := by
      intro a c
      have hF : Measurable fun ω => F 0 l a c ω :=
        Measurable.comp (g := fun z : (ℝ × ℝ) × Ω => F 0 l z.1.1 z.1.2 z.2)
          (f := fun ω => ((a, c), ω)) (hM.measF 0 l hl) measurable_prodMk_left
      have hG' : Measurable fun ω => G 0 l a c ω :=
        Measurable.comp (g := fun z : (ℝ × ℝ) × Ω => G 0 l z.1.1 z.1.2 z.2)
          (f := fun ω => ((a, c), ω)) (hM.measG 0 l hl) measurable_prodMk_left
      exact (hF.sub_const _).prodMk (hG'.sub_const _)
    have e : ∀ α γ : ℝ, (mapLaw P F G l).map
          (fun d (p : ℚ × ℚ) => residD l d (p.1 + α) (p.2 + γ))
        = (P.map fun ω (w : ℝ × ℝ) => resid F G 0 l (w.1 + α) (w.2 + γ) ω).map
            (fun f (p : ℚ × ℚ) => f ((p.1 : ℝ), (p.2 : ℝ))) := by
      intro α γ
      rw [mapLaw, Measure.map_map (Measurable.of_eval fun p => hr _ _) (hmeas 0 l hl),
        Measure.map_map (Measurable.of_eval fun p => measurable_pi_apply _)
          (Measurable.of_eval fun w => hR _ _)]
      refine Measure.map_congr ?_
      filter_upwards [hae 0 l hl] with ω h
      funext p
      simp only [Function.comp_apply, residD, resid, h, Rat.cast_zero, sub_zero]
    have h0 := e 0 0
    simp only [add_zero] at h0
    rw [e α γ, h0, hfam.inputShift 0 l hl α γ]
  · intro l l' l'' hl hl' hl''
    have h1 : (0 : ℚ) < l := hl
    have h2 : l < l + l' := by linarith
    have h3 : l + l' < l + l' + l'' := by linarith
    have hs : MeasurableSet {p : MapData × MapData × MapData |
        glue (glue p.1 p.2.1) p.2.2 = glue p.1 (glue p.2.1 p.2.2)} := by
      have hg : ∀ {f g : MapData × MapData × MapData → MapData}, Measurable f → Measurable g →
          Measurable fun p => glue (f p) (g p) := fun {f g} hf hg =>
        Measurable.comp (g := fun p : MapData × MapData => glue p.1 p.2)
          (f := fun p => (f p, g p)) hGM (hf.prodMk hg)
      exact measurableSet_eq_fun (hg (hg measurable_fst measurable_snd.fst) measurable_snd.snd)
        (hg measurable_fst (hg measurable_snd.fst measurable_snd.snd))
    rw [hlaw3 l l' l'' hl hl' hl'']
    refine (ae_map_iff ((hmeas _ _ h1).prodMk ((hmeas _ _ h2).prodMk
      (hmeas _ _ h3))).aemeasurable hs).2 ?_
    filter_upwards [hG Ω P F G hM 0 l (l + l') h1 h2,
      hG Ω P F G hM 0 (l + l') (l + l' + l'') (h1.trans h2) h3,
      hG Ω P F G hM l (l + l') (l + l' + l'') h2 h3,
      hG Ω P F G hM 0 l (l + l' + l'') h1 (h2.trans h3)] with ω e1 e2 e3 e4
    show glue (glue _ _) _ = glue _ (glue _ _)
    rw [e1, e2, e3, e4]
  · intro l l' hl hl' a c
    have h1 : (0 : ℚ) < l := hl
    have h2 : l < l + l' := by linarith
    set σ : MapData × MapData → ℝ → ℝ := fun p s => (p.1.ev a s).2 + (p.2.ev s c).1 with hσ
    have hσm : ∀ {f : MapData × MapData → ℝ}, Measurable f → Measurable fun p => σ p (f p) := by
      intro f hf
      exact (LawsFieldsPiece_ev hE measurable_fst measurable_const hf).snd.add
        (LawsFieldsPiece_ev hE measurable_snd hf measurable_const).fst
    have hR : Measurable fun p => LawsFieldsPiece_first (σ p) :=
      LawsFieldsPiece_first_measurable fun s => hσm measurable_const
    have hr : Measurable fun p => (LawsFieldsPiece_first (σ p)).toReal :=
      measurable_ereal_toReal.comp hR
    set S : Set (MapData × MapData) := {p | LawsFieldsPiece_first (σ p) ≠ ⊥ ∧
      σ p (LawsFieldsPiece_first (σ p)).toReal = 0 ∧
      (glue p.1 p.2).ev a c = ((p.1.ev a (LawsFieldsPiece_first (σ p)).toReal).1,
        (p.2.ev (LawsFieldsPiece_first (σ p)).toReal c).2)} with hS
    have hSm : MeasurableSet S := by
      refine MeasurableSet.inter (hR (measurableSet_singleton ⊥).compl)
        (MeasurableSet.inter (measurableSet_eq_fun (hσm hr) measurable_const)
          (measurableSet_eq_fun ?_ ?_))
      · exact LawsFieldsPiece_ev hE hGM measurable_const measurable_const
      · exact (LawsFieldsPiece_ev hE measurable_fst measurable_const hr).fst.prodMk
          (LawsFieldsPiece_ev hE measurable_snd hr measurable_const).snd
    have hmem : ∀ᵐ p ∂(mapLaw P F G l).prod (mapLaw P F G l'), p ∈ S := by
      rw [hlaw2 l l' hl hl']
      refine (ae_map_iff ((hmeas _ _ h1).prodMk (hmeas _ _ h2)).aemeasurable hSm).2 ?_
      filter_upwards [hae 0 l h1, hae l (l + l') h2, hae 0 (l + l') (h1.trans h2),
        hG Ω P F G hM 0 l (l + l') h1 h2, hM.cutAt 0 l (l + l') h1 h2 a c,
        hM.lineLeft 0 l h1 a, hM.lineRight l (l + l') h2 c, hM.usc 0 l h1,
        hM.usc l (l + l') h2] with ω e1 e2 e3 eg hcut hL hRt hu1 hu2
      obtain ⟨r, hglb, hzero, hF, hG'⟩ := hcut
      set p : MapData × MapData := (dataOf F G 0 l ω, dataOf F G l (l + l') ω) with hp
      have hs : σ p = fun s => G 0 l a s ω + F l (l + l') s c ω := by
        funext s
        simp only [hσ, hp, e1, e2]
      have hleft' : ∀ s, Tendsto (σ p) (𝓝[<] s) (𝓝 (σ p s)) := by
        intro s
        rw [hs]
        exact ((hL s).snd_nhds).add ((hRt s).fst_nhds)
      have husc' : UpperSemicontinuous (σ p) := by
        rw [hs]
        have c1 : Continuous fun s : ℝ => (a, s) := by fun_prop
        have c2 : Continuous fun s : ℝ => (s, c) := by fun_prop
        exact (hu1.2.comp c1).add (hu2.1.comp c2)
      have hfirst : LawsFieldsPiece_first (σ p) = (r : EReal) := by
        refine LawsFieldsPiece_first_eq hleft' husc' ?_ ?_
        · rw [hs]; exact hglb
        · rw [hs]; exact hzero.ge
      refine ⟨?_, ?_, ?_⟩
      · rw [hfirst]; exact EReal.coe_ne_bot r
      · rw [hfirst, EReal.toReal_coe, hs]; exact hzero
      · rw [hfirst, EReal.toReal_coe]
        simp only [eg, e1, e2, e3, hF, hG']
    have : IsProbabilityMeasure (mapLaw P F G l') := hprob l' hl'
    have hL1 := Measure.quasiMeasurePreserving_fst (μ := mapLaw P F G l)
      (ν := mapLaw P F G l') |>.ae (hleft l hl a)
    have hL2 := Measure.quasiMeasurePreserving_snd (μ := mapLaw P F G l)
      (ν := mapLaw P F G l') |>.ae (hright l' hl' c)
    filter_upwards [hmem, hL1, hL2] with p hp h3 h4
    obtain ⟨hbot, hzero, hglue⟩ := hp
    have hleft' : ∀ s, Tendsto (σ p) (𝓝[<] s) (𝓝 (σ p s)) := fun s =>
      ((h3 s).snd_nhds).add ((h4 s).fst_nhds)
    refine ⟨(LawsFieldsPiece_first (σ p)).toReal, ⟨fun s hs => ?_, fun t ht => ?_⟩, hzero, hglue⟩
    · have hle := LawsFieldsPiece_first_le hleft' hs
      have htop : LawsFieldsPiece_first (σ p) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top s) hle
      rw [← EReal.coe_toReal htop hbot] at hle
      exact_mod_cast hle
    · exact ht hzero.ge
  · intro M
    obtain ⟨C, hC⟩ := hfam.allMoments M
    refine ⟨C, fun l hl a c => ?_⟩
    have h := LawsFieldsPiece_ev hE (f := fun d : MapData => d) (g := fun _ => a)
      (h := fun _ => c) measurable_id measurable_const measurable_const
    have hr : Measurable fun d : MapData => residD l d a c :=
      (h.fst.sub_const _).prodMk (h.snd.sub_const _)
    have hint : Measurable fun d : MapData =>
        ENNReal.ofReal (Real.exp (M * bigger (residD l d a c) / Real.sqrt l)) := by
      unfold bigger
      exact ((((hr.fst.abs.max hr.snd.abs).const_mul M).div_const _).exp).ennreal_ofReal
    rw [mapLaw, lintegral_map hint (hmeas 0 l hl)]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hC 0 l hl a c)
    filter_upwards [hae 0 l hl] with ω e
    simp only [residD, resid, e, Rat.cast_zero, sub_zero]

#print axioms LawsFieldsPiece_holds

end ArwHyper.Variance
