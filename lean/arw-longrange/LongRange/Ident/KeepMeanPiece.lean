/-
The mean number of kept jumps is the retention probability times the mean number of jumps. Whether
jump number `j` of `x` is made does not depend on its mark, and the discarded jumps are at most the
particles.
-/
import LongRange.StageBStrong
import LongRange.StageBModelPieces
import LongRange.Model.TorusDominatePiece
import LongRange.Tree.TreeMarkPiece

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace Forest

open StageB

section Torus

variable {d N : ℕ} [NeZero N]

private lemma measurableSet_moves (x : Torus d N) (j : ℕ) (m : Move (Torus d N)) :
    MeasurableSet {ω : TorusEnv d N | torusMoves ω x j = m} := by
  have hf : Measurable fun ω : TorusEnv d N => (ω.2.2 x j, ω.2.1 x j) := by fun_prop
  have h := hf (.of_discrete (s := {q : Bool × TorusInstr d N |
    (if q.1 then q.2.map (fun y => some (x + y)) else q.2.map fun _ => none) = m}))
  convert h using 1
  ext ω
  show torusMoves ω x j = m ↔ _
  unfold torusMoves thin ofSteps
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  split <;> cases ω.2.1 x j <;> rfl

private lemma measurable_odo (hM : ArwLongrange.MeasurablePiece) (β : Torus d N → ℕ)
    (x : Torus d N) : Measurable fun ω : TorusEnv d N =>
      odometer (fun _ => 1) (torusMoves ω) (initConf β ω.1) x :=
  ((hM.1 (Torus d N) (TorusEnv d N) (fun ω => torusMoves ω) (fun ω => initConf β ω.1)
    measurableSet_moves (fun x o =>
      (show Measurable fun ω : TorusEnv d N => ω.1 x by fun_prop)
        (.of_discrete (s := {b : Bool | (if β x = 0 then (if b then none else some 0)
          else some (β x + if b then 1 else 0)) = o}))) (fun _ => 1)).1 x).1

/-- The number of jumps of the torus model is a measurable function. -/
theorem measurable_torusJumps (hM : ArwLongrange.MeasurablePiece) (β : Torus d N → ℕ) :
    Measurable fun ω : TorusEnv d N => (torusJumps β ω : ℝ) := by
  have h : Measurable fun ω : TorusEnv d N => torusJumps β ω := by
    unfold torusJumps
    refine Finset.measurable_sum _ fun x _ => ?_
    have hdep : Measurable fun q : ℕ × TorusEnv d N => departures (torusMoves q.2) x q.1 :=
      measurable_from_prod_countable_right fun n => by
        simp only [departures, Finset.card_filter]
        exact Finset.measurable_sum _ fun j _ =>
          Measurable.ite (measurableSet_moves x j none).compl measurable_const measurable_const
    exact hdep.comp
      (((Measurable.of_discrete (f := ENat.toNat)).comp (measurable_odo hM β x)).prodMk
        measurable_id)
  exact (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp h

/-- Jump number `j` of `x` is made. -/
private def madeSet (β : Torus d N → ℕ) (x : Torus d N) (j : ℕ) : Set (TorusEnv d N) :=
  {ω | (j : ℕ∞) < odometer (fun _ => 1) (torusMoves ω) (initConf β ω.1) x ∧
    torusMoves ω x j ≠ none}

/-- Jump number `j` of `x` is made and kept. -/
private def keptSet (β : Torus d N → ℕ) (x : Torus d N) (j : ℕ) : Set (TorusEnv d N) :=
  {ω | (j : ℕ∞) < odometer (fun _ => 1) (torusMoves ω) (initConf β ω.1) x ∧
    ∃ y, torusMoves ω x j = some (some y)}

private lemma measurableSet_made (hM : ArwLongrange.MeasurablePiece) (β : Torus d N → ℕ)
    (x : Torus d N) (j : ℕ) : MeasurableSet (madeSet β x j) :=
  (measurable_odo hM β x (.of_discrete (s := Set.Ioi (j : ℕ∞)))).inter
    (measurableSet_moves x j none).compl

private lemma measurableSet_kept (hM : ArwLongrange.MeasurablePiece) (β : Torus d N → ℕ)
    (x : Torus d N) (j : ℕ) : MeasurableSet (keptSet β x j) := by
  refine (measurable_odo hM β x (.of_discrete (s := Set.Ioi (j : ℕ∞)))).inter ?_
  have : {ω : TorusEnv d N | ∃ y, torusMoves ω x j = some (some y)}
      = ⋃ y, {ω | torusMoves ω x j = some (some y)} := by ext; simp
  show MeasurableSet {ω : TorusEnv d N | ∃ y, torusMoves ω x j = some (some y)}
  rw [this]
  exact MeasurableSet.iUnion fun y => measurableSet_moves x j _

end Torus

/-- One mark is independent of every event which does not depend on it. -/
private lemma keepLaw_inter_mark {V : Type} [DecidableEq V] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (x : V) (j : ℕ) (E : Set (V → ℕ → Bool)) (hE : MeasurableSet E)
    (hinv : ∀ m m' : V → ℕ → Bool, (∀ y i, ¬(y = x ∧ i = j) → m y i = m' y i) →
      (m ∈ E ↔ m' ∈ E)) :
    keepLaw V p (E ∩ {m | m x j = true}) = ENNReal.ofReal p * keepLaw V p E := by
  have := Short.MarkLaws.coin_prob h0 h1
  have hK : keepLaw V p = (Measure.infinitePi fun _ : V × ℕ => coin p).map
      (MeasurableEquiv.curry V ℕ Bool) :=
    (Measure.infinitePi_map_curry (fun (_ : V) (_ : ℕ) => coin p)).symm
  rw [hK, MeasurableEquiv.map_apply, MeasurableEquiv.map_apply]
  set E' := MeasurableEquiv.curry V ℕ Bool ⁻¹' E with hE'
  have hE'm : MeasurableSet E' := (MeasurableEquiv.curry V ℕ Bool).measurable hE
  have hmark : MeasurableSet {n : V × ℕ → Bool | n (x, j) = true} := by
    have h : Measurable fun n : V × ℕ → Bool => n (x, j) := measurable_pi_apply (x, j)
    exact h (measurableSet_singleton true)
  have key : (fun q : (V × ℕ → Bool) × Bool => Function.update q.1 (x, j) q.2) ⁻¹'
      (E' ∩ {n | n (x, j) = true}) = E' ×ˢ {true} := by
    ext ⟨n, c⟩
    have : Function.update n (x, j) c ∈ E' ↔ n ∈ E' := hinv _ _ fun y i h => by
      show Function.update n (x, j) c (y, i) = n (y, i)
      exact Function.update_of_ne (by simpa [Prod.ext_iff] using h) _ _
    simp [this]
  change (Measure.infinitePi fun _ : V × ℕ => coin p) (E' ∩ {n | n (x, j) = true}) = _
  rw [← (TreeMark.measurePreserving_update_infinitePi (fun _ : V × ℕ => coin p)
      (x, j)).measure_preimage (hE'm.inter hmark).nullMeasurableSet, key, Measure.prod_prod,
    mul_comm]
  simp [coin]

/-- Jump number `j` of `x` is made and kept with `p` times the probability that it is made. -/
private lemma measure_kept (hM : ArwLongrange.MeasurablePiece) (hRead : KeptReadBound) {d N : ℕ}
    [NeZero N] {lam α r p : ℝ} (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 ≤ p)
    (h1 : p ≤ 1) [IsProbabilityMeasure (torusStepLaw d N α)] (β : Torus d N → ℕ)
    (x : Torus d N) (j : ℕ) :
    torusLaw d N lam α r p (keptSet β x j)
      = ENNReal.ofReal p * torusLaw d N lam α r p (madeSet β x j) := by
  have : IsProbabilityMeasure (sleepLaw (torusStepLaw d N α) lam) :=
    TorusDominate.sleepLaw_prob _ .of_discrete hlam
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr.1 hr.2
  have : IsProbabilityMeasure (coin p) := Short.MarkLaws.coin_prob h0 h1
  have : IsProbabilityMeasure (keepLaw (Torus d N) p) := by unfold keepLaw; infer_instance
  have hsplit : keptSet β x j = madeSet β x j ∩ {ω | ω.2.2 x j = true} := by
    ext ω
    have : (∃ y, torusMoves ω x j = some (some y)) ↔
        torusMoves ω x j ≠ none ∧ ω.2.2 x j = true := by
      unfold torusMoves thin ofSteps
      cases ω.2.2 x j <;> cases ω.2.1 x j <;> simp
    simp only [keptSet, madeSet, Set.mem_inter_iff, Set.mem_ofPred_eq, this, and_assoc]
  have hA := measurableSet_made hM β x j
  have hB := measurableSet_kept hM β x j
  unfold torusLaw
  rw [Measure.prod_apply hB, Measure.prod_apply hA,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hA)]
  refine lintegral_congr fun a => ?_
  have hAa := measurable_prodMk_left (x := a) hA
  have hBa := measurable_prodMk_left (x := a) hB
  rw [Measure.prod_apply hBa, Measure.prod_apply hAa,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hAa)]
  refine lintegral_congr fun ins => ?_
  have hE := measurable_prodMk_left (x := ins) hAa
  have hsec : Prod.mk ins ⁻¹' (Prod.mk a ⁻¹' keptSet β x j)
      = (Prod.mk ins ⁻¹' (Prod.mk a ⁻¹' madeSet β x j)) ∩ {m | m x j = true} := by
    rw [hsplit]; rfl
  rw [hsec]
  refine keepLaw_inter_mark h0 h1 x j _ hE fun m m' h => ?_
  have hs : ∀ y i, ¬(y = x ∧ i = j) → torusMoves (a, ins, m) y i = torusMoves (a, ins, m') y i :=
    fun y i hy => by simp only [torusMoves, thin, h y i hy]
  have hj : ∀ m'' : Torus d N → ℕ → Bool,
      torusMoves (a, ins, m'') x j ≠ none ↔ ins x j ≠ none := fun m'' => by
    simp only [torusMoves, thin, ofSteps]
    split <;> cases ins x j <;> simp
  have hn := (hj m).trans (hj m').symm
  exact and_congr (hRead (Torus d N) (initConf β a) _ _ x j hs) hn

/-! ## Counting the first `n` instructions of each site -/

/-- The first `n` numbers which are below `k` and satisfy `Q`. -/
private lemma sum_below (Q : ℕ → Prop) [DecidablePred Q] (n k : ℕ) :
    (∑ j ∈ Finset.range n, if j < k ∧ Q j then (1 : ℝ) else 0)
      = (((Finset.range (min n k)).filter Q).card : ℝ) := by
  rw [Finset.sum_boole]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, and_assoc]

/-- The jumps which are not kept are not fewer on a longer stretch. -/
private lemma card_discarded_mono (Q R : ℕ → Prop) [DecidablePred Q] [DecidablePred R]
    (hRQ : ∀ j, R j → Q j) (m k : ℕ) (h : m ≤ k) :
    ((Finset.range m).filter Q).card + ((Finset.range k).filter R).card
      ≤ ((Finset.range m).filter R).card + ((Finset.range k).filter Q).card := by
  have split : ∀ n, ((Finset.range n).filter Q).card
      = ((Finset.range n).filter R).card + ((Finset.range n).filter fun j => Q j ∧ ¬R j).card := by
    intro n
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.range n).filter Q) R
    rw [Finset.filter_filter, Finset.filter_filter] at h1
    have h2 : (Finset.range n).filter (fun j => Q j ∧ R j) = (Finset.range n).filter R :=
      Finset.filter_congr fun j _ => ⟨fun h => h.2, fun h => ⟨hRQ j h, h⟩⟩
    rw [h2] at h1
    exact h1.symm
  have hmono := Finset.card_le_card (Finset.filter_subset_filter (fun j => Q j ∧ ¬R j)
    (Finset.range_mono h))
  have := split m
  have := split k
  omega

/-- **The discarded jumps are at most the particles**: the balance on a legal list. -/
private lemma jumps_le (hR : RunPiece) {G : Type} [Fintype G] [DecidableEq G] (β : G → ℕ)
    (a : G → Bool) (s : MStacks G) (l : List G) (hl : TLegal (fun _ => 1) s (initConf β a) l) :
    ∑ x, departures s x (l.count x) ≤ (∑ x, β x) + Fintype.card G
      + ∑ x, ((Finset.range (l.count x)).filter fun j => ∃ y, s x j = some (some y)).card := by
  have hbal : ∀ x, departures s x (l.count x) ≤ β x + 1 + arrivals s l x := by
    intro x
    have h := (hR G s (initConf β a)).2.2.2.1 (fun _ => 1) l (fun _ => le_rfl) hl x
    have h0 : ArwMonotonicity.count (initConf β a x) ≤ β x + 1 := by
      unfold initConf
      split_ifs <;> simp [ArwMonotonicity.count]
    omega
  have harr : ∑ x, arrivals s l x
      = ∑ x, ((Finset.range (l.count x)).filter fun j => ∃ y, s x j = some (some y)).card := by
    unfold arrivals
    rw [Finset.sum_comm]
    have hy : ∀ y : G, (∑ x, ((Finset.range (l.count y)).filter
        fun j => s y j = some (some x)).card)
          = ((Finset.range (l.count y)).filter fun j => ∃ x, s y j = some (some x)).card := by
      intro y
      rw [← Finset.card_biUnion]
      · congr 1
        ext j
        simp
      · intro x _ x' _ hne
        refine Finset.disjoint_filter.2 fun j _ h h' => hne ?_
        rw [h] at h'
        simpa using h'
    simp only [hy]
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hyl => ?_
    rw [List.count_eq_zero.2 (by simpa using hyl)]
    simp
  refine (Finset.sum_le_sum fun x _ => hbal x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, harr, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.card_univ]

theorem KeepMeanPiece_holds : KeepMeanPiece := by
  intro hR hT hM hRead hLink hLegal hSinks d N _ lam α r p hOK β
  have hOK' := hOK
  obtain ⟨hd, hN, hlam, hα, hr, hp0, hp1⟩ := hOK
  have hlaws := hT d N lam α r p hd hN hlam hα hr ⟨hp0, hp1.le⟩
  have := hlaws.1
  have := hlaws.2
  set μ := torusLaw d N lam α r p with hμ
  set Jn : ℕ → TorusEnv d N → ℝ := fun n ω =>
    ∑ x, ∑ j ∈ Finset.range n, (madeSet β x j).indicator (fun _ => (1 : ℝ)) ω with hJn
  set Kn : ℕ → TorusEnv d N → ℝ := fun n ω =>
    ∑ x, ∑ j ∈ Finset.range n, (keptSet β x j).indicator (fun _ => (1 : ℝ)) ω with hKn
  set P : ℝ := (∑ x, (β x : ℝ)) + Fintype.card (Torus d N) with hP
  have hind : ∀ S : Set (TorusEnv d N), MeasurableSet S →
      Integrable (S.indicator fun _ => (1 : ℝ)) μ := fun S hS => (integrable_const 1).indicator hS
  have hJi : ∀ n, Integrable (Jn n) μ := fun n => integrable_finsetSum _ fun x _ =>
    integrable_finsetSum _ fun j _ => hind _ (measurableSet_made hM β x j)
  have hKi : ∀ n, Integrable (Kn n) μ := fun n => integrable_finsetSum _ fun x _ =>
    integrable_finsetSum _ fun j _ => hind _ (measurableSet_kept hM β x j)
  have hEK : ∀ n, ∫ ω, Kn n ω ∂μ = p * ∫ ω, Jn n ω ∂μ := by
    intro n
    simp only [hKn, hJn]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun j _ =>
        hind _ (measurableSet_kept hM β x j),
      integral_finsetSum _ fun x _ => integrable_finsetSum _ fun j _ =>
        hind _ (measurableSet_made hM β x j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun j _ => hind _ (measurableSet_kept hM β x j),
      integral_finsetSum _ fun j _ => hind _ (measurableSet_made hM β x j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ (measurableSet_kept hM β x j),
      integral_indicator_const _ (measurableSet_made hM β x j), smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, measureReal_def, measureReal_def, hμ,
      measure_kept hM hRead hlam hr hp0 hp1.le β x j, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp0]
  have hae : ∀ᵐ ω ∂μ, (∀ n, Jn n ω ≤ (torusJumps β ω : ℝ)) ∧ (∀ n, Jn n ω ≤ Kn n ω + P) ∧
      (∀ᶠ n in atTop, Jn n ω = (torusJumps β ω : ℝ) ∧ Kn n ω = (torusKept β ω : ℝ)) ∧
      (∀ n, |Kn n ω| ≤ (torusJumps β ω : ℝ)) := by
    filter_upwards [hLink d N lam α r p hOK' 1 le_rfl β, hSinks d N lam α r p hOK']
      with ω hL hS
    obtain ⟨m, hm⟩ : ∃ m, proc 1 β ω = (step 1 (torusMoves ω))^[m] (start ω.1 β) := by
      unfold proc final
      split_ifs
      exacts [⟨_, rfl⟩, ⟨0, rfl⟩]
    have hleg := (hLegal (Torus d N) 1 (torusMoves ω) ω.1 β m le_rfl hS).1
    rw [← hm] at hleg
    set l := (proc 1 β ω).log with hl
    set k : Torus d N → ℕ := fun x => l.count x with hk
    have hodo : ∀ x, odometer (fun _ => 1) (torusMoves ω) (initConf β ω.1) x = (k x : ℕ∞) :=
      hL.2.1
    set Q : Torus d N → ℕ → Prop := fun x j => torusMoves ω x j ≠ none with hQ
    set R : Torus d N → ℕ → Prop := fun x j => ∃ y, torusMoves ω x j = some (some y) with hR'
    have hRQ : ∀ x j, R x j → Q x j := fun x j ⟨y, hy⟩ => by simp [hQ, hy]
    have hJ : (torusJumps β ω : ℝ) = ∑ x, (((Finset.range (k x)).filter (Q x)).card : ℝ) := by
      simp only [torusJumps, hodo, ENat.toNat_natCast, departures, Nat.cast_sum, hQ]
    have hK : (torusKept β ω : ℝ) = ∑ x, (((Finset.range (k x)).filter (R x)).card : ℝ) := by
      simp only [torusKept, hodo, ENat.toNat_natCast, Nat.cast_sum, hR']
    have hJv : ∀ n, Jn n ω = ∑ x, (((Finset.range (min n (k x))).filter (Q x)).card : ℝ) := by
      intro n
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sum_below]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Set.indicator_apply, madeSet, Set.mem_ofPred_eq, hodo, Nat.cast_lt, hQ]
    have hKv : ∀ n, Kn n ω = ∑ x, (((Finset.range (min n (k x))).filter (R x)).card : ℝ) := by
      intro n
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sum_below]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Set.indicator_apply, keptSet, Set.mem_ofPred_eq, hodo, Nat.cast_lt, hR']
    have hcard : ∀ (S : ℕ → Prop) [DecidablePred S] (n m : ℕ),
        (((Finset.range (min n m)).filter S).card : ℝ) ≤ ((Finset.range m).filter S).card :=
      fun S _ n m => by
        exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.range_mono (min_le_right _ _)))
    have hJle : ∀ n, Jn n ω ≤ (torusJumps β ω : ℝ) := fun n => by
      rw [hJv, hJ]
      exact Finset.sum_le_sum fun x _ => hcard _ _ _
    have hbal : (torusJumps β ω : ℝ) ≤ P + (torusKept β ω : ℝ) := by
      have h := jumps_le hR β ω.1 (torusMoves ω) l hleg
      rw [hJ, hK, hP]
      exact_mod_cast h
    have hdisc : ∀ n, Jn n ω + (torusKept β ω : ℝ) ≤ Kn n ω + (torusJumps β ω : ℝ) := by
      intro n
      rw [hJv, hKv, hJ, hK, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      exact_mod_cast card_discarded_mono (Q x) (R x) (hRQ x) _ _ (min_le_right n (k x))
    refine ⟨hJle, fun n => by linarith [hdisc n], ?_, fun n => ?_⟩
    · refine eventually_atTop.2 ⟨∑ x, k x, fun n hn => ?_⟩
      have hmin : ∀ x, min n (k x) = k x := fun x => min_eq_right
        ((Finset.single_le_sum (fun y _ => Nat.zero_le (k y)) (Finset.mem_univ x)).trans hn)
      refine ⟨(hJv n).trans (Eq.trans ?_ hJ.symm), (hKv n).trans (Eq.trans ?_ hK.symm)⟩ <;>
        exact Finset.sum_congr rfl fun x _ => by rw [hmin x]
    · have h0 : 0 ≤ Kn n ω := by
        rw [hKv]
        exact Finset.sum_nonneg fun x _ => Nat.cast_nonneg _
      rw [abs_of_nonneg h0]
      refine le_trans ?_ (hJle n)
      rw [hJv, hKv]
      refine Finset.sum_le_sum fun x _ => ?_
      exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun j _ => hRQ x j)
  -- the mean of the truncated counts is bounded, since `p < 1`
  have hbound : ∀ n, ∫ ω, Jn n ω ∂μ ≤ P / (1 - p) := by
    intro n
    have h : ∫ ω, Jn n ω ∂μ ≤ ∫ ω, (Kn n ω + P) ∂μ :=
      integral_mono_ae (hJi n) ((hKi n).add (integrable_const P)) (hae.mono fun ω h => h.2.1 n)
    rw [integral_add (hKi n) (integrable_const P), hEK, integral_const, probReal_univ,
      one_smul] at h
    rw [le_div_iff₀ (by linarith [hp1])]
    linarith
  -- the limit `n → ∞`
  have hJ0 : ∀ n ω, 0 ≤ Jn n ω := fun n ω => Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hmono : ∀ ω, Monotone fun n => Jn n ω := fun ω n n' h => Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hJint : Integrable (fun ω => (torusJumps β ω : ℝ)) μ := by
    refine ⟨(measurable_torusJumps hM β).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => Nat.cast_nonneg _)).2 ?_⟩
    have h : ∫⁻ ω, ENNReal.ofReal (torusJumps β ω : ℝ) ∂μ
        ≤ ∫⁻ ω, ⨆ n, ENNReal.ofReal (Jn n ω) ∂μ := by
      refine lintegral_mono_ae (hae.mono fun ω h => ?_)
      obtain ⟨n, hn⟩ := h.2.2.1.exists
      rw [← hn.1]
      exact le_iSup (fun n => ENNReal.ofReal (Jn n ω)) n
    refine h.trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := P / (1 - p))))
    rw [lintegral_iSup' (fun n => (hJi n).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun ω n n' h => ENNReal.ofReal_le_ofReal (hmono ω h))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hJi n) (ae_of_all _ (hJ0 n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hlimJ : Tendsto (fun n => ∫ ω, Jn n ω ∂μ) atTop (𝓝 (∫ ω, (torusJumps β ω : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (hJi n).aestronglyMeasurable) hJint
      (fun n => hae.mono fun ω h => (Real.norm_of_nonneg (hJ0 n ω)).le.trans (h.1 n))
      (hae.mono fun ω h => tendsto_const_nhds.congr' (h.2.2.1.mono fun n hn => hn.1.symm))
  have hKt : ∀ᵐ ω ∂μ, Tendsto (fun n => Kn n ω) atTop (𝓝 (torusKept β ω : ℝ)) :=
    hae.mono fun ω h => tendsto_const_nhds.congr' (h.2.2.1.mono fun n hn => hn.2.symm)
  have hKle : ∀ᵐ ω ∂μ, ‖(torusKept β ω : ℝ)‖ ≤ (torusJumps β ω : ℝ) := by
    filter_upwards [hae] with ω h
    obtain ⟨n, hn⟩ := h.2.2.1.exists
    rw [Real.norm_eq_abs, ← hn.2]
    exact h.2.2.2 n
  have hKint : Integrable (fun ω => (torusKept β ω : ℝ)) μ :=
    hJint.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hKi n).aestronglyMeasurable) hKt) hKle
  have hlimK : Tendsto (fun n => ∫ ω, Kn n ω ∂μ) atTop (𝓝 (∫ ω, (torusKept β ω : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (hKi n).aestronglyMeasurable) hJint
      (fun n => hae.mono fun ω h => (Real.norm_eq_abs _).le.trans (h.2.2.2 n)) hKt
  refine ⟨hJint, hKint, tendsto_nhds_unique hlimK ?_⟩
  simp only [hEK]
  exact hlimJ.const_mul p

end Forest
end ArwLongrange
