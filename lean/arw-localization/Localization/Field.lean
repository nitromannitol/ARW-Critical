/-
The odometer as a random field: the data at distinct sites are independent, the odometer of a box
about `x` is a function of the data on that box, translations move the field, and the odometer of a
box is at most the odometer.
-/
import Localization.Pieces
import ArwDensity.OdoShift
import ArwDensity.OdoVMeas
import ArwDensity.StackProb
import ArwPoint.CapStab
import ArwPoint.StabCongr
import Spread.P4

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical Topology

namespace ArwLocalization

/-- The number of particles and the instructions at the site `y`. -/
def siteVar (d : ℕ) (y : Site d) (ω : Stacks d) : ℕ × (ℕ → Instr d) := (ω.1 y, ω.2 y)

/-- The law of the data at one site. -/
noncomputable def siteData (d : ℕ) (lam : ℝ) (p : ℝ≥0) : Measure (ℕ × (ℕ → Instr d)) :=
  (poissonMeasure p).prod (Measure.infinitePi fun _ : ℕ => instrLaw d lam)

lemma measurable_siteVar (d : ℕ) (y : Site d) : Measurable (siteVar d y) :=
  ((measurable_pi_apply y).comp measurable_fst).prodMk
    ((measurable_pi_apply y).comp measurable_snd)

lemma isProbabilityMeasure_stackMeasure {d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (p : ℝ≥0) : IsProbabilityMeasure (stackMeasure d lam p) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  unfold stackMeasure
  infer_instance

/-- The data at distinct sites are independent, each with the law `siteData`. -/
lemma iIndep_siteVar {d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (p : ℝ≥0) :
    iIndepFun (siteVar d) (stackMeasure d lam p) ∧
      ∀ y, (stackMeasure d lam p).map (siteVar d y) = siteData d lam p := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have := isProbabilityMeasure_stackMeasure hd hlam p
  have hmarg : ∀ y, (stackMeasure d lam p).map (siteVar d y) = siteData d lam p := by
    intro y
    have h := (measurePreserving_eval_infinitePi
      (fun _ : Site d => poissonMeasure p) y).prod (measurePreserving_eval_infinitePi
        (fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam) y)
    exact h.map_eq
  refine ⟨iIndepFun_iff_finset.2 fun s => ?_, hmarg⟩
  have hm : ∀ i : s, Measurable (s.restrict (siteVar d) i) := fun i => measurable_siteVar d i
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable]
  have h1 : (fun ω (i : s) => s.restrict (siteVar d) i ω)
      = (MeasurableEquiv.arrowProdEquivProdArrow ℕ (ℕ → Instr d) s).symm ∘
        Prod.map s.restrict s.restrict := rfl
  have h2 : (fun i : s => (stackMeasure d lam p).map (s.restrict (siteVar d) i))
      = fun _ => siteData d lam p := funext fun i => hmarg i
  have h3 := measurePreserving_arrowProdEquivProdArrow ℕ (ℕ → Instr d) s
    (fun _ => poissonMeasure p) (fun _ => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
  rw [h1, h2, ← Measure.map_map
    (MeasurableEquiv.arrowProdEquivProdArrow ℕ (ℕ → Instr d) s).symm.measurable
    ((Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s))]
  unfold stackMeasure
  rw [← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact (h3.symm _).map_eq

/-- Blocks of sites with disjoint supports are independent. -/
lemma iIndep_blocks {d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (p : ℝ≥0)
    {J S : Type} (f : J × S → Site d) (hf : Function.Injective f) :
    iIndepFun (fun (j : J) (ω : Stacks d) (w : S) => siteVar d (f (j, w)) ω)
      (stackMeasure d lam p) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have := isProbabilityMeasure_stackMeasure hd hlam p
  obtain ⟨hind, hmarg⟩ := iIndep_siteVar hd hlam p
  have hν : IsProbabilityMeasure (siteData d lam p) := by
    unfold siteData
    infer_instance
  have hlaw : ∀ {T : Type} (g : T → Site d), Function.Injective g →
      (stackMeasure d lam p).map (fun ω t => siteVar d (g t) ω)
        = Measure.infinitePi fun _ : T => siteData d lam p := by
    intro T g hg
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map fun t => measurable_siteVar d (g t)).1
      (hind.precomp hg)]
    simp only [hmarg]
  have hm : ∀ j : J, Measurable fun (ω : Stacks d) (w : S) => siteVar d (f (j, w)) ω :=
    fun j => Measurable.of_eval fun w => measurable_siteVar d _
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have h1 : (fun (ω : Stacks d) (j : J) (w : S) => siteVar d (f (j, w)) ω)
      = MeasurableEquiv.curry J S (ℕ × (ℕ → Instr d)) ∘
        fun ω q => siteVar d (f q) ω := rfl
  have h2 : (fun j : J => (stackMeasure d lam p).map fun ω w => siteVar d (f (j, w)) ω)
      = fun _ => Measure.infinitePi fun _ : S => siteData d lam p :=
    funext fun j => hlaw (fun w => f (j, w)) fun a b h => (Prod.ext_iff.1 (hf h)).2
  rw [h1, h2, ← Measure.map_map (MeasurableEquiv.curry J S (ℕ × (ℕ → Instr d))).measurable
    (Measurable.of_eval fun q => measurable_siteVar d _), hlaw f hf]
  exact Measure.infinitePi_map_curry (fun (_ : J) (_ : S) => siteData d lam p)

/-- The data on a box, completed by no particles and no jumps. -/
def extendData (d R : ℕ) (v : box d R → ℕ × (ℕ → Instr d)) : Stacks d :=
  (fun y => if h : y ∈ box d R then (v ⟨y, h⟩).1 else 0,
    fun y => if h : y ∈ box d R then (v ⟨y, h⟩).2 else fun _ => none)

/-- The odometer at the origin of the box of radius `R`, as a function of the data on the box. -/
noncomputable def boxFun (d R : ℕ) (v : box d R → ℕ × (ℕ → Instr d)) : ℝ :=
  ((ArwSpread.jumpsV d (box d R) (extendData d R v) 0).toNat : ℝ)

private lemma measurable_extendData (d R : ℕ) : Measurable (extendData d R) := by
  refine Measurable.prodMk (Measurable.of_eval fun y => ?_) (Measurable.of_eval fun y => ?_)
  · by_cases h : y ∈ box d R
    · simp only [dite_eq_left h]
      exact measurable_fst.comp (measurable_pi_apply _)
    · simp only [dite_eq_right h]
      exact measurable_const
  · by_cases h : y ∈ box d R
    · simp only [dite_eq_left h]
      exact measurable_snd.comp (measurable_pi_apply _)
    · simp only [dite_eq_right h]
      exact measurable_const

lemma measurable_boxFun (d R : ℕ) : Measurable (boxFun d R) := by
  have hj : Measurable fun ω : Stacks d => ArwSpread.jumpsV d (box d R) ω 0 := by
    have ho : Measurable fun ω : Stacks d => odoV d (box d R) ω 0 := odoVMeas_holds d _ _
    refine Measurable.ite (ho (measurableSet_singleton ⊤)) measurable_const ?_
    have h1 : Measurable fun q : Stacks d × ℕ => jumpsOut d q.1 0 q.2 :=
      measurable_from_prod_countable_left fun n =>
        (measurable_jumpsOut (fun _ => 0) 0 n).comp measurable_snd
    have h2 : Measurable fun ω : Stacks d => (odoV d (box d R) ω 0).toNat :=
      (Measurable.of_discrete (f := fun a : ℕ∞ => a.toNat)).comp ho
    exact (Measurable.of_discrete (f := fun n : ℕ => (n : ℕ∞))).comp
      (h1.comp (measurable_id.prodMk h2))
  exact (Measurable.of_discrete (f := fun a : ℕ∞ => ((a.toNat : ℕ) : ℝ))).comp
    (hj.comp (measurable_extendData d R))

/-- The odometer of the box about `x` is a function of the data on that box. -/
lemma uBox_eq_boxFun (d R : ℕ) (ω : Stacks d) (x : Site d) :
    uBox d R ω x = boxFun d R fun w => siteVar d ((w : Site d) + x) ω := by
  set ω' := extendData d R fun w => siteVar d ((w : Site d) + x) ω with hω'
  have h0 : (0 : Site d) ∈ box d R :=
    Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (by simp)
  have hshift : ArwDensity.shift d (-x) (ArwDensity.shift d x (box d R)) = box d R := by
    ext w
    simp [ArwDensity.shift, Finset.mem_map_equiv]
  have h1 := ArwSpread.ShiftCov_holds.1 d (ArwDensity.shift d x (box d R)) ω x 0
  rw [hshift, zero_add] at h1
  have hagree : ∀ y ∈ box d R, (shiftStacks x ω).1 y = ω'.1 y ∧
      (shiftStacks x ω).2 y = ω'.2 y := by
    intro y hy
    simp only [hω', extendData, dite_eq_left hy]
    exact ⟨rfl, rfl⟩
  have ho := odoV_congr_on (box d R) (shiftStacks x ω) ω' hagree 0
  have h2 : ArwSpread.jumpsV d (box d R) (shiftStacks x ω) 0
      = ArwSpread.jumpsV d (box d R) ω' 0 := by
    unfold ArwSpread.jumpsV
    rw [ho]
    simp only [jumpsOut, (hagree 0 h0).2]
  unfold uBox boxFun
  rw [← h1, h2]

/-- The odometer at `x` is the odometer at the origin of the translated data. -/
lemma uInf_shift (d : ℕ) (ω : Stacks d) (z x : Site d) :
    uInf d (shiftStacks z ω) x = uInf d ω (x + z) := by
  have h : ArwSpread.jumpsInf d (shiftStacks z ω) x = ArwSpread.jumpsInf d ω (x + z) := by
    unfold ArwSpread.jumpsInf
    rw [odoShift_holds d z ω x]
    rfl
  unfold uInf
  rw [h]

lemma measurePreserving_shift {d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (p : ℝ≥0)
    (z : Site d) :
    MeasurePreserving (shiftStacks z) (stackMeasure d lam p) (stackMeasure d lam p) :=
  ArwSpread.ShiftCov_holds.2 d lam p z hd hlam

lemma uInf_nonneg (d : ℕ) (ω : Stacks d) (x : Site d) : 0 ≤ uInf d ω x := Nat.cast_nonneg _

lemma uBox_nonneg (d R : ℕ) (ω : Stacks d) (x : Site d) : 0 ≤ uBox d R ω x := Nat.cast_nonneg _

/-- The odometer of a box is at most the odometer, where the latter is finite. -/
lemma uBox_le_uInf (d R : ℕ) (ω : Stacks d) (x : Site d) (h : ArwSpread.jumpsInf d ω x ≠ ⊤) :
    uBox d R ω x ≤ uInf d ω x := by
  have htop : odometer d ω x ≠ ⊤ := fun ht => h (ite_eq_left ht)
  have hle : odoV d (ArwDensity.shift d x (box d R)) ω x ≤ odometer d ω x :=
    le_iSup (fun V => odoV d V ω x) _
  have htop' : odoV d (ArwDensity.shift d x (box d R)) ω x ≠ ⊤ :=
    ne_top_of_le_ne_top htop hle
  unfold uBox uInf ArwSpread.jumpsV ArwSpread.jumpsInf
  rw [ite_eq_right htop, ite_eq_right htop']
  simp only [ENat.toNat_natCast]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_mono (ENat.toNat_le_toNat hle htop)))

lemma memLp_uBox {d : ℕ} {lam : ℝ} {p : ℝ≥0} {β : ℝ}
    (h : LocalBound d lam p β) (R : ℕ) (x : Site d) :
    MemLp (fun ω => uBox d R ω x) 4 (stackMeasure d lam p) := by
  have hmeas : Measurable fun ω : Stacks d => uBox d R ω x := by
    simp only [uBox_eq_boxFun]
    exact (measurable_boxFun d R).comp
      (Measurable.of_eval fun w => measurable_siteVar d _)
  refine (h.memLp4 x).mono hmeas.aestronglyMeasurable ?_
  filter_upwards [h.finite] with ω hω
  rw [Real.norm_of_nonneg (uBox_nonneg d R ω x), Real.norm_of_nonneg (uInf_nonneg d ω x)]
  exact uBox_le_uInf d R ω x (hω x)

lemma measurable_uInf (d : ℕ) (x : Site d) : Measurable fun ω : Stacks d => uInf d ω x := by
  have hodo : Measurable fun ω : Stacks d => odometer d ω x := by
    have hle : ∀ a : ℕ∞, MeasurableSet {ω : Stacks d | odometer d ω x ≤ a} := by
      intro a
      simp only [odometer, iSup_le_iff, Set.ofPred_forall]
      exact MeasurableSet.iInter fun V =>
        odoVMeas_holds d V x (MeasurableSet.of_discrete (s := Set.Iic a))
    refine measurable_to_countable' fun c => ?_
    have e : (fun ω : Stacks d => odometer d ω x) ⁻¹' {c} =
        {ω | odometer d ω x ≤ c} \ ⋃ (b : ℕ∞) (_ : b < c), {ω | odometer d ω x ≤ b} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_iUnion, not_exists]
      exact ⟨fun h => ⟨h.le, fun b hb hb' => absurd (h ▸ hb') (not_le.2 hb)⟩,
        fun h => le_antisymm h.1 (not_lt.1 fun hc => h.2 _ hc le_rfl)⟩
    rw [e]
    exact (hle c).diff (MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => hle b)
  have hj : Measurable fun ω : Stacks d => ArwSpread.jumpsInf d ω x := by
    refine Measurable.ite (hodo (measurableSet_singleton ⊤)) measurable_const ?_
    have h1 : Measurable fun q : Stacks d × ℕ => jumpsOut d q.1 x q.2 :=
      measurable_from_prod_countable_left fun n =>
        (measurable_jumpsOut (fun _ => 0) x n).comp measurable_snd
    have h2 : Measurable fun ω : Stacks d => (odometer d ω x).toNat :=
      (Measurable.of_discrete (f := fun a : ℕ∞ => a.toNat)).comp hodo
    exact (Measurable.of_discrete (f := fun n : ℕ => (n : ℕ∞))).comp
      (h1.comp (measurable_id.prodMk h2))
  exact (Measurable.of_discrete (f := fun a : ℕ∞ => ((a.toNat : ℕ) : ℝ))).comp hj

/-- The covariance of the odometer at two sites depends only on their difference. -/
lemma cov_uInf_eq_covU {d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (p : ℝ≥0)
    (x y : Site d) :
    cov[fun ω => uInf d ω x, fun ω => uInf d ω y; stackMeasure d lam p]
      = covU d lam p 0 (y - x) := by
  have hT := measurePreserving_shift hd hlam p x
  have h := covariance_map_fun (μ := stackMeasure d lam p) (Z := shiftStacks x)
    (X := fun ω => uInf d ω 0) (Y := fun ω => uInf d ω (y - x))
    (measurable_uInf d 0).aestronglyMeasurable (measurable_uInf d (y - x)).aestronglyMeasurable
    hT.measurable.aemeasurable
  rw [hT.map_eq] at h
  unfold covU
  rw [h]
  simp only [uInf_shift, zero_add, sub_add_cancel]

/-- All moments of the odometer are the same at every site. -/
lemma integral_uInf_pow {d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (p : ℝ≥0)
    (x : Site d) (n : ℕ) :
    ∫ ω, uInf d ω x ^ n ∂stackMeasure d lam p = ∫ ω, uInf d ω 0 ^ n ∂stackMeasure d lam p := by
  have hT := measurePreserving_shift hd hlam p x
  have h := integral_map (μ := stackMeasure d lam p) hT.measurable.aemeasurable
    (f := fun ω => uInf d ω 0 ^ n) ((measurable_uInf d 0).pow_const n).aestronglyMeasurable
  rw [hT.map_eq] at h
  rw [h]
  simp only [uInf_shift, zero_add]

lemma variance_sum_uInf {d : ℕ} {lam : ℝ} {p : ℝ≥0} {β : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (h : LocalBound d lam p β) (A : Finset (Site d)) :
    variance (fun ω => ∑ x ∈ A, uInf d ω x) (stackMeasure d lam p)
      = ∑ x ∈ A, ∑ y ∈ A, covU d lam p 0 (y - x) := by
  have := isProbabilityMeasure_stackMeasure hd hlam p
  rw [variance_fun_sum' fun x _ => (h.memLp4 x).mono_exponent (by norm_num)]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    cov_uInf_eq_covU hd hlam p x y

end ArwLocalization
