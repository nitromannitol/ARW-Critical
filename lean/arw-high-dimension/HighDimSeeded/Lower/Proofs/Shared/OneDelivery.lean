/-
One delivery on fresh stacks. A toppling which starts with one or two active particles has the law
of one draw of the release tree, and the instructions and coins which it leaves are fresh again.
-/
import HighDimSeeded.Lower.Cuts.Redirect
import HighDimSeeded.Lower.Proofs.Shared.ReleaseFib
import ArwPoint.CapStab

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## One draw -/

/-- The law of one direction. -/
noncomputable def dirLaw (d : ℕ) : Measure (Fin d × Bool) :=
  ((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e

/-- The law of one draw; `treeLaw d lam p` is the product of its copies over the addresses. -/
noncomputable def drawLaw (d : ℕ) (lam p : ℝ) : Measure (TreeDatum d) :=
  (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => (dirLaw d).prod (coin01 p))

/-- The new value of the toppled site: a held site keeps one active particle. -/
noncomputable def drawVal (H : Set (Torus d n)) (y : Torus d n) (D : TreeDatum d) : Option ℕ := by
  classical
  exact if y ∈ H then some 1 else if D.1 then none else some 0

/-- The number of jumps of a toppling which starts with `k` active particles. -/
noncomputable def drawNum (H : Set (Torus d n)) (y : Torus d n) (D : TreeDatum d) (k : ℕ) : ℕ := by
  classical
  exact if y ∈ H then k - 1 else k - (if D.1 then 1 else 0)

/-- The sites to which the retained ones of the first `m` jumps of the draw `D` at `y` go. -/
def drawJumps (y : Torus d n) (D : TreeDatum d) (m : ℕ) : List (Torus d n) :=
  ((List.finRange 2).filter fun i => decide (i.val < m) && (D.2 i).2).map
    fun i => tstep y (D.2 i).1

lemma drawJumps_eq (y : Torus d n) (w : List (Fin 2)) (D : TreeDatum d) (m : ℕ) :
    drawJumps y D m = (treeKids y w D m).map Prod.fst := by
  simp [drawJumps, treeKids, List.map_map, Function.comp_def]

/-! ## The laws -/

lemma prob_coin {q : ℝ} (h : q ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (coin q) := by
  constructor
  rw [coin, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add h.1 (sub_nonneg.2 h.2)]
  norm_num

lemma prob_dirLaw (hd : 0 < d) : IsProbabilityMeasure (dirLaw d) := by
  constructor
  rw [dirLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [mul_comm d 2]
  exact ENNReal.inv_mul_cancel (by simp; omega) (ENNReal.natCast_ne_top _)

lemma prob_lawT {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (lawT d n lam r p) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have := prob_coin hr
  unfold lawT lawKV
  infer_instance

lemma lintegral_coin (q : ℝ) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂coin q = ENNReal.ofReal q * f true + ENNReal.ofReal (1 - q) * f false := by
  rw [coin, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

lemma lintegral_dirLaw (f : Fin d × Bool → ℝ≥0∞) :
    ∫⁻ e, f e ∂dirLaw d = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ * ∑ e, f e := by
  rw [dirLaw, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  simp only [lintegral_dirac]

/-- An instruction is a sleep with probability `s`, otherwise a uniform direction. -/
lemma lintegral_instr (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) (f : Instr d → ℝ≥0∞) :
    ∫⁻ a, f a ∂instrLaw d lam = ENNReal.ofReal (sOf lam) * f none
      + ENNReal.ofReal (1 - sOf lam) * ∫⁻ e, f (some e) ∂dirLaw d := by
  have hw : ENNReal.ofReal (1 / ((1 + lam) * (2 * d)))
      = ENNReal.ofReal (1 - sOf lam) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
    have h1 : (0 : ℝ) < 1 + lam := by linarith
    have h2 : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * d)
    have h3 : 1 - sOf lam = 1 / (1 + lam) := by
      unfold sOf
      rw [eq_div_iff h1.ne', sub_mul, one_mul, div_mul_cancel₀ _ h1.ne']
      ring
    rw [h3, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos h2,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    rw [one_div, one_div, mul_inv]
  rw [instrLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [lintegral_dirLaw, ← mul_assoc (ENNReal.ofReal (1 - sOf lam)), ← hw, Finset.mul_sum]
  rfl

lemma lintegral_fin_two {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → X → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ f : Fin 2 → X, F (f 0) (f 1) ∂Measure.pi (fun _ => μ) = ∫⁻ x, ∫⁻ x', F x x' ∂μ ∂μ := by
  have h := measurePreserving_finTwoArrow μ
  rw [lintegral_lintegral hF.aemeasurable]
  exact h.lintegral_comp hF

/-! ## Measurability -/

lemma measurable_bind' {K A B : Type*} [MeasurableSpace K] [MeasurableSpace B] [Countable A]
    {f : K → A} (hf : ∀ a, MeasurableSet {κ | f κ = a}) {g : A → K → B}
    (hg : ∀ a, Measurable (g a)) : Measurable fun κ => g (f κ) κ := by
  intro s hs
  have e : (fun κ => g (f κ) κ) ⁻¹' s = ⋃ a, {κ | f κ = a} ∩ g a ⁻¹' s := by
    ext κ
    simp
  rw [e]
  exact .iUnion fun a => (hf a).inter (hg a hs)

lemma measurable_shiftK (m : Torus d n → ℕ) :
    Measurable fun κ : KEnvV (Torus d n) d => shiftK κ m := by
  unfold shiftK
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun i =>
      (measurable_pi_apply _).comp ((measurable_pi_apply x).comp
        (measurable_snd.comp measurable_fst))
  · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun i =>
      (measurable_pi_apply _).comp ((measurable_pi_apply x).comp measurable_snd)

lemma measurable_insOf : Measurable (insOf : KEnvV (Torus d n) d → Ins d n) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

lemma measurable_envOf : Measurable (envOf : Ins d n → KEnvV (Torus d n) d) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

/-- What a toppling leaves is measurable in the environment. -/
lemma measurable_out (H : Set (Torus d n)) (y : Torus d n) (st : Conf (Torus d n))
    (g : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) (hg : ∀ c l, Measurable (g c l)) :
    Measurable fun κ : KEnvV (Torus d n) d =>
      g (localW tstep κ H y (st, fun _ => 0)).1.1 (localW tstep κ H y (st, fun _ => 0)).2
        (shiftK κ (localW tstep κ H y (st, fun _ => 0)).1.2) :=
  measurable_bind' (f := fun κ => localW tstep κ H y (st, fun _ => 0))
    (measurableSet_localW tstep H y (st, fun _ => 0))
    (g := fun q κ => g q.1.1 q.2 (shiftK κ q.1.2))
    fun _ => (hg _ _).comp (measurable_shiftK _)

/-! ## The first instruction -/

/-- The first instruction and coin at `y` are independent of what comes after them. -/
lemma firstInstr (hF : FixedFreshStmt) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) (y : Torus d n)
    (G : Instr d → Bool → Ins d n → ℝ≥0∞) (hG : ∀ a c, Measurable (G a c)) :
    ∫⁻ κ, G (κ.1.2 y 0) (κ.2 y 0) (shiftK κ (Pi.single y 1)) ∂lawT d n lam r p
      = ∫⁻ a, ∫⁻ c, ∫⁻ κ, G a c (insOf κ) ∂lawT d n lam r p ∂coin01 p ∂instrLaw d lam := by
  classical
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have := prob_coin hr
  set A : Instr d × Bool → Set (KEnvV (Torus d n) d) :=
    fun z => {κ | κ.1.2 y 0 = z.1 ∧ κ.2 y 0 = z.2} with hAdef
  have hi : Measurable fun κ : KEnvV (Torus d n) d => κ.1.2 y 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply y).comp
      (measurable_snd.comp measurable_fst))
  have hc : Measurable fun κ : KEnvV (Torus d n) d => κ.2 y 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply y).comp measurable_snd)
  have hA : ∀ z, MeasurableSet (A z) := fun z =>
    (hi (MeasurableSet.of_discrete (s := {z.1}))).inter (hc (measurableSet_singleton z.2))
  have hmass : ∀ z, lawT d n lam r p (A z) = instrLaw d lam {z.1} * coin01 p {z.2} := by
    intro z
    have e : A z = ((Set.univ : Set (Torus d n → Bool))
          ×ˢ {ω : Torus d n → ℕ → Instr d | ω y 0 = z.1})
          ×ˢ {χ : Torus d n → ℕ → Bool | χ y 0 = z.2} := by
      ext κ
      simp [hAdef]
    have h1 : (Measure.infinitePi fun _ : Torus d n =>
          Measure.infinitePi fun _ : ℕ => instrLaw d lam) {ω | ω y 0 = z.1}
        = instrLaw d lam {z.1} := by
      have a := measurePreserving_eval_infinitePi
        (fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => instrLaw d lam) y
      have b := measurePreserving_eval_infinitePi (fun _ : ℕ => instrLaw d lam) 0
      exact (b.comp a).measure_preimage
        (MeasurableSet.of_discrete (s := {z.1})).nullMeasurableSet
    have h2 : (Measure.infinitePi fun _ : Torus d n =>
          Measure.infinitePi fun _ : ℕ => coin01 p) {χ | χ y 0 = z.2} = coin01 p {z.2} := by
      have a := measurePreserving_eval_infinitePi
        (fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => coin01 p) y
      have b := measurePreserving_eval_infinitePi (fun _ : ℕ => coin01 p) 0
      exact (b.comp a).measure_preimage (measurableSet_singleton z.2).nullMeasurableSet
    rw [e]
    unfold lawT lawKV
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, h1, h2]
  have hpart : ∀ z, ∫⁻ κ in A z, G z.1 z.2 (shiftK κ (Pi.single y 1)) ∂lawT d n lam r p
      = lawT d n lam r p (A z) * ∫⁻ κ, G z.1 z.2 (insOf κ) ∂lawT d n lam r p := by
    intro z
    refine hF d n lam r p hd hlam hr hp (Pi.single y 1) (A z) (hA z) ?_ (G z.1 z.2) (hG _ _)
    intro κ κ' _ hag hκ
    have h := hag y 0 (by simp)
    exact ⟨h.1.trans hκ.1, h.2.trans hκ.2⟩
  have hsum : ∀ κ : KEnvV (Torus d n) d,
      G (κ.1.2 y 0) (κ.2 y 0) (shiftK κ (Pi.single y 1))
        = ∑ z, (A z).indicator (fun κ => G z.1 z.2 (shiftK κ (Pi.single y 1))) κ := by
    intro κ
    rw [Finset.sum_eq_single (κ.1.2 y 0, κ.2 y 0)]
    · rw [Set.indicator_of_mem (show κ ∈ A (κ.1.2 y 0, κ.2 y 0) from ⟨rfl, rfl⟩)]
    · intro z _ hz
      refine Set.indicator_of_notMem (fun h => hz ?_) _
      exact Prod.ext h.1.symm h.2.symm
    · simp
  have hm : ∀ z ∈ (Finset.univ : Finset (Instr d × Bool)),
      Measurable ((A z).indicator fun κ => G z.1 z.2 (shiftK κ (Pi.single y 1))) :=
    fun z _ => Measurable.indicator (f := fun κ => G z.1 z.2 (shiftK κ (Pi.single y 1)))
      ((hG z.1 z.2).comp (measurable_shiftK _)) (hA z)
  rw [lintegral_congr hsum, lintegral_finsetSum _ hm]
  simp only [lintegral_indicator (hA _), hpart, hmass]
  rw [lintegral_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-! ## The toppling, one instruction at a time -/

/-- The configuration after `y` has used the instruction `a`. -/
def stepConf (st : Conf (Torus d n)) (y : Torus d n) : Instr d → Conf (Torus d n)
  | none => attempt st y
  | some _ => leave st y

/-- The retained jump of the instruction `a` with coin `c`. -/
def stepJump (y : Torus d n) : Instr d → Bool → List (Torus d n)
  | none, _ => []
  | some e, c => if c then [tstep y e] else []

lemma emit_shift (κ : KEnvV (Torus d n) d) (m : Torus d n → ℕ) (y : Torus d n)
    (l₀ : List (Torus d n)) :
    Function.Semiconj
      (fun q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) =>
        ((q.1.1, m + q.1.2), l₀ ++ q.2))
      (emitW tstep (envOf (shiftK κ m)) y) (emitW tstep κ y) := by
  rintro ⟨⟨c, k⟩, l⟩
  have hk : Function.update (m + k) y ((m + k) y + 1)
      = m + Function.update k y (k y + 1) := by
    funext x
    by_cases h : x = y
    · subst h
      simp [Function.update_self, add_assoc]
    · simp [Function.update_of_ne h]
  have hi : (envOf (shiftK κ m)).1.2 y (k y) = κ.1.2 y ((m + k) y) := rfl
  have hj : (envOf (shiftK κ m)).2 y (k y) = κ.2 y ((m + k) y) := rfl
  unfold emitW
  simp only [hi, hj, hk]
  cases κ.1.2 y ((m + k) y) with
  | none => rfl
  | some e =>
    by_cases h : κ.2 y (m y + k y) = true <;> simp [Pi.add_apply, h]

lemma emit_first (κ : KEnvV (Torus d n) d) (y : Torus d n) (st : Conf (Torus d n)) :
    emitW tstep κ y ((st, fun _ => 0), [])
      = ((stepConf st y (κ.1.2 y 0), Pi.single y 1),
          stepJump y (κ.1.2 y 0) (κ.2 y 0)) := by
  have h1 : Function.update (fun _ : Torus d n => 0) y (0 + 1) = Pi.single y 1 := rfl
  unfold emitW
  simp only [h1]
  cases κ.1.2 y 0 with
  | none => rfl
  | some e =>
    by_cases h : κ.2 y 0 = true
    · simp [h, stepConf, stepJump]
    · simp [h, stepConf, stepJump]

/-- The toppling stops. -/
def Stops (κ : KEnvV (Torus d n) d) (H : Set (Torus d n)) (y : Torus d n)
    (st : Conf (Torus d n)) : Prop :=
  ∃ m, actives (((emitW tstep κ y)^[m] ((st, fun _ => 0), [])).1.1 y) ≤ keepsW H y

lemma iter_first (κ : KEnvV (Torus d n) d) (y : Torus d n) (st : Conf (Torus d n)) (K : ℕ) :
    (emitW tstep κ y)^[K + 1] ((st, fun _ => 0), [])
      = (fun q => ((q.1.1, Pi.single y 1 + q.1.2), stepJump y (κ.1.2 y 0) (κ.2 y 0) ++ q.2))
          ((emitW tstep (envOf (shiftK κ (Pi.single y 1))) y)^[K]
            ((stepConf st y (κ.1.2 y 0), fun _ => 0), [])) := by
  have h := (emit_shift κ (Pi.single y 1) y
    (stepJump y (κ.1.2 y 0) (κ.2 y 0))).iterate_right K
    ((stepConf st y (κ.1.2 y 0), fun _ => 0), [])
  rw [Function.iterate_succ_apply, emit_first]
  refine Eq.trans ?_ h.symm
  congr 1
  refine Prod.ext (Prod.ext rfl ?_) (List.append_nil _).symm
  funext x
  simp

lemma stops_of_next {κ : KEnvV (Torus d n) d} {H : Set (Torus d n)} {y : Torus d n}
    {st : Conf (Torus d n)}
    (h : Stops (envOf (shiftK κ (Pi.single y 1))) H y (stepConf st y (κ.1.2 y 0))) :
    Stops κ H y st := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m + 1, ?_⟩
  rw [iter_first]
  exact hm

lemma manyJumps_shift {κ : KEnvV (Torus d n) d} (h : ManyJumps (insOf κ)) (m : Torus d n → ℕ) :
    ManyJumps (insOf (envOf (shiftK κ m))) := by
  intro x N
  obtain ⟨k, hk, hj⟩ := h x (m x + N)
  refine ⟨k - m x, by omega, ?_⟩
  have e : m x + (k - m x) = k := by omega
  show κ.1.2 x (m x + (k - m x)) ≠ none
  rw [e]
  exact hj

lemma stops_of_manyJumps (H : Set (Torus d n)) (y : Torus d n) :
    ∀ (a N : ℕ) (κ : KEnvV (Torus d n) d) (st : Conf (Torus d n)), actives (st y) = a →
      κ.1.2 y N ≠ none → ManyJumps (insOf κ) → Stops κ H y st := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
      intro κ st ha hN hM
      by_cases hs : actives (st y) ≤ keepsW H y
      · exact ⟨0, hs⟩
      refine stops_of_next ?_
      have hM' := manyJumps_shift hM (Pi.single y 1)
      have hpos : 0 < a := by omega
      cases h0 : κ.1.2 y 0 with
      | some e =>
        obtain ⟨N', _, hN'⟩ := hM' y 0
        refine iha (a - 1) (by omega) N' _ _ ?_ hN' hM'
        simp [stepConf, leave, actives, ← ha]
      | none =>
        have hN0 : N ≠ 0 := by
          rintro rfl
          exact hN h0
        obtain ⟨j, hj⟩ : ∃ j, st y = some j := by
          cases h : st y with
          | none => simp [h, actives] at ha; omega
          | some j => exact ⟨j, rfl⟩
        have haj : j = a := by simpa [hj, actives] using ha
        by_cases h1 : j = 1
        · refine ⟨0, ?_⟩
          have : stepConf st y none y = none := by
            simp [stepConf, attempt, hj, h1, sleepTry]
          simp [this, actives]
        · have hst : stepConf st y none = st := by
            have : sleepTry (st y) = st y := by
              rw [hj]
              match j, h1 with
              | 0, _ => rfl
              | (k + 2), _ => rfl
            simp [stepConf, attempt, this]
          rw [hst]
          refine ihN (N - 1) (by omega) _ _ ha ?_ hM'
          show κ.1.2 y (Pi.single (M := fun _ : Torus d n => ℕ) y 1 y + (N - 1)) ≠ none
          rw [Pi.single_eq_same, show 1 + (N - 1) = N by omega]
          exact hN

/-- A toppling which has something to do uses one instruction and goes on. -/
lemma localW_first {κ : KEnvV (Torus d n) d} {H : Set (Torus d n)} {y : Torus d n}
    {st : Conf (Torus d n)} (hs : ¬ actives (st y) ≤ keepsW H y)
    (ht : Stops (envOf (shiftK κ (Pi.single y 1))) H y (stepConf st y (κ.1.2 y 0))) :
    localW tstep κ H y (st, fun _ => 0)
      = (fun q => ((q.1.1, Pi.single y 1 + q.1.2), stepJump y (κ.1.2 y 0) (κ.2 y 0) ++ q.2))
          (localW tstep (envOf (shiftK κ (Pi.single y 1))) H y
            (stepConf st y (κ.1.2 y 0), fun _ => 0)) := by
  obtain ⟨K, h1, h2, h3⟩ := localW_spec tstep (envOf (shiftK κ (Pi.single y 1))) H y
    (stepConf st y (κ.1.2 y 0), fun _ => 0) ht
  rw [h3, ← iter_first]
  refine localW_eq tstep κ H y _ (K + 1) ?_ fun k hk => ?_
  · rw [iter_first]
    exact h1
  · cases k with
    | zero => exact hs
    | succ k =>
      rw [iter_first]
      exact h2 k (by omega)

lemma localW_stopped (κ : KEnvV (Torus d n) d) {H : Set (Torus d n)} {y : Torus d n}
    {st : Conf (Torus d n)} (hs : actives (st y) ≤ keepsW H y) :
    localW tstep κ H y (st, fun _ => 0) = ((st, fun _ => 0), []) :=
  localW_eq tstep κ H y _ 0 hs fun k hk => absurd hk (Nat.not_lt_zero k)

/-! ## The law -/

/-- The expectation of `g` of what the toppling of `y` leaves. -/
noncomputable def topE (lam r p : ℝ) (H : Set (Torus d n)) (y : Torus d n) (st : Conf (Torus d n))
    (g : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ κ, g (localW tstep κ H y (st, fun _ => 0)).1.1 (localW tstep κ H y (st, fun _ => 0)).2
    (shiftK κ (localW tstep κ H y (st, fun _ => 0)).1.2) ∂lawT d n lam r p

/-- The expectation of `g` on unused stacks. -/
noncomputable def freshE (lam r p : ℝ)
    (g : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) (c : Conf (Torus d n))
    (l : List (Torus d n)) : ℝ≥0∞ :=
  ∫⁻ κ, g c l (insOf κ) ∂lawT d n lam r p

lemma topE_stopped (lam r p : ℝ) {H : Set (Torus d n)} {y : Torus d n} {st : Conf (Torus d n)}
    (hs : actives (st y) ≤ keepsW H y)
    (g : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) :
    topE lam r p H y st g = freshE lam r p g st [] := by
  refine lintegral_congr fun κ => ?_
  rw [localW_stopped κ hs]
  have : shiftK κ (fun _ => 0) = insOf κ := by
    unfold shiftK insOf
    simp
  rw [this]

section
variable {lam r p : ℝ} (hF : FixedFreshStmt) (hL : RunLocalStmt) (hd : 0 < d) (hlam : 0 < lam)
  (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
include hF hL hd hlam hr hp

lemma topE_first {H : Set (Torus d n)} {y : Torus d n} {st : Conf (Torus d n)}
    (hs : ¬ actives (st y) ≤ keepsW H y)
    (g : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) (hg : ∀ c l, Measurable (g c l)) :
    topE lam r p H y st g
      = ∫⁻ a, ∫⁻ c, topE lam r p H y (stepConf st y a)
          (fun c' l i => g c' (stepJump y a c ++ l) i) ∂coin01 p ∂instrLaw d lam := by
  set G : Instr d → Bool → Ins d n → ℝ≥0∞ := fun a c i =>
    g (localW tstep (envOf i) H y (stepConf st y a, fun _ => 0)).1.1
      (stepJump y a c ++ (localW tstep (envOf i) H y (stepConf st y a, fun _ => 0)).2)
      (shiftK (envOf i) (localW tstep (envOf i) H y (stepConf st y a, fun _ => 0)).1.2)
    with hGdef
  have hG : ∀ a c, Measurable (G a c) := fun a c =>
    (measurable_out H y (stepConf st y a) (fun c' l i => g c' (stepJump y a c ++ l) i)
      fun c' l => hg _ _).comp measurable_envOf
  have hae : ∀ᵐ κ ∂lawT d n lam r p,
      g (localW tstep κ H y (st, fun _ => 0)).1.1 (localW tstep κ H y (st, fun _ => 0)).2
          (shiftK κ (localW tstep κ H y (st, fun _ => 0)).1.2)
        = G (κ.1.2 y 0) (κ.2 y 0) (shiftK κ (Pi.single y 1)) := by
    filter_upwards [(hL d n).1 lam r p hd hlam hr hp] with κ hκ
    have hκ' := manyJumps_shift hκ (Pi.single y 1)
    obtain ⟨N, _, hN⟩ := hκ' y 0
    have ht := stops_of_manyJumps H y _ N _ (stepConf st y (κ.1.2 y 0)) rfl hN hκ'
    rw [localW_first hs ht]
    have e : ∀ m : Torus d n → ℕ,
        shiftK κ (Pi.single y 1 + m) = shiftK (envOf (shiftK κ (Pi.single y 1))) m := by
      intro m
      refine Prod.ext (funext fun x => funext fun i => ?_) (funext fun x => funext fun i => ?_)
      · show κ.1.2 x ((Pi.single (M := fun _ : Torus d n => ℕ) y 1 + m) x + i)
          = κ.1.2 x (Pi.single (M := fun _ : Torus d n => ℕ) y 1 x + (m x + i))
        rw [Pi.add_apply, add_assoc]
      · show κ.2 x ((Pi.single (M := fun _ : Torus d n => ℕ) y 1 + m) x + i)
          = κ.2 x (Pi.single (M := fun _ : Torus d n => ℕ) y 1 x + (m x + i))
        rw [Pi.add_apply, add_assoc]
    simp only [hGdef, e]
  unfold topE
  rw [lintegral_congr_ae hae, firstInstr hF hd hlam hr hp y G hG]
  rfl

/-- One active particle: it falls asleep or jumps. -/
lemma topE_one {H : Set (Torus d n)} {y : Torus d n} (hy : y ∉ H) {st : Conf (Torus d n)}
    (hst : st y = some 1)
    (g : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) (hg : ∀ c l, Measurable (g c l)) :
    topE lam r p H y st g
      = ENNReal.ofReal (sOf lam) * freshE lam r p g (Function.update st y none) []
        + ENNReal.ofReal (1 - sOf lam) * ∫⁻ x, freshE lam r p g (Function.update st y (some 0))
            (stepJump y (some x.1) x.2) ∂(dirLaw d).prod (coin01 p) := by
  have := prob_dirLaw hd
  have hk : keepsW H y = 0 := by simp [keepsW, hy]
  have hs : ¬ actives (st y) ≤ keepsW H y := by simp [hst, hk, actives]
  rw [topE_first hF hL hd hlam hr hp hs g hg, lintegral_instr hd hlam,
    lintegral_prod _ (measurable_of_finite _).aemeasurable]
  have h0 : stepConf st y none = Function.update st y none := by
    simp [stepConf, attempt, hst, sleepTry]
  have h1 : ∀ e, stepConf st y (some e) = Function.update st y (some 0) := by
    intro e
    simp [stepConf, leave, hst, actives]
  congr 2
  · have : ∀ c : Bool, topE lam r p H y (stepConf st y none)
        (fun c' l i => g c' (stepJump y none c ++ l) i)
          = freshE lam r p g (Function.update st y none) [] := by
      intro c
      rw [h0, topE_stopped lam r p (by simp [actives])]
      rfl
    simp only [this, lintegral_const, measure_univ, mul_one]
  · refine lintegral_congr fun e => lintegral_congr fun c => ?_
    rw [h1, topE_stopped lam r p (by simp [actives])]
    simp [freshE]

/-- Two active particles: the sleep instructions do nothing, and the first jump comes. -/
lemma topE_two_bdd {H : Set (Torus d n)} {y : Torus d n} {st : Conf (Torus d n)}
    (hst : st y = some 2)
    (g : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) (hg : ∀ c l, Measurable (g c l))
    (M : ℕ) (hM : ∀ c l i, g c l i ≤ M) :
    topE lam r p H y st g
      = ∫⁻ x, topE lam r p H y (Function.update st y (some 1))
          (fun c' l i => g c' (stepJump y (some x.1) x.2 ++ l) i) ∂(dirLaw d).prod (coin01 p) := by
  have := prob_dirLaw hd
  have := prob_lawT (n := n) (p := p) hd hlam hr
  have hk : keepsW H y ≤ 1 := by
    unfold keepsW
    split_ifs <;> omega
  have hs : ¬ actives (st y) ≤ keepsW H y := by
    simp [hst, actives]
    omega
  have h0 : stepConf st y none = st := by
    have : sleepTry (st y) = st y := by rw [hst]; rfl
    simp [stepConf, attempt, this]
  have h1 : ∀ e, stepConf st y (some e) = Function.update st y (some 1) := by
    intro e
    simp [stepConf, leave, hst, actives]
  have hfin : topE lam r p H y st g ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) ?_
    refine (lintegral_mono fun κ => hM _ _ _).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hrec := topE_first hF hL hd hlam hr hp hs g hg
  rw [lintegral_instr hd hlam] at hrec
  have hsleep : ∫⁻ c, topE lam r p H y (stepConf st y none)
      (fun c' l i => g c' (stepJump y none c ++ l) i) ∂coin01 p = topE lam r p H y st g := by
    have : ∀ c : Bool, topE lam r p H y (stepConf st y none)
        (fun c' l i => g c' (stepJump y none c ++ l) i) = topE lam r p H y st g := by
      intro c
      rw [h0]
      rfl
    simp only [this, lintegral_const, measure_univ, mul_one]
  rw [hsleep] at hrec
  simp only [h1] at hrec
  rw [lintegral_prod _ (measurable_of_finite _).aemeasurable]
  set X := topE lam r p H y st g with hX
  set s := ENNReal.ofReal (sOf lam) with hsdef
  have hs0 : 0 ≤ sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  have hslt : s < 1 := ENNReal.ofReal_lt_one.2 hs1
  have hsc : ENNReal.ofReal (1 - sOf lam) = 1 - s := by
    rw [ENNReal.ofReal_sub _ hs0, ENNReal.ofReal_one]
  rw [hsc] at hrec
  have h2 : s * X + (1 - s) * X = s * X + (1 - s) * ∫⁻ e, ∫⁻ c, topE lam r p H y
      (Function.update st y (some 1)) (fun c' l i => g c' (stepJump y (some e) c ++ l) i)
        ∂coin01 p ∂dirLaw d := by
    rw [← add_mul, add_tsub_cancel_of_le hslt.le, one_mul]
    exact hrec
  have h3 := (ENNReal.add_right_inj (ENNReal.mul_ne_top hslt.ne_top hfin)).1 h2
  exact (ENNReal.mul_right_inj (tsub_pos_of_lt hslt).ne'
    (ENNReal.sub_ne_top ENNReal.one_ne_top)).1 h3

/-- The law of one toppling, for bounded `g`. -/
lemma oneDelivery_bdd (H : Set (Torus d n)) (y : Torus d n) (st : Conf (Torus d n)) (k : ℕ)
    (hk : k = 1 ∨ k = 2) (hst : st y = some k)
    (g : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) (hg : ∀ c l, Measurable (g c l))
    (M : ℕ) (hM : ∀ c l i, g c l i ≤ M) :
    topE lam r p H y st g
      = ∫⁻ D, freshE lam r p g (Function.update st y (drawVal H y D))
          (drawJumps y D (drawNum H y D k)) ∂drawLaw d lam p := by
  classical
  have := prob_dirLaw hd
  have hs0 : 0 ≤ sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam ≤ 1 := by
    unfold sOf
    rw [div_le_one (by linarith)]
    linarith
  have := prob_coin (q := sOf lam) ⟨hs0, hs1⟩
  set μ := (dirLaw d).prod (coin01 p) with hμ
  set J : (Fin d × Bool) × Bool → List (Torus d n) := fun x => stepJump y (some x.1) x.2 with hJ
  have h2 : List.finRange 2 = [0, 1] := rfl
  have j0 : ∀ D : TreeDatum d, drawJumps y D 0 = [] := by
    intro D
    simp [drawJumps]
  have j1 : ∀ D : TreeDatum d, drawJumps y D 1 = J (D.2 0) := by
    intro D
    cases h0 : (D.2 0).2 <;> cases h1 : (D.2 1).2 <;>
      simp [drawJumps, h2, hJ, stepJump, h0, h1]
  have j2 : ∀ D : TreeDatum d, drawJumps y D 2 = J (D.2 0) ++ J (D.2 1) := by
    intro D
    cases h0 : (D.2 0).2 <;> cases h1 : (D.2 1).2 <;>
      simp [drawJumps, h2, hJ, stepJump, h0, h1]
  have hD : ∀ Ψ : TreeDatum d → ℝ≥0∞, ∫⁻ D, Ψ D ∂drawLaw d lam p
      = ∫⁻ b, ∫⁻ f, Ψ (b, f) ∂Measure.pi (fun _ : Fin 2 => μ) ∂coin (sOf lam) :=
    fun Ψ => lintegral_prod _ (measurable_of_finite _).aemeasurable
  have one : ∀ F : (Fin d × Bool) × Bool → ℝ≥0∞,
      ∫⁻ f : Fin 2 → (Fin d × Bool) × Bool, F (f 0) ∂Measure.pi (fun _ => μ) = ∫⁻ x, F x ∂μ := by
    intro F
    rw [lintegral_fin_two μ (fun x _ => F x) (measurable_of_finite _)]
    simp only [lintegral_const, measure_univ, mul_one]
  rw [hD]
  by_cases hy : y ∈ H
  · have hv : ∀ D : TreeDatum d, drawVal H y D = some 1 := fun D => by simp [drawVal, hy]
    have hm : ∀ D : TreeDatum d, drawNum H y D k = k - 1 := fun D => by simp [drawNum, hy]
    have hkeep : keepsW H y = 1 := by simp [keepsW, hy]
    simp only [hv, hm]
    rcases hk with rfl | rfl
    · have he : Function.update st y (some 1) = st := by rw [← hst, Function.update_eq_self]
      rw [topE_stopped lam r p (by simp [hst, hkeep, actives])]
      simp only [Nat.sub_self, j0, he, lintegral_const, measure_univ, mul_one]
    · have e : ∀ x : (Fin d × Bool) × Bool,
          topE lam r p H y (Function.update st y (some 1))
            (fun c' l i => g c' (stepJump y (some x.1) x.2 ++ l) i)
          = freshE lam r p g (Function.update st y (some 1)) (J x) := by
        intro x
        rw [topE_stopped lam r p (by simp [hkeep, actives])]
        simp [freshE, hJ]
      rw [topE_two_bdd hF hL hd hlam hr hp hst g hg M hM]
      simp only [e, show 2 - 1 = 1 from rfl, j1]
      rw [one (fun x => freshE lam r p g (Function.update st y (some 1)) (J x))]
      simp only [lintegral_const, measure_univ, mul_one, hμ]
  · have hv : ∀ (b : Bool) f, drawVal H y ((b, f) : TreeDatum d) = if b then none else some 0 :=
      fun b f => by simp [drawVal, hy]
    have hm : ∀ (b : Bool) f, drawNum H y ((b, f) : TreeDatum d) k = k - if b then 1 else 0 :=
      fun b f => by simp [drawNum, hy]
    simp only [hv, hm]
    rw [lintegral_coin]
    rcases hk with rfl | rfl
    · simp only [ite_true, Bool.false_eq_true, ite_false, Nat.sub_self, Nat.sub_zero, j0, j1]
      rw [topE_one hF hL hd hlam hr hp hy hst g hg,
        one (fun x => freshE lam r p g (Function.update st y (some 0)) (J x))]
      simp only [lintegral_const, measure_univ, mul_one]
      rfl
    · simp only [ite_true, Bool.false_eq_true, ite_false, show 2 - 1 = 1 from rfl, Nat.sub_zero,
        j1, j2]
      have e : ∀ x : (Fin d × Bool) × Bool,
          topE lam r p H y (Function.update st y (some 1))
            (fun c' l i => g c' (stepJump y (some x.1) x.2 ++ l) i)
          = ENNReal.ofReal (sOf lam) * freshE lam r p g (Function.update st y none) (J x)
            + ENNReal.ofReal (1 - sOf lam) * ∫⁻ x',
                freshE lam r p g (Function.update st y (some 0)) (J x ++ J x') ∂μ := by
        intro x
        rw [topE_one hF hL hd hlam hr hp hy (Function.update_self y (some 1) st)
          (fun c' l i => g c' (stepJump y (some x.1) x.2 ++ l) i) (fun c' l => hg _ _)]
        simp only [Function.update_idem]
        simp [freshE, hJ, hμ]
      rw [topE_two_bdd hF hL hd hlam hr hp hst g hg M hM]
      simp only [e]
      rw [one (fun x => freshE lam r p g (Function.update st y none) (J x)),
        lintegral_fin_two μ (fun x x' =>
          freshE lam r p g (Function.update st y (some 0)) (J x ++ J x')) (measurable_of_finite _),
        ← hμ, lintegral_add_left (measurable_of_finite _),
        lintegral_const_mul _ (measurable_of_finite _),
        lintegral_const_mul _ (measurable_of_finite _)]

/-- **One toppling on fresh stacks.** From one or two active particles at `y`, the new state, the
retained jumps and the unused stacks have the law of one draw and independent fresh stacks. -/
theorem oneDelivery (H : Set (Torus d n)) (y : Torus d n) (st : Conf (Torus d n)) (k : ℕ)
    (hk : k = 1 ∨ k = 2) (hst : st y = some k)
    (g : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) (hg : ∀ c l, Measurable (g c l)) :
    ∫⁻ κ, g (localW tstep κ H y (st, fun _ => 0)).1.1 (localW tstep κ H y (st, fun _ => 0)).2
        (shiftK κ (localW tstep κ H y (st, fun _ => 0)).1.2) ∂lawT d n lam r p
      = ∫⁻ D, ∫⁻ κ, g (Function.update st y (drawVal H y D))
          (drawJumps y D (drawNum H y D k)) (insOf κ) ∂lawT d n lam r p ∂drawLaw d lam p := by
  have hsup : ∀ x : ℝ≥0∞, ⨆ M : ℕ, min x M = x := by
    intro x
    refine le_antisymm (iSup_le fun M => min_le_left _ _) ?_
    by_cases hx : x = ∞
    · simp [hx, ENNReal.iSup_natCast]
    · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hx
      exact le_iSup_of_le M (le_min le_rfl hM.le)
  set gM : ℕ → Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞ :=
    fun M c l i => min (g c l i) M with hgM
  have hgm : ∀ M c l, Measurable (gM M c l) := fun M c l => (hg c l).min measurable_const
  have hmono : ∀ c l i, Monotone fun M => gM M c l i := fun c l i a b hab =>
    min_le_min le_rfl (Nat.cast_le.2 hab)
  have eq : ∀ M, topE lam r p H y st (gM M)
      = ∫⁻ D, freshE lam r p (gM M) (Function.update st y (drawVal H y D))
          (drawJumps y D (drawNum H y D k)) ∂drawLaw d lam p := fun M =>
    oneDelivery_bdd hF hL hd hlam hr hp H y st k hk hst (gM M) (hgm M) M
      fun _ _ _ => min_le_right _ _
  have left : topE lam r p H y st g = ⨆ M, topE lam r p H y st (gM M) := by
    unfold topE
    rw [← lintegral_iSup (fun M => measurable_out H y st (gM M) (hgm M))
      (fun a b hab κ => hmono _ _ _ hab)]
    exact lintegral_congr fun κ => (hsup _).symm
  have inner : ∀ c l, freshE lam r p g c l = ⨆ M, freshE lam r p (gM M) c l := by
    intro c l
    have hm : ∀ M, Measurable fun κ : KEnvV (Torus d n) d => gM M c l (insOf κ) :=
      fun M => (hgm M c l).comp measurable_insOf
    unfold freshE
    rw [← lintegral_iSup hm (fun a b hab κ => hmono _ _ _ hab)]
    exact lintegral_congr fun κ => (hsup _).symm
  show topE lam r p H y st g = ∫⁻ D, freshE lam r p g (Function.update st y (drawVal H y D))
    (drawJumps y D (drawNum H y D k)) ∂drawLaw d lam p
  rw [left]
  simp only [eq, inner]
  rw [lintegral_iSup (fun M => measurable_of_finite _)]
  intro a b hab D
  exact lintegral_mono fun κ => hmono _ _ _ hab

/-- **One delivery.** A particle arrives at `y`, which holds no active particle unless it is held,
and `y` is toppled. -/
theorem oneArrival (H : Set (Torus d n)) (y : Torus d n) (st : Conf (Torus d n))
    (hst : st y = none ∨ st y = some 0 ∨ st y = some 1)
    (g : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) (hg : ∀ c l, Measurable (g c l)) :
    ∫⁻ κ, g (localW tstep κ H y (Function.update st y (arrive (st y)), fun _ => 0)).1.1
        (localW tstep κ H y (Function.update st y (arrive (st y)), fun _ => 0)).2
        (shiftK κ (localW tstep κ H y (Function.update st y (arrive (st y)), fun _ => 0)).1.2)
          ∂lawT d n lam r p
      = ∫⁻ D, ∫⁻ κ, g (Function.update st y (drawVal H y D))
          (drawJumps y D (drawNum H y D (if st y = some 0 then 1 else 2))) (insOf κ)
          ∂lawT d n lam r p ∂drawLaw d lam p := by
  have ha : arrive (st y) = some (if st y = some 0 then 1 else 2) := by
    rcases hst with h | h | h <;> simp [h, arrive]
  have hk : (if st y = some 0 then 1 else 2) = 1 ∨ (if st y = some 0 then 1 else 2) = 2 := by
    split_ifs <;> simp
  have h := oneDelivery hF hL hd hlam hr hp H y (Function.update st y (arrive (st y)))
    (if st y = some 0 then 1 else 2) hk (by rw [Function.update_self, ha]) g hg
  simpa only [Function.update_idem] using h

end

end ArwHighDim.Seeded.Lower.LowerCut
