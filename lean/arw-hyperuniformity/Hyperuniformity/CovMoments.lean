/-
The centred trials read while `h` particles are stabilized have mean zero and their sum has the
second moment of `eq:var` (lower.tex l.505-519).

The arrivals are the limit of the iteration `z ↦ h + arr (dL b z)` started at zero. The iteration
reads the bit at `m ≥ 1` of a site only when it stands at `m`, so whether the `m`-th arrival
happens does not depend on that bit, and of two arrivals the one which is not later does not
depend on the bit of the other. Drawing one bit again keeps the law of the stacks.
-/
import Hyperuniformity.PenaltySteps
import ArwStacks.AllMeasurable
import ArwStacks.LeastSolves
import ArwStacks.PopCompare

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

/-! ### Drawing one coordinate again -/

private lemma map_update_infinitePi {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (m : ι) :
    Measure.map (fun p : (ι → X) × X => Function.update p.1 m p.2)
      ((Measure.infinitePi μ).prod (μ m)) = Measure.infinitePi μ := by
  have hmeas : Measurable fun p : (ι → X) × X => Function.update p.1 m p.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i = m
    · subst h
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : (fun p : (ι → X) × X => Function.update p.1 m p.2) ⁻¹' Set.pi s t
      = (Set.pi (s.erase m) t) ×ˢ (if m ∈ s then t m else Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i hi.2
        rwa [Function.update_of_ne hi.1] at this
      · split_ifs with hm
        · have := h m hm
          rwa [Function.update_self] at this
        · trivial
    · rintro ⟨h1, h2⟩ i hi
      by_cases hm : i = m
      · subst hm
        rw [Function.update_self]
        simpa [hi] using h2
      · rw [Function.update_of_ne hm]
        exact h1 i ⟨hm, hi⟩
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi μ fun i _ => ht i]
  by_cases hm : m ∈ s
  · simp only [hm, ↓reduceIte]
    exact Finset.prod_erase_mul s (fun i => μ i (t i)) hm
  · simp only [hm, ↓reduceIte, Finset.erase_eq_of_notMem hm, measure_univ, mul_one]

namespace Sys

variable (S : Sys)

private lemma map_redraw (j : S.V) (m : ℤ) :
    Measure.map (fun p : Bits S.V × Bool => Function.update p.1 j (Function.update (p.1 j) m p.2))
      ((iidBits S.s).prod (coin (S.s j)).toMeasure) = iidBits S.s := by
  set Q : Measure (S.V × ℤ → Bool) :=
    Measure.infinitePi fun p : S.V × ℤ => (coin (S.s p.1)).toMeasure with hQ
  set c := (coin (S.s j)).toMeasure with hc
  have hcur : iidBits S.s = Measure.map (MeasurableEquiv.curry S.V ℤ Bool) Q := by
    rw [hQ, Measure.infinitePi_map_curry (fun i (_ : ℤ) => (coin (S.s i)).toMeasure)]
    rfl
  have hupd : Measure.map (fun p : (S.V × ℤ → Bool) × Bool => Function.update p.1 (j, m) p.2)
      (Q.prod c) = Q :=
    map_update_infinitePi (fun p : S.V × ℤ => (coin (S.s p.1)).toMeasure) (j, m)
  have hu : Measurable fun p : (S.V × ℤ → Bool) × Bool => Function.update p.1 (j, m) p.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i = (j, m)
    · subst h
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  have hf : Measurable fun p : Bits S.V × Bool =>
      Function.update p.1 j (Function.update (p.1 j) m p.2) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
    simp only [Function.update_apply]
    split_ifs with hi
    · simp only [Function.update_apply]
      split_ifs
      · exact measurable_snd
      · exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_fst)
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
  have hprod : (Measure.map (MeasurableEquiv.curry S.V ℤ Bool) Q).prod c
      = Measure.map (Prod.map (MeasurableEquiv.curry S.V ℤ Bool) id) (Q.prod c) := by
    have h := Measure.map_prod_map Q c (MeasurableEquiv.curry S.V ℤ Bool).measurable
      measurable_id
    rwa [Measure.map_id] at h
  have hcomm : (fun p : Bits S.V × Bool =>
        Function.update p.1 j (Function.update (p.1 j) m p.2))
        ∘ Prod.map (MeasurableEquiv.curry S.V ℤ Bool) id
      = (MeasurableEquiv.curry S.V ℤ Bool)
        ∘ fun p : (S.V × ℤ → Bool) × Bool => Function.update p.1 (j, m) p.2 := by
    funext p i k
    change Function.update (fun i k => p.1 (i, k)) j
        (Function.update (fun k => p.1 (j, k)) m p.2) i k
      = Function.update p.1 (j, m) p.2 (i, k)
    by_cases hi : i = j
    · subst hi
      by_cases hk : k = m
      · subst hk
        simp
      · simp [hk]
    · simp [hi]
  rw [hcur, hprod, Measure.map_map hf
    ((MeasurableEquiv.curry S.V ℤ Bool).measurable.prodMap measurable_id), hcomm,
    ← Measure.map_map (MeasurableEquiv.curry S.V ℤ Bool).measurable hu, hupd]

private lemma measurePreserving_setBit (j : S.V) (m : ℕ) :
    MeasurePreserving (fun p : Env S.A × Bool => S.setBit j m p.2 p.1)
      ((S.net.law (iidBits S.s)).prod (coin (S.s j)).toMeasure) (S.net.law (iidBits S.s)) := by
  have : IsProbabilityMeasure (iidBits S.s) := by unfold iidBits; infer_instance
  have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
  have hf : MeasurePreserving (fun p : Bits S.V × Bool =>
      Function.update p.1 j (Function.update (p.1 j) (m : ℤ) p.2))
      ((iidBits S.s).prod (coin (S.s j)).toMeasure) (iidBits S.s) := by
    refine ⟨?_, S.map_redraw j m⟩
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
    simp only [Function.update_apply]
    split_ifs with hi
    · simp only [Function.update_apply]
      split_ifs
      · exact measurable_snd
      · exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_fst)
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
  exact ((MeasurePreserving.id S.net.dirLaw).prod hf).comp
    (measurePreserving_prodAssoc S.net.dirLaw (iidBits S.s) (coin (S.s j)).toMeasure)

/-! ### What the other bits do not see -/

lemma setBit_of_ne (j : S.V) (m : ℕ) (c : Bool) (ω : Env S.A) (i : S.V) (k : ℤ)
    (h : i ≠ j ∨ k ≠ m) : (S.setBit j m c ω).2 i k = ω.2 i k := by
  change Function.update ω.2 j (Function.update (ω.2 j) (m : ℤ) c) i k = ω.2 i k
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self, Function.update_of_ne (h.resolve_left fun h' => h' rfl)]
  · rw [Function.update_of_ne hi]

lemma setBit_self (j : S.V) (m : ℕ) (c : Bool) (ω : Env S.A) :
    (S.setBit j m c ω).2 j m = c := by
  simp [setBit]

private lemma setBit_back (j : S.V) (m : ℕ) (c : Bool) (ω : Env S.A) :
    S.setBit j m (ω.2 j m) (S.setBit j m c ω) = ω := by
  simp [setBit]

private lemma dep_setBit (j : S.V) (m : ℕ) (c : Bool) (ω : Env S.A) (z : S.V → ℤ)
    (hz : z j ≠ m) : dep (S.setBit j m c ω).2 z = dep ω.2 z := by
  funext i
  have h : i ≠ j ∨ z i ≠ m := by
    by_cases hi : i = j
    · exact Or.inr (hi ▸ hz)
    · exact Or.inl hi
  simp only [dep, bit, Pi.sub_apply, S.setBit_of_ne j m c ω i (z i) h]

private lemma Gev_setBit (j : S.V) (m : ℕ) (hm : 1 ≤ m) (c : Bool) (ω : Env S.A) :
    S.setBit j m c ω ∈ S.net.Gev ↔ ω ∈ S.net.Gev := by
  have h : ∀ z : S.V → ℤ, z j ≤ 0 → dep (S.setBit j m c ω).2 z = dep ω.2 z := fun z hz =>
    S.dep_setBit j m c ω z (by omega)
  refine forall_congr' fun w => imp_congr_right fun _ => exists_congr fun i => ?_
  rw [h (fun i => -(w i : ℤ)) (by simp), h 0 le_rfl]
  rfl

private lemma coin_int (j : S.V) (g : Bool → ℝ) :
    ∫ b, g b ∂(coin (S.s j)).toMeasure = S.s j * g true + (1 - S.s j) * g false := by
  have h1 : min (ENNReal.ofReal (S.s j)) 1 = ENNReal.ofReal (S.s j) :=
    min_eq_left (by simpa using (S.s_lt j).le)
  have ht : (coin (S.s j) true).toReal = S.s j := by
    change (min (ENNReal.ofReal (S.s j)) 1).toReal = S.s j
    rw [h1, ENNReal.toReal_ofReal (S.s_pos j).le]
  have hf : (coin (S.s j) false).toReal = 1 - S.s j := by
    change (1 - min (ENNReal.ofReal (S.s j)) 1).toReal = 1 - S.s j
    rw [h1, ENNReal.toReal_sub_of_le (by simpa using (S.s_lt j).le) ENNReal.one_ne_top,
      ENNReal.toReal_ofReal (S.s_pos j).le, ENNReal.toReal_one]
  rw [PMF.integral_eq_sum, Fintype.sum_bool, ht, hf, smul_eq_mul, smul_eq_mul]

/-- A function which does not see the bit at `m ≥ 1` of `j` factors from a function of it. -/
lemma integral_redraw (hGm : MeasurableSet S.net.Gev) (j : S.V) (m : ℕ) (hm : 1 ≤ m)
    (F : Env S.A → ℝ) (hF : Measurable F) (hinv : ∀ c ω, F (S.setBit j m c ω) = F ω)
    (g : Bool → ℝ) :
    ∫ ω, F ω * g (ω.2 j m) ∂S.law
      = (∫ ω, F ω ∂S.law) * (S.s j * g true + (1 - S.s j) * g false) := by
  have key : ∫ ω in S.net.Gev, F ω * g (ω.2 j m) ∂(S.net.law (iidBits S.s))
      = (∫ ω in S.net.Gev, F ω ∂(S.net.law (iidBits S.s)))
        * ∫ b, g b ∂(coin (S.s j)).toMeasure := by
    have : IsProbabilityMeasure (iidBits S.s) := by unfold iidBits; infer_instance
    have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
    have : IsProbabilityMeasure (S.net.law (iidBits S.s)) := by unfold Net.law; infer_instance
    have hmp := S.measurePreserving_setBit j m
    have hbit : Measurable fun ω : Env S.A => g (ω.2 j m) :=
      (measurable_of_finite g).comp
        ((measurable_pi_apply (m : ℤ)).comp ((measurable_pi_apply j).comp measurable_snd))
    have hG : Measurable fun ω => S.net.Gev.indicator F ω * g (ω.2 j m) :=
      (hF.indicator hGm).mul hbit
    have hG' : ∀ c ω, S.net.Gev.indicator F (S.setBit j m c ω) = S.net.Gev.indicator F ω := by
      intro c ω
      by_cases h : ω ∈ S.net.Gev
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((S.Gev_setBit j m hm c ω).2 h),
          hinv]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (mt (S.Gev_setBit j m hm c ω).1 h)]
    have e : (fun ω => S.net.Gev.indicator (fun ω => F ω * g (ω.2 j m)) ω)
        = fun ω => S.net.Gev.indicator F ω * g (ω.2 j m) := by
      funext ω
      by_cases h : ω ∈ S.net.Gev <;> simp [h]
    rw [← integral_indicator hGm, ← integral_indicator hGm, e,
      ← integral_prod_mul (S.net.Gev.indicator F) g]
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hG', S.setBit_self]
  rw [← S.coin_int j g]
  unfold Sys.law Net.lawG ProbabilityTheory.cond
  rw [integral_smul_measure, integral_smul_measure, key, smul_mul_assoc]

/-! ### The iteration -/

private noncomputable def iter (h : S.V → ℕ) (ω : Env S.A) : ℕ → S.V → ℤ
  | 0 => 0
  | t + 1 => fun i => S.int h i + S.net.arr ω.1 (dL ω.2 (iter h ω t)) i

private lemma step_mono (h : S.V → ℕ) (ω : Env S.A) {z w : S.V → ℤ} (hzw : z ≤ w) (i : S.V) :
    S.int h i + S.net.arr ω.1 (dL ω.2 z) i ≤ S.int h i + S.net.arr ω.1 (dL ω.2 w) i :=
  add_le_add le_rfl
    (Least.arr_mono S.net ω.1 (sub_le_sub_right (Compare.dep_mono ω.2 hzw) _) i)

private lemma iter_mono (h : S.V → ℕ) (ω : Env S.A) : Monotone (S.iter h ω) := by
  refine monotone_nat_of_le_succ fun t => ?_
  induction t with
  | zero =>
    intro i
    have h0 : S.net.arr ω.1 (dL ω.2 0) i = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have : dL ω.2 0 k = 0 := by simp [dL]
      rw [this]
      simp [ArwStacks.count]
    change (0 : ℤ) ≤ S.int h i + S.net.arr ω.1 (dL ω.2 0) i
    rw [h0, add_zero]
    exact Int.natCast_nonneg _
  | succ t ih => exact fun i => S.step_mono h ω ih i

private lemma measurable_iter (h : S.V → ℕ) (t : ℕ) :
    Measurable fun ω : Env S.A => S.iter h ω t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    refine measurable_pi_iff.2 fun i => measurable_const.add ?_
    have hd : Measurable fun p : Env S.A × (S.V → ℤ) => dL p.1.2 p.2 :=
      measurable_from_prod_countable_left fun z => AllMeas.measurable_dL z
    exact AllMeas.measurable_arrDep S.net _ (hd.comp (measurable_id.prodMk ih)) i

/-- The iteration rises to the arrivals and reaches them. -/
private lemma iter_reaches (h : S.V → ℕ) (ω : Env S.A)
    (hn : IsLeast {z | S.int h ≤ S.net.H ω z} (S.arrivals h ω))
    (h0 : IsLeast {z | 0 ≤ S.net.H ω z} 0) :
    (∀ t, S.iter h ω t ≤ S.arrivals h ω) ∧ ∃ T, S.iter h ω T = S.arrivals h ω := by
  set n := S.arrivals h ω with hndef
  have hint : (0 : S.V → ℤ) ≤ S.int h := fun i => Int.natCast_nonneg _
  have hn0 : (0 : S.V → ℤ) ≤ n := h0.2 (le_trans hint hn.1)
  have hstep : ∀ i, S.int h i + S.net.arr ω.1 (dL ω.2 n) i ≤ n i := fun i => by
    have h1 := hn.1 i
    simp only [Net.H, Pi.sub_apply] at h1
    omega
  have hle : ∀ t, S.iter h ω t ≤ n := by
    intro t
    induction t with
    | zero => exact hn0
    | succ t ih => exact fun i => le_trans (S.step_mono h ω ih i) (hstep i)
  refine ⟨hle, ?_⟩
  have hstop : ∃ T, S.iter h ω (T + 1) = S.iter h ω T := by
    by_contra hc
    push Not at hc
    have hsum : ∀ t : ℕ, (t : ℤ) ≤ ∑ i, S.iter h ω t i := by
      intro t
      induction t with
      | zero => simp [iter]
      | succ t ih =>
        have hlt : S.iter h ω t < S.iter h ω (t + 1) :=
          lt_of_le_of_ne (S.iter_mono h ω t.le_succ) (hc t).symm
        obtain ⟨hle', i, hi⟩ := Pi.lt_def.1 hlt
        have : ∑ i, S.iter h ω t i < ∑ i, S.iter h ω (t + 1) i :=
          Finset.sum_lt_sum (fun k _ => hle' k) ⟨i, Finset.mem_univ i, hi⟩
        push_cast
        omega
    have h1 := hsum ((∑ i, n i).toNat + 1)
    have h2 : ∑ i, S.iter h ω ((∑ i, n i).toNat + 1) i ≤ ∑ i, n i :=
      Finset.sum_le_sum fun i _ => hle _ i
    omega
  obtain ⟨T, hT⟩ := hstop
  refine ⟨T, le_antisymm (hle T) (hn.2 fun i => ?_)⟩
  have h1 : S.int h i + S.net.arr ω.1 (dL ω.2 (S.iter h ω T)) i = S.iter h ω T i :=
    congrFun hT i
  simp only [Net.H, Pi.sub_apply]
  omega

/-- Changing a bit which the iteration has not reached changes nothing. -/
private lemma iter_setBit (h : S.V → ℕ) (ω : Env S.A) (j : S.V) (m : ℕ) (hm : 1 ≤ m)
    (c : Bool) (τ : ℕ) (hτ : ∀ t < τ, S.iter h ω t j < m) :
    ∀ t ≤ τ, S.iter h (S.setBit j m c ω) t = S.iter h ω t := by
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro ht
    have hlt := hτ t (by omega)
    have h1 : dL (S.setBit j m c ω).2 (S.iter h ω t) = dL ω.2 (S.iter h ω t) := by
      unfold dL
      rw [S.dep_setBit j m c ω _ (by omega), S.dep_setBit j m c ω 0 (by simp; omega)]
    funext i
    change S.int h i + S.net.arr ω.1 (dL (S.setBit j m c ω).2
        (S.iter h (S.setBit j m c ω) t)) i = S.int h i + S.net.arr ω.1 (dL ω.2 (S.iter h ω t)) i
    rw [ih (by omega), h1]

/-! ### The arrivals which happen -/

/-- The iteration reaches `k + 1` arrivals at `i`. -/
private def used (h : S.V → ℕ) (i : S.V) (k : ℕ) : Set (Env S.A) :=
  {ω | ∃ t, ((k + 1 : ℕ) : ℤ) ≤ S.iter h ω t i}

/-- `(i, k)` is reached no later than `(j, l)`. -/
private def notLater (h : S.V → ℕ) (i : S.V) (k : ℕ) (j : S.V) (l : ℕ) : Set (Env S.A) :=
  {ω | ∃ t, ((k + 1 : ℕ) : ℤ) ≤ S.iter h ω t i ∧
    ∀ u < t, S.iter h ω u j < ((l + 1 : ℕ) : ℤ)}

/-- `(j, l)` is reached strictly before `(i, k)`. -/
private def before (h : S.V → ℕ) (j : S.V) (l : ℕ) (i : S.V) (k : ℕ) : Set (Env S.A) :=
  {ω | ∃ t, ((l + 1 : ℕ) : ℤ) ≤ S.iter h ω t j ∧
    ∀ u ≤ t, S.iter h ω u i < ((k + 1 : ℕ) : ℤ)}

private lemma measurableSet_iter_ge (h : S.V → ℕ) (i : S.V) (t : ℕ) (a : ℤ) :
    MeasurableSet {ω : Env S.A | a ≤ S.iter h ω t i} :=
  measurableSet_le measurable_const ((measurable_pi_apply i).comp (S.measurable_iter h t))

private lemma measurableSet_iter_lt (h : S.V → ℕ) (i : S.V) (t : ℕ) (a : ℤ) :
    MeasurableSet {ω : Env S.A | S.iter h ω t i < a} :=
  measurableSet_lt ((measurable_pi_apply i).comp (S.measurable_iter h t)) measurable_const

private lemma measurableSet_used (h : S.V → ℕ) (i : S.V) (k : ℕ) :
    MeasurableSet (S.used h i k) := by
  unfold used
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun t => S.measurableSet_iter_ge h i t _

private lemma measurableSet_notLater (h : S.V → ℕ) (i : S.V) (k : ℕ) (j : S.V) (l : ℕ) :
    MeasurableSet (S.notLater h i k j l) := by
  unfold notLater
  simp only [Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  exact MeasurableSet.iUnion fun t => (S.measurableSet_iter_ge h i t _).inter
    (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => S.measurableSet_iter_lt h j u _)

private lemma measurableSet_before (h : S.V → ℕ) (j : S.V) (l : ℕ) (i : S.V) (k : ℕ) :
    MeasurableSet (S.before h j l i k) := by
  unfold before
  simp only [Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  exact MeasurableSet.iUnion fun t => (S.measurableSet_iter_ge h j t _).inter
    (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => S.measurableSet_iter_lt h i u _)

private lemma used_setBit (h : S.V → ℕ) (i : S.V) (k : ℕ) (c : Bool) (ω : Env S.A) :
    S.setBit i (k + 1) c ω ∈ S.used h i k ↔ ω ∈ S.used h i k := by
  have key : ∀ (c : Bool) (ω : Env S.A), ω ∈ S.used h i k →
      S.setBit i (k + 1) c ω ∈ S.used h i k := by
    intro c ω hω
    have hω' : ∃ t, ((k + 1 : ℕ) : ℤ) ≤ S.iter h ω t i := hω
    refine ⟨Nat.find hω', ?_⟩
    rw [S.iter_setBit h ω i (k + 1) (by omega) c (Nat.find hω')
      (fun t ht => not_le.1 (Nat.find_min hω' ht)) _ le_rfl]
    exact Nat.find_spec hω'
  refine ⟨fun hω => ?_, key c ω⟩
  have := key (ω.2 i (k + 1 : ℕ)) _ hω
  rwa [S.setBit_back] at this

private lemma notLater_setBit (h : S.V → ℕ) (i : S.V) (k : ℕ) (j : S.V) (l : ℕ) (c : Bool)
    (ω : Env S.A) :
    S.setBit j (l + 1) c ω ∈ S.notLater h i k j l ↔ ω ∈ S.notLater h i k j l := by
  have key : ∀ (c : Bool) (ω : Env S.A), ω ∈ S.notLater h i k j l →
      S.setBit j (l + 1) c ω ∈ S.notLater h i k j l := by
    rintro c ω ⟨t, ht, hu⟩
    have e := S.iter_setBit h ω j (l + 1) (by omega) c t hu
    refine ⟨t, ?_, fun u hut => ?_⟩
    · rwa [e t le_rfl]
    · rw [e u hut.le]
      exact hu u hut
  refine ⟨fun hω => ?_, key c ω⟩
  have := key (ω.2 j (l + 1 : ℕ)) _ hω
  rwa [S.setBit_back] at this

private lemma before_setBit (h : S.V → ℕ) (j : S.V) (l : ℕ) (i : S.V) (k : ℕ) (c : Bool)
    (ω : Env S.A) :
    S.setBit i (k + 1) c ω ∈ S.before h j l i k ↔ ω ∈ S.before h j l i k := by
  have key : ∀ (c : Bool) (ω : Env S.A), ω ∈ S.before h j l i k →
      S.setBit i (k + 1) c ω ∈ S.before h j l i k := by
    rintro c ω ⟨t, ht, hu⟩
    have e := S.iter_setBit h ω i (k + 1) (by omega) c t (fun u hut => hu u hut.le)
    refine ⟨t, ?_, fun u hut => ?_⟩
    · rwa [e t le_rfl]
    · rw [e u hut]
      exact hu u hut
  refine ⟨fun hω => ?_, key c ω⟩
  have := key (ω.2 i (k + 1 : ℕ)) _ hω
  rwa [S.setBit_back] at this

/-- Two arrivals which both happen are ordered in one of the two ways. -/
private lemma used_split (h : S.V → ℕ) (i : S.V) (k : ℕ) (j : S.V) (l : ℕ) (ω : Env S.A) :
    (S.used h i k).indicator (1 : Env S.A → ℝ) ω * (S.used h j l).indicator 1 ω
      = (S.used h j l ∩ S.notLater h i k j l).indicator 1 ω
        + (S.used h i k ∩ S.before h j l i k).indicator 1 ω := by
  have hexcl : ω ∈ S.notLater h i k j l → ω ∈ S.before h j l i k → False := by
    rintro ⟨t, ht, hu⟩ ⟨t', ht', hu'⟩
    rcases le_or_gt t t' with htt | htt
    · exact absurd ht (not_le.2 (hu' t htt))
    · exact absurd ht' (not_le.2 (hu t' htt))
  have h1 : ω ∈ S.notLater h i k j l → ω ∈ S.used h i k := fun ⟨t, ht, _⟩ => ⟨t, ht⟩
  have h2 : ω ∈ S.before h j l i k → ω ∈ S.used h j l := fun ⟨t, ht, _⟩ => ⟨t, ht⟩
  have h3 : ω ∈ S.used h i k → ω ∈ S.used h j l →
      ω ∈ S.notLater h i k j l ∨ ω ∈ S.before h j l i k := by
    intro hi hj
    have hi' : ∃ t, ((k + 1 : ℕ) : ℤ) ≤ S.iter h ω t i := hi
    have hj' : ∃ t, ((l + 1 : ℕ) : ℤ) ≤ S.iter h ω t j := hj
    rcases le_or_gt (Nat.find hi') (Nat.find hj') with hab | hab
    · exact Or.inl ⟨_, Nat.find_spec hi',
        fun u hu => not_le.1 (Nat.find_min hj' (lt_of_lt_of_le hu hab))⟩
    · exact Or.inr ⟨_, Nat.find_spec hj',
        fun u hu => not_le.1 (Nat.find_min hi' (lt_of_le_of_lt hu hab))⟩
  by_cases hi : ω ∈ S.used h i k <;> by_cases hj : ω ∈ S.used h j l
  · rcases h3 hi hj with hA | hB
    · have hB : ω ∉ S.before h j l i k := hexcl hA
      simp [hi, hj, hA, hB]
    · have hA : ω ∉ S.notLater h i k j l := fun hA => hexcl hA hB
      simp [hi, hj, hA, hB]
  · have hB : ω ∉ S.before h j l i k := mt h2 hj
    simp [hi, hj, hB]
  · have hA : ω ∉ S.notLater h i k j l := mt h1 hi
    simp [hi, hj, hA]
  · simp [hi, hj]

/-! ### The trials -/

/-- The centred trial of the `k + 1`-st arrival at `i`, zero if it does not happen. -/
private noncomputable def trial (h : S.V → ℕ) (p : S.V × ℕ) (ω : Env S.A) : ℝ :=
  (S.used h p.1 p.2).indicator 1 ω * (num (ω.2 p.1 (p.2 + 1 : ℕ)) - S.s p.1)

private lemma measurable_num_bit (i : S.V) (m : ℤ) :
    Measurable fun ω : Env S.A => num (ω.2 i m) :=
  (measurable_of_finite num).comp
    ((measurable_pi_apply m).comp ((measurable_pi_apply i).comp measurable_snd))

private lemma measurable_trial (h : S.V → ℕ) (p : S.V × ℕ) : Measurable (S.trial h p) :=
  (measurable_const.indicator (S.measurableSet_used h p.1 p.2)).mul
    ((S.measurable_num_bit _ _).sub_const _)

private lemma abs_trial_le (h : S.V → ℕ) (p : S.V × ℕ) (ω : Env S.A) : |S.trial h p ω| ≤ 1 := by
  have h0 := S.s_pos p.1
  have h1 := S.s_lt p.1
  have hb : |num (ω.2 p.1 (p.2 + 1 : ℕ)) - S.s p.1| ≤ 1 := by
    rw [abs_le]
    unfold num
    constructor <;> split_ifs <;> linarith
  unfold trial
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hb
  by_cases hω : ω ∈ S.used h p.1 p.2 <;> simp [hω]

section Moments

variable [IsProbabilityMeasure S.law] (hGm : MeasurableSet S.net.Gev) (h : S.V → ℕ)
include hGm

omit hGm in
private lemma integrable_of_le (F : Env S.A → ℝ) (hF : Measurable F) (C : ℝ)
    (hC : ∀ ω, |F ω| ≤ C) : Integrable F S.law :=
  Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)

omit [IsProbabilityMeasure S.law] in
private lemma integral_trial (p : S.V × ℕ) : ∫ ω, S.trial h p ω ∂S.law = 0 := by
  have := S.integral_redraw hGm p.1 (p.2 + 1) (by omega)
    ((S.used h p.1 p.2).indicator 1)
    (measurable_const.indicator (S.measurableSet_used h p.1 p.2))
    (fun c ω => by
      simp only [Set.indicator_apply, S.used_setBit h p.1 p.2 c ω, Pi.one_apply])
    (fun b => num b - S.s p.1)
  unfold trial
  rw [this]
  simp only [num, ↓reduceIte, Bool.false_eq_true]
  ring

omit [IsProbabilityMeasure S.law] in
private lemma integral_trial_sq (p : S.V × ℕ) :
    ∫ ω, S.trial h p ω * S.trial h p ω ∂S.law
      = S.s p.1 * (1 - S.s p.1) * ∫ ω, (S.used h p.1 p.2).indicator 1 ω ∂S.law := by
  have := S.integral_redraw hGm p.1 (p.2 + 1) (by omega)
    ((S.used h p.1 p.2).indicator 1)
    (measurable_const.indicator (S.measurableSet_used h p.1 p.2))
    (fun c ω => by
      simp only [Set.indicator_apply, S.used_setBit h p.1 p.2 c ω, Pi.one_apply])
    (fun b => (num b - S.s p.1) * (num b - S.s p.1))
  have e : (fun ω => S.trial h p ω * S.trial h p ω)
      = fun ω => (S.used h p.1 p.2).indicator 1 ω
        * ((num (ω.2 p.1 (p.2 + 1 : ℕ)) - S.s p.1)
          * (num (ω.2 p.1 (p.2 + 1 : ℕ)) - S.s p.1)) := by
    funext ω
    unfold trial
    by_cases hω : ω ∈ S.used h p.1 p.2 <;> simp [hω]
  rw [e, this]
  simp only [num, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma integral_trial_mul (p q : S.V × ℕ) (hpq : p ≠ q) :
    ∫ ω, S.trial h p ω * S.trial h q ω ∂S.law = 0 := by
  obtain ⟨i, k⟩ := p
  obtain ⟨j, l⟩ := q
  have hne : i ≠ j ∨ ((k + 1 : ℕ) : ℤ) ≠ ((l + 1 : ℕ) : ℤ) := by
    by_cases hij : i = j
    · exact Or.inr fun e => hpq (by rw [hij, show k = l by omega])
    · exact Or.inl hij
  have hne' : j ≠ i ∨ ((l + 1 : ℕ) : ℤ) ≠ ((k + 1 : ℕ) : ℤ) := hne.imp Ne.symm Ne.symm
  set E₁ := S.used h j l ∩ S.notLater h i k j l with hE₁
  set E₂ := S.used h i k ∩ S.before h j l i k with hE₂
  have hE₁m : MeasurableSet E₁ :=
    (S.measurableSet_used h j l).inter (S.measurableSet_notLater h i k j l)
  have hE₂m : MeasurableSet E₂ :=
    (S.measurableSet_used h i k).inter (S.measurableSet_before h j l i k)
  set a : Env S.A → ℝ := fun ω => num (ω.2 i (k + 1 : ℕ)) - S.s i with ha
  set b : Env S.A → ℝ := fun ω => num (ω.2 j (l + 1 : ℕ)) - S.s j with hb
  set F₁ : Env S.A → ℝ := fun ω => E₁.indicator 1 ω * a ω with hF₁
  set F₂ : Env S.A → ℝ := fun ω => E₂.indicator 1 ω * b ω with hF₂
  have ham : Measurable a := (S.measurable_num_bit _ _).sub_const _
  have hbm : Measurable b := (S.measurable_num_bit _ _).sub_const _
  have hF₁m : Measurable F₁ := (measurable_const.indicator hE₁m).mul ham
  have hF₂m : Measurable F₂ := (measurable_const.indicator hE₂m).mul hbm
  have e : (fun ω => S.trial h (i, k) ω * S.trial h (j, l) ω)
      = fun ω => F₁ ω * b ω + F₂ ω * a ω := by
    funext ω
    have := S.used_split h i k j l ω
    rw [← hE₁, ← hE₂] at this
    simp only [trial, hF₁, hF₂, ha, hb]
    linear_combination (num (ω.2 i (k + 1 : ℕ)) - S.s i)
      * (num (ω.2 j (l + 1 : ℕ)) - S.s j) * this
  have hab : ∀ (i : S.V) (m : ℤ) (ω : Env S.A), |num (ω.2 i m) - S.s i| ≤ 1 := by
    intro i m ω
    have h0 := S.s_pos i
    have h1 := S.s_lt i
    rw [abs_le]
    unfold num
    constructor <;> split_ifs <;> linarith
  have hbd : ∀ (E : Set (Env S.A)) (ω : Env S.A) (x y : ℝ), |x| ≤ 1 → |y| ≤ 1 →
      |E.indicator 1 ω * x * y| ≤ 1 := by
    intro E ω x y hx hy
    rw [abs_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) ?_).trans hx)).trans hy
    by_cases hω : ω ∈ E <;> simp [hω]
  have i1 : Integrable (fun ω => F₁ ω * b ω) S.law :=
    S.integrable_of_le _ (hF₁m.mul hbm) 1 fun ω => hbd _ _ _ _ (hab _ _ _) (hab _ _ _)
  have i2 : Integrable (fun ω => F₂ ω * a ω) S.law :=
    S.integrable_of_le _ (hF₂m.mul ham) 1 fun ω => hbd _ _ _ _ (hab _ _ _) (hab _ _ _)
  have h1 := S.integral_redraw hGm j (l + 1) (by omega) F₁ hF₁m
    (fun c ω => by
      have hm : S.setBit j (l + 1) c ω ∈ E₁ ↔ ω ∈ E₁ :=
        and_congr (S.used_setBit h j l c ω) (S.notLater_setBit h i k j l c ω)
      simp only [hF₁, ha, Set.indicator_apply, hm, Pi.one_apply,
        S.setBit_of_ne j (l + 1) c ω i _ hne])
    (fun x => num x - S.s j)
  have h2 := S.integral_redraw hGm i (k + 1) (by omega) F₂ hF₂m
    (fun c ω => by
      have hm : S.setBit i (k + 1) c ω ∈ E₂ ↔ ω ∈ E₂ :=
        and_congr (S.used_setBit h i k c ω) (S.before_setBit h j l i k c ω)
      simp only [hF₂, hb, Set.indicator_apply, hm, Pi.one_apply,
        S.setBit_of_ne i (k + 1) c ω j _ hne'])
    (fun x => num x - S.s i)
  rw [e, integral_add i1 i2]
  simp only [hb] at h1 ⊢
  simp only [ha] at h2 ⊢
  rw [h1, h2]
  simp only [num, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma integral_sum_trial (K : Finset (S.V × ℕ)) :
    ∫ ω, ∑ p ∈ K, S.trial h p ω ∂S.law = 0 := by
  rw [integral_finsetSum K fun p _ =>
    S.integrable_of_le _ (S.measurable_trial h p) 1 (S.abs_trial_le h p)]
  exact Finset.sum_eq_zero fun p _ => S.integral_trial hGm h p

private lemma integral_sum_trial_sq (K : Finset (S.V × ℕ)) :
    ∫ ω, (∑ p ∈ K, S.trial h p ω) ^ 2 ∂S.law
      = ∑ p ∈ K, S.s p.1 * (1 - S.s p.1)
        * ∫ ω, (S.used h p.1 p.2).indicator 1 ω ∂S.law := by
  have hint : ∀ p q : S.V × ℕ, Integrable (fun ω => S.trial h p ω * S.trial h q ω) S.law := by
    intro p q
    refine S.integrable_of_le _ ((S.measurable_trial h p).mul (S.measurable_trial h q)) 1
      fun ω => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (S.abs_trial_le h p ω)).trans
      (S.abs_trial_le h q ω)
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum K fun p _ => integrable_finsetSum K fun q _ => hint p q]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum K fun q _ => hint p q,
    Finset.sum_eq_single_of_mem p hp fun q _ hq => S.integral_trial_mul hGm h p q hq.symm]
  exact S.integral_trial_sq hGm h p

end Moments

/-! ### The limit -/

private lemma le_of_forall_mul (a b : ℝ) (ha : 0 ≤ a) (h : ∀ ε : ℝ, 0 < ε → b ≤ (1 + ε) * a) :
    b ≤ a := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 : 0 < δ / (a + 1) := div_pos hδ (by linarith)
  have h2 := h _ h1
  have h3 : δ / (a + 1) * a ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Functions with mean zero whose mean squares and mean squared differences are those of an
increasing bounded sequence: the pointwise limit has mean zero and the limit mean square. -/
private lemma limit_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : ℕ → Ω → ℝ) (f : Ω → ℝ) (a : ℕ → ℝ) (v : ℝ)
    (hF : ∀ T, MemLp (F T) 2 P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun T => F T ω) atTop (𝓝 (f ω)))
    (hmean : ∀ T, ∫ ω, F T ω ∂P = 0) (hsq : ∀ T, ∫ ω, F T ω ^ 2 ∂P = a T)
    (hdiff : ∀ T T', T ≤ T' → ∫ ω, (F T' ω - F T ω) ^ 2 ∂P = a T' - a T)
    (ha : Tendsto a atTop (𝓝 v)) :
    MemLp f 2 P ∧ ∫ ω, f ω ∂P = 0 ∧ ∫ ω, f ω ^ 2 ∂P = v := by
  have fatou : ∀ (G : ℕ → Ω → ℝ) (g : Ω → ℝ) (b : ℕ → ℝ) (c : ℝ),
      (∀ T, MemLp (G T) 2 P) → (∀ᵐ ω ∂P, Tendsto (fun T => G T ω) atTop (𝓝 (g ω))) →
      (∀ᶠ T in atTop, ∫ ω, G T ω ^ 2 ∂P = b T) → Tendsto b atTop (𝓝 c) →
      MemLp g 2 P ∧ ∫ ω, g ω ^ 2 ∂P ≤ c := by
    intro G g b c hG hg hb hc
    have hgm : AEStronglyMeasurable g P :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun T => (hG T).aestronglyMeasurable) hg
    have hc0 : 0 ≤ c := ge_of_tendsto hc (hb.mono fun T hT =>
      hT ▸ integral_nonneg fun ω => sq_nonneg _)
    have hle : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≤ ENNReal.ofReal c := by
      have h1 : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P
          = ∫⁻ ω, liminf (fun T => ENNReal.ofReal (G T ω ^ 2)) atTop ∂P := by
        refine lintegral_congr_ae (hg.mono fun ω hω => ?_)
        exact (ENNReal.tendsto_ofReal (hω.pow 2)).liminf_eq.symm
      have h2 : Tendsto (fun T => ∫⁻ ω, ENNReal.ofReal (G T ω ^ 2) ∂P) atTop
          (𝓝 (ENNReal.ofReal c)) := by
        refine (ENNReal.tendsto_ofReal hc).congr' (hb.mono fun T hT => ?_)
        rw [← hT, ofReal_integral_eq_lintegral_ofReal (hG T).integrable_sq
          (ae_of_all _ fun ω => sq_nonneg _)]
      rw [h1, ← h2.liminf_eq]
      exact lintegral_liminf_le' fun T =>
        ((hG T).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
    have hint : Integrable (fun ω => g ω ^ 2) P := by
      refine ⟨(hgm.aemeasurable.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    refine ⟨(memLp_two_iff_integrable_sq hgm).2 hint, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => sq_nonneg _)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hc0).1 hle
  have hf : MemLp f 2 P := (fatou F f a v hF hlim (Eventually.of_forall hsq) ha).1
  have hv : ∫ ω, f ω ^ 2 ∂P ≤ v := (fatou F f a v hF hlim (Eventually.of_forall hsq) ha).2
  have htail : ∀ T, ∫ ω, (f ω - F T ω) ^ 2 ∂P ≤ v - a T := fun T =>
    (fatou (fun T' ω => F T' ω - F T ω) (fun ω => f ω - F T ω) (fun T' => a T' - a T)
      (v - a T) (fun T' => (hF T').sub (hF T)) (hlim.mono fun ω hω => hω.sub_const _)
      ((eventually_ge_atTop T).mono fun T' hT' => hdiff T T' hT') (ha.sub_const _)).2
  have hzero : Tendsto (fun T => v - a T) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := v)).sub ha
  have hfF : ∀ T, Integrable (fun ω => (f ω - F T ω) ^ 2) P := fun T =>
    (hf.sub (hF T)).integrable_sq
  refine ⟨hf, ?_, le_antisymm hv ?_⟩
  · have key : ∀ ε : ℝ, 0 < ε → |∫ ω, f ω ∂P| ≤ ε := by
      intro ε hε
      have h1 : ∀ T, |∫ ω, f ω ∂P| ≤ ε + (v - a T) / (4 * ε) := by
        intro T
        have e : ∫ ω, f ω ∂P = ∫ ω, (f ω - F T ω) ∂P := by
          rw [integral_sub (hf.integrable one_le_two) ((hF T).integrable one_le_two), hmean,
            sub_zero]
        have hpt : ∀ x : ℝ, |x| ≤ ε + x ^ 2 / (4 * ε) := by
          intro x
          have h4 : 0 < 4 * ε := by linarith
          rw [← sub_le_iff_le_add', le_div_iff₀ h4]
          nlinarith [sq_nonneg (|x| - 2 * ε), sq_abs x]
        rw [e]
        refine le_trans (abs_integral_le_integral_abs) ?_
        refine le_trans (integral_mono
          (((hf.sub (hF T)).integrable one_le_two).abs)
          ((integrable_const ε).add ((hfF T).div_const (4 * ε))) fun ω => hpt _) ?_
        simp only [Pi.add_apply]
        rw [integral_add (integrable_const ε) ((hfF T).div_const (4 * ε)), integral_div,
          integral_const, probReal_univ, one_smul]
        gcongr
        · exact htail T
      have h2 : Tendsto (fun T => ε + (v - a T) / (4 * ε)) atTop (𝓝 ε) := by
        simpa using (hzero.div_const (4 * ε)).const_add ε
      exact ge_of_tendsto' h2 h1
    have : |∫ ω, f ω ∂P| ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε => by simpa using key ε hε
    exact abs_nonpos_iff.1 this
  · refine le_of_forall_mul _ _ (integral_nonneg fun ω => sq_nonneg _) fun ε hε => ?_
    have h1 : ∀ T, a T ≤ (1 + ε) * ∫ ω, f ω ^ 2 ∂P + (1 + ε⁻¹) * (v - a T) := by
      intro T
      have hpt : ∀ x y : ℝ, x ^ 2 ≤ (1 + ε) * y ^ 2 + (1 + ε⁻¹) * (y - x) ^ 2 := by
        intro x y
        have h2 : (1 + ε) * y ^ 2 + (1 + ε⁻¹) * (y - x) ^ 2 - x ^ 2
            = ε⁻¹ * (ε * y + (y - x)) ^ 2 := by
          field_simp
          ring
        have h3 : 0 ≤ ε⁻¹ * (ε * y + (y - x)) ^ 2 :=
          mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg _)
        linarith
      refine (hsq T).symm.le.trans ?_
      refine le_trans (integral_mono (hF T).integrable_sq
        ((hf.integrable_sq.const_mul (1 + ε)).add ((hfF T).const_mul (1 + ε⁻¹)))
        fun ω => hpt _ _) ?_
      simp only [Pi.add_apply]
      rw [integral_add (hf.integrable_sq.const_mul _) ((hfF T).const_mul _),
        integral_const_mul, integral_const_mul]
      have : 0 ≤ 1 + ε⁻¹ := by
        have := inv_nonneg.2 hε.le
        linarith
      gcongr
      exact htail T
    have h2 : Tendsto (fun T => (1 + ε) * ∫ ω, f ω ^ 2 ∂P + (1 + ε⁻¹) * (v - a T)) atTop
        (𝓝 ((1 + ε) * ∫ ω, f ω ^ 2 ∂P)) := by
      simpa using (hzero.const_mul (1 + ε⁻¹)).const_add ((1 + ε) * ∫ ω, f ω ^ 2 ∂P)
    exact le_of_tendsto_of_tendsto' ha h2 h1

/-! ### The count of arrivals -/

private lemma sum_range_ite (n T : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range T, (if k < n then f k else 0) = ∑ k ∈ Finset.range (min n T), f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The mean number of arrivals at `i`. -/
lemma integral_arrivals [IsProbabilityMeasure S.law] (h : S.V → ℕ) (i : S.V)
    (hstat : Stationary (iidBits S.s)) (hMJ : MeanJumpsStationary S.net (iidBits S.s))
    (hAP : AdditionsPreserve S.net (iidBits S.s))
    (hzm : Measurable fun ω => S.net.zL ω (S.int h)) :
    Integrable (fun ω => (S.arrivals h ω i : ℝ)) S.law ∧
      ∫ ω, (S.arrivals h ω i : ℝ) ∂S.law = ∑ x, (h x : ℝ) * S.net.green x i := by
  obtain ⟨hJi, hJ⟩ := hMJ hstat S.transient (S.int h) i
  have hU := hAP hstat S.transient (S.int h)
  set g : Env S.A → ℝ := fun ω => num (ω.2 i 0) with hg
  have hgm : Measurable g := S.measurable_num_bit i 0
  have hUm : Measurable (S.net.U (S.int h)) := by
    have hshift : Measurable fun p : ((S.V → ℤ) × (S.V → ℤ)) × Env S.A =>
        shift p.1.1 p.1.2 p.2 :=
      measurable_from_prod_countable_right fun q =>
        (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
          (measurable_pi_apply (q.1 i + k)).comp ((measurable_pi_apply i).comp measurable_fst)
          ).prodMk
        (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
          (measurable_pi_apply (q.2 i + k)).comp ((measurable_pi_apply i).comp measurable_snd))
    have hdL : Measurable fun p : (S.V → ℤ) × Env S.A => dL p.2.2 p.1 :=
      measurable_from_prod_countable_right fun z => AllMeas.measurable_dL z
    exact hshift.comp (((hdL.comp (hzm.prodMk measurable_id)).prodMk hzm).prodMk measurable_id)
  have hgb : ∀ ω, |g ω| ≤ 1 := fun ω => by
    rw [hg]
    unfold num
    dsimp only
    split_ifs <;> simp
  have hig : Integrable g S.law :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ hgb)
  have higU : Integrable (fun ω => g (S.net.U (S.int h) ω)) S.law :=
    Integrable.of_bound (hgm.comp hUm).aestronglyMeasurable 1
      (ae_of_all _ fun ω => hgb _)
  have hgU : ∫ ω, g (S.net.U (S.int h) ω) ∂S.law = ∫ ω, g ω ∂S.law := by
    have := integral_map (μ := S.law) hUm.aemeasurable (f := g) hgm.aestronglyMeasurable
    rw [← this]
    change ∫ ω, g ω ∂Measure.map (S.net.U (S.int h)) (S.net.lawG (iidBits S.s)) = _
    rw [hU]
    rfl
  have e : (fun ω => (S.arrivals h ω i : ℝ))
      = fun ω => (dL ω.2 (S.net.zL ω (S.int h)) i : ℝ) + g (S.net.U (S.int h) ω) - g ω := by
    funext ω
    have h1 : g (S.net.U (S.int h) ω) = num (ω.2 i (S.arrivals h ω i)) := by
      change num (ω.2 i (S.net.zL ω (S.int h) i + 0)) = _
      rw [add_zero]
      rfl
    have h2 : dL ω.2 (S.net.zL ω (S.int h)) i
        = S.arrivals h ω i - (if ω.2 i (S.arrivals h ω i) then 1 else 0)
          + (if ω.2 i 0 then 1 else 0) := by
      change (S.arrivals h ω i - (if ω.2 i (S.arrivals h ω i) then 1 else 0))
        - (0 - if ω.2 i 0 then 1 else 0) = _
      ring
    rw [h1, h2, hg]
    simp only [num]
    push_cast
    ring
  have hJi' : Integrable (fun ω => (dL ω.2 (S.net.zL ω (S.int h)) i : ℝ)) S.law := hJi
  have hJ' : ∫ ω, (dL ω.2 (S.net.zL ω (S.int h)) i : ℝ) ∂S.law
      = ∑ x, S.net.green x i * (S.int h x : ℝ) := hJ
  have hadd : Integrable (fun ω => (dL ω.2 (S.net.zL ω (S.int h)) i : ℝ)
      + g (S.net.U (S.int h) ω)) S.law := hJi'.add higU
  refine ⟨?_, ?_⟩
  · rw [e]
    exact hadd.sub hig
  · rw [e, integral_sub hadd hig, integral_add hJi' higU, hgU, hJ', add_sub_cancel_right]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]
    simp [Sys.int]

end Sys

open Sys

/-- C1, `eq:var`. -/
theorem CovMoments_holds : pC1 := by
  intro sh re S h B
  obtain ⟨hAM, _, _, _, hLE, _, _, _, hSel, _, _, _, _, _, _, _, _, hBLS, _⟩ :=
    sh.1 S (iidBits S.s)
  obtain ⟨_, hZ, hMJ, hAP, _⟩ := re S (iidBits S.s)
  have hstat : Stationary (iidBits S.s) := hBLS.1 S.s
  have hGm : MeasurableSet S.net.Gev := hAM.2.1
  have hzm : Measurable fun ω => S.net.zL ω (S.int h) := hAM.2.2.2.1 _
  have : IsProbabilityMeasure (iidBits S.s) := hstat.prob
  have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (S.net.law (iidBits S.s)) := by unfold Net.law; infer_instance
  have hG0 : S.net.law (iidBits S.s) S.net.Gev ≠ 0 := by
    obtain ⟨hdet, _, hG⟩ := hSel hstat S.transient
    rw [hG]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have : IsProbabilityMeasure S.law := cond_isProbabilityMeasure hG0
  have good : ∀ᵐ ω ∂S.law, (∀ t, S.iter h ω t ≤ S.arrivals h ω) ∧
      ∃ T, S.iter h ω T = S.arrivals h ω := by
    have h1 : ∀ᵐ ω ∂S.law, ∀ t : S.V → ℤ, ∃ z, IsLeast {z | t ≤ S.net.H ω z} z :=
      (cond_absolutelyContinuous (μ := S.net.law (iidBits S.s)) (s := S.net.Gev)).ae_le
        ((hLE hstat S.transient).mono fun ω hω t => (hω t).2.2)
    have h2 : ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev := ae_cond_mem hGm
    filter_upwards [h1, h2] with ω hω hG
    have hex := hω (S.int h)
    have hn : IsLeast {z | S.int h ≤ S.net.H ω z} (S.arrivals h ω) := by
      have e : S.arrivals h ω = hex.choose := by
        change least {z | S.int h ≤ S.net.H ω z} = _
        unfold least
        simp only [hex, ↓reduceDIte]
      rw [e]
      exact hex.choose_spec
    exact S.iter_reaches h ω hn (hZ ω hG)
  -- which arrivals happen
  have hused : ∀ᵐ ω ∂S.law, ∀ (i : S.V) (k : ℕ),
      (ω ∈ S.used h i k ↔ k < (S.arrivals h ω i).toNat) := by
    filter_upwards [good] with ω hω i k
    obtain ⟨hle, T, hT⟩ := hω
    constructor
    · rintro ⟨t, ht⟩
      have h1 : S.iter h ω t i ≤ S.arrivals h ω i := hle t i
      omega
    · intro hk
      refine ⟨T, ?_⟩
      rw [hT]
      omega
  set c : S.V → ℝ := fun i => S.s i * (1 - S.s i) with hc
  set K : ℕ → Finset (S.V × ℕ) := fun T => B ×ˢ Finset.range T with hK
  set F : ℕ → Env S.A → ℝ := fun T ω => ∑ p ∈ K T, S.trial h p ω with hF
  set m : ℕ → S.V → Env S.A → ℝ := fun T i ω =>
    (min (S.arrivals h ω i).toNat T : ℕ) with hm
  have hnm : ∀ i, Measurable fun ω => S.arrivals h ω i := fun i =>
    (measurable_pi_apply i).comp hzm
  have hmm : ∀ T i, Measurable (m T i) := fun T i =>
    (measurable_of_countable fun z : ℤ => ((min z.toNat T : ℕ) : ℝ)).comp (hnm i)
  have hmi : ∀ T i, Integrable (m T i) S.law := fun T i =>
    Integrable.of_bound (hmm T i).aestronglyMeasurable T (ae_of_all _ fun ω => by
      rw [hm]
      dsimp only
      rw [Real.norm_natCast]
      exact_mod_cast min_le_right _ _)
  -- the mean of the counted arrivals
  have hcount : ∀ (T : ℕ) (i : S.V),
      ∑ k ∈ Finset.range T, ∫ ω, (S.used h i k).indicator 1 ω ∂S.law = ∫ ω, m T i ω ∂S.law := by
    intro T i
    have hii : ∀ k, Integrable ((S.used h i k).indicator (1 : Env S.A → ℝ)) S.law := fun k =>
      (integrable_const (1 : ℝ)).indicator (S.measurableSet_used h i k)
    rw [← integral_finsetSum (Finset.range T) fun k _ => hii k]
    refine integral_congr_ae ?_
    filter_upwards [hused] with ω hω
    have e : ∀ k, (S.used h i k).indicator (1 : Env S.A → ℝ) ω
        = if k < (S.arrivals h ω i).toNat then 1 else 0 := fun k => by
      simp only [Set.indicator_apply, hω i k, Pi.one_apply]
    simp only [e, sum_range_ite, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hm]
  set a : ℕ → ℝ := fun T => ∑ i ∈ B, c i * ∫ ω, m T i ω ∂S.law with ha
  have hsum : ∀ T, ∑ p ∈ K T, c p.1 * ∫ ω, (S.used h p.1 p.2).indicator 1 ω ∂S.law = a T := by
    intro T
    rw [hK, ha]
    dsimp only
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← Finset.mul_sum, hcount]
  have hsq : ∀ T, ∫ ω, F T ω ^ 2 ∂S.law = a T := fun T => by
    rw [← hsum T]
    exact S.integral_sum_trial_sq hGm h (K T)
  have hdiff : ∀ T T', T ≤ T' → ∫ ω, (F T' ω - F T ω) ^ 2 ∂S.law = a T' - a T := by
    intro T T' hTT
    have hsub : K T ⊆ K T' :=
      Finset.product_subset_product_right (Finset.range_mono hTT)
    have e : ∀ ω, F T' ω - F T ω = ∑ p ∈ K T' \ K T, S.trial h p ω := fun ω => by
      rw [hF]
      dsimp only
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    simp only [e]
    rw [S.integral_sum_trial_sq hGm h, ← hsum T, ← hsum T', ← Finset.sum_sdiff hsub,
      add_sub_cancel_right]
  have hFm : ∀ T, MemLp (F T) 2 S.law := fun T =>
    memLp_finsetSum (K T) fun p _ =>
      MemLp.of_bound (S.measurable_trial h p).aestronglyMeasurable 1
        (ae_of_all _ (S.abs_trial_le h p))
  -- the truncated sums are eventually the sum
  have hlim : ∀ᵐ ω ∂S.law, Tendsto (fun T => F T ω) atTop (𝓝 (S.zsum h B ω)) := by
    filter_upwards [hused] with ω hω
    refine tendsto_atTop_of_eventually_const
      (i₀ := ∑ i ∈ B, (S.arrivals h ω i).toNat) fun T hT => ?_
    rw [hF, hK]
    dsimp only
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiT : (S.arrivals h ω i).toNat ≤ T :=
      le_trans (Finset.single_le_sum (f := fun i => (S.arrivals h ω i).toNat)
        (fun _ _ => Nat.zero_le _) hi) hT
    have e : ∀ k, S.trial h (i, k) ω
        = if k < (S.arrivals h ω i).toNat then num (ω.2 i ((k : ℤ) + 1)) - S.s i else 0 := by
      intro k
      unfold Sys.trial
      simp only [Set.indicator_apply, hω i k, Pi.one_apply, ite_mul, one_mul, zero_mul,
        Nat.cast_add, Nat.cast_one]
    simp only [e, sum_range_ite, min_eq_left hiT]
  -- the limit of the means
  have hn := fun i => S.integral_arrivals h i hstat hMJ hAP hzm
  have hpos : ∀ᵐ ω ∂S.law, ∀ i, 0 ≤ S.arrivals h ω i := by
    filter_upwards [good] with ω hω i
    obtain ⟨hle, -⟩ := hω
    exact hle 0 i
  have hcast : ∀ᵐ ω ∂S.law, ∀ i, (((S.arrivals h ω i).toNat : ℕ) : ℝ) = S.arrivals h ω i := by
    filter_upwards [hpos] with ω hω i
    exact_mod_cast Int.toNat_of_nonneg (hω i)
  have hmlim : ∀ i, Tendsto (fun T => ∫ ω, m T i ω ∂S.law) atTop
      (𝓝 (∫ ω, (S.arrivals h ω i : ℝ) ∂S.law)) := by
    intro i
    refine tendsto_integral_of_dominated_convergence (fun ω => (S.arrivals h ω i : ℝ))
      (fun T => (hmm T i).aestronglyMeasurable) (hn i).1 (fun T => ?_) ?_
    · filter_upwards [hcast] with ω hω
      rw [hm]
      dsimp only
      rw [Real.norm_natCast, ← hω i]
      exact_mod_cast min_le_left _ _
    · filter_upwards [hcast] with ω hω
      refine tendsto_atTop_of_eventually_const (i₀ := (S.arrivals h ω i).toNat) fun T hT => ?_
      rw [hm]
      dsimp only
      rw [min_eq_left hT, hω i]
  have hv : ∑ i ∈ B, c i * ∫ ω, (S.arrivals h ω i : ℝ) ∂S.law
      = ∑ i ∈ B, S.s i * (1 - S.s i) * ∑ x, (h x : ℝ) * S.net.green x i :=
    Finset.sum_congr rfl fun i _ => by rw [(hn i).2]
  rw [← hv]
  exact limit_moments S.law F (S.zsum h B) a _ hFm hlim
    (fun T => S.integral_sum_trial hGm h (K T)) hsq hdiff
    (tendsto_finsetSum B fun i _ => (hmlim i).const_mul (c i))

end ArwLower
