/-
An Azuma inequality along a reading of the instruction lists: a sum of bounded mean zero
functions of the values read, counted only at the jumps read in a finite set, is large with
exponentially small probability when the number of such jumps is at most `N`.

-/
import ArwPoint.PiecesB
import ArwDensity.StackProb
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-- The instruction lists of all sites. -/
private abbrev Lists (d : ℕ) := Site d → ℕ → Instr d

/-! ### Changing one entry -/

/-- The lists `ω` with the entry at the address `a` replaced by `v`. -/
private def rdUpd (ω : Lists d) (a : Site d × ℕ) (v : Instr d) : Lists d :=
  Function.update ω a.1 (Function.update (ω a.1) a.2 v)

private lemma rdUpd_self (ω : Lists d) (a : Site d × ℕ) (v : Instr d) :
    rdUpd ω a v a.1 a.2 = v := by
  rw [rdUpd, Function.update_self, Function.update_self]

private lemma rdUpd_ne (ω : Lists d) {a p : Site d × ℕ} {v : Instr d} (h : p ≠ a) :
    rdUpd ω a v p.1 p.2 = ω p.1 p.2 := by
  by_cases hy : p.1 = a.1
  · have hk : p.2 ≠ a.2 := fun hk => h (Prod.ext hy hk)
    rw [rdUpd, hy, Function.update_self, Function.update_of_ne hk]
  · rw [rdUpd, Function.update_of_ne hy]

private lemma rdUpd_rdUpd (ω : Lists d) (a : Site d × ℕ) (v : Instr d) :
    rdUpd (rdUpd ω a v) a (ω a.1 a.2) = ω := by
  funext y j
  by_cases h : (y, j) = a
  · rw [← h]
    exact rdUpd_self _ _ _
  · exact (rdUpd_ne _ h).trans (rdUpd_ne _ h)

/-- The sum of `φ` over the first `k` addresses of the reading and the values read there. -/
private def rdExpo (next : Lists d → ℕ → Site d × ℕ) (φ : Site d × ℕ → Instr d → ℝ) (k : ℕ)
    (ω : Lists d) : ℝ :=
  ∑ i ∈ Finset.range k, φ (next ω i) (ω (next ω i).1 (next ω i).2)

/-- If the `k`-th address of the reading is `a`, changing the entry at `a` changes neither the
first `k + 1` addresses nor the values read before step `k`. -/
private lemma reading_upd {next : Lists d → ℕ → Site d × ℕ} (hR : IsReading next) {ω : Lists d}
    {a : Site d × ℕ} {k : ℕ} (hk : next ω k = a) (v : Instr d) (φ : Site d × ℕ → Instr d → ℝ) :
    next (rdUpd ω a v) k = a ∧ rdExpo next φ k (rdUpd ω a v) = rdExpo next φ k ω := by
  have hne : ∀ i < k, next ω i ≠ a := fun i hi h => by
    have := hR.2.1 ω (h.trans hk.symm)
    omega
  have hsame : ∀ n ≤ k, next (rdUpd ω a v) n = next ω n := fun n hn =>
    (hR.2.2 ω (rdUpd ω a v) n fun i hi => (rdUpd_ne ω (hne i (by omega))).symm).symm
  refine ⟨(hsame k le_rfl).trans hk, ?_⟩
  unfold rdExpo
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i < k := Finset.mem_range.1 hi
  rw [hsame i hi.le, rdUpd_ne ω (hne i hi)]

/-- The past of the reading on the event that its `k`-th address is `a` does not depend on the
entry at `a`. -/
private lemma ind_inv {next : Lists d → ℕ → Site d × ℕ} (hR : IsReading next)
    (φ : Site d × ℕ → Instr d → ℝ) (k : ℕ) (a : Site d × ℕ) (ω : Lists d) (v : Instr d) :
    {ω | next ω k = a}.indicator (fun ω => ENNReal.ofReal (Real.exp (rdExpo next φ k ω)))
        (rdUpd ω a v)
      = {ω | next ω k = a}.indicator (fun ω => ENNReal.ofReal (Real.exp (rdExpo next φ k ω)))
        ω := by
  by_cases h : next ω k = a
  · obtain ⟨h1, h2⟩ := reading_upd hR h v φ
    rw [Set.indicator_of_mem (show rdUpd ω a v ∈ {ω | next ω k = a} from h1),
      Set.indicator_of_mem (show ω ∈ {ω | next ω k = a} from h), h2]
  · have h' : next (rdUpd ω a v) k ≠ a := fun h1 => by
      have := (reading_upd hR h1 (ω a.1 a.2) φ).1
      rw [rdUpd_rdUpd] at this
      exact h this
    rw [Set.indicator_of_notMem (show rdUpd ω a v ∉ {ω | next ω k = a} from h'),
      Set.indicator_of_notMem (show ω ∉ {ω | next ω k = a} from h)]

private lemma tsum_indicator_mul {next : Lists d → ℕ → Site d × ℕ} (k : ℕ) (f : Lists d → ℝ≥0∞)
    (G : Site d × ℕ → Lists d → ℝ≥0∞) (ω : Lists d) :
    ∑' a, {ω | next ω k = a}.indicator f ω * G a ω = f ω * G (next ω k) ω := by
  rw [tsum_eq_single (next ω k)]
  · rw [Set.indicator_of_mem (show ω ∈ {ω' : Lists d | next ω' k = next ω k} from rfl)]
  · intro a ha
    rw [Set.indicator_of_notMem (show ω ∉ {ω | next ω k = a} from fun h => ha h.symm),
      zero_mul]

/-! ### Measurability -/

private lemma measurable_entry (p : Site d × ℕ) : Measurable fun ω : Lists d => ω p.1 p.2 :=
  (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

private lemma measurable_val {next : Lists d → ℕ → Site d × ℕ} (hR : IsReading next) (i : ℕ) :
    Measurable fun ω : Lists d => ω (next ω i).1 (next ω i).2 := by
  have h : Measurable fun q : Lists d × (Site d × ℕ) => q.1 q.2.1 q.2.2 :=
    measurable_from_prod_countable_left fun p => measurable_entry p
  exact h.comp (measurable_id.prodMk (hR.1 i))

private lemma measurable_rdExpo {next : Lists d → ℕ → Site d × ℕ} (hR : IsReading next)
    (φ : Site d × ℕ → Instr d → ℝ) (k : ℕ) : Measurable (rdExpo next φ k) := by
  have : MeasurableSingletonClass (Instr d) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  show Measurable fun ω => ∑ i ∈ Finset.range k, φ (next ω i) (ω (next ω i).1 (next ω i).2)
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable fun q : (Site d × ℕ) × Instr d => φ q.1 q.2).comp
      ((hR.1 i).prodMk (measurable_val hR i))

/-! ### Independence of the entries

The first three lemmas repeat private lemmas of the file on the filling in this project. -/

private lemma isProbabilityMeasure_instrMeasure' [NeZero d] {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (instrMeasure d lam) := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  unfold instrMeasure
  infer_instance

private lemma map_uncurry_instrMeasure' [NeZero d] {lam : ℝ} (hlam : 0 < lam) :
    (instrMeasure d lam).map (fun ins (p : Site d × ℕ) => ins p.1 p.2)
      = Measure.infinitePi fun _ : Site d × ℕ => instrLaw d lam := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  exact Measure.infinitePi_map_curry_symm fun (_ : Site d) (_ : ℕ) => instrLaw d lam

private lemma map_entry [NeZero d] {lam : ℝ} (hlam : 0 < lam) (p : Site d × ℕ) :
    (instrMeasure d lam).map (fun ω : Lists d => ω p.1 p.2) = instrLaw d lam := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  have e : (fun ω : Lists d => ω p.1 p.2)
      = (fun f : Site d × ℕ → Instr d => f p) ∘ fun ω q => ω q.1 q.2 := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply p) (Measurable.of_eval measurable_entry),
    map_uncurry_instrMeasure' hlam, Measure.infinitePi_map_eval]

private lemma iIndepFun_entries' [NeZero d] {lam : ℝ} (hlam : 0 < lam) :
    iIndepFun (fun (p : Site d × ℕ) (ω : Lists d) => ω p.1 p.2) (instrMeasure d lam) := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  have := isProbabilityMeasure_instrMeasure' (d := d) hlam
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map measurable_entry).2 ?_
  rw [map_uncurry_instrMeasure' hlam]
  exact congrArg _ (funext fun p => (map_entry hlam p).symm)

/-- A function which does not depend on the entry at the address `a` is independent of it. -/
private lemma lintegral_coord [NeZero d] {lam : ℝ} (hlam : 0 < lam) (a : Site d × ℕ)
    (f : Lists d → ℝ≥0∞) (hf : Measurable f) (hinv : ∀ ω v, f (rdUpd ω a v) = f ω)
    (F : Instr d → ℝ≥0∞) :
    ∫⁻ ω, f ω * F (ω a.1 a.2) ∂instrMeasure d lam
      = (∫⁻ ω, f ω ∂instrMeasure d lam) * ∫⁻ o, F o ∂instrLaw d lam := by
  have := isProbabilityMeasure_instrMeasure' (d := d) hlam
  set m : Site d × ℕ → MeasurableSpace (Lists d) := fun p =>
    MeasurableSpace.comap (fun ω => ω p.1 p.2) inferInstance
  have hle : ∀ p, m p ≤ MeasurableSpace.pi := fun p => (measurable_entry p).comap_le
  have hind : iIndep m (instrMeasure d lam) :=
    (iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_entries' hlam)
  have key := indep_iSup_of_disjoint hle hind
    (disjoint_compl_left (a := ({a} : Set (Site d × ℕ))))
  have entry : ∀ (T : Set (Site d × ℕ)) (p : Site d × ℕ), p ∈ T →
      Measurable[⨆ q ∈ T, m q] fun ω : Lists d => ω p.1 p.2 := fun T p hp =>
    Measurable.of_comap_le (le_iSup₂ (f := fun q (_ : q ∈ T) => m q) p hp)
  have hr : Measurable[⨆ q ∈ ({a}ᶜ : Set (Site d × ℕ)), m q] fun ω => rdUpd ω a none := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ ({a}ᶜ : Set (Site d × ℕ)), m q) _ _ fun y =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ ({a}ᶜ : Set (Site d × ℕ)), m q) _ _ fun k => ?_
    by_cases hk : (y, k) = a
    · have e : (fun ω => rdUpd ω a none y k) = fun _ => none := by
        funext ω
        rw [← hk]
        exact rdUpd_self ω (y, k) none
      rw [e]
      exact measurable_const
    · have e : (fun ω => rdUpd ω a none y k) = fun ω => ω y k := funext fun ω => rdUpd_ne ω hk
      rw [e]
      exact entry _ (y, k) hk
  have hfm : Measurable[⨆ q ∈ ({a}ᶜ : Set (Site d × ℕ)), m q] f := by
    have e : f = f ∘ fun ω => rdUpd ω a none := funext fun ω => (hinv ω none).symm
    rw [e]
    exact hf.comp hr
  have hFm : Measurable[⨆ q ∈ ({a} : Set (Site d × ℕ)), m q] fun ω => F (ω a.1 a.2) :=
    (measurable_from_top (f := F)).comp (entry _ a (Set.mem_singleton a))
  refine (lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (iSup₂_le fun q _ => hle q) (iSup₂_le fun q _ => hle q) key hfm hFm).trans ?_
  rw [← map_entry hlam a, lintegral_map measurable_from_top (measurable_entry a)]

/-! ### One step -/

private lemma lintegral_instrLaw (lam : ℝ) (F : Instr d → ℝ≥0∞) :
    ∫⁻ o, F o ∂instrLaw d lam = ENNReal.ofReal (lam / (1 + lam)) * F none
      + ∑ e : Fin d × Bool, ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) * F (some e) := by
  have : MeasurableSingletonClass (Instr d) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  simp only [instrLaw, lintegral_add_measure, lintegral_finsetSum_measure,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Hoeffding's bound for a uniform choice among the `2d` directions. -/
private lemma sum_exp_le (y : Fin d × Bool → ℝ) (θ : ℝ) {b : ℝ} (hb : 0 < b)
    (hy : ∀ e, |y e| ≤ b) (h0 : ∑ e, y e = 0) :
    ∑ e, Real.exp (θ * y e - θ ^ 2 * b ^ 2 / 2) ≤ 2 * d := by
  have h1 : ∀ e, Real.exp (θ * y e) ≤ Real.cosh (θ * b) + y e / b * Real.sinh (θ * b) := by
    intro e
    have ht : |y e / b| ≤ 1 := by
      rw [abs_div, abs_of_pos hb, div_le_one hb]
      exact hy e
    have h := Real.exp_mul_le_cosh_add_mul_sinh ht (θ * b)
    rwa [show y e / b * (θ * b) = θ * y e by
      rw [div_mul_eq_mul_div, div_eq_iff hb.ne']; ring] at h
  have h2 : ∑ e, Real.exp (θ * y e) ≤ 2 * d * Real.cosh (θ * b) := by
    calc ∑ e, Real.exp (θ * y e)
        ≤ ∑ e, (Real.cosh (θ * b) + y e / b * Real.sinh (θ * b)) :=
          Finset.sum_le_sum fun e _ => h1 e
      _ = 2 * d * Real.cosh (θ * b) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, h0, zero_div, zero_mul,
            add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          push_cast
          ring
  have h3 : Real.cosh (θ * b) ≤ Real.exp (θ ^ 2 * b ^ 2 / 2) :=
    (Real.cosh_le_exp_half_sq _).trans_eq (by rw [mul_pow])
  have he : ∀ e, Real.exp (θ * y e - θ ^ 2 * b ^ 2 / 2)
      = Real.exp (θ * y e) / Real.exp (θ ^ 2 * b ^ 2 / 2) := fun e => Real.exp_sub _ _
  rw [Finset.sum_congr rfl fun e _ => he e, ← Finset.sum_div, div_le_iff₀ (Real.exp_pos _)]
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  exact h2.trans (mul_le_mul_of_nonneg_left h3 hd)

/-- One step of the supermartingale: the factor has mean at most one under the law of an
instruction. -/
private lemma step_le [NeZero d] {lam : ℝ} (hlam : 0 < lam) (V : Finset (Site d))
    (g : Site d → Instr d → ℝ) (hg0 : ∀ x, g x none = 0)
    (hgs : ∀ x, ∑ e : Fin d × Bool, g x (some e) = 0) {b : ℝ} (hb : 0 < b)
    (hgb : ∀ x v, |g x v| ≤ b) (hV : ∀ x ∉ V, ∀ v, g x v = 0) (θ : ℝ) (p : Site d × ℕ) :
    ∫⁻ o, ENNReal.ofReal (Real.exp (θ * g p.1 o
      - θ ^ 2 * b ^ 2 / 2 * (if p.1 ∈ V ∧ o ≠ none then 1 else 0))) ∂instrLaw d lam ≤ 1 := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  by_cases hx : p.1 ∈ V
  · rw [lintegral_instrLaw]
    have hn : ENNReal.ofReal (Real.exp (θ * g p.1 none
        - θ ^ 2 * b ^ 2 / 2 * (if p.1 ∈ V ∧ (none : Instr d) ≠ none then 1 else 0))) = 1 := by
      simp [hg0]
    have hs : ∀ e : Fin d × Bool, ENNReal.ofReal (Real.exp (θ * g p.1 (some e)
        - θ ^ 2 * b ^ 2 / 2 * (if p.1 ∈ V ∧ (some e : Instr d) ≠ none then 1 else 0)))
        = ENNReal.ofReal (Real.exp (θ * g p.1 (some e) - θ ^ 2 * b ^ 2 / 2)) := fun e => by
      simp [hx]
    simp only [hn, hs, mul_one]
    have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have hl1 : 0 < 1 + lam := by linarith
    have hl : 1 + lam ≠ 0 := hl1.ne'
    have hd' : (d : ℝ) ≠ 0 := hd.ne'
    have hq : (0 : ℝ) ≤ 1 / ((1 + lam) * (2 * d)) :=
      div_nonneg zero_le_one (mul_nonneg hl1.le (by positivity))
    have hS : ∑ e : Fin d × Bool, Real.exp (θ * g p.1 (some e) - θ ^ 2 * b ^ 2 / 2) ≤ 2 * d :=
      sum_exp_le _ θ hb (fun e => hgb _ _) (hgs p.1)
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun e _ => (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_add (div_nonneg hlam.le hl1.le)
        (mul_nonneg hq (Finset.sum_nonneg fun e _ => (Real.exp_pos _).le)),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 / ((1 + lam) * (2 * d)) * (2 * d) = 1 / (1 + lam) := by
      field_simp
    calc lam / (1 + lam) + 1 / ((1 + lam) * (2 * d))
          * ∑ e : Fin d × Bool, Real.exp (θ * g p.1 (some e) - θ ^ 2 * b ^ 2 / 2)
        ≤ lam / (1 + lam) + 1 / ((1 + lam) * (2 * d)) * (2 * d) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hS hq)
      _ = 1 := by
          rw [h1, ← add_div, div_eq_one_iff_eq hl]
          ring
  · have h0 : ∀ o : Instr d, ENNReal.ofReal (Real.exp (θ * g p.1 o
        - θ ^ 2 * b ^ 2 / 2 * (if p.1 ∈ V ∧ o ≠ none then 1 else 0))) = 1 := fun o => by
      simp [hV p.1 hx o, hx]
    simp only [h0, lintegral_const, measure_univ, mul_one, le_refl]

/-! ### The supermartingale -/

/-- Along a reading, `exp` of the sum of `φ` over the values read has mean at most one when every
single factor has mean at most one. -/
private lemma mean_le_one [NeZero d] {lam : ℝ} (hlam : 0 < lam)
    {next : Lists d → ℕ → Site d × ℕ} (hR : IsReading next) (φ : Site d × ℕ → Instr d → ℝ)
    (hφ : ∀ p, ∫⁻ o, ENNReal.ofReal (Real.exp (φ p o)) ∂instrLaw d lam ≤ 1) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (rdExpo next φ k ω)) ∂instrMeasure d lam ≤ 1 := by
  have := isProbabilityMeasure_instrMeasure' (d := d) hlam
  induction k with
  | zero => simp [rdExpo]
  | succ k ih =>
    set f : Lists d → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (rdExpo next φ k ω))
      with hf_def
    set F : Site d × ℕ → Instr d → ℝ≥0∞ := fun p o => ENNReal.ofReal (Real.exp (φ p o))
      with hF_def
    have hf : Measurable f :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_rdExpo hR φ k))
    have hA : ∀ a, MeasurableSet {ω : Lists d | next ω k = a} := fun a =>
      hR.1 k (measurableSet_singleton a)
    have hterm : ∀ a, Measurable fun ω : Lists d =>
        {ω | next ω k = a}.indicator f ω * F a (ω a.1 a.2) := fun a =>
      (hf.indicator (hA a)).mul ((measurable_from_top (f := F a)).comp (measurable_entry a))
    have e1 : ∀ ω, ENNReal.ofReal (Real.exp (rdExpo next φ (k + 1) ω))
        = ∑' a, {ω | next ω k = a}.indicator f ω * F a (ω a.1 a.2) := by
      intro ω
      refine Eq.trans ?_ (tsum_indicator_mul k f (fun a ω => F a (ω a.1 a.2)) ω).symm
      simp only [hf_def, hF_def, rdExpo, Finset.sum_range_succ, Real.exp_add]
      exact ENNReal.ofReal_mul (Real.exp_pos _).le
    have e0 : ∀ ω, f ω = ∑' a, {ω | next ω k = a}.indicator f ω := by
      intro ω
      have := tsum_indicator_mul (next := next) k f (fun _ _ => (1 : ℝ≥0∞)) ω
      simp only [mul_one] at this
      exact this.symm
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (rdExpo next φ (k + 1) ω)) ∂instrMeasure d lam
        = ∑' a, ∫⁻ ω, {ω | next ω k = a}.indicator f ω * F a (ω a.1 a.2)
            ∂instrMeasure d lam := by
          simp_rw [e1]
          exact lintegral_tsum fun a => (hterm a).aemeasurable
      _ = ∑' a, (∫⁻ ω, {ω | next ω k = a}.indicator f ω ∂instrMeasure d lam)
            * ∫⁻ o, F a o ∂instrLaw d lam :=
          tsum_congr fun a => lintegral_coord hlam a _ (hf.indicator (hA a))
            (fun ω v => ind_inv hR φ k a ω v) (F a)
      _ ≤ ∑' a, ∫⁻ ω, {ω | next ω k = a}.indicator f ω ∂instrMeasure d lam := by
          refine ENNReal.tsum_le_tsum fun a => ?_
          calc _ ≤ (∫⁻ ω, {ω | next ω k = a}.indicator f ω ∂instrMeasure d lam) * 1 := by
                gcongr
                exact hφ a
            _ = _ := mul_one _
      _ = ∫⁻ ω, f ω ∂instrMeasure d lam := by
          rw [← lintegral_tsum fun a => (hf.indicator (hA a)).aemeasurable]
          exact lintegral_congr fun ω => (e0 ω).symm
      _ ≤ 1 := ih

/-! ### One side -/

private lemma rdExpo_eq {next : Lists d → ℕ → Site d × ℕ} {V : Finset (Site d)}
    {g : Site d → Instr d → ℝ} {θ c : ℝ} {φ : Site d × ℕ → Instr d → ℝ}
    (hφ : ∀ p o, φ p o = θ * g p.1 o - c * (if p.1 ∈ V ∧ o ≠ none then 1 else 0))
    (n : ℕ) (ω : Lists d) :
    rdExpo next φ n ω = θ * ∑ i ∈ Finset.range n, g (next ω i).1 (ω (next ω i).1 (next ω i).2)
      - c * (((Finset.range n).filter fun i =>
          (next ω i).1 ∈ V ∧ ω (next ω i).1 (next ω i).2 ≠ none).card : ℝ) := by
  rw [Finset.natCast_card_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => hφ _ _

/-- The bound for the upper tail. -/
private lemma side [NeZero d] {lam : ℝ} (hlam : 0 < lam) {next : Lists d → ℕ → Site d × ℕ}
    (hR : IsReading next) (V : Finset (Site d)) (g : Site d → Instr d → ℝ)
    (hg0 : ∀ x, g x none = 0) (hgs : ∀ x, ∑ e : Fin d × Bool, g x (some e) = 0) {b : ℝ}
    (hb : 0 < b) (hgb : ∀ x v, |g x v| ≤ b) (hV : ∀ x ∉ V, ∀ v, g x v = 0) (n N : ℕ) {t : ℝ}
    (ht : 0 < t) (hN : 1 ≤ N) :
    instrMeasure d lam {ω |
        t ≤ ∑ i ∈ Finset.range n, g (next ω i).1 (ω (next ω i).1 (next ω i).2) ∧
        ((Finset.range n).filter fun i =>
          (next ω i).1 ∈ V ∧ ω (next ω i).1 (next ω i).2 ≠ none).card ≤ N}
      ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * b ^ 2 * N))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hb' : b ≠ 0 := hb.ne'
  have hN' : (N : ℝ) ≠ 0 := hN0.ne'
  set θ : ℝ := t / (b ^ 2 * N) with hθ_def
  set K : ℝ := t ^ 2 / (2 * b ^ 2 * N) with hK_def
  have hθ : 0 ≤ θ := div_nonneg ht.le (by positivity)
  have hc : 0 ≤ θ ^ 2 * b ^ 2 / 2 := by positivity
  have hθK : θ * t - θ ^ 2 * b ^ 2 / 2 * N = K := by
    rw [hθ_def, hK_def]
    field_simp
    ring
  obtain ⟨φ, hφ⟩ : ∃ φ : Site d × ℕ → Instr d → ℝ, ∀ p o,
      φ p o = θ * g p.1 o - θ ^ 2 * b ^ 2 / 2 * (if p.1 ∈ V ∧ o ≠ none then 1 else 0) :=
    ⟨_, fun _ _ => rfl⟩
  have hmean := mean_le_one hlam hR φ (fun p => by
    simp only [hφ]
    exact step_le hlam V g hg0 hgs hb hgb hV θ p) n
  refine le_trans (measure_mono (t := {ω | ENNReal.ofReal (Real.exp K)
    ≤ ENNReal.ofReal (Real.exp (rdExpo next φ n ω))}) ?_) ?_
  · intro ω hω
    obtain ⟨h1, h2⟩ := hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [rdExpo_eq hφ]
    have hJ := (Nat.cast_le (α := ℝ)).2 h2
    nlinarith [mul_le_mul_of_nonneg_left h1 hθ, mul_le_mul_of_nonneg_left hJ hc]
  · have hm := mul_meas_ge_le_lintegral₀ (μ := instrMeasure d lam)
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_rdExpo hR φ n))).aemeasurable
      (ENNReal.ofReal (Real.exp K))
    rw [neg_div, ← hK_def, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ENNReal.le_inv_iff_mul_le]
    exact (mul_comm _ _).trans_le (hm.trans hmean)

/-! ### The theorem -/

/-- Azuma's inequality along a reading of the instruction lists, with the number of jumps read
in `V` as the clock: both tails together have probability at most `2 exp (-t² / (2 b² N))`. -/
theorem ReadAzuma_holds : ReadAzuma := by
  intro d _ lam hlam next hR V g hg0 hgs b hb hgb hV n N t ht hN
  have hp := side hlam hR V g hg0 hgs hb hgb hV n N ht hN
  have hm := side hlam hR V (fun x v => -g x v) (fun x => by simp [hg0])
    (fun x => by simp [Finset.sum_neg_distrib, hgs]) hb (fun x v => by simpa using hgb x v)
    (fun x hx v => by simp [hV x hx]) n N ht hN
  refine le_trans (measure_mono ?_)
    ((measure_union_le _ _).trans ((add_le_add hp hm).trans_eq ?_))
  · intro ω hω
    rcases le_abs.1 hω.1 with h | h
    · exact Or.inl ⟨h, hω.2⟩
    · refine Or.inr ⟨?_, hω.2⟩
      simp only [Finset.sum_neg_distrib]
      exact h
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    congr 1
    ring

end ArwPoint
