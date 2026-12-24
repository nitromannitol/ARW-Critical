/-
The total number of instructions used in a box of side `2 N + 1` has a stretched exponential
tail. A site with many used instructions has many sleep attempts or many jumps, and the jumps
are dominated by the odometer of the free walks, which has exponential moments.
-/
import Localization.Pieces
import ArwPoint.WalkMgf
import ArwPoint.JumpsLeWalk
import ArwPoint.ArrowPush
import ArwPoint.CapStab
import ArwPoint.GreenBox
import ArwStacks.GreenBasic
import ArwDensity.BoxOdo
import ArwDensity.OdoMeas
import ArwDensity.MoveLawSpec

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwPoint ArwStacks
open scoped ENNReal NNReal

namespace ArwLocalization

variable {d : ℕ}

private lemma moveMeasure_isProbability (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (V : Finset (Site d)) : IsProbabilityMeasure (moveMeasure (grid d lam V)) := by
  have : ∀ i : V, IsProbabilityMeasure (moveLaw (grid d lam V) i) := fun i =>
    (moveLawSpec_holds V _ (gridAdmissible d hd lam hlam V) i).1
  unfold moveMeasure
  infer_instance

/-- The instructions of the sites of `V` have the law of the network. -/
private lemma moves_map (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) :
    Measurable (fun ins : Site d → ℕ → Instr d => boxMoves V (fun _ => 1, ins)) ∧
      (instrMeasure d lam).map (fun ins => boxMoves V (fun _ => 1, ins))
        = moveMeasure (grid d lam V) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  have hg : Measurable (fun ins : Site d → ℕ → Instr d => boxMoves V (fun _ => 1, ins)) :=
    Measurable.of_eval fun v => Measurable.of_eval fun k =>
      (measurable_from_top (f := moveOf V v)).comp
        ((measurable_pi_apply k).comp (measurable_pi_apply (v : Site d)))
  refine ⟨hg, ?_⟩
  obtain ⟨h1, h2⟩ := boxPush_holds d lam 0 hd hlam V
  have h3 := congrArg (Measure.map Prod.snd) h2
  have : IsProbabilityMeasure (ArwDensity.input 0 : Measure (V → ℕ)) := by
    unfold ArwDensity.input
    infer_instance
  have := moveMeasure_isProbability lam hd hlam V
  have h4 : (stackMeasure d lam 0).map Prod.snd = instrMeasure d lam := by
    unfold stackMeasure instrMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [Measure.map_map measurable_snd h1, Measure.map_snd_prod, measure_univ, one_smul] at h3
  rw [← h3, ← h4, Measure.map_map hg measurable_snd]
  rfl

private lemma walk_meas (V : Finset (Site d)) (h : Site d → ℕ) (x : V) :
    Measurable fun a : Site d → ℕ → Fin d × Bool => walkOdo d V h a x := by
  have e : (fun a : Site d → ℕ → Fin d × Bool => walkOdo d V h a x)
      = fun a => modo (boxMoves V (h, fun y k => some (a y k))) (fun v : V => some (h v)) x :=
    funext fun a => boxOdo_holds d V (h, fun y k => some (a y k)) x
  rw [e]
  refine (odoMeas_holds V x fun v : V => some (h v)).comp ?_
  exact Measurable.of_eval fun v => Measurable.of_eval fun k =>
    (measurable_of_countable fun p : Fin d × Bool => moveOf V v (some p)).comp
      ((measurable_pi_apply k).comp (measurable_pi_apply (v : Site d)))

/-- The tail of the walk odometer for at most two particles per site. -/
private lemma walk_tail (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ V : Finset (Site d), V ⊆ box d N → ∀ h : Site d → ℕ, ∑ v ∈ V, h v ≤ 2 * V.card →
    ∀ (x : V) (K : ℕ), arrowMeasure d {a | (K : ℕ∞) ≤ walkOdo d V h a x}
      ≤ ENNReal.ofReal (Real.exp (-(K : ℝ) / (4 * (C * N)) + 2 * V.card)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hG⟩ := ArwStacks.GreenBasicAll_holds d hd
  refine ⟨6 * C + 1, by linarith, fun N hN V hV h hh x K => ?_⟩
  have hsh : V ⊆ ArwDensity.shift d (fun _ => -(N : ℤ)) (cube d (2 * N + 1)) :=
    hV.trans (box_subset_shift N)
  obtain ⟨-, hgreen⟩ := hG (2 * N + 1) (by omega) _ V hsh
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set L : ℝ := C * ArwStacks.gBound d (2 * N + 1) with hL
  have hL0 : 0 ≤ L := mul_nonneg hC.le (ArwStacks.gBound_nonneg d (by omega))
  set B : ℝ := (6 * C + 1) * N with hB
  have hB0 : 0 < B := by positivity
  have hB1 : 1 ≤ B := by
    rw [hB]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hNR
  have hLB : L ≤ B := by
    have h1 : ArwStacks.gBound d (2 * N + 1) ≤ 6 * N := by
      rcases Nat.lt_or_ge 1 d with h2 | h2
      · rw [ArwStacks.gBound_of_two_le h2]
        refine (Real.log_le_self (by positivity)).trans ?_
        push_cast
        linarith
      · obtain rfl : d = 1 := by omega
        rw [ArwStacks.gBound_one]
        push_cast
        linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    rw [hB, hL]
    nlinarith
  set θ : ℝ := 1 / (4 * B) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    linarith
  have he0 : 0 ≤ Real.exp θ - 1 := by
    have := Real.one_le_exp hθ0.le
    linarith
  have he : Real.exp θ - 1 ≤ 1 / (2 * B) := by
    have h1 := Real.abs_exp_sub_one_le (x := θ) (by rwa [abs_of_pos hθ0])
    rw [abs_of_nonneg he0, abs_of_pos hθ0] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hθ]
    field_simp
    ring
  set g : ℝ := greenAt d V x x with hg
  have hgx : g = greenMat d V x x := by
    rw [hg]
    unfold greenAt
    rw [dite_eq_left ⟨x.2, x.2⟩]
  have hgB : g ≤ B := by
    rw [hgx]
    exact (hgreen x x).2.2.trans hLB
  have hhalf : (g - 1) * (Real.exp θ - 1) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (by linarith : g - 1 ≤ B) he0).trans ?_
    refine (mul_le_mul_of_nonneg_left he hB0.le).trans (le_of_eq ?_)
    field_simp
  obtain ⟨hfin, hint⟩ := WalkMgf_holds d hd V h x θ (by rw [← hg]; linarith)
  rw [← hg] at hint
  have hw0 : 0 ≤ meanVisits d V h x := by
    unfold meanVisits pot
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hgreen x i).1 (Nat.cast_nonneg _)
  have hw : meanVisits d V h x ≤ B * (2 * V.card) := by
    have h1 : meanVisits d V h x ≤ ∑ i : V, B * (h i : ℝ) := by
      unfold meanVisits pot
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right
        (((hgreen x i).2.1.trans (hgreen x i).2.2).trans hLB) (Nat.cast_nonneg _)
    refine h1.trans ?_
    rw [← Finset.mul_sum, Finset.sum_coe_sort V fun i => (h i : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hB0.le
  have hexp : (Real.exp θ - 1) / (1 - (g - 1) * (Real.exp θ - 1)) * meanVisits d V h x
      ≤ 2 * V.card := by
    have h1 : (Real.exp θ - 1) / (1 - (g - 1) * (Real.exp θ - 1)) ≤ 1 / B := by
      rw [div_le_iff₀ (by linarith)]
      have h2 : 1 / (2 * B) = 1 / B * (1 / 2) := by
        field_simp
      refine he.trans (h2.le.trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (mul_le_mul h1 hw hw0 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hmeas : AEMeasurable (fun a =>
      ENNReal.ofReal (Real.exp (θ * ((walkOdo d V h a x).toNat : ℝ)))) (arrowMeasure d) :=
    ((measurable_from_top (f := fun n : ℕ∞ => ENNReal.ofReal (Real.exp (θ * (n.toNat : ℝ))))).comp
      (walk_meas V h x)).aemeasurable
  have hsub : arrowMeasure d {a | (K : ℕ∞) ≤ walkOdo d V h a x}
      ≤ arrowMeasure d {a | ENNReal.ofReal (Real.exp (θ * K))
          ≤ ENNReal.ofReal (Real.exp (θ * ((walkOdo d V h a x).toNat : ℝ)))} := by
    refine measure_mono_ae ?_
    filter_upwards [hfin] with a ha hK
    change (K : ℕ∞) ≤ walkOdo d V h a x at hK
    have h1 : K ≤ (walkOdo d V h a x).toNat := by
      have := ENat.toNat_le_toNat hK ha
      rwa [ENat.toNat_natCast] at this
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hθ0.le))
  refine hsub.trans ?_
  have hmarkov := (mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (Real.exp (θ * K)))).trans
    (hint.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp)))
  have e : ENNReal.ofReal (Real.exp (-(K : ℝ) / (4 * B) + 2 * V.card))
      = ENNReal.ofReal (Real.exp (2 * V.card)) / ENNReal.ofReal (Real.exp (θ * K)) := by
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    congr 2
    rw [hθ]
    ring
  rw [e, ENNReal.le_div_iff_mul_le (Or.inl (by simp [Real.exp_pos]))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmarkov

/-- Few jumps among the first `M` instructions of a site. -/
private lemma sleeps (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (x : Site d) (M K : ℕ) :
    (instrMeasure d lam).real {ins | ((Finset.range M).filter fun j => ins x j ≠ none).card < K}
      ≤ Real.exp (K - M * (1 / (1 + lam)) / 2) := by
  classical
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set ν := instrLaw d lam with hν
  set f : Instr d → ℝ := fun a => if a = none then 1 else Real.exp (-1) with hf
  have hf0 : ∀ a, 0 ≤ f a := by
    intro a
    simp only [hf]
    split_ifs
    · exact zero_le_one
    · exact (Real.exp_pos _).le
  have hmp : MeasurePreserving (fun (ins : Site d → ℕ → Instr d) (j : Fin M) => ins x j)
      (instrMeasure d lam) (Measure.pi fun _ : Fin M => ν) := by
    have h1 : MeasurePreserving (Function.eval x) (instrMeasure d lam)
        (Measure.infinitePi fun _ : ℕ => ν) :=
      measurePreserving_eval_infinitePi (fun _ : Site d => Measure.infinitePi fun _ : ℕ => ν) x
    have h2 : MeasurePreserving (fun (w : ℕ → Instr d) (j : Fin M) => w j)
        (Measure.infinitePi fun _ : ℕ => ν) (Measure.pi fun _ : Fin M => ν) := by
      have hm : Measurable (fun (w : ℕ → Instr d) (j : Fin M) => w j) :=
        Measurable.of_eval fun j => measurable_pi_apply (j : ℕ)
      refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
      set t' : ℕ → Set (Instr d) := fun i => if h : i < M then t ⟨i, h⟩ else Set.univ with ht'
      have e : (fun (w : ℕ → Instr d) (j : Fin M) => w j) ⁻¹' Set.univ.pi t
          = Set.pi (Finset.range M) t' := by
        ext w
        simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_range,
          Set.mem_Iio]
        constructor
        · intro h i hi
          simpa [ht', hi] using h ⟨i, hi⟩
        · intro h j
          simpa [ht', j.2] using h j j.2
      rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), e, Measure.infinitePi_pi]
      · rw [← Fin.prod_univ_eq_prod_range (fun i => ν (t' i))]
        exact Finset.prod_congr rfl fun j _ => by simp [ht', j.2]
      · intro i _
        exact MeasurableSet.of_discrete
    exact h2.comp h1
  set F : (Fin M → Instr d) → ℝ := fun w => ∏ j, f (w j) with hF
  have hint : ∫ w, F w ∂Measure.pi (fun _ : Fin M => ν) = (∫ a, f a ∂ν) ^ M := by
    rw [hF, integral_fintype_prod_eq_prod (fun (_ : Fin M) a => f a), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hmean : ∫ a, f a ∂ν ≤ Real.exp (-(1 / (1 + lam)) / 2) := by
    have h1 : ∫ a, f a ∂ν = ν.real {none} + Real.exp (-1) * (1 - ν.real {none}) := by
      have e : f = fun a => Real.exp (-1)
          + ({none} : Set (Instr d)).indicator (fun _ => 1 - Real.exp (-1)) a := by
        funext a
        by_cases ha : a = none
        · simp [hf, ha]
        · simp [hf, ha]
      rw [e, integral_add (integrable_const _) Integrable.of_finite,
        integral_indicator_const _ MeasurableSet.of_discrete, integral_const, probReal_univ]
      simp only [smul_eq_mul, one_mul]
      ring
    have h2 : ν.real {none} = lam / (1 + lam) := by
      rw [measureReal_def, hν, instrLaw_none, ENNReal.toReal_ofReal (by positivity)]
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.exp_neg_one_lt_d9
      linarith
    have h4 : lam / (1 + lam) = 1 - 1 / (1 + lam) := by
      field_simp
      ring
    rw [h1, h2, h4]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h5 : (0 : ℝ) ≤ 1 / (1 + lam) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h3 h5]
  have hFm : Measurable F := measurable_of_countable _
  have hFi : Integrable F (Measure.pi fun _ : Fin M => ν) := Integrable.of_finite
  have hFK : ∀ w : Fin M → Instr d,
      (Finset.univ.filter fun j => w j ≠ none).card < K → Real.exp (-(K : ℝ)) ≤ F w := by
    intro w hw
    have e : F w = Real.exp (-((Finset.univ.filter fun j => w j ≠ none).card : ℝ)) := by
      simp only [hF, hf]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, ← Real.exp_nat_mul]
      simp
    rw [e, Real.exp_le_exp, neg_le_neg_iff]
    exact_mod_cast hw.le
  have hset : {ins : Site d → ℕ → Instr d |
        ((Finset.range M).filter fun j => ins x j ≠ none).card < K}
      ⊆ (fun (ins : Site d → ℕ → Instr d) (j : Fin M) => ins x j) ⁻¹'
          {w | Real.exp (-(K : ℝ)) ≤ F w} := by
    intro ins hins
    refine hFK _ (lt_of_le_of_lt ?_ hins)
    refine Finset.card_le_card_of_injOn (fun j : Fin M => (j : ℕ)) (fun j hj => ?_)
      Fin.val_injective.injOn
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_range] at hj ⊢
    exact ⟨j.2, hj⟩
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  refine (measureReal_mono hset).trans ?_
  change (instrMeasure d lam).real ((fun (ins : Site d → ℕ → Instr d) (j : Fin M) => ins x j) ⁻¹'
    (F ⁻¹' Set.Ici (Real.exp (-(K : ℝ))))) ≤ _
  rw [← map_measureReal_apply hmp.measurable (hFm measurableSet_Ici), hmp.map_eq]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun w => Finset.prod_nonneg fun j _ => hf0 (w j)) hFi (Real.exp (-(K : ℝ)))
  rw [hint] at hmarkov
  have hpow : (∫ a, f a ∂ν) ^ M ≤ Real.exp (-(M * (1 / (1 + lam)) / 2)) := by
    refine (pow_le_pow_left₀ (integral_nonneg hf0) hmean M).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h := hmarkov.trans hpow
  rw [sub_eq_add_neg, Real.exp_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Real.exp_pos (K : ℝ)).le)
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rfl

/-- Many instructions at a site: few jumps among them, or many visits of the free walks. -/
private lemma site_tail (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d))
    (h : Site d → ℕ) (x : Site d) (M K : ℕ) :
    (instrMeasure d lam) {ins | (M : ℕ∞) ≤ odoV d V (h, ins) x}
      ≤ instrMeasure d lam {ins | ((Finset.range M).filter fun j => ins x j ≠ none).card < K}
        + arrowMeasure d {a | (K : ℕ∞) ≤ walkOdo d V h a x} := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hm, hmap⟩ := ArrowPush_holds d lam hlam
  have h2 : instrMeasure d lam ((arwModel d lam).arrow ⁻¹' {a | (K : ℕ∞) ≤ walkOdo d V h a x})
      ≤ arrowMeasure d {a | (K : ℕ∞) ≤ walkOdo d V h a x} := by
    rw [← hmap]
    exact Measure.le_map_apply hm.aemeasurable _
  refine le_trans ?_ (add_le_add le_rfl h2)
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [ae_infinite_jumps hd hlam] with ins hinf hM
  change (M : ℕ∞) ≤ odoV d V (h, ins) x at hM
  by_cases hK : ((Finset.range M).filter fun j => ins x j ≠ none).card < K
  · exact Or.inl hK
  refine Or.inr ?_
  change (K : ℕ∞) ≤ walkOdo d V h ((arwModel d lam).arrow ins) x
  refine le_trans ?_ (JumpsLeWalk_holds d lam V h ins (fun y _ => hinf y) x)
  change (K : ℕ∞) ≤ if odoV d V (h, ins) x = ⊤ then ⊤
    else (jumpsOut d (h, ins) x (odoV d V (h, ins) x).toNat : ℕ∞)
  split_ifs with htop
  · exact le_top
  have h3 : M ≤ (odoV d V (h, ins) x).toNat := by
    have := ENat.toNat_le_toNat hM htop
    rwa [ENat.toNat_natCast] at this
  refine Nat.cast_le.2 ((not_lt.1 hK).trans ?_)
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h3))

/-- The total number of instructions used in a box has an exponential tail (l.558). -/
theorem TotalTail_holds : TotalTail := by
  intro d lam hd hlam
  have hd1 : 1 ≤ d := by omega
  obtain ⟨B, hB, htail⟩ := walk_tail (d := d) hd
  set p : ℝ := 1 / (1 + lam) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    linarith
  set D : ℝ := (3 : ℝ) ^ d with hD
  have hD1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  set a : ℝ := p / (64 * D * B) with ha
  have ha0 : 0 < a := by positivity
  set X : ℝ := max ((2 * D + 2) / a) (max (16 * D / p) (2 * D)) with hX
  set N0 : ℕ := ⌈X⌉₊ with hN0
  refine ⟨max (2 * D) (Real.exp ((N0 : ℝ) ^ (2 * d))), 1, one_pos,
    fun N hN V hV h hh => ?_⟩
  have := isProbabilityMeasure_instrLaw d lam hd1 hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  obtain ⟨hg, hmap⟩ := moves_map lam hd1 hlam V
  change (moveMeasure (grid d lam V)).real _ ≤ _
  have := moveMeasure_isProbability lam hd1 hlam V
  by_cases hsmall : N < N0
  · refine measureReal_le_one.trans ?_
    have h1 : (N : ℝ) ^ (2 * d) ≤ (N0 : ℝ) ^ (2 * d) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsmall.le) _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have hXN : X ≤ (N : ℝ) := by
    refine (Nat.le_ceil X).trans ?_
    exact_mod_cast not_lt.1 hsmall
  have hNa : (2 * D + 2) / a ≤ (N : ℝ) := (le_max_left _ _).trans hXN
  have hNp : 16 * D / p ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hXN
  have hND : 2 * D ≤ (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hXN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set n : ℕ := N ^ (2 * d + 4) with hn
  set M : ℕ := n / 3 ^ d with hM
  set K : ℕ := ⌊(M : ℝ) * p / 4⌋₊ with hK
  set h' : Site d → ℕ := fun y => if hy : y ∈ V then h ⟨y, hy⟩ else 0 with hh'
  have hh'v : ∀ v : V, h' v = h v := fun v => by simp [hh', v.2]
  have hsum : ∑ v ∈ V, h' v ≤ 2 * V.card := by
    rw [← Finset.sum_coe_sort V h', Finset.sum_congr rfl fun v _ => hh'v v]
    exact hh
  have hcard : V.card ≤ 3 ^ d * N ^ d := by
    refine (Finset.card_le_card hV).trans ?_
    rw [ArwPoint.card_box, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  set t : ℝ := (N : ℝ) ^ (2 * d) with ht
  have ht1 : 1 ≤ t := one_le_pow₀ hNR
  have hNd : (N : ℝ) ^ d ≤ t := pow_le_pow_right₀ hNR (by omega)
  have hcardR : (V.card : ℝ) ≤ D * (N : ℝ) ^ d := by
    rw [hD]
    exact_mod_cast hcard
  have hnR : (n : ℝ) = (N : ℝ) ^ 4 * t := by
    rw [hn, ht]
    push_cast
    rw [← pow_add]
    ring_nf
  have hN4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := le_self_pow₀ hNR (by norm_num)
  have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := le_self_pow₀ hNR (by norm_num)
  have hnD : 2 * D ≤ (n : ℝ) := by
    rw [hnR]
    exact (hND.trans hN4).trans (le_mul_of_one_le_right (by positivity) ht1)
  have hMR : (n : ℝ) / (2 * D) ≤ (M : ℝ) := by
    have h1 : n < 3 ^ d * (M + 1) := Nat.lt_mul_div_succ n (by positivity)
    have h2 : (n : ℝ) ≤ D * ((M : ℝ) + 1) := by
      rw [hD]
      exact_mod_cast h1.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hMp : 8 * ((N : ℝ) ^ 3 * t) * p / (16 * D) ≤ (M : ℝ) * p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hMR hp0.le)
    rw [hnR]
    have h1 : (N : ℝ) ^ 3 * t ≤ (N : ℝ) ^ 4 * t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hNR (by norm_num)) (by positivity)
    have e : 8 * ((N : ℝ) ^ 3 * t) * p / (16 * D) = (N : ℝ) ^ 3 * t / (2 * D) * p := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity)) hp0.le
  have hbig : 8 * t ≤ (M : ℝ) * p := by
    refine le_trans ?_ hMp
    rw [le_div_iff₀ (by positivity)]
    have h1 : 16 * D ≤ (N : ℝ) ^ 3 * p := by
      have h2 := (div_le_iff₀ hp0).1 hNp
      exact h2.trans (mul_le_mul_of_nonneg_right hN3 hp0.le)
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 8 * t by positivity)
    linarith
  have hKle : (K : ℝ) ≤ (M : ℝ) * p / 4 := Nat.floor_le (by positivity)
  have hKge : (M : ℝ) * p / 8 ≤ (K : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((M : ℝ) * p / 4)
    rw [← hK] at h1
    linarith
  have hwalk : a * ((N : ℝ) ^ 3 * t) * 1 ≤ (K : ℝ) / (4 * (B * N)) * 1 + 0 := by
    have h1 : a * ((N : ℝ) ^ 3 * t) ≤ (K : ℝ) / (4 * (B * N)) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ hKge
      have e : a * ((N : ℝ) ^ 3 * t) * (4 * (B * N))
          = 8 * ((N : ℝ) ^ 4 * t) * p / (16 * D) / 8 := by
        rw [ha]
        field_simp
        ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hMR hp0.le)
      rw [hnR]
      ring
    simpa using h1
  have hsite : ∀ x : V, (instrMeasure d lam).real {ins | (M : ℕ∞) ≤ odoV d V (h', ins) x}
      ≤ 2 * Real.exp (-(2 * t)) := by
    intro x
    have h1 := site_tail lam hd1 hlam V h' x M K
    have h2 := htail N hN V hV h' hsum x K
    have h3 := sleeps lam hd1 hlam (x : Site d) M K
    have h4 : (instrMeasure d lam).real {ins | (M : ℕ∞) ≤ odoV d V (h', ins) x}
        ≤ Real.exp (K - M * p / 2)
          + Real.exp (-(K : ℝ) / (4 * (B * N)) + 2 * V.card) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans ?_)
      rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      refine add_le_add ?_ h2
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal h3
    refine h4.trans ?_
    have h5 : Real.exp (K - M * p / 2) ≤ Real.exp (-(2 * t)) := by
      rw [Real.exp_le_exp]
      linarith
    have h6 : Real.exp (-(K : ℝ) / (4 * (B * N)) + 2 * V.card) ≤ Real.exp (-(2 * t)) := by
      rw [Real.exp_le_exp, neg_div]
      have h7 : (2 * D + 2) * t ≤ a * ((N : ℝ) ^ 3 * t) := by
        have h8 := (div_le_iff₀ ha0).1 hNa
        have h9 : 2 * D + 2 ≤ a * (N : ℝ) ^ 3 := by
          refine h8.trans (le_trans (le_of_eq (mul_comm _ _)) ?_)
          exact mul_le_mul_of_nonneg_left hN3 ha0.le
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h9 (by positivity)
      have h10 : (V.card : ℝ) ≤ D * t :=
        hcardR.trans (mul_le_mul_of_nonneg_left hNd (by positivity))
      simp only [mul_one, add_zero] at hwalk
      nlinarith
    linarith
  set g : (Site d → ℕ → Instr d) → MStacks V := fun ins => boxMoves V (fun _ => 1, ins) with hgdef
  set E : Set (MStacks V) :=
    {s | ((N ^ (3 * d + 4) : ℕ) : ℕ∞) ≤ ∑ x, modo s (fun v => some (h v)) x} with hE
  have hEm : MeasurableSet E := by
    have h1 : Measurable fun s : MStacks V => ∑ x, modo s (fun v => some (h v)) x :=
      Finset.measurable_sum _ fun x _ => odoMeas_holds V x _
    exact h1 (MeasurableSet.of_discrete (s := Set.Ici ((N ^ (3 * d + 4) : ℕ) : ℕ∞)))
  have hodo : ∀ ins (x : V), modo (g ins) (fun v => some (h v)) x = odoV d V (h', ins) x := by
    intro ins x
    rw [boxOdo_holds d V (h', ins) x]
    congr 1
    funext v
    exact congrArg some (hh'v v).symm
  have hMpos : 0 < M := by
    have h1 : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hMR
    exact_mod_cast h1
  have hsub : g ⁻¹' E ⊆ ⋃ x : V, {ins | (M : ℕ∞) ≤ odoV d V (h', ins) x} := by
    intro ins hins
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_le] at hcon
    change ((N ^ (3 * d + 4) : ℕ) : ℕ∞) ≤ ∑ x, modo (g ins) (fun v => some (h v)) x at hins
    have h1 : ∀ x : V, modo (g ins) (fun v => some (h v)) x ≤ ((M - 1 : ℕ) : ℕ∞) := by
      intro x
      rw [hodo]
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (hcon x).ne_top
      have hkM := hcon x
      rw [← hk] at hkM ⊢
      have := Nat.cast_lt.1 hkM
      exact Nat.cast_le.2 (by omega)
    have h2 := hins.trans (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Nat.cast_mul,
      Nat.cast_le] at h2
    have h3 : V.card * M ≤ N ^ (3 * d + 4) := by
      calc V.card * M ≤ (3 ^ d * N ^ d) * M := Nat.mul_le_mul_right _ hcard
        _ = N ^ d * (3 ^ d * M) := by ring
        _ ≤ N ^ d * n := Nat.mul_le_mul_left _ (Nat.mul_div_le n (3 ^ d))
        _ = N ^ (3 * d + 4) := by
            rw [hn, ← pow_add]
            congr 1
            omega
    have h4 : 0 < V.card := by
      rcases Nat.eq_zero_or_pos V.card with h5 | h5
      · rw [h5, zero_mul] at h2
        have : 0 < N ^ (3 * d + 4) := by positivity
        omega
      · exact h5
    have h6 : V.card * (M - 1) < V.card * M := Nat.mul_lt_mul_of_pos_left (by omega) h4
    omega
  have h1 : (moveMeasure (grid d lam V)).real E = (instrMeasure d lam).real (g ⁻¹' E) := by
    rw [← hmap, map_measureReal_apply hg hEm]
  rw [h1]
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum fun x _ => hsite x).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, neg_mul, one_mul]
  have h2 : (V.card : ℝ) ≤ D * Real.exp t := by
    refine hcardR.trans (mul_le_mul_of_nonneg_left (hNd.trans ?_) (by positivity))
    have := Real.add_one_le_exp t
    linarith
  have h3 : Real.exp (-(2 * t)) * Real.exp t = Real.exp (-t) := by
    rw [← Real.exp_add]
    ring_nf
  calc (V.card : ℝ) * (2 * Real.exp (-(2 * t)))
      ≤ (D * Real.exp t) * (2 * Real.exp (-(2 * t))) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * D * Real.exp (-t) := by rw [← h3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end ArwLocalization
