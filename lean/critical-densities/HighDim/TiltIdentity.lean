/-
For activated random walk on a finite set of sites, tilting the law of the bits at index zero by
`exp t` multiplies the probability of the event `G` by the generating function of the number of
occupied sites in the final configuration of the finite chain started with one active particle at
every site. Given the bits at index zero, the stacks have the same law with or without the tilt,
and the tilt changes the weight of a pattern `y` of these bits by the factor
`exp (t * occ y) / (1 - s + s * exp t) ^ |V|`. On the event `G` the shifted bits at index zero are
the terminal configuration, whose law on `F` is that of the finite chain.
-/
import HighDim.Pieces
import HighDim.Shared
import ArwStacks.TerminalLawARW
import ArwStacks.SelectionProb
import ArwStacks.ShiftBijection
import ArwStacks.BitLawsStationary
import ArwStacks.AllMeasurable
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import ArwMonotonicity.Absorption
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.LinearCombination

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- The tilt multiplies the mass of a bit by `exp t` if it is one, up to normalisation. -/
private lemma cr_tilt {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (t : ℝ) (b : Bool) :
    bitMass (tilt s t) b * (1 - s + s * Real.exp t)
      = bitMass s b * (if b then Real.exp t else 1) := by
  have hd : 1 - s + s * Real.exp t ≠ 0 :=
    (add_pos (by linarith) (mul_pos hs (Real.exp_pos t))).ne'
  cases b
  · show (1 - tilt s t) * _ = (1 - s) * 1
    rw [tilt, sub_mul, div_mul_cancel₀ _ hd]
    ring
  · show tilt s t * _ = s * Real.exp t
    rw [tilt, div_mul_cancel₀ _ hd]

section
variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma prod_exp (t : ℝ) (y : V → Bool) :
    ∏ i, (if y i then Real.exp t else 1) = Real.exp (t * occ y) := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_nat_mul,
    mul_comm]
  rfl

/-- Bits with mean `s`, except those at index zero, which have mean `p`. -/
noncomputable abbrev nuB (s p : ℝ) : Measure (Bits V) :=
  Measure.infinitePi fun _ : V => Measure.infinitePi fun k : ℤ =>
    (coin (if k = 0 then p else s)).toMeasure

/-- The same law, indexed by pairs of a site and an index. -/
private noncomputable abbrev flatB (s p : ℝ) : Measure (V × ℤ → Bool) :=
  Measure.infinitePi fun q : V × ℤ => (coin (if q.2 = 0 then p else s)).toMeasure

private noncomputable abbrev flatS (s : ℝ) : Measure (V × ℤ → Bool) :=
  Measure.infinitePi fun _ : V × ℤ => (coin s).toMeasure

private noncomputable abbrev cvec (p : ℝ) : Measure (V → Bool) :=
  Measure.infinitePi fun _ : V => (coin p).toMeasure

/-- Replace the bits at index zero by those of `c`. -/
private def repl (cb : (V → Bool) × (V × ℤ → Bool)) (q : V × ℤ) : Bool :=
  if q.2 = 0 then cb.1 q.1 else cb.2 q

private def zeroIs (y : V → Bool) : Set (Bits V) := (fun b : Bits V => fun i => b i 0) ⁻¹' {y}

omit [DecidableEq V] in
private lemma measurableSet_zeroIs (y : V → Bool) : MeasurableSet (zeroIs y) :=
  (by fun_prop : Measurable fun b : Bits V => fun i => b i 0) (measurableSet_singleton y)

omit [Fintype V] [DecidableEq V] in
private lemma measurable_repl : Measurable (repl (V := V)) := by
  refine Measurable.of_eval fun q => ?_
  by_cases h : q.2 = 0
  · simp only [repl, ite_eq_left h]
    fun_prop
  · simp only [repl, ite_eq_right h]
    fun_prop

/-- Independent bits at index zero, put in place of those of an independent family, give the
product law with these bits at index zero. -/
private lemma flat_eq (s p : ℝ) : ((cvec (V := V) p).prod (flatS s)).map repl = flatB s p := by
  refine Measure.eq_infinitePi _ fun S T hT => ?_
  have hpre : repl ⁻¹' Set.pi (↑S) T =
      Set.pi ↑((S.filter fun q => q.2 = 0).image Prod.fst) (fun i => T (i, 0)) ×ˢ
        Set.pi ↑(S.filter fun q => ¬ q.2 = 0) T := by
    ext ⟨c, b⟩
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun q hq => ?_⟩
      · obtain ⟨⟨j, k⟩, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
        obtain ⟨hqS, hk⟩ := Finset.mem_filter.1 hq
        have hk' : k = 0 := hk
        subst hk'
        simpa [repl] using h (j, 0) (Finset.mem_coe.2 hqS)
      · obtain ⟨hqS, hq0⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
        simpa [repl, hq0] using h q (Finset.mem_coe.2 hqS)
    · rintro ⟨h1, h2⟩ q hq
      by_cases hq0 : q.2 = 0
      · have := h1 q.1 (Finset.mem_coe.2 (Finset.mem_image.2
          ⟨q, Finset.mem_filter.2 ⟨Finset.mem_coe.1 hq, hq0⟩, rfl⟩))
        obtain ⟨j, k⟩ := q
        have hk : k = 0 := hq0
        subst hk
        simpa [repl] using this
      · simpa [repl, hq0] using
          h2 q (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hq, hq0⟩))
  rw [Measure.map_apply measurable_repl (MeasurableSet.pi S.countable_toSet fun q _ => hT q),
    hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => hT (i, 0),
    Measure.infinitePi_pi _ fun q _ => hT q,
    ← Finset.prod_filter_mul_prod_filter_not S fun q => q.2 = 0]
  congr 1
  · rw [Finset.prod_image fun a ha b hb hab => Prod.ext hab
      ((Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2.trans
        (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2.symm)]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq0 : q.2 = 0 := (Finset.mem_filter.1 hq).2
    rw [ite_eq_left hq0, show ((q.1, 0) : V × ℤ) = q from Prod.ext rfl hq0.symm]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [ite_eq_right (Finset.mem_filter.1 hq).2]

private lemma nuB_eq (s p : ℝ) : nuB (V := V) s p =
    ((cvec p).prod (flatS s)).map (MeasurableEquiv.curry V ℤ Bool ∘ repl) := by
  rw [← Measure.map_map (MeasurableEquiv.curry V ℤ Bool).measurable measurable_repl, flat_eq]
  exact (Measure.infinitePi_map_curry fun (_ : V) (k : ℤ) =>
    (coin (if k = 0 then p else s)).toMeasure).symm

/-- The bits with a prescribed pattern `y` at index zero: the mean `p` at index zero enters only
through the probability of `y`. -/
private lemma nuB_slice (s p : ℝ) {B : Set (Bits V)} (hB : MeasurableSet B) (y : V → Bool) :
    nuB s p (B ∩ zeroIs y) =
      cvec p {y} * flatS s {b | MeasurableEquiv.curry V ℤ Bool (repl (y, b)) ∈ B} := by
  rw [nuB_eq, Measure.map_apply
    ((MeasurableEquiv.curry V ℤ Bool).measurable.comp measurable_repl)
    (hB.inter (measurableSet_zeroIs y)), ← Measure.prod_prod]
  congr 1
  ext ⟨c, b⟩
  have key : (fun i => (MeasurableEquiv.curry V ℤ Bool ∘ repl) (c, b) i 0) = c :=
    funext fun i => show (if ((i, (0 : ℤ)) : V × ℤ).2 = 0 then c i else b (i, 0)) = c i from
      ite_eq_left rfl
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : (fun i => (MeasurableEquiv.curry V ℤ Bool ∘ repl) (c, b) i 0) = y := h2
    obtain rfl : c = y := key.symm.trans h2'
    exact Set.mk_mem_prod (Set.mem_singleton _) h1
  · rintro ⟨h1, h2⟩
    obtain rfl : c = y := h1
    exact Set.mem_preimage.2 (Set.mem_inter h2 key)

lemma law_slice (x : Matrix V V ℝ) (s : ℝ) {A : Set (Env fun _ : V => Letter V)}
    (hA : MeasurableSet A) (y : V → Bool) : ∃ C : ℝ≥0∞, ∀ p : ℝ,
      (net x).law (nuB s p) (A ∩ Prod.snd ⁻¹' zeroIs y) = cvec p {y} * C := by
  refine ⟨∫⁻ e, flatS s {b | MeasurableEquiv.curry V ℤ Bool (repl (y, b)) ∈ Prod.mk e ⁻¹' A}
    ∂(net x).dirLaw, fun p => ?_⟩
  rw [Net.law, Measure.prod_apply (hA.inter (measurable_snd (measurableSet_zeroIs y))),
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine lintegral_congr fun e => ?_
  rw [← nuB_slice s p (measurable_prodMk_left hA) y]
  rfl

lemma sum_slices (μ : Measure (Env fun _ : V => Letter V))
    (G : Set (Env fun _ : V => Letter V)) : ∑ y, μ (G ∩ Prod.snd ⁻¹' zeroIs y) = μ G := by
  have hm : ∀ y : V → Bool,
      MeasurableSet (Prod.snd ⁻¹' zeroIs y : Set (Env fun _ : V => Letter V)) :=
    fun y => measurable_snd (measurableSet_zeroIs y)
  have h := sum_measure_preimage_singleton (μ := μ.restrict G) Finset.univ
    (f := fun ω : Env fun _ : V => Letter V => fun i => ω.2 i 0) fun y _ => hm y
  rw [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Set.inter_comm]
  exact (Measure.restrict_apply (hm y)).symm

lemma net_P {x : Matrix V V ℝ} (hx : Sub x) : (net x).P = x := by
  ext i j
  have hp : (net x).p i (some j) = ENNReal.ofReal (x i j) :=
    rowPMF_some (r := x i) (hx.1 i) (hx.2 i) j
  show ∑ a : Option V, (if a = some j then ((net x).p i a).toReal else 0) = x i j
  rw [Finset.sum_ite_eq' Finset.univ (some j), ite_eq_left (Finset.mem_univ _), hp,
    ENNReal.toReal_ofReal (hx.1 i j)]

omit [DecidableEq V] in
/-- The tilted mass of a pattern of the bits at index zero. -/
private lemma cvec_tilt {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (t : ℝ) (y : V → Bool) :
    (cvec (tilt s t) {y}).toReal * (1 - s + s * Real.exp t) ^ Fintype.card V
      = (cvec s {y}).toReal * Real.exp (t * occ y) := by
  have ht := tilt_mem hs hs1 t
  rw [Measure.infinitePi_singleton_of_fintype, Measure.infinitePi_singleton_of_fintype,
    ENNReal.toReal_prod, ENNReal.toReal_prod, ← prod_exp, ← Finset.prod_mul_distrib,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [coin_toReal ht.1 ht.2, coin_toReal hs.le hs1.le]
  exact cr_tilt hs hs1 t (y i)

end

/-- The tilted probability of `G` is the determinant times the generating function of the
number of occupied sites at the end of the finite chain. -/
theorem TiltIdentity_holds : TiltIdentity := by
  intro V _ _ x hx lam hlam t s
  have hs0 : 0 < s := div_pos hlam (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set N : ArwMonotonicity.Data V := ⟨x, fun _ => lam⟩
  have hN : Admissible N := ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2, fun _ => hlam⟩
  have hPx : (net x).P = x := net_P hx.1
  have htr : (net x).Transient := by unfold Net.Transient; rw [hPx]; exact hx.2.2
  have hstat := (BitLawsStationary_holds V).1 fun _ => s
  have hmeas := AllMeasurable_holds (net := net x)
  obtain ⟨hdet, hF, -⟩ := SelectionProb_holds (net := net x) hstat htr
  rw [hPx] at hdet hF
  have hbij := Bij.measure_inter_preimage_Phi (net := net x) CountCocycle_holds
    (ShiftsPreserve_holds (net := net x) (ν := iidBits fun _ => s)) hmeas hstat htr 1
  have hpre : ∀ y : V → Bool,
      (net x).Phi 1 ⁻¹' (Prod.snd ⁻¹' zeroIs y) = {ω | (net x).eta ω 1 = y} := by
    intro y
    ext ω
    show (fun i => ω.2 i ((net x).zsol ω 1 i + 0)) = y ↔
      (fun i => ω.2 i ((net x).zsol ω 1 i)) = y
    simp only [add_zero]
  have hy : ∀ y : V → Bool,
      (net x).law (iidBits fun _ : V => s) ((net x).Gev ∩ Prod.snd ⁻¹' zeroIs y)
        = ENNReal.ofReal (1 - x).det *
            ENNReal.ofReal (ArwMonotonicity.law N (fun _ => 1) y) := by
    intro y
    have hT : (net x).lawF (iidBits fun _ : V => s) {ω | (net x).eta ω 1 = y}
        = ENNReal.ofReal (ArwMonotonicity.law N (fun _ => 1) y) :=
      TerminalLawARW_holds (net x) N hN hPx 1 y
    rw [Net.lawF, cond_apply hmeas.1, hF] at hT
    rw [← hbij.2 _ (measurable_snd (measurableSet_zeroIs y)), hpre y, ← hT,
      ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.2 hdet).ne' ENNReal.ofReal_ne_top]
  have hν : nuB s s = iidBits fun _ : V => s := by
    show _ = Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℤ => (coin s).toMeasure
    simp only [nuB, ite_self]
  have hreal : ∀ y : V → Bool,
      ((net x).law (nuB s (tilt s t)) ((net x).Gev ∩ Prod.snd ⁻¹' zeroIs y)).toReal
        * (1 - s + s * Real.exp t) ^ Fintype.card V
      = (1 - x).det * (ArwMonotonicity.law N (fun _ => 1) y * Real.exp (t * occ y)) := by
    intro y
    obtain ⟨C, hC⟩ := law_slice x s hmeas.2.1 y
    have hl : 0 ≤ ArwMonotonicity.law N (fun _ => 1) y := lawFrom_nonneg hN _ y
    have h1 : (cvec s {y}).toReal * C.toReal =
        (1 - x).det * ArwMonotonicity.law N (fun _ => 1) y := by
      rw [← ENNReal.toReal_mul, ← hC s, hν, hy y, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hdet.le, ENNReal.toReal_ofReal hl]
    rw [hC, ENNReal.toReal_mul]
    linear_combination C.toReal * cvec_tilt hs0 hs1 t y + Real.exp (t * occ y) * h1
  have : IsProbabilityMeasure ((net x).law (nuB s (tilt s t))) := by
    unfold Net.law Net.dirLaw; infer_instance
  show ((net x).law (nuB s (tilt s t)) (net x).Gev).toReal *
    (1 - s + s * Real.exp t) ^ Fintype.card V = _
  rw [← sum_slices ((net x).law (nuB s (tilt s t))) (net x).Gev,
    ENNReal.toReal_sum fun y _ => measure_ne_top _ _, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => hreal y

end ArwHighDim
