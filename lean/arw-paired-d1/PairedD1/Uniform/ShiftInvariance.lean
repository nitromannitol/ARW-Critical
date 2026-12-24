/-
The invariance of the extended law under the shifts `T_i`, and the identity of the heights along
them. The extended law is the product of the unconditioned law of one site and of the law of the
interval. The shift keeps the first factor and, for every state of the first factor, the second one.
The counts at the site `0` are additive, and so are the exit counts of the interval.
-/
import PairedD1.Uniform.ExtCommon
import PairedD1.Uniform.Statements
import PairedD1.Chain.LineTransient
import ArwStacks.AllMeasurable
import ArwStacks.BitLawsStationary
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import ArwStacks.RestAdditions

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired

namespace ShiftAux

/-- The stacks of one site: directions and bits. -/
private abbrev Site : Type := (ℤ → Bool) × (ℤ → Bool)

/-- The stacks of the interval of `n` sites. -/
private abbrev Old (n : ℕ) : Type := Env fun _ : Fin n => Bool

/-- The alternating bits with a fair phase at one site. -/
private noncomputable def bits : Measure (ℤ → Bool) :=
  Measure.map (fun (c : Bool) (k : ℤ) => xor c (decide (Odd k))) (coin (1 / 2)).toMeasure

private noncomputable def site : Measure Site := ExtC.dirSite.prod bits

private lemma measurable_alt :
    Measurable fun (c : Bool) (k : ℤ) => xor c (decide (Odd k)) :=
  measurable_of_finite _

private instance : IsProbabilityMeasure bits :=
  (Measure.isProbabilityMeasure_map_iff measurable_alt.aemeasurable).2 inferInstance

private instance : IsProbabilityMeasure site := by unfold site; infer_instance

private lemma parity_eq (m : ℕ) :
    parityBits (V := Fin m) = Measure.pi fun _ : Fin m => bits := by
  have : ∀ _ : Fin m, SigmaFinite
      (Measure.map (fun (c : Bool) (k : ℤ) => xor c (decide (Odd k)))
        (coin (1 / 2)).toMeasure) := fun _ => by
    change SigmaFinite bits
    infer_instance
  unfold parityBits bits
  rw [Measure.infinitePi_eq_pi]
  exact Measure.pi_map_pi fun _ => measurable_alt.aemeasurable

private lemma law_eq (m : ℕ) :
    (ArwHyper.lineZ m).law parityBits
      = (Measure.pi fun _ : Fin m => ExtC.dirSite).prod (Measure.pi fun _ : Fin m => bits) := by
  unfold Net.law
  rw [parity_eq]
  congr 1
  unfold Net.dirLaw
  rw [Measure.infinitePi_eq_pi]
  rfl

private instance (m : ℕ) : IsProbabilityMeasure ((ArwHyper.lineZ m).law parityBits) := by
  rw [law_eq]
  infer_instance

private lemma split_law (m : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) (Fin m))
      (Measure.pi fun _ : Fin m => site) ((ArwHyper.lineZ m).law parityBits) := by
  rw [law_eq]
  exact measurePreserving_arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) (Fin m)
    (fun _ => ExtC.dirSite) (fun _ => bits)

/-- The stacks of `[0, n]` as the stacks of the site `0` and those of the other sites. -/
private def cut (n : ℕ) : Env (fun _ : Fin (n + 1) => Bool) ≃ᵐ Site × Old n :=
  (MeasurableEquiv.arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) (Fin (n + 1))).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Site) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Site)
        (MeasurableEquiv.arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) (Fin n))))

private lemma cut_apply (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) :
    cut n ω = ((ω.1 0, ω.2 0), tailEnv n ω) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    change ω.1 ((0 : Fin (n + 1)).succAbove i) = ω.1 i.succ
    rw [Fin.zero_succAbove]
  · funext i
    change ω.2 ((0 : Fin (n + 1)).succAbove i) = ω.2 i.succ
    rw [Fin.zero_succAbove]

private lemma cut_symm (n : ℕ) (s : Site) (τ : Old n) :
    (cut n).symm (s, τ) = (Fin.cons (α := fun _ => ℤ → Bool) s.1 τ.1,
      Fin.cons (α := fun _ => ℤ → Bool) s.2 τ.2) := by
  rw [MeasurableEquiv.symm_apply_eq, cut_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp
  · simp
  · funext i
    simp [tailEnv]
  · funext i
    simp [tailEnv]

private lemma cut_law (n : ℕ) :
    MeasurePreserving (cut n) ((ArwHyper.lineZ (n + 1)).law parityBits)
      (site.prod ((ArwHyper.lineZ n).law parityBits)) := by
  have h1 := (split_law (n + 1)).symm
    (MeasurableEquiv.arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) (Fin (n + 1)))
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => site) 0
  have h3 := (MeasurePreserving.id site).prod (split_law n)
  exact h3.comp (h2.comp h1)

/-- The extended law is the product of the law of the site `0` and of the law of the interval. -/
private lemma cut_ext (n : ℕ) :
    MeasurePreserving (cut n) (extLaw n) (site.prod (pileEnv n)) := by
  have h := cut_law n
  have hG : MeasurableSet (ArwHyper.lineZ n).Gev := (AllMeasurable_holds (ArwHyper.lineZ n)).2.1
  refine ⟨(cut n).measurable, ?_⟩
  have hset : {ω : Env (fun _ : Fin (n + 1) => Bool) | tailEnv n ω ∈ (ArwHyper.lineZ n).Gev}
      = cut n ⁻¹' (Set.univ ×ˢ (ArwHyper.lineZ n).Gev) := by
    ext ω
    simp [cut_apply]
  have hS : MeasurableSet (Set.univ ×ˢ (ArwHyper.lineZ n).Gev : Set (Site × Old n)) :=
    MeasurableSet.univ.prod hG
  have hm : (ArwHyper.lineZ (n + 1)).law parityBits
        (cut n ⁻¹' (Set.univ ×ˢ (ArwHyper.lineZ n).Gev))
      = (ArwHyper.lineZ n).law parityBits (ArwHyper.lineZ n).Gev := by
    rw [h.measure_preimage hS.nullMeasurableSet, Measure.prod_prod, measure_univ, one_mul]
  unfold extLaw pileEnv Net.lawG ProbabilityTheory.cond
  rw [hset, hm, Measure.map_smul _ (cut n).measurable.aemeasurable,
    ← Measure.restrict_map (cut n).measurable hS, h.map_eq,
    Measure.prod_smul_right, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The shift of the directions of the site `0` at the input `i`. -/
private def back (b : ℤ → Bool) (i : ℕ) : ℤ :=
  -(i : ℤ) - (if b (-(i : ℤ)) then 1 else 0) - (0 - (if b 0 then 1 else 0))

/-- The site `0` after it is shifted past its first `i` reverse inputs. -/
private def turn (i : ℕ) (s : Site) : Site :=
  (fun k => s.1 (back s.2 i + k), fun k => s.2 (-(i : ℤ) + k))

/-- The reverse outputs of the site `0` at the input `i`. -/
private noncomputable def out (s : Site) (i : ℕ) : ℕ :=
  (-(count s.1 {true} (back s.2 i))).toNat

private lemma dL_src (n i : ℕ) (b : Bits (Fin (n + 1))) :
    dL b (src (n + 1) (-(i : ℤ))) 0 = back (b 0) i := by
  simp [dL, dep, bit, src, back]

private lemma retCount_eq (n i : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) :
    retCount n ω i = out (ω.1 0, ω.2 0) i := by
  unfold retCount out
  rw [dL_src]

private lemma extShift_eq (n i : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) :
    extShift n i ω = (cut n).symm (turn i (cut n ω).1,
      (ArwHyper.lineZ n).U (src n (-(out (cut n ω).1 i : ℤ))) (cut n ω).2) := by
  rw [cut_apply, cut_symm]
  unfold extShift turn
  simp only [retCount_eq, dL_src]

private lemma back_add (b : ℤ → Bool) (i j : ℕ) :
    back (fun k => b (-(i : ℤ) + k)) j = back b (i + j) - back b i := by
  have h : -(i : ℤ) + -(j : ℤ) = -((i + j : ℕ) : ℤ) := by push_cast; ring
  simp only [back, h, add_zero]
  push_cast
  ring

private lemma back_anti (b : ℤ → Bool) (i j : ℕ) : back b (i + j) ≤ back b i := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · unfold back
    push_cast
    split_ifs <;> omega

private lemma back_nonpos (b : ℤ → Bool) (i : ℕ) : back b i ≤ 0 := by
  have h := back_anti b 0 i
  rw [Nat.zero_add] at h
  refine h.trans_eq ?_
  simp [back]

private lemma count_nonpos (e : ℤ → Bool) {l : ℤ} (hl : l ≤ 0) : count e {true} l ≤ 0 := by
  unfold count
  rw [Finset.Ioc_eq_empty (not_lt.2 hl), Finset.sum_empty, zero_sub, neg_nonpos]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> omega

private lemma out_add (s : Site) (i j : ℕ) : out s (i + j) = out s i + out (turn i s) j := by
  have h : count s.1 {true} (back s.2 (i + j))
      = count s.1 {true} (back s.2 i) + count (turn i s).1 {true} (back (turn i s).2 j) := by
    have h := CountCocycle_holds s.1 {true} (back s.2 i) (back s.2 (i + j) - back s.2 i)
    rw [add_sub_cancel] at h
    simp only [turn, back_add]
    exact h
  have h1 := count_nonpos s.1 (back_nonpos s.2 i)
  have h2 := count_nonpos (turn i s).1 (back_nonpos (turn i s).2 j)
  unfold out
  omega

private lemma measurable_back (i : ℕ) : Measurable fun b : ℤ → Bool => back b i := by
  have h : ∀ k : ℤ, Measurable fun b : ℤ → Bool => (if b k then 1 else 0 : ℤ) := fun k =>
    (measurable_of_finite fun c : Bool => (if c then 1 else 0 : ℤ)).comp (measurable_pi_apply k)
  exact (measurable_const.sub (h _)).sub (measurable_const.sub (h 0))

private lemma measurable_turned (i : ℕ) :
    Measurable fun p : (ℤ → Bool) × (ℤ → Bool) => fun k => p.2 (back p.1 i + k) := by
  have heval : Measurable fun q : ℤ × (ℤ → Bool) => q.2 q.1 :=
    measurable_from_prod_countable_right fun z => measurable_pi_apply z
  refine measurable_pi_iff.2 fun k => ?_
  exact heval.comp
    ((((measurable_back i).comp measurable_fst).add_const k).prodMk measurable_snd)

private lemma measurable_out (i : ℕ) : Measurable fun s : Site => out s i := by
  have h : Measurable fun q : ℤ × Site => count q.2.1 {true} q.1 :=
    measurable_from_prod_countable_right (f := fun q : ℤ × Site => count q.2.1 {true} q.1)
      fun z => AllMeas.measurable_count (fun s : Site => s.1)
        (fun k => (measurable_pi_apply k).comp measurable_fst) {true}
        (measurableSet_singleton true) z
  have hc : Measurable fun s : Site => count s.1 {true} (back s.2 i) :=
    Measurable.comp (g := fun q : ℤ × Site => count q.2.1 {true} q.1)
      (f := fun s : Site => (back s.2 i, s)) h
      (((measurable_back i).comp measurable_snd).prodMk measurable_id)
  unfold out
  exact Measurable.comp (g := fun z : ℤ => (-z).toNat)
    (f := fun s : Site => count s.1 {true} (back s.2 i)) (measurable_of_countable _) hc

private lemma bits_shift (i : ℕ) :
    MeasurePreserving (fun (b : ℤ → Bool) k => b (-(i : ℤ) + k)) bits bits := by
  have h := (BitLawsStationary_holds (Fin 1)).2.shift fun _ => -(i : ℤ)
  rw [parity_eq] at h
  have hu := measurePreserving_funUnique bits (Fin 1)
  exact hu.comp (h.comp (hu.symm (MeasurableEquiv.funUnique (Fin 1) (ℤ → Bool))))

/-- The shift of the site `0` keeps its law: the bits are shifted by a fixed amount, and for every
value of the bits the directions are shifted by a fixed amount. -/
private lemma turn_preserves (i : ℕ) : MeasurePreserving (turn i) site site := by
  have hdir : ∀ b : ℤ → Bool,
      Measure.map (fun (e : ℤ → Bool) k => e (back b i + k)) ExtC.dirSite = ExtC.dirSite := fun b =>
    Shifts.shift_iid _ (back b i)
  have h := (bits_shift i).skew_product (μc := ExtC.dirSite) (μd := ExtC.dirSite)
    (g := fun (b : ℤ → Bool) (e : ℤ → Bool) k => e (back b i + k))
    (measurable_turned i) (Filter.Eventually.of_forall hdir)
  unfold site
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

private lemma measurable_U' {n : ℕ} (t : Fin n → ℤ) : Measurable ((ArwHyper.lineZ n).U t) := by
  have hν := (BitLawsStationary_holds (Fin n)).2
  have hshift : Measurable fun p : ((Fin n → ℤ) × (Fin n → ℤ)) × Old n =>
      shift p.1.1 p.1.2 p.2 :=
    measurable_from_prod_countable_right fun p =>
      ((ShiftsPreserve_holds (ArwHyper.lineZ n) _ hν).1 p.1 p.2).measurable
  have hdL : Measurable fun p : (Fin n → ℤ) × Old n => dL p.2.2 p.1 :=
    measurable_from_prod_countable_right fun z => AllMeas.measurable_dL z
  have hz : Measurable fun ω => (ArwHyper.lineZ n).zL ω t :=
    AllMeas.measurable_zL (ArwHyper.lineZ n) t
  exact hshift.comp (((hdL.comp (hz.prodMk measurable_id)).prodMk hz).prodMk measurable_id)

private lemma measurable_pick {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (f : ℕ → β → γ) (hf : ∀ l, Measurable (f l)) (m : α → ℕ)
    (hm : Measurable m) : Measurable (Function.uncurry fun a b => f (m a) b) :=
  (measurable_from_prod_countable_right (f := fun q : ℕ × β => f q.1 q.2) hf).comp
    ((hm.comp measurable_fst).prodMk measurable_snd)

private instance (n : ℕ) : IsZeroOrProbabilityMeasure (pileEnv n) := by
  unfold pileEnv Net.lawG
  infer_instance

private lemma preserves (n i : ℕ) : MeasurePreserving (extShift n i) (extLaw n) (extLaw n) := by
  have hQ : MeasurePreserving (fun p : Site × Old n =>
      (turn i p.1, (ArwHyper.lineZ n).U (src n (-(out p.1 i : ℤ))) p.2))
      (site.prod (pileEnv n)) (site.prod (pileEnv n)) := by
    refine (turn_preserves i).skew_product (μc := pileEnv n) (μd := pileEnv n)
      (g := fun s τ => (ArwHyper.lineZ n).U (src n (-(out s i : ℤ))) τ) ?_
      (Filter.Eventually.of_forall fun s => ?_)
    · exact measurable_pick (fun (l : ℕ) τ => (ArwHyper.lineZ n).U (src n (-(l : ℤ))) τ)
        (fun _ => measurable_U' _) (fun s => out s i) (measurable_out i)
    · exact AdditionsPreserve_holds (ArwHyper.lineZ n) parityBits
        (BitLawsStationary_holds (Fin n)).2 (LineAux.transient_lineZ n) _
  have h := cut_ext n
  have he : extShift n i = (cut n).symm ∘ (fun p : Site × Old n =>
      (turn i p.1, (ArwHyper.lineZ n).U (src n (-(out p.1 i : ℤ))) p.2)) ∘ cut n :=
    funext fun ω => extShift_eq n i ω
  rw [he]
  exact (h.symm (cut n)).comp (hQ.comp h)

private lemma height (k1 : ExitCounts) (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    ∀ᵐ ω ∂extLaw n, ∀ j, hgt n (extShift n i ω) j = hgt n ω (i + j) - hgt n ω i := by
  have htail : ∀ᵐ ω ∂extLaw n, ∀ a c, F n (tailEnv n ω) (a + c) = F n (tailEnv n ω) a
      + F n ((ArwHyper.lineZ n).U (src n (-(a : ℤ))) (tailEnv n ω)) c := by
    have h := (Measure.quasiMeasurePreserving_snd.comp
      (cut_ext n).quasiMeasurePreserving).ae ((k1 n hn).1.mono fun τ hτ => hτ.2.2)
    filter_upwards [h] with ω hω
    simpa only [Function.comp_apply, cut_apply] using hω
  filter_upwards [htail] with ω hω
  intro j
  have htl : tailEnv n (extShift n i ω)
      = (ArwHyper.lineZ n).U (src n (-(retCount n ω i : ℤ))) (tailEnv n ω) := by
    have h := congrArg (fun p => (cut n p).2) (extShift_eq n i ω)
    simp only [MeasurableEquiv.apply_symm_apply] at h
    simp only [cut_apply] at h
    rw [retCount_eq]
    exact h
  have hsite : ((extShift n i ω).1 0, (extShift n i ω).2 0) = turn i (ω.1 0, ω.2 0) := by
    have h := congrArg (fun p => (cut n p).1) (extShift_eq n i ω)
    simp only [MeasurableEquiv.apply_symm_apply] at h
    simp only [cut_apply] at h
    exact h
  have hret : retCount n ω (i + j) = retCount n ω i + retCount n (extShift n i ω) j := by
    rw [retCount_eq, retCount_eq, retCount_eq, hsite]
    exact out_add _ i j
  have hF := hω (retCount n ω i) (retCount n (extShift n i ω) j)
  rw [← hret, ← htl] at hF
  unfold hgt
  push_cast
  omega

end ShiftAux

theorem ShiftInvariance_holds : ExitCounts → Extension → ShiftInvariance :=
  fun k1 _ n hn i => ⟨ShiftAux.preserves n i, ShiftAux.height k1 n hn i⟩

end ArwPaired
