/-
The lower bound for the mean of the odometer of one forced move (lower.tex, l.522-556):
`s i / G i i * G i j <= E W i j`.

For `j = i` the forced jump itself is counted. For `j` different from `i` the particle delivered
by the forced jump starts an ordinary addition on the network without `i`, with the current bits,
and the forced move makes at least these jumps. Those bits are a function of the past and the
addition reads only the future, so the first inequality and the mean of the jumps under the
stationary law of the network without `i` apply. The number of jumps is cut off at `N` and `N`
tends to infinity, so no integrability is needed for the addition.
-/
import Hyperuniformity.MeanUpper
import ArwStacks.RestrictTransient
import ArwStacks.PopStops
import ArwStacks.LeastExists
import ArwStacks.AllMeasurable

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology

open ArwStacks

namespace ArwLower

/-! ### The Green function split at the last visit to a site -/

private lemma green_through {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ht : net.Transient) (i : V)
    (ht' : (net.restrict (Finset.univ.erase i)).Transient) (j : ↥(Finset.univ.erase i)) :
    net.green i j.1 = net.green i i
      * ∑ k : ↥(Finset.univ.erase i),
          net.P i k.1 * (net.restrict (Finset.univ.erase i)).green k j := by
  have h1 : net.green * (1 - net.P) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Stops.det_ne_zero net ht))
  have h2 : (1 - (net.restrict (Finset.univ.erase i)).P)
      * (net.restrict (Finset.univ.erase i)).green = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2
      (Stops.det_ne_zero (net.restrict (Finset.univ.erase i)) ht'))
  have h3 : Matrix.vecMul (fun k : ↥(Finset.univ.erase i) => net.green i k.1)
      (1 - (net.restrict (Finset.univ.erase i)).P)
      = fun l : ↥(Finset.univ.erase i) => net.green i i * net.P i l.1 := by
    funext l
    have hl : l.1 ≠ i := Finset.ne_of_mem_erase l.2
    have e := congrFun (congrFun h1 i) l.1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.one_apply_ne hl.symm,
      Matrix.mul_apply] at e
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply]
    have e2 : Matrix.vecMul (fun k : ↥(Finset.univ.erase i) => net.green i k.1)
        (net.restrict (Finset.univ.erase i)).P l
        = ∑ k ∈ Finset.univ.erase i, net.green i k * net.P k l.1 := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
      refine Finset.sum_congr rfl fun k _ => ?_
      change net.green i k.1 * (net.restrict (Finset.univ.erase i)).P k l = _
      rw [Restr.P_restrict]
    rw [e2]
    have e3 := Finset.sum_erase_add Finset.univ (fun k => net.green i k * net.P k l.1)
      (Finset.mem_univ i)
    linarith
  have h4 := congrArg (fun v => Matrix.vecMul v (net.restrict (Finset.univ.erase i)).green) h3
  simp only [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one] at h4
  have h5 := congrFun h4 j
  change net.green i j.1 = ∑ k : ↥(Finset.univ.erase i),
    net.green i i * net.P i k.1 * (net.restrict (Finset.univ.erase i)).green k j at h5
  rw [h5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### An ordinary addition which reads only the future -/

section Addition

variable {W : Type} [Fintype W] [DecidableEq W] {B : W → Type}
  [∀ i, Fintype (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSingletonClass (B i)]

/-- The environment with the given bits at index zero. -/
def setBits (x : W → Bool) (ω : Env B) : Env B :=
  (ω.1, fun k => Function.update (ω.2 k) 0 (x k))

/-- An environment with the given future. -/
def unfut (f : Chain.Fwd B) : Env B :=
  (fun i n => f.1 i (n.toNat - 1), fun i n => f.2 i (n.toNat - 1))

/-- The least number of jumps at `j` over the nonnegative supersolutions. -/
noncomputable def jumps (net : Net W B) (t : W → ℤ) (j : W) (ω : Env B) : ℝ≥0∞ :=
  ⨅ z : W → ℤ, if 0 ≤ z ∧ t ≤ net.H ω z then ((dL ω.2 z j).toNat : ℝ≥0∞) else ⊤

omit [Fintype W] [DecidableEq W] in
private lemma dL_at (b : Bits W) (z : W → ℤ) (k : W) :
    dL b z k = z k - (if b k (z k) then 1 else 0) - (0 - if b k 0 then 1 else 0) := rfl

private lemma ind_bounds (c : Bool) :
    0 ≤ (if c then (1 : ℤ) else 0) ∧ (if c then (1 : ℤ) else 0) ≤ 1 := by
  cases c <;> simp

omit [Fintype W] [DecidableEq W] in
private lemma dL_nn (b : Bits W) (z : W → ℤ) (hz : 0 ≤ z) : 0 ≤ dL b z := by
  intro k
  have h : 0 ≤ z k := hz k
  rw [Pi.zero_apply, dL_at]
  have h1 := ind_bounds (b k (z k))
  have h2 := ind_bounds (b k 0)
  rcases h.eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · have h3 : 1 ≤ z k := by omega
    revert h1 h2
    cases b k (z k) <;> cases b k 0 <;> simp <;> omega

omit [Fintype W] [DecidableEq W] [∀ i, Fintype (B i)] [∀ i, MeasurableSpace (B i)]
  [∀ i, MeasurableSingletonClass (B i)] in
lemma dL_setBits_mono {x y : W → Bool} (h : x ≤ y) (ω : Env B) (z : W → ℤ) (hz : 0 ≤ z) :
    dL (setBits x ω).2 z ≤ dL (setBits y ω).2 z := by
  intro k
  have h0 : 0 ≤ z k := hz k
  rw [dL_at, dL_at]
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · have hk := h k
    simp only [setBits, Function.update_self, Function.update_of_ne h0.ne']
    revert hk
    cases x k <;> cases y k <;> simp

omit [DecidableEq W] [∀ i, Fintype (B i)] [∀ i, MeasurableSingletonClass (B i)] in
lemma jumps_mono (net : Net W B) (t : W → ℤ) (j : W) (ω : Env B) {x y : W → Bool}
    (h : x ≤ y) : jumps net t j (setBits x ω) ≤ jumps net t j (setBits y ω) := by
  refine le_iInf fun z => ?_
  split_ifs with hz
  swap
  · exact le_top
  have hd := dL_setBits_mono h ω z hz.1
  have hH : net.H (setBits y ω) z ≤ net.H (setBits x ω) z :=
    sub_le_sub_left (Least.arr_mono net ω.1 hd) z
  refine (iInf_le _ z).trans ?_
  rw [ite_eq_left ⟨hz.1, hz.2.trans hH⟩]
  exact_mod_cast Int.toNat_le_toNat (hd j)

omit [DecidableEq W] [∀ i, Fintype (B i)] [∀ i, MeasurableSpace (B i)]
  [∀ i, MeasurableSingletonClass (B i)] in
lemma jumps_future (net : Net W B) (t : W → ℤ) (j : W) (x : W → Bool) (ω : Env B) :
    jumps net t j (setBits x (unfut (Chain.fwd ω))) = jumps net t j (setBits x ω) := by
  refine iInf_congr fun z => ?_
  by_cases hz : 0 ≤ z
  swap
  · rw [ite_eq_right fun h => hz h.1, ite_eq_right fun h => hz h.1]
  have hidx : ∀ n : ℤ, 0 < n → (((n.toNat - 1 : ℕ) : ℤ) + 1) = n := fun n hn => by omega
  have hb : ∀ (k : W) (n : ℤ), 0 ≤ n →
      (setBits x (unfut (Chain.fwd ω))).2 k n = (setBits x ω).2 k n := by
    intro k n hn
    rcases hn.eq_or_lt with h0 | h0
    · simp [← h0, setBits]
    · simp only [setBits, Function.update_of_ne h0.ne']
      change ω.2 k (((n.toNat - 1 : ℕ) : ℤ) + 1) = ω.2 k n
      rw [hidx n h0]
  have hd : dL (setBits x (unfut (Chain.fwd ω))).2 z = dL (setBits x ω).2 z := by
    funext k
    rw [dL_at, dL_at, hb k (z k) (hz k), hb k 0 le_rfl]
  have ha : net.arr (setBits x (unfut (Chain.fwd ω))).1 (dL (setBits x ω).2 z)
      = net.arr (setBits x ω).1 (dL (setBits x ω).2 z) := by
    funext l
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 : 0 ≤ dL (setBits x ω).2 z k := dL_nn _ z hz k
    unfold ArwStacks.count
    rw [Finset.Ioc_eq_empty (a := dL (setBits x ω).2 z k) (b := 0) (by omega)]
    refine congrArg (· - _) (Finset.sum_congr rfl fun n hn => ?_)
    have hn' := (Finset.mem_Ioc.1 hn).1
    have e : (setBits x (unfut (Chain.fwd ω))).1 k n = (setBits x ω).1 k n := by
      change ω.1 k (((n.toNat - 1 : ℕ) : ℤ) + 1) = ω.1 k n
      rw [hidx n hn']
    rw [e]
  have hH : net.H (setBits x (unfut (Chain.fwd ω))) z = net.H (setBits x ω) z := by
    unfold Net.H
    rw [hd, ha]
  rw [hH, hd]

omit [Fintype W] [DecidableEq W] [∀ i, Fintype (B i)] [∀ i, MeasurableSpace (B i)]
  [∀ i, MeasurableSingletonClass (B i)] in
lemma setBits_self (ω : Env B) : setBits (bits0 ω) ω = ω := by
  refine Prod.ext rfl (funext fun k => ?_)
  exact Function.update_eq_self _ _

omit [Fintype W] [DecidableEq W] [∀ i, Fintype (B i)] [∀ i, MeasurableSingletonClass (B i)] in
private lemma measurable_unfut : Measurable (unfut (B := B)) := by
  refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
    (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)

omit [Fintype W] [DecidableEq W] [∀ i, Fintype (B i)] [∀ i, MeasurableSingletonClass (B i)] in
lemma measurable_setBits (x : W → Bool) : Measurable (setBits (B := B) x) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun k => Measurable.of_eval fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Function.update_self]
    exact measurable_const
  · simp only [Function.update_of_ne hn]
    exact (measurable_pi_apply n).comp ((measurable_pi_apply k).comp measurable_snd)

lemma measurable_jumps (net : Net W B) (t : W → ℤ) (j : W) :
    Measurable (jumps net t j) := by
  refine Measurable.iInf fun z => ?_
  have hd := AllMeas.measurable_dL (A := B) z
  have hH : Measurable fun ω : Env B => net.H ω z := by
    refine measurable_pi_iff.2 fun l => ?_
    change Measurable fun ω : Env B => z l - net.arr ω.1 (dL ω.2 z) l
    exact measurable_const.sub (AllMeas.measurable_arrDep net _ hd l)
  refine Measurable.ite ?_ ((measurable_of_countable fun m : ℤ => (m.toNat : ℝ≥0∞)).comp
    ((measurable_pi_apply j).comp hd)) measurable_const
  exact (MeasurableSet.const _).inter ((Set.to_countable {y : W → ℤ | t ≤ y}).measurableSet.preimage
    hH)

end Addition

/-! ### The future may be drawn afresh -/

lemma lintegral_fresh (S : Sys) (hF : FreshFutureIID S.net)
    [IsFiniteMeasure S.law] (Φ : (S.V → Bool) × Chain.Fwd S.A → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (bits0 ω, Chain.fwd ω) ∂S.law
      = ∫⁻ ω, ∫⁻ ω', Φ (bits0 ω, Chain.fwd ω') ∂S.net.law (iidBits S.s) ∂S.law := by
  set past : Env S.A → (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) :=
    fun ω => (fun i k => ω.1 i (-(k : ℤ)), fun i k => ω.2 i (-(k : ℤ))) with hpast
  obtain ⟨hind, hmap⟩ := hF S.transient S.s
  change IndepFun Chain.fwd past S.law at hind
  change Measure.map Chain.fwd S.law = Measure.map Chain.fwd (S.net.law (iidBits S.s)) at hmap
  have hp : Measurable past := by
    refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
      (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)
  have hf : Measurable (Chain.fwd (A := S.A)) := by
    refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
      (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)
  set q : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) → (S.V → Bool) := fun p i => p.2 i 0 with hq
  have hqm : Measurable q := Measurable.of_eval fun i =>
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)
  have hbits : ∀ ω : Env S.A, bits0 ω = q (past ω) := fun ω => by
    funext i
    simp [bits0, hq, hpast]
  have hm : Measurable fun p : (((∀ i, ℕ → S.A i) × (S.V → ℕ → Bool)) × Chain.Fwd S.A) =>
      Φ (q p.1, p.2) := hΦ.comp ((hqm.comp measurable_fst).prodMk measurable_snd)
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hf.aemeasurable).1
    hind.symm
  have : IsFiniteMeasure (Measure.map Chain.fwd (S.net.law (iidBits S.s))) :=
    hmap ▸ inferInstance
  simp only [hbits]
  rw [← lintegral_map hm (hp.prodMk hf), hjoint, lintegral_prod _ hm.aemeasurable, hmap,
    lintegral_map hm.lintegral_prod_right' hp]
  refine lintegral_congr fun ω => ?_
  exact lintegral_map (hΦ.comp ((measurable_const (a := q (past ω))).prodMk measurable_id)) hf

/-! ### The lower bound -/

/-- The network without `i`. -/
private noncomputable abbrev without (S : Sys) (i : S.V)
    (hT : RestrictTransient (V := S.V) (A := S.A)) : Sys where
  V := ↥(Finset.univ.erase i)
  A := fun k => S.A k.1
  net := S.net.restrict (Finset.univ.erase i)
  s := fun k => S.s k.1
  transient := hT S.net S.transient _
  zeroDiag := fun k => by rw [Restr.P_restrict]; exact S.zeroDiag _
  s_pos := fun k => S.s_pos _
  s_lt := fun k => S.s_lt _

private lemma prob_law (hShared : SharedUsed) (S : Sys) : IsProbabilityMeasure S.law := by
  obtain ⟨-, -, -, -, -, -, -, -, hsel, -, -, -, -, -, -, -, -, hbs, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  have hstat : Stationary (iidBits S.s) := hbs.1 S.s
  have : IsProbabilityMeasure (iidBits S.s) := hstat.prob
  have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (S.net.law (iidBits S.s)) := by unfold Net.law; infer_instance
  obtain ⟨hdet, -, hG⟩ := hsel hstat S.transient
  refine cond_isProbabilityMeasure ?_
  rw [hG]
  exact (ENNReal.ofReal_pos.2 hdet).ne'

private lemma measurable_bits0 (S : Sys) : Measurable (bits0 (A := S.A)) :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)

/-- The mean number of jumps at `j` of the addition of a particle at `l`. -/
private lemma lintegral_jumps (hShared : SharedUsed) (hRest : RestUsed) (T : Sys) (l j : T.V) :
    ∫⁻ ω, jumps T.net (Pi.single l 1) j ω ∂T.law = ENNReal.ofReal (T.net.green l j) := by
  obtain ⟨hA, -, -, -, hLE, -, -, -, -, -, -, -, -, -, -, -, -, hbs, -, -⟩ :=
    hShared.1 T (iidBits T.s)
  obtain ⟨-, hZ, hMJ, -⟩ := hRest T (iidBits T.s)
  have hst : Stationary (iidBits T.s) := hbs.1 T.s
  obtain ⟨hint, heq⟩ := hMJ hst T.transient (Pi.single l 1) j
  change Integrable _ T.law at hint
  change ∫ ω, _ ∂T.law = _ at heq
  have h1 : ∀ᵐ ω ∂T.law, ω ∈ T.net.Gev := ae_cond_mem hA.2.1
  have h2 : ∀ᵐ ω ∂T.law, ∀ t : T.V → ℤ, ∃ z, IsLeast {z | t ≤ T.net.H ω z} z :=
    cond_absolutelyContinuous.ae_le ((hLE hst T.transient).mono fun ω h t => (h t).2.2)
  have ht : (0 : T.V → ℤ) ≤ Pi.single l 1 := Pi.single_nonneg.2 zero_le_one
  have hae : ∀ᵐ ω ∂T.law, 0 ≤ (dL ω.2 (T.net.zL ω (Pi.single l 1)) j : ℝ) ∧
      jumps T.net (Pi.single l 1) j ω
        = ENNReal.ofReal (dL ω.2 (T.net.zL ω (Pi.single l 1)) j : ℝ) := by
    filter_upwards [h1, h2] with ω hω hex
    obtain ⟨z, hz⟩ := hex (Pi.single l 1)
    have hzL : T.net.zL ω (Pi.single l 1) = z := by
      have h : ∃ z, IsLeast {z | Pi.single l 1 ≤ T.net.H ω z} z := ⟨z, hz⟩
      unfold Net.zL least
      rw [dite_eq_left h]
      exact h.choose_spec.unique hz
    have hz0 : 0 ≤ z := (hZ ω hω).2 (show (0 : T.V → ℤ) ≤ T.net.H ω z from ht.trans hz.1)
    have hd : 0 ≤ dL ω.2 z j := dL_nn ω.2 z hz0 j
    rw [hzL]
    refine ⟨by exact_mod_cast hd, ?_⟩
    have e : ENNReal.ofReal (dL ω.2 z j : ℝ) = ((dL ω.2 z j).toNat : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hd).symm
    rw [e]
    refine le_antisymm ((iInf_le _ z).trans_eq (ite_eq_left ⟨hz0, hz.1⟩)) (le_iInf fun y => ?_)
    split_ifs with hy
    swap
    · exact le_top
    have h3 : dL ω.2 z j ≤ dL ω.2 y j :=
      sub_le_sub_right (Compare.dep_mono _ (hz.2 hy.2)) (dep ω.2 0) j
    exact_mod_cast Int.toNat_le_toNat h3
  rw [lintegral_congr_ae (hae.mono fun ω h => h.2),
    ← ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun ω h => h.1), heq,
    Finset.sum_eq_single l]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

/-- The letter of index one at `i` is independent of the network without `i`. -/
private lemma lintegral_letter (hShared : SharedUsed) (S : Sys) (i : S.V)
    (l : ↥(Finset.univ.erase i))
    (Y : Env (fun k : ↥(Finset.univ.erase i) => S.A k.1) → ℝ≥0∞) (hY : Measurable Y) :
    ∫⁻ ω, (if S.net.head i (ω.1 i 1) = some l.1
        then Y (restrictEnv (Finset.univ.erase i) ω) else 0) ∂S.net.law (iidBits S.s)
      = ENNReal.ofReal (S.net.P i l.1)
        * ∫⁻ ω, Y ω ∂(S.net.restrict (Finset.univ.erase i)).law (iidBits fun k => S.s k.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbs, hRL, -⟩ :=
    hShared.1 S (iidBits S.s)
  have hst : Stationary (iidBits S.s) := hbs.1 S.s
  have : IsProbabilityMeasure (iidBits S.s) := hst.prob
  have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (S.net.law (iidBits S.s)) := by unfold Net.law; infer_instance
  have hb : restrictBits (Finset.univ.erase i) (iidBits S.s)
      = iidBits fun k : ↥(Finset.univ.erase i) => S.s k.1 := by
    unfold restrictBits iidBits
    exact (Measure.infinitePi_map_restrict
      (μ := fun i => Measure.infinitePi fun _ : ℤ => (coin (S.s i)).toMeasure)
      (I := Finset.univ.erase i)).trans (Measure.infinitePi_eq_pi
        (μ := fun k : ↥(Finset.univ.erase i) =>
          Measure.infinitePi fun _ : ℤ => (coin (S.s k.1)).toMeasure)).symm
  have hR := hRL S.net (iidBits S.s) hst (Finset.univ.erase i)
  rw [hb] at hR
  have hlet := redrawLetter_preserving S.net (iidBits S.s) i 1
  set T : Set (S.A i) := {a | S.net.head i a = some l.1} with hT
  have hfm : Measurable fun ω : Env S.A => if S.net.head i (ω.1 i 1) = some l.1
      then Y (restrictEnv (Finset.univ.erase i) ω) else 0 := by
    refine Measurable.ite ?_ (hY.comp hR.measurable) measurable_const
    exact (Set.toFinite T).measurableSet.preimage
      ((measurable_pi_apply 1).comp ((measurable_pi_apply i).comp measurable_fst))
  have he : ∀ q : S.A i × Env S.A,
      (if S.net.head i ((redrawLetter i 1 q).1 i 1) = some l.1
        then Y (restrictEnv (Finset.univ.erase i) (redrawLetter i 1 q)) else 0)
      = T.indicator 1 q.1 * Y (restrictEnv (Finset.univ.erase i) q.2) := by
    intro q
    have e1 : (redrawLetter i 1 q).1 i 1 = q.1 := by simp [redrawLetter]
    have e2 : restrictEnv (Finset.univ.erase i) (redrawLetter i 1 q)
        = restrictEnv (Finset.univ.erase i) q.2 := by
      refine Prod.ext (funext fun k => ?_) rfl
      exact Function.update_of_ne (Finset.ne_of_mem_erase k.2) _ _
    rw [e1, e2]
    by_cases h : S.net.head i q.1 = some l.1
    · rw [ite_eq_left h, Set.indicator_of_mem (show q.1 ∈ T from h), Pi.one_apply, one_mul]
    · rw [ite_eq_right h, Set.indicator_of_notMem (show q.1 ∉ T from h), zero_mul]
  have hp : (S.net.p i).toMeasure T = ENNReal.ofReal (S.net.P i l.1) := by
    rw [PMF.toMeasure_apply_fintype]
    simp only [Net.P, Matrix.of_apply]
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Set.indicator_apply]
    by_cases h : S.net.head i a = some l.1
    · rw [ite_eq_left (show a ∈ T from h), ite_eq_left h,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    · rw [ite_eq_right (show a ∉ T from h), ite_eq_right h, ENNReal.ofReal_zero]
  have hi : Measurable (T.indicator (1 : S.A i → ℝ≥0∞)) := measurable_of_countable _
  rw [← hlet.lintegral_comp hfm, lintegral_congr he]
  refine (lintegral_prod_mul (ν := S.net.law (iidBits S.s)) hi.aemeasurable
    (hY.comp hR.measurable).aemeasurable).trans ?_
  exact congrArg₂ (· * ·) ((lintegral_indicator_one (Set.toFinite T).measurableSet).trans hp)
    (hR.lintegral_comp hY)

/-- The forced operation makes at least the jumps of the addition on the network without `i`. -/
private lemma jumps_le_forced (S : Sys) (i : S.V) (l j : ↥(Finset.univ.erase i)) (ω : Env S.A)
    (z : S.V → ℤ) (hz : 0 ≤ z) (hsup : S.delivered i ω ≤ S.net.H (S.forcedEnv i ω) z)
    (hl : S.net.head i (ω.1 i 1) = some l.1) :
    jumps (S.net.restrict (Finset.univ.erase i)) (Pi.single l 1) j
        (restrictEnv (Finset.univ.erase i) ω)
      ≤ ((dL (S.forcedEnv i ω).2 z j.1).toNat : ℝ≥0∞) := by
  have hdir : ∀ k, k ≠ i → (S.forcedEnv i ω).1 k = ω.1 k := by
    intro k hk
    funext n
    change ω.1 k ((Pi.single i 1 : S.V → ℤ) k + n) = ω.1 k n
    rw [Pi.single_eq_of_ne hk, zero_add]
  have hbit : ∀ k, k ≠ i → (S.forcedEnv i ω).2 k = ω.2 k := by
    intro k hk
    funext n
    simp [Sys.forcedEnv, ArwStacks.shift, shiftBits, flipBit, Function.update_of_ne hk]
  have hd : ∀ k : ↥(Finset.univ.erase i),
      dL (restrictEnv (Finset.univ.erase i) ω).2 (fun m => z m.1) k
        = dL (S.forcedEnv i ω).2 z k.1 := by
    intro k
    rw [dL_at, dL_at, hbit k.1 (Finset.ne_of_mem_erase k.2)]
    rfl
  refine (iInf_le _ fun m : ↥(Finset.univ.erase i) => z m.1).trans ?_
  rw [ite_eq_left, hd j]
  refine ⟨fun m => hz m.1, fun k => ?_⟩
  have h := hsup k.1
  have hk : S.delivered i ω k.1 = (Pi.single l 1 : ↥(Finset.univ.erase i) → ℤ) k := by
    unfold Sys.delivered
    rw [hl]
    rcases eq_or_ne k l with rfl | hne
    · simp
    · rw [Pi.single_eq_of_ne hne, ite_eq_right]
      exact fun h => hne (Subtype.ext (Option.some.inj h).symm)
  have hhead : ∀ m : ↥(Finset.univ.erase i),
      {a | (S.net.restrict (Finset.univ.erase i)).head m a = some k}
        = {a | S.net.head m.1 a = some k.1} := by
    intro m
    ext a
    change (S.net.head m.1 a).bind (fun j => if h : j ∈ Finset.univ.erase i
      then some ⟨j, h⟩ else none) = some k ↔ S.net.head m.1 a = some k.1
    rcases S.net.head m.1 a with _ | b
    · simp
    · simp only [Option.bind_some, Option.some.injEq]
      split_ifs with hb
      · rw [Option.some.injEq, Subtype.ext_iff]
      · simp only [false_iff]
        exact fun h => hb (h ▸ k.2)
  have harr : (S.net.restrict (Finset.univ.erase i)).arr (restrictEnv (Finset.univ.erase i) ω).1
        (dL (restrictEnv (Finset.univ.erase i) ω).2 fun m => z m.1) k
      ≤ S.net.arr (S.forcedEnv i ω).1 (dL (S.forcedEnv i ω).2 z) k.1 := by
    unfold Net.arr
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
      ← Finset.sum_coe_sort (Finset.univ.erase i)]
    refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) ?_
    · rw [hdir m.1 (Finset.ne_of_mem_erase m.2), hhead m, hd m]
      rfl
    · have h0 : 0 ≤ dL (S.forcedEnv i ω).2 z i := dL_nn _ z hz i
      refine le_trans (le_of_eq ?_) (Least.count_mono _ _ h0)
      simp [ArwStacks.count]
  rw [← hk]
  refine h.trans ?_
  change z k.1 - _ ≤ z k.1 - _
  exact sub_le_sub_left harr _

set_option maxHeartbeats 1000000 in
theorem pM3_holds : pM3 := by
  intro hShared hRest hTZ hUp hFirst S i j
  have := prob_law hShared S
  have hWint : Integrable (fun ω => (S.W i j ω : ℝ)) S.law := ((hUp S).1 i j).1
  have hae := ae_forced_addition hShared hRest S i
  have hW0 : ∀ᵐ ω ∂S.law, (0 : ℝ) ≤ S.W i j ω :=
    hae.mono fun ω h => by exact_mod_cast (h.1 j).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hRT⟩ :=
    hShared.1 S (iidBits S.s)
  set T := without S i hRT with hT
  have hTprob : IsProbabilityMeasure T.law := prob_law hShared T
  have hπ : T.net.stat (iidBits T.s) = Measure.map bits0 T.law := (hTZ T).symm
  have hFI := hFirst S i
  change ∀ g : (T.V → Bool) → ℝ, Monotone g → (∀ η, 0 ≤ g η) →
    S.s i * ∫ η, g η ∂T.net.stat (iidBits T.s)
      ≤ ∫ ω, Sys.num (bits0 ω i) * g (fun k => bits0 ω k.1) ∂S.law at hFI
  by_cases hj : j = i
  · subst hj
    have hs : S.s j ≤ ∫ ω, (S.W j j ω : ℝ) ∂S.law := by
      have h := hFI (fun _ => 1) monotone_const fun _ => zero_le_one
      have : IsProbabilityMeasure (T.net.stat (iidBits T.s)) := by
        rw [hπ]
        exact (Measure.isProbabilityMeasure_map_iff (measurable_bits0 T).aemeasurable).2 hTprob
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
      refine h.trans (integral_mono_of_nonneg ?_ hWint ?_)
      · exact Filter.Eventually.of_forall fun ω => by
          dsimp only [Pi.zero_apply]
          unfold Sys.num
          split_ifs <;> norm_num
      filter_upwards [hae, hW0] with ω h h0
      by_cases hbit : ω.2 j 0 = true
      swap
      · have : Sys.num (bits0 ω j) = 0 := by simp [Sys.num, bits0, hbit]
        rw [this]
        exact h0
      have h1 : Sys.num (bits0 ω j) = 1 := by simp [Sys.num, bits0, hbit]
      have h2 : 0 ≤ dL (S.forcedEnv j ω).2 (S.forcedZ j ω) j := dL_nn _ _ (h.2.2 hbit).1 j
      have h3 : 1 ≤ S.W j j ω := by
        rw [Sys.W, ite_eq_left hbit, ite_eq_left rfl]
        omega
      rw [h1]
      exact_mod_cast h3
    refine le_trans ?_ hs
    rcases eq_or_ne (S.net.green j j) 0 with h | h
    · rw [h, mul_zero]
      exact (S.s_pos j).le
    · rw [div_mul_cancel₀ _ h]
  rcases eq_or_ne (S.net.green i i) 0 with hG0 | hG0
  · rw [hG0, div_zero, zero_mul]
    exact integral_nonneg_of_ae hW0
  set j' : T.V := ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩ with hj'
  have hG := green_through S.net S.transient i T.transient j'
  change S.net.green i j = S.net.green i i
    * ∑ l : T.V, S.net.P i l.1 * T.net.green l j' at hG
  have hgoal : S.s i / S.net.green i i * S.net.green i j
      = ∑ l : T.V, S.net.P i l.1 * (S.s i * T.net.green l j') := by
    rw [hG, ← mul_assoc, div_mul_cancel₀ _ hG0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hgoal]
  have hfreshT : FreshFutureIID T.net := (hRest T (iidBits T.s)).1
  have hfreshS : FreshFutureIID S.net := (hRest S (iidBits S.s)).1
  -- For a fixed cut-off `N`.
  have hN : ∀ N : ℕ, ∑ l : T.V, ENNReal.ofReal (S.net.P i l.1) * (ENNReal.ofReal (S.s i)
        * ∫⁻ ω, min (N : ℝ≥0∞) (jumps T.net (Pi.single l 1) j' ω) ∂T.law)
      ≤ ∫⁻ ω, ENNReal.ofReal (S.W i j ω) ∂S.law := by
    intro N
    set g : T.V → (T.V → Bool) → ℝ≥0∞ := fun l x =>
      ∫⁻ ω', min (N : ℝ≥0∞) (jumps T.net (Pi.single l 1) j' (setBits x ω'))
        ∂T.net.law (iidBits T.s) with hg
    have hYm : ∀ (l : T.V) (x : T.V → Bool), Measurable fun ω' : Env T.A =>
        min (N : ℝ≥0∞) (jumps T.net (Pi.single l 1) j' (setBits x ω')) := fun l x =>
      measurable_const.min ((measurable_jumps _ _ _).comp (measurable_setBits x))
    have hgN : ∀ l x, g l x ≠ ⊤ := by
      intro l x
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbs, -, -⟩ :=
        hShared.1 T (iidBits T.s)
      have : IsProbabilityMeasure (iidBits T.s) := (hbs.1 T.s).prob
      have : IsProbabilityMeasure T.net.dirLaw := by unfold Net.dirLaw; infer_instance
      have : IsProbabilityMeasure (T.net.law (iidBits T.s)) := by unfold Net.law; infer_instance
      refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) ?_
      refine (lintegral_mono fun ω' => min_le_left _ _).trans ?_
      simp
    have ha : ∀ l, ∫⁻ ω, g l (bits0 ω) ∂T.law
        = ∫⁻ ω, min (N : ℝ≥0∞) (jumps T.net (Pi.single l 1) j' ω) ∂T.law := by
      intro l
      have hΦ : Measurable fun p : (T.V → Bool) × Chain.Fwd T.A =>
          min (N : ℝ≥0∞) (jumps T.net (Pi.single l 1) j' (setBits p.1 (unfut p.2))) :=
        measurable_from_prod_countable_right
          (f := fun p : (T.V → Bool) × Chain.Fwd T.A =>
            min (N : ℝ≥0∞) (jumps T.net (Pi.single l 1) j' (setBits p.1 (unfut p.2))))
          fun x => (hYm l x).comp measurable_unfut
      have h := lintegral_fresh T hfreshT _ hΦ
      simp only [jumps_future, setBits_self] at h
      exact h.symm
    have hb : ∀ l, ENNReal.ofReal (S.s i) * ∫⁻ ω, g l (bits0 ω) ∂T.law
        ≤ ∫⁻ ω, (if bits0 ω i = true then g l (fun k => bits0 ω k.1) else 0) ∂S.law := by
      intro l
      have hmono : Monotone fun x => (g l x).toReal := fun x y hxy =>
        ENNReal.toReal_mono (hgN l y)
          (lintegral_mono fun ω' => min_le_min le_rfl (jumps_mono _ _ _ _ hxy))
      have h := hFI _ hmono fun _ => ENNReal.toReal_nonneg
      have hgm : Measurable (g l) := measurable_of_countable _
      have e1 : ∫ η, (g l η).toReal ∂T.net.stat (iidBits T.s)
          = (∫⁻ ω, g l (bits0 ω) ∂T.law).toReal := by
        rw [hπ, integral_toReal hgm.aemeasurable
          (Filter.Eventually.of_forall fun x => (hgN l x).lt_top),
          lintegral_map hgm (measurable_bits0 T)]
      have hsm : Measurable fun ω : Env S.A => fun k : T.V => bits0 ω k.1 :=
        Measurable.of_eval fun k => (measurable_pi_apply k.1).comp (measurable_bits0 S)
      have him : Measurable fun ω : Env S.A =>
          if bits0 ω i = true then g l (fun k => bits0 ω k.1) else 0 :=
        Measurable.ite ((measurableSet_singleton true).preimage
          ((measurable_pi_apply i).comp (measurable_bits0 S))) (hgm.comp hsm) measurable_const
      have hfin : ∀ ω : Env S.A,
          (if bits0 ω i = true then g l (fun k => bits0 ω k.1) else 0) < ⊤ := fun ω => by
        split_ifs
        exacts [(hgN l _).lt_top, ENNReal.zero_lt_top]
      have e2 : ∫ ω, Sys.num (bits0 ω i) * (g l (fun k => bits0 ω k.1)).toReal ∂S.law
          = (∫⁻ ω, (if bits0 ω i = true then g l (fun k => bits0 ω k.1) else 0)
              ∂S.law).toReal := by
        rw [← integral_toReal him.aemeasurable (Filter.Eventually.of_forall hfin)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        unfold Sys.num
        by_cases hbit : bits0 ω i = true
        · simp [hbit]
        · simp [hbit]
      rw [e1, e2] at h
      have h1 : ∫⁻ ω, g l (bits0 ω) ∂T.law ≠ ⊤ := by
        rw [ha l]
        refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) ?_
        refine (lintegral_mono fun ω' => min_le_left _ _).trans ?_
        simp
      have h2 : ∫⁻ ω, (if bits0 ω i = true then g l (fun k => bits0 ω k.1) else 0) ∂S.law
          ≠ ⊤ := by
        refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) ?_
        refine (lintegral_mono (g := fun _ => (N : ℝ≥0∞)) fun ω => ?_).trans (by simp)
        split_ifs
        swap
        · exact zero_le
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbs, -, -⟩ :=
          hShared.1 T (iidBits T.s)
        have : IsProbabilityMeasure (iidBits T.s) := (hbs.1 T.s).prob
        have : IsProbabilityMeasure T.net.dirLaw := by unfold Net.dirLaw; infer_instance
        have : IsProbabilityMeasure (T.net.law (iidBits T.s)) := by unfold Net.law; infer_instance
        refine (lintegral_mono fun ω' => min_le_left _ _).trans ?_
        simp
      have h3 := ENNReal.ofReal_le_ofReal h
      rwa [ENNReal.ofReal_mul (S.s_pos i).le, ENNReal.ofReal_toReal h1,
        ENNReal.ofReal_toReal h2] at h3
    set Φ : T.V → (S.V → Bool) × Chain.Fwd S.A → ℝ≥0∞ := fun l p =>
      if p.1 i = true then
        (if S.net.head i (p.2.1 i 0) = some l.1 then
          min (N : ℝ≥0∞) (jumps T.net (Pi.single l 1) j' (setBits (fun k => p.1 k.1)
            (restrictEnv (Finset.univ.erase i) (unfut p.2)))) else 0)
      else 0 with hΦdef
    have hrm : Measurable (restrictEnv (A := S.A) (Finset.univ.erase i)) := by
      refine Measurable.prodMk (Measurable.of_eval fun k => ?_) (Measurable.of_eval fun k => ?_)
      · exact (measurable_pi_apply k.1).comp measurable_fst
      · exact (measurable_pi_apply k.1).comp measurable_snd
    have hΦm : ∀ l, Measurable (Φ l) := by
      intro l
      refine measurable_from_prod_countable_right (f := Φ l) fun x => ?_
      change Measurable fun f : Chain.Fwd S.A => if x i = true then _ else 0
      refine Measurable.ite (MeasurableSet.const _) (Measurable.ite ?_ ?_ measurable_const)
        measurable_const
      · exact (Set.toFinite {a | S.net.head i a = some l.1}).measurableSet.preimage
          ((measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_fst))
      · exact (hYm l _).comp (hrm.comp measurable_unfut)
    have hc : ∀ l, ENNReal.ofReal (S.net.P i l.1)
          * ∫⁻ ω, (if bits0 ω i = true then g l (fun k => bits0 ω k.1) else 0) ∂S.law
        = ∫⁻ ω, Φ l (bits0 ω, Chain.fwd ω) ∂S.law := by
      intro l
      rw [lintegral_fresh S hfreshS _ (hΦm l), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      by_cases hbit : bits0 ω i = true
      swap
      · simp [hΦdef, hbit]
      have e : ∀ ω' : Env S.A, Φ l (bits0 ω, Chain.fwd ω')
          = if S.net.head i (ω'.1 i 1) = some l.1 then
              min (N : ℝ≥0∞) (jumps T.net (Pi.single l 1) j' (setBits (fun k => bits0 ω k.1)
                (restrictEnv (Finset.univ.erase i) ω'))) else 0 := by
        intro ω'
        have e1 : restrictEnv (Finset.univ.erase i) (unfut (Chain.fwd ω'))
            = unfut (Chain.fwd (restrictEnv (Finset.univ.erase i) ω')) := rfl
        have e2 : (Chain.fwd ω').1 i 0 = ω'.1 i 1 := rfl
        change (if bits0 ω i = true then _ else 0) = _
        rw [ite_eq_left hbit]
        dsimp only
        rw [e2, e1]
        erw [jumps_future]
      rw [ite_eq_left hbit, lintegral_congr e]
      exact (lintegral_letter hShared S i l _ (hYm l _)).symm
    have hd : ∀ᵐ ω ∂S.law, ∑ l, Φ l (bits0 ω, Chain.fwd ω) ≤ ENNReal.ofReal (S.W i j ω) := by
      filter_upwards [hae] with ω h
      by_cases hbit : ω.2 i 0 = true
      swap
      · refine le_of_eq_of_le (Finset.sum_eq_zero fun l _ => ?_) zero_le
        exact ite_eq_right hbit
      obtain ⟨hz0, hz⟩ := h.2.2 hbit
      have hWj : ENNReal.ofReal (S.W i j ω)
          = ((dL (S.forcedEnv i ω).2 (S.forcedZ i ω) j).toNat : ℝ≥0∞) := by
        have h0 : 0 ≤ dL (S.forcedEnv i ω).2 (S.forcedZ i ω) j := dL_nn _ _ hz0 j
        have h1 : S.W i j ω = dL (S.forcedEnv i ω).2 (S.forcedZ i ω) j := by
          rw [Sys.W, ite_eq_left hbit, ite_eq_right hj, zero_add]
        rw [h1, ← ENNReal.ofReal_natCast]
        congr 1
        exact_mod_cast (Int.toNat_of_nonneg h0).symm
      have hle : ∀ l : T.V, Φ l (bits0 ω, Chain.fwd ω)
          ≤ if S.net.head i (ω.1 i 1) = some l.1 then ENNReal.ofReal (S.W i j ω) else 0 := by
        intro l
        have e1 : restrictEnv (Finset.univ.erase i) (unfut (Chain.fwd ω))
            = unfut (Chain.fwd (restrictEnv (Finset.univ.erase i) ω)) := rfl
        have e2 : (Chain.fwd ω).1 i 0 = ω.1 i 1 := rfl
        have e3 : (fun k : ↥(Finset.univ.erase i) => bits0 ω k.1)
            = bits0 (restrictEnv (Finset.univ.erase i) ω) := rfl
        change (if bits0 ω i = true then _ else 0) ≤ _
        rw [ite_eq_left (show bits0 ω i = true from hbit)]
        dsimp only
        rw [e2, e1]
        split_ifs with hhead
        swap
        · exact le_rfl
        refine (min_le_right _ _).trans ?_
        erw [jumps_future, e3, setBits_self]
        rw [hWj]
        exact jumps_le_forced S i l j' ω _ hz0 hz.1 hhead
      refine (Finset.sum_le_sum fun l _ => hle l).trans ?_
      rcases hh : S.net.head i (ω.1 i 1) with _ | b
      · simp
      by_cases hb : b ∈ Finset.univ.erase i
      · rw [Finset.sum_eq_single (⟨b, hb⟩ : T.V)]
        · simp
        · intro k _ hk
          rw [ite_eq_right]
          exact fun h => hk (Subtype.ext (Option.some.inj h).symm)
        · simp
      · refine le_of_eq_of_le (Finset.sum_eq_zero fun l _ => ?_) zero_le
        rw [ite_eq_right]
        exact fun h => hb (Option.some.inj h ▸ l.2)
    have hΦc : ∀ l, Measurable fun ω : Env S.A => Φ l (bits0 ω, Chain.fwd ω) := by
      intro l
      refine (hΦm l).comp ((measurable_bits0 S).prodMk ?_)
      refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
        (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
      · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
      · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)
    calc _ ≤ ∑ l : T.V, ∫⁻ ω, Φ l (bits0 ω, Chain.fwd ω) ∂S.law := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [← hc l, ← ha l]
          exact mul_le_mul_right (hb l) _
      _ = ∫⁻ ω, ∑ l : T.V, Φ l (bits0 ω, Chain.fwd ω) ∂S.law :=
          (lintegral_finsetSum _ fun l _ => hΦc l).symm
      _ ≤ _ := lintegral_mono_ae hd
  -- The cut-off tends to infinity.
  have hlim : ∑ l : T.V, ENNReal.ofReal (S.net.P i l.1) * (ENNReal.ofReal (S.s i)
        * ENNReal.ofReal (T.net.green l j'))
      ≤ ∫⁻ ω, ENNReal.ofReal (S.W i j ω) ∂S.law := by
    have hmono : ∀ l : T.V, Monotone fun N : ℕ =>
        ∫⁻ ω, min (N : ℝ≥0∞) (jumps T.net (Pi.single l 1) j' ω) ∂T.law := fun l a b h =>
      lintegral_mono fun ω => min_le_min (by exact_mod_cast h) le_rfl
    have hsup : ∀ l : T.V, ENNReal.ofReal (T.net.green l j')
        = ⨆ N : ℕ, ∫⁻ ω, min (N : ℝ≥0∞) (jumps T.net (Pi.single l 1) j' ω) ∂T.law := by
      intro l
      rw [← lintegral_jumps hShared hRest T l j',
        ← lintegral_iSup (fun N => measurable_const.min (measurable_jumps _ _ _))
          fun a b h ω => min_le_min (by exact_mod_cast h) le_rfl]
      refine lintegral_congr fun ω => ?_
      change _ = ⨆ N : ℕ, (N : ℝ≥0∞) ⊓ jumps T.net (Pi.single l 1) j' ω
      rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
    simp only [hsup, ENNReal.mul_iSup]
    have hm2 : ∀ l : T.V, Monotone fun N : ℕ => ENNReal.ofReal (S.net.P i l.1)
        * (ENNReal.ofReal (S.s i)
          * ∫⁻ ω, min (N : ℝ≥0∞) (jumps T.net (Pi.single l 1) j' ω) ∂T.law) :=
      fun l a b h => mul_le_mul_right (mul_le_mul_right (hmono l h) _) _
    exact (ENNReal.finsetSum_iSup_of_monotone hm2).trans_le (iSup_le hN)
  have hint : ∫⁻ ω, ENNReal.ofReal (S.W i j ω) ∂S.law
      = ENNReal.ofReal (∫ ω, (S.W i j ω : ℝ) ∂S.law) :=
    (ofReal_integral_eq_lintegral_ofReal hWint hW0).symm
  have hg0 : ∀ l : T.V, 0 ≤ T.net.green l j' := fun l => Least.green_nonneg T.net T.transient l j'
  have hp0 : ∀ l : T.V, 0 ≤ S.net.P i l.1 := fun l => Least.P_nonneg S.net i l.1
  have hs0 : 0 ≤ S.s i := (S.s_pos i).le
  rw [hint] at hlim
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hW0)).1 (le_trans (le_of_eq ?_) hlim)
  rw [ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (hp0 l) (mul_nonneg hs0 (hg0 l))]
  exact Finset.sum_congr rfl fun l _ => by
    rw [ENNReal.ofReal_mul (hp0 l), ENNReal.ofReal_mul hs0]

end ArwLower
