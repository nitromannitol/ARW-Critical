/-
T1, l.656-663: hold `i` as a sink and hold back the jumps which leave `[-ML, ML]^d`. The restricted
experiment, started from its own stationary bits, bounds the Laplace transform of the number of
arrivals at `i`.

The full solution restricted to the small set is one of the supersolutions of the restricted count.
The stationary laws are compared by the monotonicity theorem.
-/
import Hyperuniformity.RestrictedCount
import ArwMonotonicity.Main

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

namespace Restricted

/-! ### Products read along an injective map of the indices -/

private lemma infinitePi_map_inj {ι κ Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (f : κ → ι) (hf : Function.Injective f) :
    Measure.map (fun (g : ι → Ω) k => g (f k)) (Measure.infinitePi fun _ : ι => ρ)
      = Measure.infinitePi fun _ : κ => ρ := by
  have hm : Measurable fun (g : ι → Ω) k => g (f k) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have h : (fun (g : ι → Ω) k => g (f k)) ⁻¹' Set.pi s t
      = Set.pi (s.map ⟨f, hf⟩) (Function.extend f t fun _ => Set.univ) := by
    ext g
    simp [hf.extend_apply]
  rw [h, Measure.infinitePi_pi]
  · rw [Finset.prod_map]
    simp [hf.extend_apply]
  · intro v hv
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hv
    simpa [hf.extend_apply] using ht k

/-! ### The walk on a smaller set -/

variable (d : ℕ) [NeZero d] (U V : Finset (Site d))

private def incl (hUV : U ⊆ V) (u : U) : V := ⟨u.1, hUV u.2⟩

private def res (hUV : U ⊆ V) (ω : Env fun _ : V => Fin d × Bool) :
    Env fun _ : U => Fin d × Bool :=
  (fun u => ω.1 (incl d U V hUV u), fun u => ω.2 (incl d U V hUV u))

omit [NeZero d] in
private lemma incl_injective (hUV : U ⊆ V) : Function.Injective (incl d U V hUV) :=
  fun a b h => Subtype.ext (by simpa [incl] using h)

private lemma map_res (hUV : U ⊆ V) (s : ℝ) :
    Measure.map (res d U V hUV) ((gridNet d V).law (iidBits fun _ => s))
      = (gridNet d U).law (iidBits fun _ => s) := by
  have hinj := incl_injective d U V hUV
  have h1 := infinitePi_map_inj
    (Measure.infinitePi fun _ : ℤ => (PMF.uniformOfFintype (Fin d × Bool)).toMeasure)
    (incl d U V hUV) hinj
  have h2 := infinitePi_map_inj
    (Measure.infinitePi fun _ : ℤ => (coin s).toMeasure) (incl d U V hUV) hinj
  unfold Net.law Net.dirLaw iidBits
  simp only [gridNet]
  rw [← h1, ← h2, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rfl

private lemma head_eq (W : Finset (Site d)) (l : W) (a : Fin d × Bool) (j : W) :
    (gridNet d W).head l a = some j ↔ nbr (l : Site d) a = (j : Site d) := by
  change (if h : nbr (l : Site d) a ∈ W then some (⟨_, h⟩ : W) else none) = some j ↔ _
  split_ifs with h
  · rw [Option.some.injEq, Subtype.ext_iff]
  · exact ⟨fun h' => by simp at h', fun e => (h (e ▸ j.2)).elim⟩

omit [NeZero d] in
private lemma sum_incl_le (hUV : U ⊆ V) (f : V → ℤ) (hf : ∀ v, 0 ≤ f v) :
    ∑ u, f (incl d U V hUV u) ≤ ∑ v, f v := by
  rw [← Finset.sum_image (f := f) (g := incl d U V hUV) (s := Finset.univ)
    fun a _ b _ h => incl_injective d U V hUV h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hf v

private lemma count_nonneg' {α : Type*} (s : ℤ → α) (T : Set α) {l : ℤ} (hl : 0 ≤ l) :
    0 ≤ ArwStacks.count s T l := by
  have h := Least.count_mono s T hl
  simpa [ArwStacks.count] using h

private lemma sum_count_singleton {α : Type*} [DecidableEq α] (s : ℤ → α) (F : Finset α) (l : ℤ) :
    ∑ a ∈ F, ArwStacks.count s {a} l = ArwStacks.count s (F : Set α) l := by
  unfold ArwStacks.count
  rw [Finset.sum_sub_distrib]
  congr 1 <;>
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by simp [Finset.sum_ite_eq]

/-- The arrivals in the small set from the small set are at most those from the large set. -/
private lemma arr_res_le (hUV : U ⊆ V) (ω : Env fun _ : V => Fin d × Bool) (y : V → ℤ)
    (hy : 0 ≤ y) (j : U) :
    (gridNet d U).arr (res d U V hUV ω).1 (fun u => y (incl d U V hUV u)) j
      ≤ (gridNet d V).arr ω.1 y (incl d U V hUV j) := by
  unfold Net.arr
  refine le_of_eq_of_le (Finset.sum_congr rfl fun u _ => ?_)
    (sum_incl_le d U V hUV (fun v => ArwStacks.count (ω.1 v)
      {a | (gridNet d V).head v a = some (incl d U V hUV j)} (y v))
      fun v => count_nonneg' _ _ (hy v))
  have e : {a | (gridNet d U).head u a = some j}
      = {a | (gridNet d V).head (incl d U V hUV u) a = some (incl d U V hUV j)} := by
    ext a
    exact (head_eq d U u a j).trans (head_eq d V (incl d U V hUV u) a (incl d U V hUV j)).symm
  rw [e]
  rfl

/-- The marked jumps of the small set into `i` are among the arrivals at `i`. -/
private lemma marked_res_le (hUV : U ⊆ V) (ω : Env fun _ : V => Fin d × Bool) (y : V → ℤ)
    (i : V) :
    Net.marked (marksInto d U i) (res d U V hUV ω)
        (fun u => (fun u => y (incl d U V hUV u) : U → ℤ) u)
      ≤ ∑ u : U, ArwStacks.count (ω.1 (incl d U V hUV u))
          {a | (gridNet d V).head (incl d U V hUV u) a = some i}
          (dL (res d U V hUV ω).2 (fun u => y (incl d U V hUV u)) u) ∧
    ∀ z : V → ℤ, 0 ≤ z →
      ∑ u : U, ArwStacks.count (ω.1 (incl d U V hUV u))
          {a | (gridNet d V).head (incl d U V hUV u) a = some i} (z (incl d U V hUV u))
        ≤ (gridNet d V).arr ω.1 z i := by
  constructor
  · refine le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
    have e : {a | (gridNet d V).head (incl d U V hUV u) a = some i}
        = (marksInto d U i u : Set (Fin d × Bool)) := by
      ext a
      rw [Set.mem_ofPred_eq, head_eq d V]
      simp [marksInto, incl]
    rw [e, ← sum_count_singleton]
    rfl
  · intro z hz
    exact sum_incl_le d U V hUV (fun v => ArwStacks.count (ω.1 v) {a | (gridNet d V).head v a = some i} (z v))
      fun v => count_nonneg' _ _ (hz v)

/-! ### The stationary bits of the walk and their domination -/

private lemma stat_eq (sh : SharedUsed) (lam : ℝ) (hlam : 0 < lam) (hd : 1 ≤ d)
    (x : U → Bool) :
    (gridNet d U).stat (iidBits fun _ => sleep lam) {x}
      = ENNReal.ofReal (wired d lam U x) := by
  set S := gridSys d U lam hlam
  have hP : (gridNet d U).P = (grid d lam U).P := by
    rw [sh.2.1]
    rfl
  have h := sh.1 S (iidBits S.s)
  have tl : TerminalLawARW (gridNet d U) := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have am : AllMeasurable (gridNet d U) := h.1
  have hm : Measurable fun ω => (gridNet d U).eta ω 1 := by
    refine Measurable.of_eval fun i => ?_
    have hz : Measurable fun ω => (gridNet d U).zsol ω 1 i :=
      (measurable_pi_apply i).comp (am.2.2.1 1)
    have h' : Measurable fun p : (Env fun _ : U => Fin d × Bool) × ℤ => p.1.2 i p.2 :=
      measurable_from_prod_countable_left fun k =>
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)
    exact h'.comp (measurable_id.prodMk hz)
  have e := tl (grid d lam U) (gridAdmissible d hd lam hlam U) hP 1 x
  unfold Net.stat
  rw [Measure.map_apply hm (measurableSet_singleton x)]
  exact e

omit [NeZero d] in
private lemma sum_le_of_domination (lam : ℝ) (hlam : 0 < lam) (hd : 1 ≤ d) (hUV : U ⊆ V)
    (G : (U → Bool) → ℝ≥0∞) (hG : Antitone G) (hG1 : ∀ y, G y ≤ 1) :
    ∑ x : V → Bool, ENNReal.ofReal (wired d lam V x) * G (fun u => x (incl d U V hUV u))
      ≤ ∑ y : U → Bool, ENNReal.ofReal (wired d lam U y) * G y := by
  have hne : ∀ y, G y ≠ ⊤ := fun y => ((hG1 y).trans_lt ENNReal.one_lt_top).ne
  have hw : ∀ (W : Finset (Site d)) x, 0 ≤ wired d lam W x := fun W x =>
    (lawIsProbability _ _ (gridAdmissible d hd lam hlam W) _).1 x
  have key := wiredDomination d hd lam hlam U V hUV (fun y => -(G y).toReal)
    fun a b hab => neg_le_neg (ENNReal.toReal_mono (hne a) (hG hab))
  simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff, marginal, Finset.mul_sum] at key
  have hfib : ∑ y : U → Bool, ∑ x ∈ Finset.univ.filter
        (fun x : V → Bool => x ∘ (fun u : U => (⟨u, hUV u.2⟩ : V)) = y),
        (G y).toReal * wired d lam V x
      = ∑ x : V → Bool, (G (fun u => x (incl d U V hUV u))).toReal * wired d lam V x := by
    rw [← Finset.sum_fiberwise Finset.univ
      (fun x : V → Bool => x ∘ (fun u : U => (⟨u, hUV u.2⟩ : V)))
      (fun x => (G (fun u => x (incl d U V hUV u))).toReal * wired d lam V x)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => ?_
    rw [← (Finset.mem_filter.1 hx).2]
    rfl
  rw [hfib] at key
  have conv : ∀ (w g : ℝ) (G' : ℝ≥0∞), G' ≠ ⊤ → 0 ≤ w → g = G'.toReal →
      ENNReal.ofReal w * G' = ENNReal.ofReal (g * w) := by
    intro w g G' h1 h2 h3
    rw [h3, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1, mul_comm]
  rw [Finset.sum_congr rfl fun x _ => conv _ _ _ (hne _) (hw V x) rfl,
    Finset.sum_congr rfl fun y _ => conv _ _ _ (hne _) (hw U y) rfl,
    ← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hw V x),
    ← ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (hw U y)]
  exact ENNReal.ofReal_le_ofReal key

end Restricted

open Restricted

set_option backward.isDefEq.respectTransparency false in
/-- **T1** (l.656-663): the restricted experiment on the box without `i` bounds the Laplace
transform of the odometer at `i`. -/
theorem pT1_holds : pT1 := by
  intro sh re tz d _ hd lam hlam M hM L hL V hV i hi k t ht
  have hd1 : 1 ≤ d := by omega
  set U := (box d (M * L)).erase (i : Site d) with hU
  have hUV : U ⊆ V := (Finset.erase_subset _ _).trans hV
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-t)) with hr
  have hr1 : r ≤ 1 := by
    rw [hr, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    linarith
  set SU := gridSys d U lam hlam with hSU
  set SV := gridSys d V lam hlam with hSV
  set mark := marksInto d U (i : Site d) with hmark
  set hn : U → ℕ := fun j => if (j.1 : Site d) = far d L then k else 0 with hhn
  set F : (U → Bool) × Fut SU → ℝ≥0∞ :=
    fun p => supPow SU mark (SU.int hn) r (glue SU p) with hF
  have hFm : Measurable F := (measurable_supPow SU mark _ r).comp (measurable_glue SU)
  set G : (U → Bool) → ℝ≥0∞ :=
    fun y => ∫⁻ ω, F (y, fut SU ω) ∂(gridNet d U).law (iidBits fun _ => sleep lam) with hG
  have hglue : ∀ ω : Env fun _ : U => Fin d × Bool,
      supPow SU mark (SU.int hn) r ω = F (bits0 (V := U) ω, fut SU ω) :=
    fun ω => supPow_glue SU mark _ hr1 ω
  have hGanti : Antitone G := by
    intro a b hab
    refine lintegral_mono fun ω => ?_
    refine supPow_anti SU mark _ hr1 (glue SU (a, fut SU ω)) (glue SU (b, fut SU ω))
      (fun j l hl => rfl) (fun j l hl => ?_) fun j => ?_
    · simp only [glue, ite_eq_right hl.ne']
    · simpa [glue] using hab j
  have hG1 : ∀ y, G y ≤ 1 := by
    intro y
    have hprob : IsProbabilityMeasure ((gridNet d U).law (iidBits fun _ => sleep lam)) := by
      have h := sh.1 SU (iidBits SU.s)
      have hst : Stationary (iidBits SU.s) :=
        (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 SU.s)
      have := hst.prob
      have : IsProbabilityMeasure (gridNet d U).dirLaw := by unfold Net.dirLaw; infer_instance
      exact inferInstanceAs (IsProbabilityMeasure ((gridNet d U).dirLaw.prod (iidBits SU.s)))
    refine le_trans (lintegral_mono fun ω => ?_) (by simp : ∫⁻ _, (1 : ℝ≥0∞)
      ∂(gridNet d U).law (iidBits fun _ => sleep lam) ≤ 1)
    refine iSup_le fun z => ?_
    split_ifs
    · exact pow_le_one₀ (zero_le) hr1
    · exact zero_le
  -- the right side
  have hR : SU.gen mark r hn = ∑ y, ENNReal.ofReal (wired d lam U y) * G y := by
    have h1 : SU.gen mark r hn = ∫⁻ ω, F (bits0 ω, fut SU ω) ∂SU.law := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_solution SU sh re (SU.int hn) fun j => Int.natCast_nonneg _] with ω hω
      exact (supPow_eq SU mark _ hr1 ω hω.1 hω.2).symm.trans (hglue ω)
    rw [h1]
    refine (lintegral_split SU re tz F hFm).trans ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    exact congrArg (· * G y) (stat_eq d U sh lam hlam hd1 y)
  -- the left side
  set FV : (V → Bool) × Fut SV → ℝ≥0∞ := fun p =>
    F (fun u => p.1 (incl d U V hUV u),
      (fun u => p.2.1 (incl d U V hUV u), fun u => p.2.2 (incl d U V hUV u))) with hFV
  have hFVm : Measurable FV := by
    refine hFm.comp ?_
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact Measurable.of_eval fun u => (measurable_pi_apply _).comp measurable_fst
    · exact Measurable.of_eval fun u =>
        (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · exact Measurable.of_eval fun u =>
        (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  have hL1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * ((gridNet d V).zL ω (drive d L V k) i : ℝ)))
        ∂gridLaw d V lam
      ≤ ∫⁻ ω, FV (bits0 ω, fut SV ω) ∂SV.law := by
    refine lintegral_mono_ae ?_
    have hdrive : (0 : V → ℤ) ≤ drive d L V k := by
      intro j
      change (0 : ℤ) ≤ if (j.1 : Site d) = far d L then (k : ℤ) else 0
      split_ifs
      · exact Int.natCast_nonneg _
      · exact le_rfl
    filter_upwards [ae_solution SV sh re (drive d L V k) hdrive] with ω hω
    set n := (gridNet d V).zL ω (drive d L V k) with hndef
    have hn0 : 0 ≤ n := hω.2
    have hsup : drive d L V k ≤ (gridNet d V).H ω n := hω.1.1
    set ω' := res d U V hUV ω with hω'
    set m : U → ℤ := fun u => n (incl d U V hUV u) with hm
    have hy : 0 ≤ dL ω.2 n := by
      intro v
      have e : (fun k => ((n k).toNat : ℤ)) = n := funext fun k => Int.toNat_of_nonneg (hn0 k)
      have h := dL_nat_nonneg SV ω.2 (fun k => (n k).toNat) v
      exact (congrArg (fun z => 0 ≤ dL ω.2 z v) e).mp h
    have hsupU : SU.int hn ≤ (gridNet d U).H ω' m := by
      intro j
      have h1 := hsup (incl d U V hUV j)
      have h2 := arr_res_le d U V hUV ω (dL ω.2 n) hy j
      have e1 : SU.int hn j = drive d L V k (incl d U V hUV j) := by
        unfold Sys.int drive
        show ((if (j.1 : Site d) = far d L then k else 0 : ℕ) : ℤ)
          = if (j.1 : Site d) = far d L then (k : ℤ) else 0
        split_ifs <;> simp
      rw [e1]
      refine h1.trans ?_
      exact sub_le_sub_left h2 _
    have hmarked : (Net.marked mark ω' m).toNat ≤ (n i).toNat := by
      refine Int.toNat_le_toNat ?_
      obtain ⟨hA, hB⟩ := marked_res_le d U V hUV ω n i
      refine hA.trans ((hB (dL ω.2 n) hy).trans ?_)
      exact sub_nonneg.mp ((hdrive i).trans (hsup i))
    have hexp : ENNReal.ofReal (Real.exp (-t * (n i : ℝ))) = r ^ (n i).toNat := by
      have e : ((n i).toNat : ℝ) = (n i : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (hn0 i)
      rw [hr, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, e, mul_comm]
    have hF' : FV (bits0 ω, fut SV ω) = F (bits0 (V := U) ω', fut SU ω') := rfl
    rw [hexp, hF', ← hglue ω']
    have ecast : (fun u => ((m u).toNat : ℤ)) = m :=
      funext fun u => Int.toNat_of_nonneg (hn0 _)
    refine le_trans (pow_le_pow_of_le_one (zero_le) hr1 hmarked) ?_
    refine le_iSup_of_le (fun u => (m u).toNat) ?_
    change r ^ (Net.marked mark ω' m).toNat
      ≤ if SU.int hn ≤ (gridNet d U).H ω' (fun u => ((m u).toNat : ℤ)) then
          r ^ (Net.marked mark ω' fun u => ((m u).toNat : ℤ)).toNat else 0
    rw [ecast, ite_eq_left hsupU]
  have hL2 : ∫⁻ ω, FV (bits0 ω, fut SV ω) ∂SV.law
      = ∑ x : V → Bool, ENNReal.ofReal (wired d lam V x) * G (fun u => x (incl d U V hUV u)) := by
    rw [lintegral_split SV re tz FV hFVm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine congrArg₂ (· * ·) (stat_eq d V sh lam hlam hd1 x) ?_
    have hres : Measurable (res d U V hUV) := by
      unfold res
      fun_prop
    change _ = ∫⁻ ω, F (fun u => x (incl d U V hUV u), fut SU ω)
      ∂(gridNet d U).law (iidBits fun _ => sleep lam)
    rw [← map_res d U V hUV (sleep lam)]
    exact (lintegral_map (f := fun ω => F (fun u => x (incl d U V hUV u), fut SU ω))
      (hFm.comp (measurable_prodMk_left.comp (measurable_fut SU))) hres).symm
  calc _ ≤ _ := hL1
    _ = _ := hL2
    _ ≤ ∑ y, ENNReal.ofReal (wired d lam U y) * G y :=
        sum_le_of_domination d U V lam hlam hd1 hUV G hGanti hG1
    _ = _ := hR.symm

end ArwLower
