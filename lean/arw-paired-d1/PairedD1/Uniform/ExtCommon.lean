/-
The network on `0, ..., n`: its law splits into the site `0` and the sites `1, ..., n`, the same
holds after conditioning on the reverse test of the sites `1, ..., n`, and the number of reverse
inputs and outputs of the site `0`.
-/
import PairedD1.Uniform.Statements
import PairedD1.Chain.LineTransient
import ArwStacks.SelectionProb
import ArwStacks.RestLine
import ArwStacks.AllMeasurable
import ArwStacks.BitLawsStationary

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired
namespace ExtC

/-! ### The law as a product over the sites -/

/-- Independent fair directions at one site. -/
noncomputable def dirSite : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ => (coin (1 / 2)).toMeasure

/-- Alternating bits with a fair phase at one site. -/
noncomputable def bitSite : Measure (ℤ → Bool) :=
  Measure.map (fun (h : Bool) (k : ℤ) => xor h (decide (Odd k))) (coin (1 / 2)).toMeasure

/-- The stacks of one site. -/
noncomputable def siteLaw : Measure ((ℤ → Bool) × (ℤ → Bool)) := dirSite.prod bitSite

lemma measurable_phase :
    Measurable fun (h : Bool) (k : ℤ) => xor h (decide (Odd k)) :=
  measurable_of_finite _

instance : IsProbabilityMeasure dirSite := by unfold dirSite; infer_instance

instance : IsProbabilityMeasure bitSite :=
  (Measure.isProbabilityMeasure_map_iff measurable_phase.aemeasurable).2 inferInstance

instance : IsProbabilityMeasure siteLaw := by unfold siteLaw; infer_instance

lemma law_eq (m : ℕ) :
    (ArwHyper.lineZ m).law parityBits
      = Measure.map (MeasurableEquiv.arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) (Fin m))
          (Measure.pi fun _ : Fin m => siteLaw) := by
  have hd : (ArwHyper.lineZ m).dirLaw = Measure.pi fun _ : Fin m => dirSite := by
    unfold Net.dirLaw
    rw [Measure.infinitePi_eq_pi]
    rfl
  have hb : parityBits (V := Fin m) = Measure.pi fun _ : Fin m => bitSite := by
    unfold parityBits bitSite
    rw [Measure.infinitePi_eq_pi]
    have : ∀ _ : Fin m, SigmaFinite ((coin (1 / 2)).toMeasure.map
        fun (h : Bool) (k : ℤ) => xor h (decide (Odd k))) := fun _ => by
      change SigmaFinite bitSite
      infer_instance
    exact (Measure.pi_map_pi (μ := fun _ : Fin m => (coin (1 / 2)).toMeasure)
      (f := fun _ (h : Bool) (k : ℤ) => xor h (decide (Odd k)))
      (fun _ => measurable_phase.aemeasurable))
  unfold Net.law siteLaw
  rw [hd, hb]
  exact (measurePreserving_arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) (Fin m)
    (fun _ => dirSite) (fun _ => bitSite)).map_eq.symm

lemma stat_bits (m : ℕ) : Stationary (parityBits (V := Fin m)) :=
  (BitLawsStationary_holds (Fin m)).2

instance (m : ℕ) : IsProbabilityMeasure ((ArwHyper.lineZ m).law parityBits) := by
  have : IsProbabilityMeasure (parityBits (V := Fin m)) := (stat_bits m).prob
  have : IsProbabilityMeasure (ArwHyper.lineZ m).dirLaw := by unfold Net.dirLaw; infer_instance
  unfold Net.law
  infer_instance

lemma measurable_tailEnv (n : ℕ) : Measurable (tailEnv n) :=
  (measurable_pi_iff.2 fun i => (measurable_pi_apply i.succ).comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun i => (measurable_pi_apply i.succ).comp measurable_snd)

/-- The stacks of the site `0` and those of the sites `1, ..., n`. -/
def split (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) :
    ((ℤ → Bool) × (ℤ → Bool)) × Env (fun _ : Fin n => Bool) :=
  ((ω.1 0, ω.2 0), tailEnv n ω)

lemma measurable_split (n : ℕ) : Measurable (split n) :=
  (((measurable_pi_apply 0).comp measurable_fst).prodMk
    ((measurable_pi_apply 0).comp measurable_snd)).prodMk (measurable_tailEnv n)

lemma map_split_law (n : ℕ) :
    ((ArwHyper.lineZ (n + 1)).law parityBits).map (split n)
      = siteLaw.prod ((ArwHyper.lineZ n).law parityBits) := by
  set E := MeasurableEquiv.arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) (Fin n) with hE
  have hsplit := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => siteLaw) 0).map_eq
  rw [law_eq (n + 1), law_eq n, Measure.map_map (measurable_split n)
    (MeasurableEquiv.measurable _), ← hE]
  have hfun : split n ∘
        (MeasurableEquiv.arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) (Fin (n + 1)))
      = Prod.map id E ∘ (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 1) => (ℤ → Bool) × (ℤ → Bool)) 0) := by
    funext s
    rfl
  rw [hfun, ← Measure.map_map (measurable_id.prodMap E.measurable) (MeasurableEquiv.measurable _),
    hsplit, ← Measure.map_prod_map _ _ measurable_id E.measurable, Measure.map_id]

lemma map_tail_law (n : ℕ) :
    ((ArwHyper.lineZ (n + 1)).law parityBits).map (tailEnv n)
      = (ArwHyper.lineZ n).law parityBits := by
  have h : tailEnv n = Prod.snd ∘ split n := rfl
  rw [h, ← Measure.map_map measurable_snd (measurable_split n), map_split_law,
    Measure.map_snd_prod, measure_univ, one_smul]

/-! ### The reverse test -/

lemma measurable_Gev (m : ℕ) : MeasurableSet (ArwHyper.lineZ m).Gev :=
  (AllMeasurable_holds (ArwHyper.lineZ m)).2.1

lemma law_Gev (m : ℕ) :
    (ArwHyper.lineZ m).law parityBits (ArwHyper.lineZ m).Gev = ((m : ℝ≥0∞) + 1) / 2 ^ m := by
  have hsel := SelectionProb_holds (net := ArwHyper.lineZ m) (ν := parityBits) (stat_bits m)
    (LineAux.transient_lineZ m)
  rw [hsel.2.2, ← hsel.2.1]
  refine LineProb_holds m (ArwHyper.lineZ m) parityBits (stat_bits m) (fun i b => ?_)
    (fun i => rfl) fun i => rfl
  have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h3 : min (2⁻¹ : ℝ≥0∞) 1 = 2⁻¹ := min_eq_left (ENNReal.inv_le_one.2 one_le_two)
  cases b <;> simp only [ArwHyper.lineZ, coin, PMF.ofFintype_apply, Bool.cond_true,
    Bool.cond_false, h2, h3, ENNReal.one_sub_inv_two]

lemma law_Gev_ne_zero (m : ℕ) :
    (ArwHyper.lineZ m).law parityBits (ArwHyper.lineZ m).Gev ≠ 0 := by
  rw [law_Gev]
  exact (ENNReal.div_pos (by simp) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).ne'

lemma pileEnv_prob (n : ℕ) : IsProbabilityMeasure (pileEnv n) :=
  cond_isProbabilityMeasure (law_Gev_ne_zero n)

lemma law_tail_Gev (n : ℕ) :
    (ArwHyper.lineZ (n + 1)).law parityBits {ω | tailEnv n ω ∈ (ArwHyper.lineZ n).Gev}
      = (ArwHyper.lineZ n).law parityBits (ArwHyper.lineZ n).Gev := by
  rw [← map_tail_law n, Measure.map_apply (measurable_tailEnv n) (measurable_Gev n)]
  rfl

lemma measurable_tail_Gev (n : ℕ) :
    MeasurableSet {ω | tailEnv n ω ∈ (ArwHyper.lineZ n).Gev} :=
  measurable_tailEnv n (measurable_Gev n)

/-! ### The extended law -/

lemma extLaw_prob (n : ℕ) : IsProbabilityMeasure (extLaw n) := by
  refine cond_isProbabilityMeasure ?_
  rw [law_tail_Gev]
  exact law_Gev_ne_zero n

/-- Under the extended law the site `0` has its unconditioned law, the sites `1, ..., n` have the
law conditioned on their reverse test, and the two are independent. -/
lemma map_split_extLaw (n : ℕ) :
    (extLaw n).map (split n) = siteLaw.prod (pileEnv n) := by
  have hS : {ω | tailEnv n ω ∈ (ArwHyper.lineZ n).Gev}
      = split n ⁻¹' (Set.univ ×ˢ (ArwHyper.lineZ n).Gev) := by
    ext ω
    simp [split]
  have hm : MeasurableSet
      ((Set.univ : Set ((ℤ → Bool) × (ℤ → Bool))) ×ˢ (ArwHyper.lineZ n).Gev) :=
    MeasurableSet.univ.prod (measurable_Gev n)
  refine Measure.ext fun A hA => ?_
  have hR : siteLaw.prod (pileEnv n) A
      = ((ArwHyper.lineZ n).law parityBits (ArwHyper.lineZ n).Gev)⁻¹
        * (siteLaw.prod ((ArwHyper.lineZ n).law parityBits))
            ((Set.univ ×ˢ (ArwHyper.lineZ n).Gev) ∩ A) := by
    have h : siteLaw.prod (pileEnv n)
        = ((ArwHyper.lineZ n).law parityBits (ArwHyper.lineZ n).Gev)⁻¹ •
          (siteLaw.prod ((ArwHyper.lineZ n).law parityBits)).restrict
            (Set.univ ×ˢ (ArwHyper.lineZ n).Gev) := by
      unfold pileEnv Net.lawG ProbabilityTheory.cond
      rw [Measure.prod_smul_right, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [h, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA, Set.inter_comm]
  rw [Measure.map_apply (measurable_split n) hA, hR, ← map_split_law n,
    Measure.map_apply (measurable_split n) (hm.inter hA), Set.preimage_inter, ← hS]
  unfold extLaw
  rw [cond_apply (measurable_tail_Gev n), law_tail_Gev]

lemma map_tail_extLaw (n : ℕ) : (extLaw n).map (tailEnv n) = pileEnv n := by
  have := pileEnv_prob n
  have h : tailEnv n = Prod.snd ∘ split n := rfl
  rw [h, ← Measure.map_map measurable_snd (measurable_split n), map_split_extLaw,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- What holds almost surely for the sites `1, ..., n` holds almost surely for the extension. -/
lemma ae_tail (n : ℕ) {p : Env (fun _ : Fin n => Bool) → Prop}
    (h : ∀ᵐ τ ∂pileEnv n, p τ) : ∀ᵐ ω ∂extLaw n, p (tailEnv n ω) := by
  rw [← map_tail_extLaw n] at h
  exact ae_of_ae_map (measurable_tailEnv n).aemeasurable h

lemma ae_tail_Gev (n : ℕ) : ∀ᵐ ω ∂extLaw n, tailEnv n ω ∈ (ArwHyper.lineZ n).Gev :=
  ae_cond_mem (measurable_tail_Gev n)

/-! ### The site `0` -/

/-- The number of reverse inputs, as a positive number, at the input `i` at the site `0`, for the
bit sequence `b`. -/
def ell (b : ℤ → Bool) (i : ℕ) : ℕ :=
  i + (cond (b (-(i : ℤ))) 1 0) - cond (b 0) 1 0

/-- The number of letters `true` of `e` at the indices `-m + 1, ..., 0`. -/
def lcount (e : ℤ → Bool) (m : ℕ) : ℕ :=
  ((Finset.Ioc (-(m : ℤ)) 0).filter fun k => e k = true).card

lemma ell_zero (b : ℤ → Bool) : ell b 0 = 0 := by
  simp [ell]

lemma ell_le (b : ℤ → Bool) (i : ℕ) : ell b i ≤ i + 1 := by
  unfold ell
  cases b (-(i : ℤ)) <;> cases b 0 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

lemma ell_mono (b : ℤ → Bool) : Monotone (ell b) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [ell_zero]; exact Nat.zero_le _
  unfold ell
  cases b (-(i : ℤ)) <;> cases b (-((i + 1 : ℕ) : ℤ)) <;> cases b 0 <;>
    simp only [Bool.cond_true, Bool.cond_false] <;> omega

lemma dL_neg (n : ℕ) (b : Bits (Fin n)) (z : Fin n → ℤ) (j : Fin n) (i : ℕ)
    (hz : z j = -(i : ℤ)) : dL b z j = -(ell (b j) i : ℤ) := by
  have h : dL b z j = z j - (if b j (z j) then 1 else 0) - (0 - if b j 0 then 1 else 0) := rfl
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [h, hz, ell_zero]
    simp
  rw [h, hz]
  unfold ell
  cases b j (-(i : ℤ)) <;> cases b j 0 <;>
    simp only [Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ite_true, ite_false] <;> omega

lemma count_neg (e : ℤ → Bool) (a : Bool) (m : ℕ) :
    count e {a} (-(m : ℤ))
      = -(((Finset.Ioc (-(m : ℤ)) 0).filter fun k => e k = a).card : ℤ) := by
  have h : Finset.Ioc (0 : ℤ) (-(m : ℤ)) = ∅ := Finset.Ioc_eq_empty (by omega)
  unfold count
  rw [h, Finset.sum_empty, zero_sub, neg_inj, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Set.mem_singleton_iff]
  split_ifs <;> simp

lemma lcount_zero (e : ℤ → Bool) : lcount e 0 = 0 := by
  simp [lcount]

lemma lcount_le (e : ℤ → Bool) (m : ℕ) : lcount e m ≤ m := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp

lemma lcount_mono (e : ℤ → Bool) : Monotone (lcount e) := fun a b h =>
  Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Ioc_subset_Ioc_left (by omega)))

lemma retCount_eq (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) (i : ℕ) :
    retCount n ω i = lcount (ω.1 0) (ell (ω.2 0) i) := by
  have h : dL ω.2 (src (n + 1) (-(i : ℤ))) 0 = -(ell (ω.2 0) i : ℤ) :=
    dL_neg (n + 1) ω.2 _ 0 i (by simp [src])
  unfold retCount lcount
  rw [h, count_neg, neg_neg, Int.toNat_natCast]

lemma retCount_zero (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) : retCount n ω 0 = 0 := by
  rw [retCount_eq, ell_zero, lcount_zero]

lemma retCount_le (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) (i : ℕ) :
    retCount n ω i ≤ i + 1 := by
  rw [retCount_eq]
  exact (lcount_le _ _).trans (ell_le _ _)

lemma retCount_mono (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) :
    Monotone (retCount n ω) := fun a b h => by
  rw [retCount_eq, retCount_eq]
  exact lcount_mono _ (ell_mono _ h)

/-! ### Measurability -/

lemma measurable_count (S : Set Bool) :
    Measurable fun p : (ℤ → Bool) × ℤ => count p.1 S p.2 := by
  refine measurable_from_prod_countable_left fun l => ?_
  have h : ∀ k : ℤ, Measurable fun s : ℤ → Bool => if s k ∈ S then (1 : ℤ) else 0 :=
    fun k => (measurable_of_finite fun c : Bool => if c ∈ S then (1 : ℤ) else 0).comp
      (measurable_pi_apply k)
  change Measurable fun s : ℤ → Bool =>
    (∑ k ∈ Finset.Ioc 0 l, if s k ∈ S then (1 : ℤ) else 0)
      - ∑ k ∈ Finset.Ioc l 0, if s k ∈ S then (1 : ℤ) else 0
  exact (Finset.measurable_sum (Finset.Ioc 0 l) fun k _ => h k).sub
    (Finset.measurable_sum (Finset.Ioc l 0) fun k _ => h k)

private lemma measurable_app {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (g : β → γ → δ)
    (hg : Measurable fun p : β × γ => g p.1 p.2) {f₁ : α → β} {f₂ : α → γ}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) : Measurable fun a => g (f₁ a) (f₂ a) :=
  hg.comp (h₁.prodMk h₂)

lemma measurable_retCount (n i : ℕ) : Measurable fun ω => retCount n ω i := by
  have hb : Measurable fun ω : Env (fun _ : Fin (n + 1) => Bool) => ω.2 0 :=
    (measurable_pi_apply 0).comp measurable_snd
  have hell : Measurable fun b : ℤ → Bool => -(ell b i : ℤ) := by
    have h1 : Measurable fun b : ℤ → Bool => (b (-(i : ℤ)), b 0) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact (measurable_of_finite fun p : Bool × Bool =>
      -((i + (cond p.1 1 0) - cond p.2 1 0 : ℕ) : ℤ)).comp h1
  have h : (fun ω => retCount n ω i)
      = fun ω => (-(count (ω.1 0) {true} (-(ell (ω.2 0) i : ℤ)))).toNat := by
    funext ω
    unfold retCount
    rw [dL_neg (n + 1) ω.2 (src (n + 1) (-(i : ℤ))) 0 i (by simp [src])]
  rw [h]
  have h1 : Measurable fun ω : Env (fun _ : Fin (n + 1) => Bool) =>
      count (ω.1 0) {true} (-(ell (ω.2 0) i : ℤ)) :=
    measurable_app (fun (s : ℤ → Bool) (l : ℤ) => count s {true} l) (measurable_count {true})
      ((measurable_pi_apply 0).comp measurable_fst) (hell.comp hb)
  exact (measurable_of_countable fun z : ℤ => (-z).toNat).comp h1

lemma measurable_hgt (n : ℕ)
    (hF : ∀ k : ℕ, Measurable fun τ => F n τ k) (j : ℕ) : Measurable fun ω => hgt n ω j := by
  have h2 : Measurable fun p : Env (fun _ : Fin n => Bool) × ℕ => F n p.1 p.2 :=
    measurable_from_prod_countable_left (f := fun p : Env (fun _ : Fin n => Bool) × ℕ =>
      F n p.1 p.2) hF
  have h4 := measurable_app (fun τ k => F n τ k) h2 (measurable_tailEnv n)
    (measurable_retCount n j)
  unfold hgt
  exact measurable_app (fun (a b : ℤ) => a - b) (measurable_of_countable _)
    (measurable_const (a := (j : ℤ))) h4

end ExtC
end ArwPaired
