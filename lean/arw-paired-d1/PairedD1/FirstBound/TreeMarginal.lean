/-
Lines 320-326 of the text: under the tree law the sites `1, ..., n` carry the two stacks
conditioned on no directed cycle among the arrows at index zero, and all other sites are
independent of them with the law `P^L`.

`Lib_TreeMarginal_map_restr` is the statement `TreeSelected`, and `Lib_TreeMarginal_join_law`
says that the line environment under the tree law is the interval part and an independent copy
of `P^L` put together. The description of the acyclic arrows on the interval is taken from the
shared library (`RestLine`, Ahmed Bou-Rabee).
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.Common.LeastExistence

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-! ### The arrows without a directed cycle on an interval -/

private lemma Lib_TreeMarginal_true_succ (n : ℕ) (a : Fin n → Bool) (ha : (lineZ n).Acyclic a)
    (i : ℕ) (hi : i + 1 < n) (h : a ⟨i, by omega⟩ = true) : a ⟨i + 1, hi⟩ = true := by
  by_contra hc
  rw [Bool.not_eq_true] at hc
  set x : Fin n := ⟨i, by omega⟩ with hx
  set y : Fin n := ⟨i + 1, hi⟩ with hy
  have hxy : (lineZ n).head x (a x) = some y := by
    have hlt : x.1 + 1 < n := hi
    simp only [lineZ, h, Bool.cond_true]
    rw [dite_eq_left hlt]
  have hyx : (lineZ n).head y (a y) = some x := by
    have h0 : y.1 ≠ 0 := Nat.succ_ne_zero i
    simp only [lineZ, hc, Bool.cond_false]
    rw [ite_eq_right h0]
    rfl
  obtain ⟨k, hk, hout⟩ := ha {x, y} ⟨x, by simp⟩
  rcases Finset.mem_insert.1 hk with rfl | hk
  · exact hout y (by simp) hxy
  · rw [Finset.mem_singleton] at hk
    subst hk
    exact hout x (by simp) hyx

/-- The acyclic arrows step left below some `B` and right from `B` on. -/
lemma Lib_TreeMarginal_acyclic_iff (n : ℕ) (a : Fin n → Bool) :
    (lineZ n).Acyclic a ↔ ∃ B ≤ n, ∀ i : Fin n, a i = decide (B ≤ i.1) := by
  classical
  constructor
  · intro ha
    have up : ∀ i : Fin n, a i = true → ∀ m (hm : i.1 + m < n), a ⟨i.1 + m, hm⟩ = true := by
      intro i hi m
      induction m with
      | zero => exact fun _ => hi
      | succ m ih =>
        intro hm
        exact Lib_TreeMarginal_true_succ n a ha (i.1 + m) hm (ih (by omega))
    have hex : ∃ B, B = n ∨ ∃ h : B < n, a ⟨B, h⟩ = true := ⟨n, Or.inl rfl⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), fun i => ?_⟩
    by_cases hi : Nat.find hex ≤ i.1
    · rw [decide_eq_true hi]
      rcases Nat.find_spec hex with h | ⟨h, hB⟩
      · omega
      · have := up ⟨_, h⟩ hB (i.1 - Nat.find hex) (by dsimp only; omega)
        simpa only [Nat.add_sub_cancel' hi] using this
    · rw [decide_eq_false hi, ← Bool.not_eq_true]
      exact fun hc => hi (Nat.find_min' hex (Or.inr ⟨i.2, hc⟩))
  · rintro ⟨B, -, h⟩
    rw [show a = fun i : Fin n => decide (B ≤ i.1) from funext h]
    intro C hC
    set m := C.min' hC with hm
    by_cases hB : B ≤ m.1
    · refine ⟨C.max' hC, C.max'_mem hC, fun j hj h => ?_⟩
      have hM : B ≤ (C.max' hC).1 := le_trans hB (C.min'_le _ (C.max'_mem hC))
      simp only [lineZ, decide_eq_true hM, Bool.cond_true] at h
      split_ifs at h
      have h1 : j.1 ≤ (C.max' hC).1 := C.le_max' j hj
      have h2 := congrArg Fin.val (Option.some.inj h)
      dsimp only at h2
      omega
    · refine ⟨m, C.min'_mem hC, fun j hj h => ?_⟩
      simp only [lineZ, decide_eq_false hB, Bool.cond_false] at h
      split_ifs at h with h0
      have h1 : m.1 ≤ j.1 := C.min'_le j hj
      have h2 := congrArg Fin.val (Option.some.inj h)
      dsimp only at h2
      omega

/-! ### Putting the interval and the other sites together -/

/-- The sites `1, ..., n` from the first environment, all others from the second. -/
def Lib_TreeMarginal_join (n : ℕ) (p : Env (fun _ : Fin n => Bool) × LineEnv) : LineEnv :=
  (fun x => if h : 1 ≤ x ∧ x ≤ (n : ℤ) then p.1.1 ⟨(x - 1).toNat, by omega⟩ else p.2.1 x,
    fun x => if h : 1 ≤ x ∧ x ≤ (n : ℤ) then p.1.2 ⟨(x - 1).toNat, by omega⟩ else p.2.2 x)

lemma Lib_TreeMarginal_measurable_join (n : ℕ) : Measurable (Lib_TreeMarginal_join n) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) (measurable_pi_iff.2 fun x => ?_)
  all_goals
    by_cases h : 1 ≤ x ∧ x ≤ (n : ℤ)
    · simp only [dite_eq_left h]; fun_prop
    · simp only [dite_eq_right h]; fun_prop

lemma Lib_TreeMarginal_join_restr (n : ℕ) (ω ω' : LineEnv) (x : ℤ) :
    (Lib_TreeMarginal_join n (restr 0 n ω, ω')).1 x
        = (if 1 ≤ x ∧ x ≤ (n : ℤ) then ω.1 x else ω'.1 x) ∧
      (Lib_TreeMarginal_join n (restr 0 n ω, ω')).2 x
        = (if 1 ≤ x ∧ x ≤ (n : ℤ) then ω.2 x else ω'.2 x) := by
  by_cases h : 1 ≤ x ∧ x ≤ (n : ℤ)
  · have e : (0 : ℤ) + 1 + ((x - 1).toNat : ℤ) = x := by omega
    refine ⟨?_, ?_⟩
    all_goals
      simp only [Lib_TreeMarginal_join, restr, dite_eq_left h, ite_eq_left h]
      funext k
      rw [e]
  · simp only [Lib_TreeMarginal_join, dite_eq_right h, ite_eq_right h, and_self]

/-- Two independent product environments, mixed site by site, are again such an environment. -/
lemma Lib_TreeMarginal_mix {X : Type*} [MeasurableSpace X] (μ : ℤ → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (P : ℤ → Prop) [DecidablePred P] :
    MeasurePreserving (fun p : (ℤ → X) × (ℤ → X) => fun x => if P x then p.1 x else p.2 x)
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  have hm : Measurable
      (fun p : (ℤ → X) × (ℤ → X) => fun x => if P x then p.1 x else p.2 x) := by
    refine measurable_pi_iff.2 fun x => ?_
    by_cases h : P x
    · simp only [ite_eq_left h]; fun_prop
    · simp only [ite_eq_right h]; fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hpre : (fun p : (ℤ → X) × (ℤ → X) => fun x => if P x then p.1 x else p.2 x) ⁻¹'
        (s : Set ℤ).pi t
      = ((s.filter P : Finset ℤ) : Set ℤ).pi t ×ˢ
        ((s.filter fun x => ¬P x : Finset ℤ) : Set ℤ).pi t := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · simpa [hx.2] using h x hx.1
      · simpa [hx.2] using h x hx.1
    · intro h x hx
      by_cases hP : P x
      · simpa [hP] using h.1 x ⟨hx, hP⟩
      · simpa [hP] using h.2 x ⟨hx, hP⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i), hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i _ => ht i, Measure.infinitePi_pi _ fun i _ => ht i,
    Finset.prod_filter_mul_prod_filter_not]

private lemma Lib_TreeMarginal_shuffle {a b c d : Type*} [MeasurableSpace a] [MeasurableSpace b]
    [MeasurableSpace c] [MeasurableSpace d] (α : Measure a) (β : Measure b) (γ : Measure c)
    (δ : Measure d) [SFinite α] [SFinite β] [SFinite γ] [SFinite δ] :
    MeasurePreserving (fun p : (a × b) × (c × d) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((α.prod β).prod (γ.prod δ)) ((α.prod γ).prod (β.prod δ)) := by
  have h1 := measurePreserving_prodAssoc α β (γ.prod δ)
  have h2 := (MeasurePreserving.id α).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc β γ δ))
  have h3 := (MeasurePreserving.id α).prod
    ((Measure.measurePreserving_swap (μ := β) (ν := γ)).prod (MeasurePreserving.id δ))
  have h4 := (MeasurePreserving.id α).prod (measurePreserving_prodAssoc γ β δ)
  have h5 := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc α γ (β.prod δ))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Under `P^L`: the interval of one environment and the rest of an independent one. -/
lemma Lib_TreeMarginal_mix_left (lam : Model) (n : ℕ) :
    MeasurePreserving
      (fun p : LineEnv × LineEnv => Lib_TreeMarginal_join n (restr 0 n p.1, p.2))
      ((lawLeft lam).prod (lawLeft lam)) (lawLeft lam) := by
  set D : Measure (ℤ → ℤ → Bool) := Measure.infinitePi fun _ : ℤ => LeastAE.pinSite with hD
  set B : Measure (ℤ → ℤ → Bool) := Measure.infinitePi fun _ : ℤ => lam.bits with hB
  have := lam.prob
  have hL : lawLeft lam = D.prod B := rfl
  have h1 := Lib_TreeMarginal_mix (fun _ : ℤ => LeastAE.pinSite)
    (fun x => 1 ≤ x ∧ x ≤ (n : ℤ))
  have h2 := Lib_TreeMarginal_mix
    (fun _ : ℤ => lam.bits)
    (fun x => 1 ≤ x ∧ x ≤ (n : ℤ))
  rw [← hD] at h1
  rw [← hB] at h2
  have h := (h1.prod h2).comp (Lib_TreeMarginal_shuffle D B D B)
  rw [hL]
  convert h using 1
  funext p
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · exact (Lib_TreeMarginal_join_restr n p.1 p.2 x).1
  · exact (Lib_TreeMarginal_join_restr n p.1 p.2 x).2

/-! ### The tree law -/

lemma Lib_TreeMarginal_measurable_setArrows (n b : ℕ) : Measurable (setArrows n b) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun k => ?_)
    measurable_snd
  exact Measurable.ite (MeasurableSet.const _) measurable_const (by fun_prop)

lemma Lib_TreeMarginal_prob (lam : Model) (n : ℕ) : IsProbabilityMeasure (lawTree lam n) := by
  refine ⟨?_⟩
  have h : ∀ b ∈ Finset.range (n + 1),
      (lawLeft lam).map (setArrows n b) Set.univ = 1 := fun b _ => by
    rw [Measure.map_apply (Lib_TreeMarginal_measurable_setArrows n b) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  unfold lawTree
  rw [Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_congr rfl h, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

private lemma Lib_TreeMarginal_coin_half (b : Bool) : (coin (1 / 2)) b = 2⁻¹ := by
  cases b <;> simp [coin, ENNReal.one_sub_inv_two]

/-- Fixing the arrow at index zero to `c` under the pinned law conditions the fair law. -/
private lemma Lib_TreeMarginal_site (c : Bool) :
    LeastAE.pinSite.map (fun (s : ℤ → Bool) (k : ℤ) => if k = 0 then c else s k)
      = (2 : ℝ≥0∞) • LeastAE.fairSite.restrict {s | s 0 = c} := by
  set F : (ℤ → Bool) → ℤ → Bool := fun s k => if k = 0 then c else s k with hF
  set G : (ℤ → Bool) → ℤ → Bool := fun s k => if k = 0 then xor (s 0) c else s k with hG
  have hGm : Measurable G := by
    refine measurable_pi_iff.2 fun k => ?_
    by_cases hk : k = 0
    · simp only [hG, ite_eq_left hk]
      exact (measurable_of_finite fun b => xor b c).comp (measurable_pi_apply 0)
    · simp only [hG, ite_eq_right hk]; exact measurable_pi_apply k
  have hcoin : (coin (1 / 2)).toMeasure.map (fun b => xor b c) = (coin (1 / 2)).toMeasure := by
    refine Measure.ext_of_singleton fun b => ?_
    have hp : (fun x => xor x c) ⁻¹' {b} = {xor b c} := by
      ext x; cases x <;> cases b <;> cases c <;> simp
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), hp,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Lib_TreeMarginal_coin_half, Lib_TreeMarginal_coin_half]
  have hflip : LeastAE.fairSite.map G = LeastAE.fairSite := by
    set g : ℤ → Bool → Bool := fun k b => if k = 0 then xor b c else b with hg
    have hgm : ∀ k, Measurable (g k) := fun k => measurable_of_finite _
    have e : G = fun (s : ℤ → Bool) k => g k (s k) := by
      funext s k
      by_cases hk : k = 0
      · subst hk; simp [hG, hg]
      · simp [hG, hg, hk]
    unfold LeastAE.fairSite
    rw [e, Measure.infinitePi_map_pi (f := g) _ hgm]
    congr 1
    funext k
    by_cases hk : k = 0
    · have : g k = fun b => xor b c := funext fun b => by simp [hg, hk]
      rw [this, hcoin]
    · have : g k = id := funext fun b => by simp [hg, hk]
      rw [this, Measure.map_id]
  have hE : MeasurableSet LeastAE.leftAtZero :=
    measurable_pi_apply (X := fun _ : ℤ => Bool) 0 (measurableSet_singleton false)
  have hEc : MeasurableSet {s : ℤ → Bool | s 0 = c} :=
    measurable_pi_apply (X := fun _ : ℤ => Bool) 0 (measurableSet_singleton c)
  have h0 : ∀ᵐ s ∂LeastAE.pinSite, s 0 = false := by
    rw [LeastAE.pinSite_eq]
    exact Measure.ae_smul_measure (ae_restrict_mem hE) _
  have hFG : LeastAE.pinSite.map F = LeastAE.pinSite.map G := by
    refine Measure.map_congr (h0.mono fun s hs => funext fun k => ?_)
    simp [hF, hG, hs]
  have hpre : G ⁻¹' {s | s 0 = c} = LeastAE.leftAtZero := by
    ext s
    simp only [hG, LeastAE.leftAtZero, Set.mem_preimage, Set.mem_ofPred_eq, ite_true]
    cases s 0 <;> cases c <;> simp
  rw [hFG, LeastAE.pinSite_eq, Measure.map_smul, ← hpre, ← Measure.restrict_map hGm hEc, hflip]
  exact hGm.aemeasurable

/-- The statement `TreeSelected`: the interval under the tree law is conditioned on no cycle. -/
theorem Lib_TreeMarginal_map_restr (lam : Model) (n : ℕ) :
    (lawTree lam n).map (restr 0 n)
      = (lineZ n).lawF (lam.all _) := by
  set ν : Measure (Bits (Fin n)) := lam.all _ with hν
  have : IsProbabilityMeasure ν := (LeastAE.stationary_modelAll lam _).prob
  set L : Measure (Fin n → ℤ → Bool) := Measure.pi fun _ : Fin n => LeastAE.fairSite with hL
  have hdir : (lineZ n).dirLaw = L := by rw [hL, ← Measure.infinitePi_eq_pi]; rfl
  have hlaw : (lineZ n).law ν = L.prod ν := by
    change (lineZ n).dirLaw.prod ν = L.prod ν
    rw [hdir]
  set P : ℕ → Set (Fin n → ℤ → Bool) := fun b =>
    Set.univ.pi fun i : Fin n => {s : ℤ → Bool | s 0 = decide (b ≤ i.1)} with hP
  have hPm : ∀ b, MeasurableSet (P b) := fun b => .univ_pi fun i =>
    measurable_pi_apply (X := fun _ : ℤ => Bool) 0 (measurableSet_singleton _)
  set force : ℕ → (Fin n → ℤ → Bool) → Fin n → ℤ → Bool := fun b a i k =>
    if k = 0 then decide (b ≤ i.1) else a i k with hforce
  have hfm : ∀ b, Measurable (force b) := fun b => by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
    exact Measurable.ite (MeasurableSet.const _) measurable_const
      ((measurable_pi_apply k).comp (measurable_pi_apply i))
  have hfl : ∀ b, (Measure.pi fun _ : Fin n => LeastAE.pinSite).map (force b)
      = (2 : ℝ≥0∞) ^ n • L.restrict (P b) := by
    intro b
    set F : Fin n → (ℤ → Bool) → ℤ → Bool := fun i s k =>
      if k = 0 then decide (b ≤ i.1) else s k with hF
    have hFm : ∀ i, Measurable (F i) := fun i => by
      refine measurable_pi_iff.2 fun k => ?_
      exact Measurable.ite (MeasurableSet.const _) measurable_const (measurable_pi_apply k)
    have hsite : ∀ i, LeastAE.pinSite.map (F i)
        = (2 : ℝ≥0∞) • LeastAE.fairSite.restrict {s | s 0 = decide (b ≤ i.1)} :=
      fun i => Lib_TreeMarginal_site _
    have hfin : ∀ i, SigmaFinite (LeastAE.pinSite.map (F i)) := fun i => by
      have := (Measure.isProbabilityMeasure_map_iff (μ := LeastAE.pinSite)
        (hFm i).aemeasurable).2 inferInstance
      infer_instance
    have e : force b = fun a i => F i (a i) := rfl
    rw [e, Measure.pi_map_pi (hμ := hfin) fun i => (hFm i).aemeasurable]
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, Measure.restrict_apply' (hPm b), hP, ← Set.pi_inter_distrib, hL,
      Measure.pi_pi, smul_eq_mul]
    have h1 : ∀ i, LeastAE.pinSite.map (F i) (s i)
        = 2 * LeastAE.fairSite (s i ∩ {s | s 0 = decide (b ≤ i.1)}) := fun i => by
      have hEc : MeasurableSet {s : ℤ → Bool | s 0 = decide (b ≤ i.1)} :=
        measurable_pi_apply (X := fun _ : ℤ => Bool) 0 (measurableSet_singleton _)
      rw [hsite, Measure.smul_apply, Measure.restrict_apply' hEc, smul_eq_mul]
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hr := LeastAE.measurable_restr 0 n
  have hsa := Lib_TreeMarginal_measurable_setArrows n
  have hb : ∀ b, (lawLeft lam).map (restr 0 n ∘ setArrows n b)
      = (2 : ℝ≥0∞) ^ n • ((lineZ n).law ν).restrict (P b ×ˢ Set.univ) := by
    intro b
    have e : restr 0 n ∘ setArrows n b = Prod.map (force b) id ∘ restr 0 n := by
      funext ω
      refine Prod.ext (funext fun i => funext fun k => ?_) rfl
      have h1 : 1 ≤ (0 : ℤ) + 1 + (i.1 : ℤ) ∧ (0 : ℤ) + 1 + (i.1 : ℤ) ≤ (n : ℤ) := by
        have := i.2; omega
      have h2 : decide ((b : ℤ) < 0 + 1 + (i.1 : ℤ)) = decide (b ≤ i.1) :=
        decide_eq_decide.2 (by omega)
      by_cases hk : k = 0
      · simp only [Function.comp, restr, setArrows, hforce, Prod.map, hk, h1, and_self, ite_true,
          h2]
      · simp only [Function.comp, restr, setArrows, hforce, Prod.map, hk, false_and, ite_false]
    rw [e, ← Measure.map_map ((hfm b).prodMap measurable_id) hr, LeastAE.map_restr,
      Measure.infinitePi_eq_pi, ← hν, ← Measure.map_prod_map _ _ (hfm b) measurable_id,
      Measure.map_id, hfl b, Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ, hlaw]
  have hFev : (lineZ n).Fev = ⋃ b ∈ Finset.range (n + 1), P b ×ˢ Set.univ := by
    ext η
    change (lineZ n).Acyclic (fun i => η.1 i 0) ↔ _
    rw [Lib_TreeMarginal_acyclic_iff]
    simp only [hP, Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true, Set.mem_univ_pi,
      Set.mem_ofPred_eq, Finset.mem_range, exists_prop, Nat.lt_succ_iff]
  have hdisj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
      (fun b => (P b ×ˢ Set.univ : Set (Env fun _ : Fin n => Bool))) := by
    intro b hb' c hc hne
    refine Set.disjoint_left.2 fun η h h' => hne ?_
    rw [Finset.coe_range, Set.mem_Iio] at hb' hc
    by_contra hbc
    have hm : min b c < n := by omega
    have h1 := (h.1 ⟨_, hm⟩ (Set.mem_univ _)).symm.trans (h'.1 ⟨_, hm⟩ (Set.mem_univ _))
    rw [decide_eq_decide] at h1
    dsimp only at h1
    omega
  have hA : (lawTree lam n).map (restr 0 n)
      = (((n : ℝ≥0∞) + 1)⁻¹ * 2 ^ n) • ((lineZ n).law ν).restrict (lineZ n).Fev := by
    refine Measure.ext fun E hE => ?_
    have h1 : ∀ b ∈ Finset.range (n + 1), (lawLeft lam).map (setArrows n b) (restr 0 n ⁻¹' E)
        = 2 ^ n * ((lineZ n).law ν).restrict E (P b ×ˢ Set.univ) := by
      intro b _
      rw [Measure.map_apply (hsa b) (hr hE), ← Set.preimage_comp,
        ← Measure.map_apply (hr.comp (hsa b)) hE, hb b, Measure.smul_apply,
        Measure.restrict_apply hE, Measure.restrict_apply ((hPm b).prod MeasurableSet.univ),
        Set.inter_comm, smul_eq_mul]
    have h2 : ((lineZ n).law ν).restrict (lineZ n).Fev E
        = ∑ b ∈ Finset.range (n + 1), ((lineZ n).law ν).restrict E (P b ×ˢ Set.univ) := by
      rw [← measure_biUnion_finset hdisj fun b _ => (hPm b).prod MeasurableSet.univ, ← hFev,
        Measure.restrict_apply hE,
        Measure.restrict_apply (show MeasurableSet (lineZ n).Fev from
          hFev ▸ Finset.measurableSet_biUnion _ fun b _ => (hPm b).prod MeasurableSet.univ),
        Set.inter_comm]
    rw [Measure.map_apply hr hE, Measure.smul_apply, h2]
    unfold lawTree
    rw [Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_congr rfl h1, ← Finset.mul_sum,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  have h1 : (lawTree lam n).map (restr 0 n) Set.univ = 1 := by
    have := Lib_TreeMarginal_prob lam n
    rw [Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [hA, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h1
  rw [hA, Net.lawF, ProbabilityTheory.cond, ENNReal.eq_inv_of_mul_eq_one_left h1]

/-- The tree law is the interval part and an independent `P^L` environment put together. -/
theorem Lib_TreeMarginal_join_law (lam : Model) (n : ℕ) :
    (((lawTree lam n).map (restr 0 n)).prod (lawLeft lam)).map (Lib_TreeMarginal_join n)
      = lawTree lam n := by
  have := Lib_TreeMarginal_prob lam n
  have hr := LeastAE.measurable_restr 0 n
  set mix : LineEnv × LineEnv → LineEnv :=
    fun p => Lib_TreeMarginal_join n (restr 0 n p.1, p.2) with hmixdef
  have hmix : Measurable mix := (Lib_TreeMarginal_mix_left lam n).measurable
  have e : (((lawTree lam n).map (restr 0 n)).prod (lawLeft lam)).map (Lib_TreeMarginal_join n)
      = ((lawTree lam n).prod (lawLeft lam)).map mix := by
    have h := Measure.map_prod_map (lawTree lam n) (lawLeft lam) hr measurable_id
    rw [Measure.map_id] at h
    rw [h, Measure.map_map (Lib_TreeMarginal_measurable_join n) (hr.prodMap measurable_id)]
    rfl
  rw [e]
  have hb : ∀ b, (((lawLeft lam).map (setArrows n b)).prod (lawLeft lam)).map mix
      = (lawLeft lam).map (setArrows n b) := by
    intro b
    have hsa := Lib_TreeMarginal_measurable_setArrows n b
    have h := Measure.map_prod_map (lawLeft lam) (lawLeft lam) hsa measurable_id
    rw [Measure.map_id] at h
    have hcomm : mix ∘ Prod.map (setArrows n b) id = setArrows n b ∘ mix := by
      funext p
      refine Prod.ext (funext fun x => funext fun k => ?_) (funext fun x => ?_)
      · have h1 := (Lib_TreeMarginal_join_restr n (setArrows n b p.1) p.2 x).1
        have h2 := (Lib_TreeMarginal_join_restr n p.1 p.2 x).1
        change (Lib_TreeMarginal_join n (restr 0 n (setArrows n b p.1), p.2)).1 x k
          = if k = 0 ∧ 1 ≤ x ∧ x ≤ (n : ℤ) then decide ((b : ℤ) < x)
            else (Lib_TreeMarginal_join n (restr 0 n p.1, p.2)).1 x k
        rw [h1, h2]
        by_cases hx : 1 ≤ x ∧ x ≤ (n : ℤ)
        · simp only [ite_eq_left hx, setArrows]
        · have hx' : ¬(k = 0 ∧ 1 ≤ x ∧ x ≤ (n : ℤ)) := fun h => hx h.2
          simp only [ite_eq_right hx, ite_eq_right hx']
      · have h1 := (Lib_TreeMarginal_join_restr n (setArrows n b p.1) p.2 x).2
        have h2 := (Lib_TreeMarginal_join_restr n p.1 p.2 x).2
        change (Lib_TreeMarginal_join n (restr 0 n (setArrows n b p.1), p.2)).2 x
          = (Lib_TreeMarginal_join n (restr 0 n p.1, p.2)).2 x
        rw [h1, h2]
        rfl
    rw [h, Measure.map_map hmix (hsa.prodMap measurable_id), hcomm,
      ← Measure.map_map hsa hmix, (Lib_TreeMarginal_mix_left lam n).map_eq]
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply hmix hE, Measure.prod_apply (hmix hE)]
  unfold lawTree
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, Measure.smul_apply,
    Measure.finsetSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Measure.prod_apply (hmix hE), ← Measure.map_apply hmix hE, hb b]

end ArwHyper
