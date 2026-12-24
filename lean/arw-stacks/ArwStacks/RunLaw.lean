/-
The law of the run on the stacks. Given the first bits `x`, the terminal pattern after the additions
`t` has the law of the finite chain started with these additions.
-/
import ArwStacks.RestCut
import ArwStacks.ChainMean
import ArwStacks.BitLawsStationary
import ArwStacks.SelectionProb
import ArwStacks.LeastExists
import ArwStacks.AllMeasurable

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks.Rest

open Chain

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [(i : V) → Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma map_fwd_law (s : V → ℝ) :
    (net.law (iidBits s)).map fwd = fwdLaw net s := by
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (iidBits s) := by unfold iidBits; infer_instance
  have hD : net.dirLaw.map (fun d i (k : ℕ) => d i (k + 1))
      = Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (net.p i).toMeasure :=
    map_positive fun i => (net.p i).toMeasure
  have hB : (iidBits s).map (fun b i (k : ℕ) => b i (k + 1))
      = Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (coin (s i)).toMeasure :=
    map_positive (X := fun _ => Bool) fun i => (coin (s i)).toMeasure
  unfold fwdLaw
  rw [← hD, ← hB, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rfl

/-- The letters and bits read after `t` arrivals; `b i` is the first bit where `t i = 0`. -/
private def phi {V : Type u} {A : V → Type v} (t : V → ℕ) (b : V → Bool) (w : Fwd A) : Fwd A :=
  (w.1, fun i k => if t i = 0 then cons (b i) (w.2 i) k else w.2 i (t i - 1 + k))

private lemma iterate_tail {α : Type*} (n : ℕ) (x : ℕ → α) :
    (fun (y : ℕ → α) k => y (k + 1))^[n] x = fun k => x (n + k) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    funext k
    congr 1
    omega

private lemma phi_preserving (s : V → ℝ) (t : V → ℕ) :
    MeasurePreserving (fun q : (V → Bool) × Fwd A => phi t q.1 q.2)
      ((Measure.pi fun i => (coin (s i)).toMeasure).prod (fwdLaw net s)) (fwdLaw net s) := by
  let f : ∀ _ : V, Bool × (ℕ → Bool) → (ℕ → Bool) := fun i q k =>
    if t i = 0 then cons q.1 q.2 k else q.2 (t i - 1 + k)
  have hf : ∀ i, MeasurePreserving (f i)
      ((coin (s i)).toMeasure.prod (Measure.infinitePi fun _ : ℕ => (coin (s i)).toMeasure))
      (Measure.infinitePi fun _ : ℕ => (coin (s i)).toMeasure) := by
    intro i
    by_cases h : t i = 0
    · have e : f i = fun q => cons q.1 q.2 := by
        funext q k
        simp [f, h]
      rw [e]
      exact cons_preserving _
    · have e : f i = (fun (y : ℕ → Bool) k => y (k + 1))^[t i - 1] ∘ Prod.snd := by
        funext q
        rw [Function.comp_apply, iterate_tail]
        funext k
        simp [f, h]
      rw [e]
      exact ((tail_preserving _).iterate _).comp measurePreserving_snd
  have hg : MeasurePreserving (fun q : (V → Bool) × (V → ℕ → Bool) => fun i => f i (q.1 i, q.2 i))
      ((Measure.pi fun i => (coin (s i)).toMeasure).prod
        (Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (coin (s i)).toMeasure))
      (Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (coin (s i)).toMeasure) := by
    rw [Measure.infinitePi_eq_pi]
    exact (measurePreserving_pi _ _ hf).comp
      ((measurePreserving_arrowProdEquivProdArrow Bool (ℕ → Bool) V _ _).symm _)
  exact bits_preserving net _ s _ hg

/-- The run does not see the first bit at a site with no active particle. -/
private lemma run_agree_sites (n : ℕ) (η : Conf V) (ω ω' : Fwd A) (h1 : ω.1 = ω'.1)
    (h2 : ∀ j k, (actives (η j) = 0 → k ≠ 0) → ω.2 j k = ω'.2 j k) :
    ((next net)^[n] (η, ω)).1 = ((next net)^[n] (η, ω')).1 := by
  suffices H : ∀ S : Finset V, (∀ j ∈ S, actives (η j) = 0) → ∀ ω : Fwd A, ω.1 = ω'.1 →
      (∀ j k, (j ∈ S → k ≠ 0) → ω.2 j k = ω'.2 j k) →
      ((next net)^[n] (η, ω)).1 = ((next net)^[n] (η, ω')).1 by
    refine H (Finset.univ.filter fun j => actives (η j) = 0) (fun j hj => ?_) ω h1 fun j k h => ?_
    · exact (Finset.mem_filter.1 hj).2
    · exact h2 j k fun h0 => h (Finset.mem_filter.2 ⟨Finset.mem_univ j, h0⟩)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ ω h1 h2
    have : ω = ω' := Prod.ext h1 (funext fun j => funext fun k => h2 j k (by simp))
    rw [this]
  | insert i S _ ih =>
    intro hS ω h1 h2
    set w : Fwd A := (ω.1, Function.update ω.2 i (ω'.2 i)) with hw
    have e : ((next net)^[n] (η, ω)).1 = ((next net)^[n] (η, w)).1 := by
      refine run_agree net i n η ω w (hS i (Finset.mem_insert_self _ _)) rfl fun j k h => ?_
      rcases eq_or_ne j i with rfl | hj
      · simpa [hw] using h2 j k fun _ => h rfl
      · simp [hw, Function.update_of_ne hj]
    rw [e]
    refine ih (fun j hj => hS j (Finset.mem_insert_of_mem hj)) w h1 fun j k h => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [hw]
    · simp only [hw, Function.update_of_ne hj]
      exact h2 j k fun hm => h ((Finset.mem_insert.1 hm).resolve_left hj)

omit [Fintype V] [DecidableEq V] in
private lemma actives_initConf (x : V → Bool) (t : V → ℕ) (j : V) (h : t j = 0) :
    actives (initConf x t j) = 0 := by
  cases hx : x j <;> simp [initConf, h, hx, actives]

private lemma run_phi (t : V → ℕ) (ω : Env A) (b : V → Bool) (n : ℕ) :
    runAt net t ω n
      = ((next net)^[n] (initConf (fun i => ω.2 i 0) t, phi t b (fwd ω))).1 := by
  refine run_agree_sites net n _ _ _ rfl fun j k h => ?_
  by_cases ht : t j = 0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (h (actives_initConf _ t j ht))
    simp [fwdAt, phi, fwd, ht, cons]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ht
    simp only [fwdAt, phi, fwd, hm, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    push_cast
    ring_nf

private lemma run_phi_bit (x : V → Bool) (t : V → ℕ) (b b' : V → Bool) (w : Fwd A) (n : ℕ) :
    ((next net)^[n] (initConf x t, phi t b w)).1
      = ((next net)^[n] (initConf x t, phi t b' w)).1 := by
  refine run_agree_sites net n _ _ _ rfl fun j k h => ?_
  by_cases ht : t j = 0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (h (actives_initConf _ t j ht))
    simp [phi, ht, cons]
  · simp [phi, ht]

/-- The runs from `η` which end in the pattern `y`. -/
private def ends (η : Conf V) (y : V → Bool) : Set (Fwd A) :=
  {w | ∀ᶠ n in atTop, Stable ((next net)^[n] (η, w)).1 ∧ pattern ((next net)^[n] (η, w)).1 = y}

private lemma measurableSet_ends (η : Conf V) (y : V → Bool) : MeasurableSet (ends net η y) := by
  set R : ℕ → Fwd A → Conf V := fun n w => ((next net)^[n] (η, w)).1 with hR
  have h1 : ∀ n, MeasurableSet {w | Stable (R n w) ∧ pattern (R n w) = y} := fun n => by
    have h2 := measurable_run net n η
      (fun ζ => if Stable ζ ∧ pattern ζ = y then 1 else 0) (measurableSet_singleton 1)
    convert h2 using 1
    ext w
    by_cases h : Stable (R n w) ∧ pattern (R n w) = y <;> simp_all [R]
  have e : ends net η y
      = ⋃ m, ⋂ n, ⋂ (_ : m ≤ n), {w | Stable (R n w) ∧ pattern (R n w) = y} := by
    ext w
    simp [ends, R, eventually_atTop]
  rw [e]
  exact .iUnion fun m => .iInter fun n => .iInter fun _ => h1 n

/-- If the run ends almost surely, its final pattern has the law of the finite chain. -/
private lemma law_end (N : Data V) (hN : Admissible N) (hP : net.P = N.P) (η : Conf V)
    (y : V → Bool)
    (hQ : fwdLaw net (fun i => N.lam i / (1 + N.lam i)) (⋃ z, ends net η z) = 1) :
    fwdLaw net (fun i => N.lam i / (1 + N.lam i)) (ends net η y)
      = ENNReal.ofReal (lawFrom N η y) := by
  set s : V → ℝ := fun i => N.lam i / (1 + N.lam i) with hs
  set R : ℕ → Fwd A → Conf V := fun n w => ((next net)^[n] (η, w)).1 with hR
  have hb : ∀ ζ, lawFrom N ζ y ≤ 1 := fun ζ => (sum_lawFrom hN ζ) ▸
    Finset.single_le_sum (fun z _ => lawFrom_nonneg hN ζ z) (Finset.mem_univ y)
  have hlim : Tendsto (fun n => ∫⁻ w, ENNReal.ofReal (lawFrom N (R n w) y) ∂fwdLaw net s) atTop
      (𝓝 (∫⁻ w, (ends net η y).indicator 1 w ∂fwdLaw net s)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun n => measurable_run net n η fun ζ => ENNReal.ofReal (lawFrom N ζ y))
      (fun n => .of_forall fun w => ENNReal.ofReal_le_one.2 (hb _)) (by simp) ?_
    filter_upwards [(mem_ae_iff_prob_eq_one
      (.iUnion fun z => measurableSet_ends net η z)).2 hQ] with w hw
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hw
    have hSc : w ∈ ends net η y ↔ c = y := ⟨fun h => by
      obtain ⟨n, h1, h2⟩ := (hc.and h).exists
      exact h1.2.symm.trans h2.2, fun h => h ▸ hc⟩
    refine tendsto_const_nhds.congr' (hc.mono fun n hn => ?_)
    dsimp only [R]
    rw [lawFrom_eq_stab hN, stab_of_stable (fun i _ => hn.1 i)]
    simp only [Set.indicator_apply, hSc, hn.2, Pi.one_apply]
    split_ifs <;> simp
  have key := tendsto_nhds_unique hlim
    (tendsto_const_nhds (x := ENNReal.ofReal (lawFrom N η y))
      |>.congr fun n => (mean_run net N hN hP y n η).symm)
  rwa [lintegral_indicator_one (measurableSet_ends net η y)] at key

private lemma law_phi (s : V → ℝ) (t : V → ℕ) (b : V → Bool) (S : Set (Fwd A))
    (hS : MeasurableSet S) (h : ∀ b' w, phi t b' w ∈ S ↔ phi t b w ∈ S) :
    fwdLaw net s (phi t b ⁻¹' S) = fwdLaw net s S := by
  have e : (fun q : (V → Bool) × Fwd A => phi t q.1 q.2) ⁻¹' S = Set.univ ×ˢ (phi t b ⁻¹' S) := by
    ext ⟨b', w⟩
    simp [h b' w]
  have hm := (phi_preserving net s t).measure_preimage hS.nullMeasurableSet
  rwa [e, Measure.prod_prod, measure_univ, one_mul] at hm

theorem PieceRunLaw_holds : PieceRunLaw.{u, v} := by
  intro hends hfresh V _ _ A _ _ _ net N hN hP x y t μ
  set s : V → ℝ := fun i => N.lam i / (1 + N.lam i) with hs
  have hstat : Stationary (iidBits s) := (BitLawsStationary_holds V).1 s
  have htr : net.Transient := by unfold Net.Transient; rw [hP]; exact hN.transient
  have : IsProbabilityMeasure (iidBits s) := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law (iidBits s)) := by unfold Net.law; infer_instance
  obtain ⟨hdet, -, hG⟩ := SelectionProb_holds (net := net) (ν := iidBits s) hstat htr
  have h0 : net.law (iidBits s) net.Gev ≠ 0 := by
    rw [hG]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  -- the unread letters and bits are independent of the bits at zero
  obtain ⟨hind, hmap⟩ := hfresh V A net htr s
  have hmf : Measurable (fwd : Env A → Fwd A) := by
    unfold fwd
    fun_prop
  have hfwd : Measure.map (fwd : Env A → Fwd A) μ = fwdLaw net s :=
    hmap.trans (map_fwd_law net s)
  set X : Set (Env A) := {ω | (fun i => ω.2 i 0) = x} with hX
  have hprod : ∀ S : Set (Fwd A), MeasurableSet S → μ (X ∩ fwd ⁻¹' S) = μ X * fwdLaw net s S := by
    intro S hS
    have h := (indepFun_iff_measure_inter_preimage_eq_mul.1 hind) S
      {p : (∀ i, ℕ → A i) × (V → ℕ → Bool) | (fun i => p.2 i 0) = x} hS
      ((show Measurable fun (p : (∀ i, ℕ → A i) × (V → ℕ → Bool)) i => p.2 i 0 by fun_prop)
        (measurableSet_singleton x))
    have e : (fun ω : Env A => ((fun i (k : ℕ) => ω.1 i (-(k : ℤ))),
          (fun i (k : ℕ) => ω.2 i (-(k : ℤ))))) ⁻¹'
        {p : (∀ i, ℕ → A i) × (V → ℕ → Bool) | (fun i => p.2 i 0) = x} = X := by
      ext ω
      simp [hX]
    rw [e] at h
    rw [Set.inter_comm, mul_comm, ← hfwd, Measure.map_apply hmf hS]
    exact h
  set η : Conf V := initConf x t with hη
  set b : V → Bool := fun _ => false
  have hmphi : Measurable (phi t b : Fwd A → Fwd A) :=
    (phi_preserving net s t).measurable.comp measurable_prodMk_left
  have hinv : ∀ z b' (w : Fwd A), phi t b' w ∈ ends net η z ↔ phi t b w ∈ ends net η z := by
    intro z b' w
    simp only [ends, Set.mem_ofPred_eq, hη, run_phi_bit net x t b' b w]
  have hae : ∀ᵐ ω ∂μ, ω ∈ X → phi t b (fwd ω) ∈ (⋃ z, ends net η z) ∧
      ((∀ i, ω.2 i (net.zL ω (fun j => (t j : ℤ)) i) = y i) ↔
        phi t b (fwd ω) ∈ ends net η y) := by
    have hex : ∀ᵐ ω ∂μ, ∃ z, IsLeast {z | (fun j => (t j : ℤ)) ≤ net.H ω z} z :=
      cond_absolutelyContinuous.ae_le
        ((LeastExists_holds (net := net) (ν := iidBits s) hstat htr).mono fun ω h =>
          (h fun j => (t j : ℤ)).2.2)
    filter_upwards [hex, ae_cond_mem (AllMeasurable_holds net).2.1] with ω hω hmem hx
    have h1 := hends V A net ω t hmem hω
    have h2 : phi t b (fwd ω) ∈ ends net η
        (fun i => ω.2 i (net.zL ω (fun j => (t j : ℤ)) i)) := by
      refine h1.mono fun n hn => ?_
      rw [run_phi net t ω b n, show (fun i => ω.2 i 0) = x from hx] at hn
      exact hn
    refine ⟨Set.mem_iUnion.2 ⟨_, h2⟩, fun h => ?_, fun h => ?_⟩
    · rwa [funext h] at h2
    · obtain ⟨n, hn1, hn2⟩ := (h2.and h).exists
      exact fun i => congrFun (hn1.2.symm.trans hn2.2) i
  have hQm : MeasurableSet (⋃ z, ends net η z) := .iUnion fun z => measurableSet_ends net η z
  have hF : μ {ω | (fun i => ω.2 i 0) = x ∧ ∀ i, ω.2 i (net.zL ω (fun j => (t j : ℤ)) i) = y i}
      = μ X * fwdLaw net s (ends net η y) := by
    rw [← law_phi net s t b _ (measurableSet_ends net η y) (hinv y),
      ← hprod _ (hmphi (measurableSet_ends net η y))]
    refine measure_congr ?_
    filter_upwards [hae] with ω hω
    exact propext (and_congr_right fun h => (hω h).2)
  have hQ : μ X = μ X * fwdLaw net s (⋃ z, ends net η z) := by
    have hinvU : ∀ b' (w : Fwd A), phi t b' w ∈ (⋃ z, ends net η z) ↔
        phi t b w ∈ (⋃ z, ends net η z) := fun b' w => by
      simp only [Set.mem_iUnion, hinv _ b' w]
    rw [← law_phi net s t b _ hQm hinvU, ← hprod _ (hmphi hQm)]
    refine measure_congr ?_
    filter_upwards [hae] with ω hω
    exact propext ⟨fun h => ⟨h, (hω h).1⟩, fun h => h.1⟩
  change _ = μ X * ENNReal.ofReal (lawFrom N η y)
  rw [hF]
  rcases eq_or_ne (μ X) 0 with hz | hz
  · rw [hz, zero_mul, zero_mul]
  have hfin : μ X ≠ ⊤ := by
    have : IsProbabilityMeasure μ := cond_isProbabilityMeasure h0
    exact measure_ne_top _ _
  rw [law_end net N hN hP η y ((ENNReal.mul_eq_left hz hfin).1 hQ.symm)]

end ArwStacks.Rest
