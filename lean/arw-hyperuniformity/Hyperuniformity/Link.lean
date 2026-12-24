/-
The stacks realize the weighted chain: given the current bits, the mean of the product of the
weights of the counted letters is `wlaw` of the sleepers with the added particles. The weight of the
run keeps its mean, the run reads the counted letters, and what it reads is independent of the
current bits.
-/
import Hyperuniformity.LabelledSteps
import ArwStacks.ChainMean
import ArwStacks.RestZero

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-! ### The first bits at the sites with no active particle are not read -/

/-- The same configuration and letters, and the same bits except perhaps the first ones at sites
with no active particle. -/
private def Agree (c c' : Conf S.V × Chain.Fwd S.A) : Prop :=
  c.1 = c'.1 ∧ c.2.1 = c'.2.1 ∧ ∀ j k, (actives (c.1 j) = 0 → k ≠ 0) → c.2.2 j k = c'.2.2 j k

private lemma agree_step (r : ∀ i, S.A i → ℝ≥0∞) (c c' : Conf S.V × Chain.Fwd S.A)
    (h : S.Agree c c') :
    S.Agree (Chain.next S.net c) (Chain.next S.net c') ∧ S.letterW r c = S.letterW r c' := by
  obtain ⟨η, ω⟩ := c
  obtain ⟨η', ω'⟩ := c'
  obtain ⟨rfl : η = η', hl : ω.1 = ω'.1, hb⟩ := h
  by_cases hex : ∃ i, 0 < actives (η i)
  swap
  · have hn : ∀ w : Chain.Fwd S.A, Chain.next S.net (η, w) = (η, w) := fun w => dite_eq_right hex
    have hw : ∀ w : Chain.Fwd S.A, S.letterW r (η, w) = 1 := fun w => dite_eq_right hex
    rw [hn, hn, hw, hw]
    exact ⟨⟨rfl, hl, hb⟩, rfl⟩
  have hn : ∀ w : Chain.Fwd S.A, Chain.next S.net (η, w) = Chain.act S.net hex.choose (η, w) :=
    fun w => dite_eq_left hex
  have hw : ∀ w : Chain.Fwd S.A, S.letterW r (η, w)
      = if actives (η hex.choose) = 1 ∧ w.2 hex.choose 0 = true then 1
        else r hex.choose (w.1 hex.choose 0) := fun w => dite_eq_left hex
  have hi := hex.choose_spec
  rw [hn, hn, hw, hw]
  generalize hex.choose = i at hi ⊢
  have hbi : ω.2 i 0 = ω'.2 i 0 := hb i 0 fun h0 => absurd (show actives (η i) = 0 from h0) hi.ne'
  refine ⟨?_, by rw [hbi, hl]⟩
  unfold Chain.act
  dsimp only
  rw [hbi, hl]
  split_ifs with hc
  · refine ⟨rfl, hl, fun j k hjk => hb j k fun h0 => hjk ?_⟩
    change actives (η j) = 0 at h0
    change actives (attempt η i j) = 0
    rcases eq_or_ne j i with rfl | hj
    · omega
    · simpa [attempt, Function.update_of_ne hj] using h0
  have hleave : ∀ j, actives (η j) = 0 → actives (leave η i j) = 0 := fun j h0 => by
    rcases eq_or_ne j i with rfl | hj
    · omega
    · simpa [leave, Function.update_of_ne hj] using h0
  refine ⟨rfl, by simp only [Chain.adv, hl], fun j k hjk => ?_⟩
  cases ho : S.net.head i (ω'.1 i 0) with
  | none =>
    simp only [Chain.adv, ho, Option.elim_none]
    refine hb j k fun h0 => hjk ?_
    change actives (Chain.moveTo η i (S.net.head i (ω'.1 i 0)) j) = 0
    rw [ho]
    exact hleave j h0
  | some l =>
    simp only [Chain.adv, ho, Option.elim_some]
    rcases eq_or_ne j l with rfl | hj
    · simp only [Chain.shiftAt, Function.update_self]
      exact hb j (k + 1) fun _ => Nat.succ_ne_zero k
    · simp only [Chain.shiftAt, Function.update_of_ne hj]
      refine hb j k fun h0 => hjk ?_
      change actives (Chain.moveTo η i (S.net.head i (ω'.1 i 0)) j) = 0
      rw [ho, Chain.moveTo_apply, ite_eq_right (by simpa using hj.symm)]
      exact hleave j h0

private lemma agree_run (r : ∀ i, S.A i → ℝ≥0∞) (c c' : Conf S.V × Chain.Fwd S.A)
    (h : S.Agree c c') (n : ℕ) :
    S.Agree ((Chain.next S.net)^[n] c) ((Chain.next S.net)^[n] c')
      ∧ S.runW r n c = S.runW r n c' := by
  induction n with
  | zero => exact ⟨h, by simp [runW]⟩
  | succ n ih =>
    have hs := S.agree_step r _ _ ih.1
    refine ⟨?_, ?_⟩
    · simpa only [Function.iterate_succ_apply'] using hs.1
    · unfold runW at ih ⊢
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih.2, hs.2]

/-! ### Measurability -/

private lemma measurable_runW (r : ∀ i, S.A i → ℝ≥0∞) (η : Conf S.V) (n : ℕ) :
    Measurable fun w : Chain.Fwd S.A => S.runW r n (η, w) := by
  let _ : MeasurableSpace (Conf S.V) := ⊤
  have : DiscreteMeasurableSpace (Conf S.V) := ⟨fun _ => trivial⟩
  have h : Measurable (S.letterW r) := by
    refine measurable_from_prod_countable_right fun η => ?_
    by_cases hex : ∃ i, 0 < actives (η i)
    swap
    · simp only [show ∀ w : Chain.Fwd S.A, S.letterW r (η, w) = 1 from fun w => dite_eq_right hex]
      exact measurable_const
    simp only [show ∀ w : Chain.Fwd S.A, S.letterW r (η, w)
        = if actives (η hex.choose) = 1 ∧ w.2 hex.choose 0 = true then 1
          else r hex.choose (w.1 hex.choose 0) from fun w => dite_eq_left hex]
    exact Measurable.ite ((MeasurableSet.const _).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const)) measurable_const
      ((measurable_of_countable (r hex.choose)).comp (by fun_prop))
  exact Finset.measurable_prod _ fun k _ =>
    h.comp (((Chain.measurable_next S.net).iterate k).comp
      (measurable_const.prodMk measurable_id))

/-! ### The letters and bits read after `t` arrivals -/

/-- The letters and bits read after `t` arrivals; `b i` is the first bit where `t i = 0`. -/
private def phi (t : S.V → ℕ) (b : S.V → Bool) (w : Chain.Fwd S.A) : Chain.Fwd S.A :=
  (w.1, fun i k => if t i = 0 then Chain.cons (b i) (w.2 i) k else w.2 i (t i - 1 + k))

private lemma iterate_tail {α : Type*} (n : ℕ) (x : ℕ → α) :
    (fun (y : ℕ → α) k => y (k + 1))^[n] x = fun k => x (n + k) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    funext k
    congr 1
    omega

private lemma phi_preserving (t : S.V → ℕ) :
    MeasurePreserving (fun q : (S.V → Bool) × Chain.Fwd S.A => S.phi t q.1 q.2)
      ((Measure.pi fun i => (coin (S.s i)).toMeasure).prod (Chain.fwdLaw S.net S.s))
      (Chain.fwdLaw S.net S.s) := by
  let f : ∀ _ : S.V, Bool × (ℕ → Bool) → (ℕ → Bool) := fun i q k =>
    if t i = 0 then Chain.cons q.1 q.2 k else q.2 (t i - 1 + k)
  have hf : ∀ i, MeasurePreserving (f i)
      ((coin (S.s i)).toMeasure.prod (Measure.infinitePi fun _ : ℕ => (coin (S.s i)).toMeasure))
      (Measure.infinitePi fun _ : ℕ => (coin (S.s i)).toMeasure) := by
    intro i
    by_cases h : t i = 0
    · have e : f i = fun q => Chain.cons q.1 q.2 := by
        funext q k
        simp [f, h]
      rw [e]
      exact Chain.cons_preserving _
    · have e : f i = (fun (y : ℕ → Bool) k => y (k + 1))^[t i - 1] ∘ Prod.snd := by
        funext q
        rw [Function.comp_apply, iterate_tail]
        funext k
        simp [f, h]
      rw [e]
      exact ((Chain.tail_preserving _).iterate _).comp measurePreserving_snd
  have hg : MeasurePreserving
      (fun q : (S.V → Bool) × (S.V → ℕ → Bool) => fun i => f i (q.1 i, q.2 i))
      ((Measure.pi fun i => (coin (S.s i)).toMeasure).prod
        (Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (coin (S.s i)).toMeasure))
      (Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (coin (S.s i)).toMeasure) := by
    rw [Measure.infinitePi_eq_pi]
    exact (measurePreserving_pi _ _ hf).comp
      ((measurePreserving_arrowProdEquivProdArrow Bool (ℕ → Bool) S.V _ _).symm _)
  exact Chain.bits_preserving S.net _ S.s _ hg

/-- The unread letters and bits are independent of the bits at zero. -/
private lemma split (hfresh : FreshFutureIID S.net) (x : S.V → Bool) :
    (S.law.restrict {ω | bits0 ω = x}).map Chain.fwd
      = S.law {ω | bits0 ω = x} • Chain.fwdLaw S.net S.s := by
  obtain ⟨hind, hmap⟩ := hfresh S.transient S.s
  have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (iidBits S.s) := by unfold iidBits; infer_instance
  have hD : S.net.dirLaw.map (fun d i (k : ℕ) => d i (k + 1))
      = Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (S.net.p i).toMeasure :=
    Chain.map_positive fun i => (S.net.p i).toMeasure
  have hB : (iidBits S.s).map (fun b i (k : ℕ) => b i (k + 1))
      = Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (coin (S.s i)).toMeasure :=
    Chain.map_positive (X := fun _ => Bool) fun i => (coin (S.s i)).toMeasure
  have hfwd : Measure.map (Chain.fwd : Env S.A → Chain.Fwd S.A) S.law
      = Chain.fwdLaw S.net S.s := by
    refine hmap.trans ?_
    unfold Chain.fwdLaw
    rw [← hD, ← hB, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rfl
  have hmf : Measurable (Chain.fwd : Env S.A → Chain.Fwd S.A) := by
    unfold Chain.fwd
    fun_prop
  refine Measure.ext fun T hT => ?_
  have h := (indepFun_iff_measure_inter_preimage_eq_mul.1 hind) T
    {p : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) | (fun i => p.2 i 0) = x} hT
    ((show Measurable fun (p : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool)) i => p.2 i 0 by fun_prop)
      (measurableSet_singleton x))
  have e : (fun ω : Env S.A => ((fun i (k : ℕ) => ω.1 i (-(k : ℤ))),
        (fun i (k : ℕ) => ω.2 i (-(k : ℤ))))) ⁻¹'
      {p : (∀ i, ℕ → S.A i) × (S.V → ℕ → Bool) | (fun i => p.2 i 0) = x}
      = {ω | bits0 ω = x} := by
    ext ω
    simp [bits0, funext_iff]
  rw [e] at h
  rw [Measure.map_apply hmf hT, Measure.restrict_apply (hmf hT), Measure.smul_apply,
    smul_eq_mul, ← hfwd, Measure.map_apply hmf hT, mul_comm]
  exact h

end Sys

open Sys

theorem pieceL4_holds : PieceL4 := by
  intro wb rr rm sh re S r hr x y t
  obtain ⟨hall, -⟩ := sh
  obtain ⟨hm, -, -, -, hle, -, -, -, hsel, -, -, -, -, -, -, -, -, hbs, -, -⟩ :=
    hall S (iidBits S.s)
  have hstat : Stationary (iidBits S.s) := hbs.1 S.s
  have hprob : IsProbabilityMeasure S.law := by
    have : IsProbabilityMeasure (iidBits S.s) := hstat.prob
    have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
    have : IsProbabilityMeasure (S.net.law (iidBits S.s)) := by unfold Net.law; infer_instance
    obtain ⟨hdet, -, hG⟩ := hsel hstat S.transient
    refine cond_isProbabilityMeasure ?_
    rw [hG]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  set η : Conf S.V := S.start x t with hη
  set X : Set (Env S.A) := {ω | bits0 ω = x} with hX
  set Y : Set (Env S.A) := {ω | S.finalBits t ω = y} with hY
  set P : Env S.A → ℝ≥0∞ :=
    fun ω => ∏ i, ∏ a, r i a ^ (outCount ω (S.arrivals t ω) i a).toNat with hP
  set G : ℕ → Chain.Fwd S.A → ℝ≥0∞ := fun n w =>
    S.runW r n (η, w) * S.wlaw r ((Chain.next S.net)^[n] (η, w)).1 y with hG
  have hGm : ∀ n, Measurable (G n) := fun n =>
    (S.measurable_runW r η n).mul
      (Chain.measurable_run S.net n η fun ζ => S.wlaw r ζ y)
  have hG1 : ∀ n w, G n w ≤ 1 := by
    intro n w
    refine mul_le_one' (Finset.prod_le_one fun k _ => ?_) (wb S r hr _ y).1
    unfold letterW
    split_ifs
    exacts [le_rfl, hr _ _, le_rfl]
  have hmf : Measurable (Chain.fwd : Env S.A → Chain.Fwd S.A) := by
    unfold Chain.fwd
    fun_prop
  have hmphi : Measurable (S.phi t x) :=
    (S.phi_preserving t).measurable.comp measurable_prodMk_left
  have hYm : MeasurableSet Y := by
    have hev : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
      measurable_from_prod_countable_left fun n => measurable_pi_apply n
    have hf : Measurable (S.finalBits t) := Measurable.of_eval fun i =>
      hev.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply i).comp (hm.2.2.2.1 (S.int t))))
    exact hf (measurableSet_singleton y)
  have hlim : ∀ᵐ ω ∂S.law, ω ∈ X →
      Tendsto (fun n => G n (S.phi t x (Chain.fwd ω))) atTop (𝓝 (Y.indicator P ω)) := by
    have hex : ∀ᵐ ω ∂S.law, ∃ z, IsLeast {z | S.int t ≤ S.net.H ω z} z :=
      cond_absolutelyContinuous.ae_le
        ((hle hstat S.transient).mono fun ω h => (h (S.int t)).2.2)
    filter_upwards [hex, ae_cond_mem hm.2.1] with ω h1 h2 hx
    change bits0 ω = x at hx
    have hw : S.phi t x (Chain.fwd ω) = Rest.fwdAt t ω := by
      refine Prod.ext rfl (funext fun i => funext fun k => ?_)
      by_cases ht : t i = 0
      · refine (ite_eq_left ht).trans ?_
        cases k with
        | zero =>
          change x i = ω.2 i ((t i : ℤ) + ((0 : ℕ) : ℤ))
          rw [← congrFun hx i]
          exact congrArg (ω.2 i) (show (0 : ℤ) = _ by omega)
        | succ k =>
          change ω.2 i ((k : ℤ) + 1) = ω.2 i ((t i : ℤ) + ((k + 1 : ℕ) : ℤ))
          exact congrArg (ω.2 i) (by omega)
      · refine (ite_eq_right ht).trans ?_
        change ω.2 i (((t i - 1 + k : ℕ) : ℤ) + 1) = ω.2 i ((t i : ℤ) + (k : ℤ))
        exact congrArg (ω.2 i) (by omega)
    refine tendsto_const_nhds.congr' ((rr S r t ω h2 h1).mono fun n hn => ?_)
    obtain ⟨hs, hp, hW⟩ := hn
    have hR : ((Chain.next S.net)^[n] (η, Rest.fwdAt t ω)).1 = Rest.runAt S.net t ω n := by
      rw [hη, ← hx]
      rfl
    rw [hx] at hW
    simp only [G, hw]
    rw [hR, (wb S r hr _ y).2.1 hs, hp, hη, hW]
    by_cases h : S.finalBits t ω = y
    · rw [ite_eq_left h, mul_one, Set.indicator_of_mem (show ω ∈ Y from h)]
    · rw [ite_eq_right h, mul_zero, Set.indicator_of_notMem (show ω ∉ Y from h)]
  -- the mean over the unread letters and bits
  have hmean : ∀ n, ∫⁻ w, G n (S.phi t x w) ∂Chain.fwdLaw S.net S.s = S.wlaw r η y := by
    intro n
    have hind : ∀ b w, G n (S.phi t b w) = G n (S.phi t x w) := by
      intro b w
      have ha : S.Agree (η, S.phi t b w) (η, S.phi t x w) := by
        refine ⟨rfl, rfl, fun i k hik => ?_⟩
        by_cases ht : t i = 0
        · have h0 : actives (η i) = 0 := by
            cases hxi : x i <;> simp [hη, start, ht, hxi, actives]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hik h0)
          simp [Sys.phi, Chain.cons, ht]
        · simp [Sys.phi, ht]
      have h := S.agree_run r _ _ ha n
      simp only [G, h.2, h.1.1]
    have : IsProbabilityMeasure (Measure.pi fun i => (coin (S.s i)).toMeasure) := by
      infer_instance
    rw [← rm S r hr η y n]
    change _ = ∫⁻ w, G n w ∂Chain.fwdLaw S.net S.s
    rw [← (S.phi_preserving t).lintegral_comp (hGm n),
      lintegral_prod (fun q : (S.V → Bool) × Chain.Fwd S.A => G n (S.phi t q.1 q.2))
        ((hGm n).comp (S.phi_preserving t).measurable).aemeasurable]
    simp only [hind, lintegral_const, measure_univ, mul_one]
  have hint : ∀ n, ∫⁻ ω in X, G n (S.phi t x (Chain.fwd ω)) ∂S.law
      = S.law X * S.wlaw r η y := by
    intro n
    have h := lintegral_map (μ := S.law.restrict X) ((hGm n).comp hmphi) hmf
    simp only [Function.comp_apply] at h
    rw [← h, hX, S.split (re S (iidBits S.s)).1 x, lintegral_smul_measure, smul_eq_mul, hmean]
  have htend : Tendsto (fun n => ∫⁻ ω in X, G n (S.phi t x (Chain.fwd ω)) ∂S.law) atTop
      (𝓝 (∫⁻ ω in X, Y.indicator P ω ∂S.law)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun n => (hGm n).comp (hmphi.comp hmf)) (fun n => .of_forall fun ω => hG1 n _)
      (by rw [lintegral_one]; exact measure_ne_top _ _) ?_
    have hXm : MeasurableSet X :=
      (show Measurable fun (ω : Env S.A) i => ω.2 i 0 by fun_prop) (measurableSet_singleton x)
    exact (ae_restrict_iff' hXm).2 hlim
  have key := tendsto_nhds_unique htend
    (tendsto_const_nhds.congr fun n => (hint n).symm)
  rw [setLIntegral_indicator hYm, Set.inter_comm] at key
  exact key

end ArwLower
