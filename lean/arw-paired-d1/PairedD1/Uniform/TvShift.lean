import PairedD1.Uniform.Statements
import PairedD1.Avalanche.AvalancheBasics
import ArwStacks.RestAdditions
import ArwStacks.RestCocycle
import ArwStacks.RestZero

/-! The two facts about the sites `1, ..., n` behind `le:tv`: the law of the current bits, and the
chance that `L` reverse additions change the bits of the sites `R, ..., n`. -/

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired
namespace TvK
open ArwHyper

/-- The current bits of the sites `R, ..., n` in an environment on `1, ..., n`. -/
def win (n R : ℕ) (g : Env fun _ : Fin n => Bool) : Fin (n + 1 - R) → Bool :=
  part (R - 1) (n + 1 - R) fun i => g.2 i 0

/-- The window has the law given by `π_n`. -/
def NowLaw : Prop := ∀ (n R : ℕ) (E : Set (Fin (n + 1 - R) → Bool)),
  (pileEnv n).real {g | win n R g ∈ E} = pat n (R - 1) (n + 1 - R) E

/-- `L` reverse additions change the window with probability at most `L q_R`. -/
def ShiftChange : Prop := ∀ n R L : ℕ, 2 ≤ R → R ≤ n →
  (pileEnv n).real {g | win n R ((lineZ n).U (src n (-(L : ℤ))) g) ≠ win n R g}
    ≤ (L : ℝ) * arrive n R

lemma measurable_bits0 (n : ℕ) :
    Measurable fun g : Env (fun _ : Fin n => Bool) => fun i => g.2 i 0 :=
  measurable_pi_iff.2 fun i =>
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)

lemma measurable_win (n R : ℕ) : Measurable (win n R) :=
  (Measurable.of_discrete (f := fun y : Fin n → Bool => part (R - 1) (n + 1 - R) y)).comp
    (measurable_bits0 n)

lemma measurable_U (n : ℕ) (t : Fin n → ℤ) : Measurable ((lineZ n).U t) := by
  have hν := AvBasics.stat_bits n
  have hshift : Measurable fun p : ((Fin n → ℤ) × (Fin n → ℤ)) × Env (fun _ : Fin n => Bool) =>
      shift p.1.1 p.1.2 p.2 :=
    measurable_from_prod_countable_right fun p =>
      ((ShiftsPreserve_holds (lineZ n) parityBits hν).1 p.1 p.2).measurable
  have hdL : Measurable fun p : (Fin n → ℤ) × Env (fun _ : Fin n => Bool) => dL p.2.2 p.1 :=
    measurable_from_prod_countable_right fun z => AllMeas.measurable_dL z
  have hz : Measurable fun ω => (lineZ n).zL ω t := AllMeas.measurable_zL (lineZ n) t
  exact hshift.comp (((hdL.comp (hz.prodMk measurable_id)).prodMk hz).prodMk measurable_id)

lemma measurableSet_change (n R : ℕ) (t : Fin n → ℤ) :
    MeasurableSet {g | win n R ((lineZ n).U t g) ≠ win n R g} :=
  (measurableSet_eq_fun ((measurable_win n R).comp (measurable_U n t)) (measurable_win n R)).compl

theorem nowLaw : NowLaw := by
  intro n R E
  have h := congrArg (Measure.map Prod.fst) (AvBasics.law_now_future n)
  have hc : IsProbabilityMeasure (Measure.pi fun _ : Fin n => AvBasics.coins) := by
    have : IsProbabilityMeasure AvBasics.coins := by unfold AvBasics.coins; infer_instance
    infer_instance
  rw [Measure.map_map measurable_fst
    ((AvBasics.measurable_now n).prodMk (AvBasics.measurable_future n)),
    Measure.map_fst_prod, measure_univ, one_smul] at h
  have h' : (pileEnv n).map (fun (g : Env fun _ : Fin n => Bool) i => g.2 i 0) = Av.pile n := h
  have hset : MeasurableSet {y : Fin n → Bool | part (R - 1) (n + 1 - R) y ∈ E} := .of_discrete
  unfold pat
  change _ = (Av.pile n).real _
  rw [← h', map_measureReal_apply (measurable_bits0 n) hset]
  rfl

/-! ### Additions compose -/

lemma T_T {n : ℕ} (ω : Env fun _ : Fin n => Bool) (a h : Fin n → ℤ) :
    T (T ω a) h = T ω (a + h) := by
  have key : ∀ i, dL ω.2 a i + dL (shiftBits a ω.2) h i = dL ω.2 (a + h) i := by
    intro i
    have h1 : ∀ (b : Bits (Fin n)) (z : Fin n → ℤ),
        dL b z i = z i - cond (b i (z i)) 1 0 + cond (b i 0) 1 0 := by
      intro b z
      simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
      cases b i (z i) <;> cases b i 0 <;> simp
    have h2 : ∀ k, shiftBits a ω.2 i k = ω.2 i (a i + k) := fun _ => rfl
    rw [h1, h1, h1, h2, h2, add_zero, Pi.add_apply]
    ring
  refine Prod.ext (funext fun i => funext fun k => ?_) (funext fun i => funext fun k => ?_)
  · change ω.1 i (dL ω.2 a i + (dL (shiftBits a ω.2) h i + k)) = ω.1 i (dL ω.2 (a + h) i + k)
    rw [← add_assoc, key]
  · change ω.2 i (a i + (h i + k)) = ω.2 i (a i + h i + k)
    rw [← add_assoc]

lemma T_zero {n : ℕ} (ω : Env fun _ : Fin n => Bool) : T ω 0 = ω := by
  have h : dL ω.2 (0 : Fin n → ℤ) = 0 := by
    unfold dL; rw [sub_self]
  refine Prod.ext (funext fun i => funext fun k => ?_) (funext fun i => funext fun k => ?_)
  · change ω.1 i (dL ω.2 0 i + k) = ω.1 i k
    rw [h, Pi.zero_apply, zero_add]
  · change ω.2 i ((0 : Fin n → ℤ) i + k) = ω.2 i k
    rw [Pi.zero_apply, zero_add]

/-- The properties of an environment which hold almost surely. -/
structure Typical {n : ℕ} (g : Env fun _ : Fin n => Bool) : Prop where
  zero : (lineZ n).zL g 0 = 0
  least : ∀ t, IsLeast {z | t ≤ (lineZ n).H g z} ((lineZ n).zL g t)
  add : ∀ t h, (lineZ n).U (t + h) g = (lineZ n).U h ((lineZ n).U t g)

lemma ae_typical (n : ℕ) : ∀ᵐ g ∂pileEnv n, Typical g := by
  have hstat := AvBasics.stat_bits n
  have htr := LineAux.transient_lineZ n
  have hac : pileEnv n ≪ (lineZ n).law parityBits := by
    unfold pileEnv Net.lawG
    exact cond_absolutelyContinuous
  have h2 := (LeastExists_holds (net := lineZ n) (ν := parityBits)) hstat htr
  have h3 : ∀ᵐ g ∂pileEnv n, g ∈ (lineZ n).Gev := by
    unfold pileEnv Net.lawG
    exact ae_cond_mem (AllMeasurable_holds (lineZ n)).2.1
  have h4 := AdditionCocycle_holds (lineZ n) parityBits hstat htr
  filter_upwards [hac.ae_le h2, h3, h4] with g hex hG hc
  have hl : ∀ t, IsLeast {z | t ≤ (lineZ n).H g z} ((lineZ n).zL g t) := by
    intro t
    have h : ∃ z, IsLeast {z | t ≤ (lineZ n).H g z} z := (hex t).2.2
    unfold Net.zL least
    rw [dite_eq_left h]; exact h.choose_spec
  refine ⟨(hl 0).unique (ZeroAtZero_holds (lineZ n) g hG), hl, fun t h => ?_⟩
  unfold Net.U at *
  rw [T_T]
  exact congrArg (T g) (hc t h).2

lemma U_zero {n : ℕ} {g : Env fun _ : Fin n => Bool} (hg : Typical g) : (lineZ n).U 0 g = g := by
  unfold Net.U; rw [hg.zero, T_zero]

/-! ### One added particle which does not reach `R` leaves the window -/

lemma count_nonneg' {α : Type*} (s : ℤ → α) (S : Set α) {l : ℤ} (hl : 0 ≤ l) :
    0 ≤ count s S l := by
  unfold count
  rw [Finset.Ioc_eq_empty (not_lt.2 hl), Finset.sum_empty, sub_zero]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> omega

lemma count_zero' {α : Type*} (s : ℤ → α) (S : Set α) : count s S 0 = 0 := by
  unfold count; simp

lemma head_le {n : ℕ} (i j : Fin n) (a : Bool) (h : (lineZ n).head i a = some j) :
    j.1 ≤ i.1 + 1 := by
  cases a
  · change (if i.1 = 0 then none else some _) = some j at h
    split_ifs at h
    have := congrArg Fin.val (Option.some.inj h)
    simp only at this; omega
  · change (if h : i.1 + 1 < n then some _ else none) = some j at h
    split_ifs at h
    have := congrArg Fin.val (Option.some.inj h)
    simp only at this; omega

lemma no_arrival {n : ℕ} {g : Env fun _ : Fin n => Bool} (hg : Typical g) (r : Fin n)
    (hr : (lineZ n).zL g (src n 1) r = 0) :
    ∀ j : Fin n, r ≤ j → (lineZ n).zL g (src n 1) j = 0 := by
  set z := (lineZ n).zL g (src n 1) with hzdef
  have h01 : (0 : Fin n → ℤ) ≤ src n 1 := fun i => by
    unfold src; split_ifs <;> simp
  have hz0 : 0 ≤ z := by
    have h := ((LeastMonotone_holds (lineZ n)) g 0 (src n 1) _ _ h01).2.2 (hg.least 0)
      (hg.least (src n 1))
    rwa [hg.zero] at h
  have hdL0 : ∀ (w : Fin n → ℤ) (i : Fin n), w i = 0 → dL g.2 w i = 0 := by
    intro w i hw
    simp [dL, dep, bit, hw]
  have hdLn : ∀ i, 0 ≤ dL g.2 z i := by
    intro i
    have h := hz0 i
    simp only [Pi.zero_apply] at h
    rcases h.lt_or_eq with h | h
    · simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
      split_ifs <;> omega
    · exact (hdL0 z i h.symm).ge
  set z' : Fin n → ℤ := fun j => if r < j then 0 else z j with hz'def
  have hdL' : ∀ i, dL g.2 z' i = if r < i then 0 else dL g.2 z i := by
    intro i
    by_cases h : r < i
    · rw [ite_eq_left h]; exact hdL0 z' i (ite_eq_left h)
    · rw [ite_eq_right h]
      have : z' i = z i := ite_eq_right h
      simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply, this]
  have hmem : src n 1 ≤ (lineZ n).H g z' := by
    intro j
    have hH := (hg.least (src n 1)).1 j
    rw [← hzdef] at hH
    simp only [Net.H, Pi.sub_apply, Net.arr] at hH ⊢
    by_cases hj : r < j
    · have hs : src n 1 j = 0 := by
        have : j.1 ≠ 0 := by have : r.1 < j.1 := hj; omega
        unfold src; rw [ite_eq_right this]
      have h0 : ∑ i, count (g.1 i) {a | (lineZ n).head i a = some j} (dL g.2 z' i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases lt_trichotomy i r with hi | hi | hi
        · have e : {a | (lineZ n).head i a = some j} = ∅ := by
            refine Set.eq_empty_of_forall_notMem fun a ha => ?_
            have := head_le i j a ha
            have h1 : i.1 < r.1 := hi
            have h2 : r.1 < j.1 := hj
            omega
          unfold count
          rw [e]
          simp
        · rw [hdL', ite_eq_right (by rw [hi]; exact lt_irrefl r), hi, hdL0 z r hr, count_zero']
        · rw [hdL', ite_eq_left hi, count_zero']
      have hz'j : z' j = 0 := ite_eq_left hj
      rw [h0, hz'j, hs, sub_zero]
    · have hz'j : z' j = z j := ite_eq_right hj
      rw [hz'j]
      refine hH.trans (sub_le_sub_left (Finset.sum_le_sum fun i _ => ?_) _)
      rw [hdL']
      split_ifs
      · rw [count_zero']; exact count_nonneg' _ _ (hdLn i)
      · exact le_rfl
  have hle := (hg.least (src n 1)).2 hmem
  intro j hj
  rcases hj.lt_or_eq with h | h
  · have h1 : z j ≤ 0 := (hle j).trans_eq (ite_eq_left h)
    exact le_antisymm h1 (hz0 j)
  · rw [← h]; exact hr

lemma preserving_U (n : ℕ) (t : Fin n → ℤ) :
    MeasurePreserving ((lineZ n).U t) (pileEnv n) (pileEnv n) :=
  ⟨measurable_U n t, AdditionsPreserve_holds (lineZ n) parityBits (AvBasics.stat_bits n)
    (LineAux.transient_lineZ n) t⟩

theorem shiftChange : ShiftChange := by
  intro n R L h2 hR
  have hfin : IsFiniteMeasure (pileEnv n) := by
    unfold pileEnv Net.lawG; infer_instance
  set B : ℤ → Set (Env fun _ : Fin n => Bool) :=
    fun t => {g | win n R ((lineZ n).U (src n t) g) ≠ win n R g} with hBdef
  have hB : ∀ t, MeasurableSet (B t) := fun t => measurableSet_change n R _
  have h1 : (pileEnv n).real (B 1) ≤ arrive n R := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_typical n] with g hg
    intro (hw : win n R ((lineZ n).U (src n 1) g) ≠ win n R g)
    have hr : R - 1 < n := by omega
    refine ⟨⟨R - 1, hr⟩, by simp only; omega, ?_⟩
    have h01 : (0 : Fin n → ℤ) ≤ src n 1 := fun i => by
      unfold src; split_ifs <;> simp
    have hz0 := ((LeastMonotone_holds (lineZ n)) g 0 (src n 1) _ _ h01).2.2 (hg.least 0)
      (hg.least (src n 1)) ⟨R - 1, hr⟩
    rw [hg.zero, Pi.zero_apply] at hz0
    by_contra hlt
    have hr0 : (lineZ n).zL g (src n 1) ⟨R - 1, hr⟩ = 0 :=
      le_antisymm (by simpa using Int.le_sub_one_of_lt (not_le.1 hlt)) hz0
    apply hw
    funext j
    have hj := j.2
    have hjn : R - 1 + j.1 < n := by omega
    have hz := no_arrival hg ⟨R - 1, hr⟩ hr0 ⟨R - 1 + j.1, hjn⟩
      (Fin.mk_le_mk.2 (Nat.le_add_right _ _))
    unfold win part
    rw [dite_eq_left hjn, dite_eq_left hjn]
    change g.2 _ ((lineZ n).zL g (src n 1) _ + 0) = g.2 _ 0
    rw [hz, zero_add]
  have hsrc : ∀ a b : ℤ, src n (a + b) = src n a + src n b := by
    intro a b
    funext i
    simp only [src, Pi.add_apply]
    split_ifs <;> simp
  have hsrc0 : src n 0 = 0 := by
    funext i; simp [src]
  have hk : ∀ k : ℕ, (pileEnv n).real (B k) ≤ k * arrive n R := by
    intro k
    induction k with
    | zero =>
      have h0 : pileEnv n (B 0) = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [ae_typical n] with g hg
        intro (hw : win n R ((lineZ n).U (src n 0) g) ≠ win n R g)
        exact hw (by rw [hsrc0, U_zero hg])
      rw [Nat.cast_zero, Nat.cast_zero, zero_mul, measureReal_def, h0, ENNReal.toReal_zero]
    | succ k ih =>
      have hsub : B (k + 1 : ℕ) ≤ᵐ[pileEnv n]
          (B k ∪ (lineZ n).U (src n k) ⁻¹' B 1 : Set _) := by
        filter_upwards [ae_typical n] with g hg
        intro (hw : win n R ((lineZ n).U (src n ((k + 1 : ℕ) : ℤ)) g) ≠ win n R g)
        have e : (lineZ n).U (src n ((k + 1 : ℕ) : ℤ)) g
            = (lineZ n).U (src n 1) ((lineZ n).U (src n k) g) := by
          rw [Nat.cast_succ, hsrc, hg.add]
        by_cases h : win n R ((lineZ n).U (src n k) g) = win n R g
        · right
          change win n R ((lineZ n).U (src n 1) ((lineZ n).U (src n k) g))
            ≠ win n R ((lineZ n).U (src n k) g)
          rwa [← e, h]
        · exact Or.inl h
      have hp : (pileEnv n).real ((lineZ n).U (src n k) ⁻¹' B 1) = (pileEnv n).real (B 1) := by
        rw [measureReal_def, measureReal_def,
          (preserving_U n _).measure_preimage (hB 1).nullMeasurableSet]
      calc (pileEnv n).real (B (k + 1 : ℕ))
          ≤ (pileEnv n).real (B k ∪ (lineZ n).U (src n k) ⁻¹' B 1) :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
        _ ≤ (pileEnv n).real (B k) + (pileEnv n).real ((lineZ n).U (src n k) ⁻¹' B 1) :=
            measureReal_union_le _ _
        _ ≤ k * arrive n R + arrive n R := add_le_add ih (hp.trans_le h1)
        _ = ((k + 1 : ℕ) : ℝ) * arrive n R := by push_cast; ring
  have hinv : {g | win n R ((lineZ n).U (src n (-(L : ℤ))) g) ≠ win n R g}
      =ᵐ[pileEnv n] (lineZ n).U (src n (-(L : ℤ))) ⁻¹' B L := by
    filter_upwards [ae_typical n] with g hg
    have e : (lineZ n).U (src n L) ((lineZ n).U (src n (-(L : ℤ))) g) = g := by
      rw [← hg.add, ← hsrc, neg_add_cancel, hsrc0, U_zero hg]
    refine propext ?_
    change win n R ((lineZ n).U (src n (-(L : ℤ))) g) ≠ win n R g
      ↔ win n R ((lineZ n).U (src n L) ((lineZ n).U (src n (-(L : ℤ))) g))
        ≠ win n R ((lineZ n).U (src n (-(L : ℤ))) g)
    rw [e]; exact ne_comm
  rw [measureReal_def, measure_congr hinv,
    (preserving_U n _).measure_preimage (hB L).nullMeasurableSet, ← measureReal_def]
  exact hk L

end TvK
end ArwPaired
