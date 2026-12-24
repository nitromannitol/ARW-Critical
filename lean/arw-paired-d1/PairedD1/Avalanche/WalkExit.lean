/-
`WalkExit`, the first half of `WalkFresh`: one walk on the direction lists leaves `(lo, hi)`
almost surely, and at `hi` with probability `(x - lo) / (hi - lo)`.

After the first jump from `y` the walk is a walk on the lists without their first entry at `y`,
which are fresh and independent of that entry. So the probability of each of the two events is the
mean of its values at `y - 1` and `y + 1`.
-/
import PairedD1.Avalanche.WalkMeas
import PairedD1.Common.CoinHalf
import PairedD1.Avalanche.WalkCut
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwPaired

open Av

/-! ### The lists after their first entries are used -/

lemma WalkExit_eval (p : ℤ × ℕ) : Measurable fun l : Lists => l p.1 p.2 :=
  (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

lemma WalkExit_map : fair.map (fun l (p : ℤ × ℕ) => l p.1 p.2)
    = Measure.infinitePi fun _ : ℤ × ℕ => (coin (1 / 2)).toMeasure :=
  Measure.infinitePi_map_curry_symm fun (_ : ℤ) (_ : ℕ) => (coin (1 / 2)).toMeasure

lemma WalkExit_law (p : ℤ × ℕ) : fair.map (fun l => l p.1 p.2) = (coin (1 / 2)).toMeasure := by
  have e : (fun l : Lists => l p.1 p.2)
      = (fun f : ℤ × ℕ → Bool => f p) ∘ fun l p => l p.1 p.2 := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply p) (Measurable.of_eval WalkExit_eval),
    WalkExit_map, Measure.infinitePi_map_eval]

lemma WalkExit_entries : iIndepFun (fun (p : ℤ × ℕ) (l : Lists) => l p.1 p.2) fair := by
  have := Av.WalkMeas.fair_prob
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map WalkExit_eval).2 ?_
  rw [WalkExit_map]
  exact congrArg _ (funext fun p => (WalkExit_law p).symm)

/-- Removing a fixed number of directions at every site does not change their law. -/
lemma WalkExit_shift (c : ℤ → ℕ) : MeasurePreserving (fun l => unused l c) fair fair := by
  have := Av.WalkMeas.fair_prob
  have hT : Measurable fun l => unused l c := Measurable.of_eval fun y => Measurable.of_eval fun k =>
    WalkExit_eval (y, c y + k)
  refine ⟨hT, ?_⟩
  set g : ℤ × ℕ → ℤ × ℕ := fun p => (p.1, c p.1 + p.2) with hg
  have ginj : Function.Injective g := by
    rintro ⟨y, k⟩ ⟨z, j⟩ e
    simp only [hg, Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    exact Prod.ext rfl (by simpa using e)
  have h1 := (WalkExit_entries.precomp ginj).map_fun_eq_infinitePi_map
    fun p => WalkExit_eval (g p)
  have h2 := WalkExit_entries.map_fun_eq_infinitePi_map WalkExit_eval
  refine (MeasurableEquiv.curry ℤ ℕ Bool).symm.map_measurableEquiv_injective ?_
  change (fair.map fun l => unused l c).map (fun (l : Lists) (p : ℤ × ℕ) => l p.1 p.2)
    = fair.map (fun (l : Lists) (p : ℤ × ℕ) => l p.1 p.2)
  rw [Measure.map_map (Measurable.of_eval WalkExit_eval) hT]
  change fair.map (fun (l : Lists) (p : ℤ × ℕ) => l (g p).1 (g p).2) = _
  rw [h1, h2]
  refine congrArg _ (funext fun p => ?_)
  rw [WalkExit_law, WalkExit_law]

/-- The first direction at `y` is a fair bit, independent of the lists which follow it. -/
lemma WalkExit_step (y : ℤ) (b : Bool) (B : Set Lists) (hB : MeasurableSet B) :
    fair.real ({l | l y 0 = b} ∩ (fun l => unused l (Pi.single y 1)) ⁻¹' B)
      = 2⁻¹ * fair.real B := by
  have := Av.WalkMeas.fair_prob
  set m : ℤ × ℕ → MeasurableSpace Lists := fun p =>
    MeasurableSpace.comap (fun l : Lists => l p.1 p.2) inferInstance with hm
  have hle : ∀ p, m p ≤ MeasurableSpace.pi := fun p => (WalkExit_eval p).comap_le
  have hind : iIndep m fair := (iIndepFun_iff_iIndep _ _ _).1 WalkExit_entries
  set S : Set (ℤ × ℕ) := {(y, 0)} with hS
  have key := indep_iSup_of_disjoint hle hind (disjoint_compl_right (a := S))
  have mA : MeasurableSet[⨆ q ∈ S, m q] {l : Lists | l y 0 = b} := by
    refine le_iSup₂ (f := fun q (_ : q ∈ S) => m q) (y, 0) rfl _ ?_
    exact ⟨{b}, measurableSet_singleton b, rfl⟩
  have hsm : Measurable[⨆ q ∈ Sᶜ, m q] fun l => unused l (Pi.single y 1) := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun z =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun k => ?_
    have h : (z, (Pi.single y 1 : ℤ → ℕ) z + k) ∈ Sᶜ := by
      intro h
      rw [hS, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [Pi.single_eq_same] at h
      omega
    exact Measurable.of_comap_le (le_iSup₂ (f := fun q (_ : q ∈ Sᶜ) => m q) _ h)
  have e : fair ({l | l y 0 = b} ∩ (fun l => unused l (Pi.single y 1)) ⁻¹' B) = 2⁻¹ * fair B := by
    rw [(Indep_iff _ _ _).1 key _ _ mA (hsm hB),
      (WalkExit_shift _).measure_preimage hB.nullMeasurableSet]
    congr 1
    have := Measure.map_apply (μ := fair) (WalkExit_eval (y, 0)) (measurableSet_singleton b)
    rw [WalkExit_law, coin_apply_half] at this
    exact this.symm
  rw [measureReal_def, measureReal_def, e, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]

/-! ### The walk -/

lemma WalkExit_jump_shift (lo hi : ℤ) (l : Lists) (c : ℤ → ℕ) (s : ℤ × (ℤ → ℕ)) :
    jump lo hi l (s.1, c + s.2)
      = ((jump lo hi (unused l c) s).1, c + (jump lo hi (unused l c) s).2) := by
  unfold jump
  by_cases h : lo < s.1 ∧ s.1 < hi
  · rw [ite_eq_left h, ite_eq_left h]
    refine Prod.ext rfl (funext fun z => ?_)
    change Function.update (c + s.2) s.1 ((c + s.2) s.1 + 1) z
      = c z + Function.update s.2 s.1 (s.2 s.1 + 1) z
    by_cases hz : z = s.1
    · subst hz
      rw [Function.update_self, Function.update_self, Pi.add_apply]
      omega
    · rw [Function.update_of_ne hz, Function.update_of_ne hz, Pi.add_apply]
  · rw [ite_eq_right h, ite_eq_right h]

/-- A walk which has used `c` directions is a walk on the unused lists. -/
lemma WalkExit_iterate (lo hi : ℤ) (l : Lists) (c : ℤ → ℕ) (y : ℤ) (t : ℕ) :
    (jump lo hi l)^[t] (y, c)
      = (((jump lo hi (unused l c))^[t] (y, 0)).1,
          c + ((jump lo hi (unused l c))^[t] (y, 0)).2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, WalkExit_jump_shift]

lemma WalkExit_fixed (lo hi : ℤ) (l : Lists) (s : ℤ × (ℤ → ℕ)) (h : ¬ (lo < s.1 ∧ s.1 < hi))
    (t : ℕ) : (jump lo hi l)^[t] s = s :=
  Function.iterate_fixed (by unfold jump; rw [ite_eq_right h]) t

lemma WalkExit_first (lo hi : ℤ) (l : Lists) (y : ℤ) (h : lo < y ∧ y < hi) (t : ℕ) :
    ((jump lo hi l)^[t + 1] (y, 0)).1
      = ((jump lo hi (unused l (Pi.single y 1)))^[t] (y + cond (l y 0) 1 (-1), 0)).1 := by
  have e : jump lo hi l (y, 0) = (y + cond (l y 0) 1 (-1), Pi.single y 1) := by
    unfold jump
    rw [ite_eq_left h]
    rfl
  rw [Function.iterate_succ_apply, e, WalkExit_iterate]

lemma WalkExit_meas (lo hi : ℤ) (t : ℕ) (s : ℤ × (ℤ → ℕ)) (P : ℤ × (ℤ → ℕ) → Prop) :
    MeasurableSet {l : Lists | P ((jump lo hi l)^[t] s)} := by
  induction t generalizing s with
  | zero => exact MeasurableSet.const (P s)
  | succ t ih =>
    simp only [Function.iterate_succ_apply]
    by_cases h : lo < s.1 ∧ s.1 < hi
    · have e : {l : Lists | P ((jump lo hi l)^[t] (jump lo hi l s))}
          = ({l : Lists | l s.1 (s.2 s.1) = true} ∩ {l | P ((jump lo hi l)^[t]
              (s.1 + 1, Function.update s.2 s.1 (s.2 s.1 + 1)))})
            ∪ ({l : Lists | l s.1 (s.2 s.1) = false} ∩ {l | P ((jump lo hi l)^[t]
              (s.1 + -1, Function.update s.2 s.1 (s.2 s.1 + 1)))}) := by
        ext l
        have e : jump lo hi l s = (s.1 + cond (l s.1 (s.2 s.1)) 1 (-1),
            Function.update s.2 s.1 (s.2 s.1 + 1)) := by
          unfold jump
          rw [ite_eq_left h]
        cases hb : l s.1 (s.2 s.1) <;> simp [e, hb]
      rw [e]
      exact (((WalkExit_eval (s.1, s.2 s.1)) (measurableSet_singleton true)).inter (ih _)).union
        (((WalkExit_eval (s.1, s.2 s.1)) (measurableSet_singleton false)).inter (ih _))
    · have e : ∀ l : Lists, jump lo hi l s = s := fun l => by
        unfold jump
        rw [ite_eq_right h]
      simp only [e]
      exact ih s

/-! ### Harmonic functions on an interval -/

lemma WalkExit_linear (lo hi : ℤ) (f : ℤ → ℝ)
    (hf : ∀ y, lo < y → y < hi → f y = 2⁻¹ * f (y + 1) + 2⁻¹ * f (y - 1)) (x : ℤ)
    (h1 : lo ≤ x) (h2 : x ≤ hi) :
    ((hi : ℝ) - lo) * f x = ((hi : ℝ) - x) * f lo + ((x : ℝ) - lo) * f hi := by
  set d := f (lo + 1) - f lo with hd
  have key : ∀ n : ℕ, (lo + n ≤ hi → f (lo + n) = f lo + n * d) ∧
      (lo + n + 1 ≤ hi → f (lo + n + 1) = f lo + (n + 1) * d) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => by simp, fun _ => ?_⟩
      simp only [Nat.cast_zero, add_zero, zero_add, one_mul, hd]
      ring
    | succ n ih =>
      have e : lo + ((n + 1 : ℕ) : ℤ) = lo + n + 1 := by push_cast; ring
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [e] at h ⊢
        rw [ih.2 h]
        push_cast
        ring
      · rw [e] at h ⊢
        have a := ih.1 (by omega)
        have b := ih.2 (by omega)
        have c := hf (lo + n + 1) (by omega) (by omega)
        rw [show lo + (n : ℤ) + 1 - 1 = lo + n by ring, a, b] at c
        push_cast
        linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, hi = lo + N := ⟨(hi - lo).toNat, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x = lo + n := ⟨(x - lo).toNat, by omega⟩
  have a := (key N).1 (le_of_eq hN.symm)
  have b := (key n).1 (by omega)
  rw [← hN] at a
  rw [← hn] at b
  have eN : (hi : ℝ) = lo + N := by exact_mod_cast hN
  have en : (x : ℝ) = lo + n := by exact_mod_cast hn
  rw [a, b, eN, en]
  ring

/-! ### The proof -/

theorem WalkExit_holds : WalkExit := by
  intro lo x hi h1 h2
  have := Av.WalkMeas.fair_prob
  set T : ℤ → Lists → Lists := fun y l => unused l (Pi.single y 1) with hT
  -- a family of events which the first jump moves to the neighbour has a harmonic probability
  have harm : ∀ G : ℤ → Set Lists, (∀ y, MeasurableSet (G y)) →
      (∀ y, lo < y → y < hi → ∀ l, l ∈ G y ↔ T y l ∈ G (y + cond (l y 0) 1 (-1))) →
      ((hi : ℝ) - lo) * fair.real (G x)
        = ((hi : ℝ) - x) * fair.real (G lo) + ((x : ℝ) - lo) * fair.real (G hi) := by
    intro G hG hstep
    refine WalkExit_linear lo hi (fun y => fair.real (G y)) (fun y a b => ?_) x h1.le h2.le
    have e : G y = ({l | l y 0 = true} ∩ T y ⁻¹' G (y + 1))
        ∪ ({l | l y 0 = false} ∩ T y ⁻¹' G (y - 1)) := by
      ext l
      rw [hstep y a b l, sub_eq_add_neg]
      cases hb : l y 0 <;> simp [hb]
    have hmT : Measurable (T y) := (WalkExit_shift _).measurable
    change fair.real (G y) = 2⁻¹ * fair.real (G (y + 1)) + 2⁻¹ * fair.real (G (y - 1))
    rw [← WalkExit_step y true _ (hG (y + 1)), ← WalkExit_step y false _ (hG (y - 1))]
    conv_lhs => rw [e]
    refine measureReal_union (Set.disjoint_left.2 fun l p q => ?_)
      (((WalkExit_eval (y, 0)) (measurableSet_singleton false)).inter (hmT (hG (y - 1))))
    exact Bool.noConfusion (p.1.symm.trans q.1)
  have hlohi : (0 : ℝ) < (hi : ℝ) - lo := by
    have : (lo : ℝ) < hi := by exact_mod_cast h1.trans h2
    linarith
  -- the walk which never leaves
  set N : ℤ → Set Lists := fun y =>
    {l | ∀ t, lo < ((jump lo hi l)^[t] (y, 0)).1 ∧ ((jump lo hi l)^[t] (y, 0)).1 < hi} with hNdef
  have hNm : ∀ y, MeasurableSet (N y) := fun y => by
    have e : N y = ⋂ t, {l | lo < ((jump lo hi l)^[t] (y, 0)).1
        ∧ ((jump lo hi l)^[t] (y, 0)).1 < hi} := by
      ext l
      simp [hNdef]
    rw [e]
    exact MeasurableSet.iInter fun t => WalkExit_meas lo hi t _ fun s => lo < s.1 ∧ s.1 < hi
  have hN0 : fair.real (N x) = 0 := by
    have h := harm N hNm fun y a b l => by
      constructor
      · intro h t
        have := h (t + 1)
        rw [WalkExit_first lo hi l y ⟨a, b⟩] at this
        exact this
      · intro h t
        cases t with
        | zero => exact ⟨a, b⟩
        | succ t =>
          rw [WalkExit_first lo hi l y ⟨a, b⟩]
          exact h t
    have elo : N lo = ∅ := Set.eq_empty_of_forall_notMem fun l h => lt_irrefl lo (h 0).1
    have ehi : N hi = ∅ := Set.eq_empty_of_forall_notMem fun l h => lt_irrefl hi (h 0).2
    rw [elo, ehi, measureReal_empty, mul_zero, mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hlohi.ne'
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    refine measure_mono_null (t := N x) (fun l h => ?_) ((measureReal_eq_zero_iff).1 hN0)
    have h' : ∀ t, t ∉ outTimes lo hi l (x, fun _ => 0) := fun t ht => h ⟨t, ht⟩
    exact fun t => not_not.1 (h' t)
  -- the walk which leaves at `hi`
  set H : ℤ → Set Lists := fun y => {l | ∃ t, ((jump lo hi l)^[t] (y, 0)).1 = hi} with hHdef
  have hHm : ∀ y, MeasurableSet (H y) := fun y => by
    have e : H y = ⋃ t, {l | ((jump lo hi l)^[t] (y, 0)).1 = hi} := by
      ext l
      simp [hHdef]
    rw [e]
    exact MeasurableSet.iUnion fun t => WalkExit_meas lo hi t _ fun s => s.1 = hi
  have hH := harm H hHm fun y a b l => by
    constructor
    · rintro ⟨t, ht⟩
      cases t with
      | zero => exact absurd (show y = hi from ht) b.ne
      | succ t =>
        rw [WalkExit_first lo hi l y ⟨a, b⟩] at ht
        exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t + 1, by rw [WalkExit_first lo hi l y ⟨a, b⟩]; exact ht⟩
  have elo : H lo = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun l h => ?_
    obtain ⟨t, ht⟩ := h
    rw [WalkExit_fixed lo hi l (lo, 0) (fun h => lt_irrefl lo h.1)] at ht
    exact (h1.trans h2).ne ht
  have ehi : H hi = Set.univ := Set.eq_univ_of_forall fun l => ⟨0, rfl⟩
  rw [elo, ehi, measureReal_empty, mul_zero, zero_add, probReal_univ, mul_one] at hH
  have e : {l | (walk lo hi l (x, fun _ => 0)).1 = hi} = H x := by
    ext l
    constructor
    · intro h
      exact ⟨_, h⟩
    · rintro ⟨t, ht⟩
      have hmem : t ∈ outTimes lo hi l (x, fun _ => 0) := by
        change ¬ (lo < ((jump lo hi l)^[t] (x, 0)).1 ∧ ((jump lo hi l)^[t] (x, 0)).1 < hi)
        rw [ht]
        exact fun h => lt_irrefl hi h.2
      set s := sInf (outTimes lo hi l (x, fun _ => 0)) with hs
      have hout : ¬ (lo < ((jump lo hi l)^[s] (x, 0)).1 ∧ ((jump lo hi l)^[s] (x, 0)).1 < hi) :=
        Nat.sInf_mem ⟨t, hmem⟩
      have hst : s ≤ t := Nat.sInf_le hmem
      have e : (jump lo hi l)^[t] (x, 0) = (jump lo hi l)^[s] (x, 0) := by
        conv_lhs => rw [← Nat.sub_add_cancel hst, Function.iterate_add_apply]
        exact WalkExit_fixed lo hi l _ hout _
      change ((jump lo hi l)^[s] (x, 0)).1 = hi
      rw [← e]
      exact ht
  rw [e, eq_div_iff hlohi.ne', mul_comm]
  exact hH

end ArwPaired

#print axioms ArwPaired.WalkExit_holds
