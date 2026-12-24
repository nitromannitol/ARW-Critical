/-
The two choices of the bit which the `m`-th arrival at `i` reads (l.520-525). Whether the arrival
happens does not depend on the bit. If the drive ends exactly there, the run with the bit `false`
is the run with the bit `true` followed by the forced jump of the sleeper.
-/
import Hyperuniformity.PenaltySteps
import ArwStacks.ShiftBijection
import ArwStacks.LeastSolves
import ArwStacks.PopCompare

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

/-! ### Setting one bit keeps null sets null -/

private lemma qmp_setZero (S : Sys) (hfl : FlipOneBit S.net) (i : S.V) (c : Bool) :
    Measure.QuasiMeasurePreserving
      (fun ω : Env S.A => (ω.1, Function.update ω.2 i (Function.update (ω.2 i) 0 c)))
      (S.net.law (iidBits S.s)) (S.net.law (iidBits S.s)) := by
  set μ := S.net.law (iidBits S.s) with hμ
  have hbit : Measurable fun ω : Env S.A => ω.2 i 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)
  have hu : ∀ g : Env S.A → Bool, Measurable g → Measurable fun ω : Env S.A =>
      (ω.1, Function.update ω.2 i (Function.update (ω.2 i) 0 (g ω))) := fun g hg =>
    measurable_fst.prodMk (measurable_update'.comp (measurable_snd.prodMk
      (measurable_update'.comp (((measurable_pi_apply i).comp measurable_snd).prodMk hg))))
  have hflipm : Measurable (flipBit (A := S.A) i) :=
    hu (fun ω => !(ω.2 i 0)) ((measurable_of_countable Bool.not).comp hbit)
  have hinv : ∀ ω : Env S.A, flipBit i (flipBit i ω) = ω := fun ω => by
    simp [flipBit]
  have hflip : ∀ ω : Env S.A, (flipBit i ω).2 i 0 = !(ω.2 i 0) := fun ω => by
    simp [flipBit]
  have hsame : ∀ ω : Env S.A, ω.2 i 0 = c →
      (ω.1, Function.update ω.2 i (Function.update (ω.2 i) 0 c)) = ω := fun ω h => by
    subst h
    simp
  have hother : ∀ ω : Env S.A, ω.2 i 0 = !c →
      (ω.1, Function.update ω.2 i (Function.update (ω.2 i) 0 c)) = flipBit i ω := fun ω h => by
    simp [flipBit, h]
  have hs : ∀ j, 0 < S.s j ∧ S.s j < 1 := fun j => ⟨S.s_pos j, S.s_lt j⟩
  have hk : ENNReal.ofReal ((1 - S.s i) / S.s i) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (div_pos (sub_pos.2 (S.s_lt i)) (S.s_pos i))).ne'
  refine ⟨hu _ measurable_const, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply (hu _ measurable_const) hN]
  have hT : ∀ d : Bool, MeasurableSet (N ∩ {ω : Env S.A | ω.2 i 0 = d}) := fun d =>
    hN.inter (hbit (measurableSet_singleton d))
  have h0' : ∀ d : Bool, μ (N ∩ {ω : Env S.A | ω.2 i 0 = d}) = 0 := fun d =>
    measure_mono_null Set.inter_subset_left h0
  have key : μ (flipBit i ⁻¹' (N ∩ {ω : Env S.A | ω.2 i 0 = c})) = 0 := by
    cases c
    · have hsub : flipBit i ⁻¹' (N ∩ {ω : Env S.A | ω.2 i 0 = false})
          ⊆ {ω | ω.2 i 0 = true} := fun ω hω => by
        have := hω.2
        rw [Set.mem_ofPred_eq, hflip] at this
        simpa using this
      have h := hfl S.s hs i _ (hflipm (hT false)) hsub
      have e : flipBit i ⁻¹' (flipBit i ⁻¹' (N ∩ {ω : Env S.A | ω.2 i 0 = false}))
          = N ∩ {ω | ω.2 i 0 = false} := by
        ext ω
        simp only [Set.mem_preimage, hinv]
      rw [e, ← hμ, h0' false] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hk
    · rw [hμ, hfl S.s hs i _ (hT true) Set.inter_subset_right, ← hμ, h0' true, mul_zero]
  refine measure_mono_null (t := N ∪ flipBit i ⁻¹' (N ∩ {ω : Env S.A | ω.2 i 0 = c}))
    (fun ω hω => ?_) (measure_union_null h0 key)
  rw [Set.mem_preimage] at hω
  by_cases hb : ω.2 i 0 = c
  · rw [hsame ω hb] at hω
    exact Or.inl hω
  · have hb' : ω.2 i 0 = !c := Bool.eq_not_of_ne hb
    rw [hother ω hb'] at hω
    refine Or.inr ⟨hω, ?_⟩
    rw [Set.mem_ofPred_eq, hflip, hb', Bool.not_not]

/-- Setting the bit at `m` is setting the bit at zero between two shifts. -/
private lemma qmp_setBit (S : Sys) (hfl : FlipOneBit S.net)
    (hsh : ∀ n : S.V → ℤ, MeasurePreserving (shift 0 n) (S.net.law (iidBits S.s))
      (S.net.law (iidBits S.s))) (i : S.V) (m : ℕ) (c : Bool) :
    Measure.QuasiMeasurePreserving (S.setBit i m c)
      (S.net.law (iidBits S.s)) (S.net.law (iidBits S.s)) := by
  have e : S.setBit i m c = shift 0 (Pi.single i (-(m : ℤ)))
      ∘ (fun ω : Env S.A => (ω.1, Function.update ω.2 i (Function.update (ω.2 i) 0 c)))
      ∘ shift 0 (Pi.single i (m : ℤ)) := by
    funext ω
    refine Prod.ext ?_ ?_ <;> funext j k
    · simp [Sys.setBit, shift]
    · by_cases hj : j = i
      · subst hj
        by_cases hk : k = m
        · subst hk
          simp [Sys.setBit, shift, shiftBits]
        · have : -(m : ℤ) + k ≠ 0 := by omega
          simp [Sys.setBit, shift, shiftBits, hk, this]
      · simp [Sys.setBit, shift, shiftBits, hj]
  rw [e]
  exact (hsh _).quasiMeasurePreserving.comp
    ((qmp_setZero S hfl i c).comp (hsh _).quasiMeasurePreserving)

/-! ### The two runs -/

private lemma isLeast_zL (S : Sys) (ω : Env S.A) (t : S.V → ℤ)
    (h : ∃ z, IsLeast {z | t ≤ S.net.H ω z} z) :
    IsLeast {z | t ≤ S.net.H ω z} (S.net.zL ω t) := by
  unfold Net.zL ArwStacks.least
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The two runs differ by one jump at `i`, when `i` stands at `m`. -/
private lemma dL_lo (S : Sys) (ω : Env S.A) (i : S.V) (m : ℕ) (hm : 1 ≤ m) (z : S.V → ℤ) :
    dL (S.setBit i m false ω).2 z
      = dL (S.setBit i m true ω).2 z + Pi.single i (if z i = m then 1 else 0) := by
  have h0 : (0 : ℤ) ≠ m := by omega
  funext j
  by_cases hj : j = i
  · subst hj
    by_cases hz : z j = m
    · simp only [dL, dep, bit, Sys.setBit, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, hz,
        Function.update_self, Pi.single_eq_same, ite_true, Function.update_of_ne h0,
        Bool.false_eq_true, ite_false]
      ring
    · simp only [dL, dep, bit, Sys.setBit, Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
        Function.update_self, Function.update_of_ne hz, Function.update_of_ne h0,
        Pi.single_eq_same, ite_eq_right hz, add_zero]
  · simp [dL, dep, bit, Sys.setBit, hj]

/-- The run with the bit `false` seen from the end of the run with the bit `true`: the sleeper
leaves, and the forced operation solves for what remains. -/
private lemma H_forced (S : Sys) (hcc : CountCocycle.{0}) (ω : Env S.A) (i : S.V) (m : ℕ)
    (hm : 1 ≤ m) (a y : S.V → ℤ) (ha : a i = m) (g : Env S.A)
    (hg1 : g.1 = fun k l => ω.1 k (dL (S.setBit i m true ω).2 a k
      + ((Pi.single i 1 : S.V → ℤ) k + l)))
    (hg2 : g.2 = shiftBits a (S.setBit i m false ω).2) :
    S.net.H (S.setBit i m false ω) (a + y)
      = S.net.H (S.setBit i m true ω) a + S.net.H g y
        - S.net.arr (fun k l => ω.1 k (dL (S.setBit i m true ω).2 a k + l)) (Pi.single i 1) := by
  set lo := S.setBit i m false ω with hlo
  set hi := S.setBit i m true ω with hhi
  have hdep : dL g.2 y = dep lo.2 (a + y) - dep lo.2 a := by
    funext k
    simp only [hg2, dL, dep, bit, shiftBits, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, add_zero]
    ring
  have hsum : dL lo.2 (a + y) = dL hi.2 a + (Pi.single i 1 + dL g.2 y) := by
    have h1 : dL lo.2 a = dL hi.2 a + Pi.single i 1 := by
      rw [hlo, hhi, dL_lo S ω i m hm a, ite_eq_left ha]
    rw [← add_assoc, ← h1, hdep, dL, dL]
    abel
  have harr : S.net.arr lo.1 (dL lo.2 (a + y)) = S.net.arr hi.1 (dL hi.2 a)
      + S.net.arr (fun k l => ω.1 k (dL hi.2 a k + l)) (Pi.single i 1)
      + S.net.arr g.1 (dL g.2 y) := by
    have e : lo.1 = ω.1 := rfl
    have e' : hi.1 = ω.1 := rfl
    rw [hsum, e, e', Bij.arr_add S.net hcc, Bij.arr_add S.net hcc, ← add_assoc, hg1]
  unfold Net.H
  rw [harr]
  abel

private lemma delivered_eq (S : Sys) (i : S.V) (ω : Env S.A) :
    S.delivered i ω = S.net.arr ω.1 (Pi.single i 1) := by
  funext j
  unfold Sys.delivered Net.arr
  rw [Finset.sum_eq_single i (fun k _ hk => by
    rw [Pi.single_eq_of_ne hk, Compare.count_zero]) (by simp), Pi.single_eq_same,
    show (1 : ℤ) = 0 + 1 from rfl, Compare.count_succ, Compare.count_zero, zero_add, zero_add]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

/-- C2, l.520-525. -/
theorem pC2_holds : pC2 := by
  intro sh re S h
  obtain ⟨_, hcc, hsp, _, hex, hls, _, _, _, _, _, _, _, _, _, _, _, hbl, _, _⟩ :=
    sh.1 S (iidBits S.s)
  obtain ⟨_, _, _, _, _, _, _, hfl, _, _⟩ := re S (iidBits S.s)
  have hstat : Stationary (iidBits S.s) := hbl.1 S.s
  refine (cond_absolutelyContinuous (μ := S.net.law (iidBits S.s)) (s := S.net.Gev)).ae_le ?_
  have hall : ∀ᵐ ω ∂S.net.law (iidBits S.s), ∀ (i : S.V) (m : ℕ) (c : Bool) (t : S.V → ℤ),
      ∃ z, IsLeast {z | t ≤ S.net.H (S.setBit i m c ω) z} z := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun m => ae_all_iff.2 fun c => ?_
    have h1 : ∀ᵐ ω ∂S.net.law (iidBits S.s), ∀ t : S.V → ℤ,
        ∃ z, IsLeast {z | t ≤ S.net.H ω z} z :=
      (hex hstat S.transient).mono fun ω h t => (h t).2.2
    exact (qmp_setBit S hfl (fun n => (hsp hstat).1 0 n) i m c).ae h1
  filter_upwards [hall] with ω hω
  intro i m hm hi lo
  have hia := isLeast_zL S hi (S.int h) (hω i m true _)
  have hib := isLeast_zL S lo (S.int h) (hω i m false _)
  change IsLeast _ (S.arrivals h hi) at hia
  change IsLeast _ (S.arrivals h lo) at hib
  set t := S.int h with ht
  set a := S.arrivals h hi with haa
  set b := S.arrivals h lo with hbb
  have hHle : ∀ z, S.net.H lo z ≤ S.net.H hi z := fun z => by
    refine sub_le_sub_left (Least.arr_mono S.net ω.1 ?_) z
    change dL hi.2 z ≤ dL lo.2 z
    rw [show dL lo.2 z = _ from dL_lo S ω i m hm z]
    refine le_add_of_nonneg_right (Pi.single_nonneg.2 ?_)
    split <;> omega
  have hab : a ≤ b := hia.2 (le_trans hib.1 (hHle b))
  have hne : a i ≠ m → b = a := fun hi' => by
    refine le_antisymm (hib.2 ?_) hab
    have e : dL lo.2 a = dL hi.2 a := by
      rw [show dL lo.2 a = _ from dL_lo S ω i m hm a, ite_eq_right hi', Pi.single_zero, add_zero]
    have : S.net.H lo a = S.net.H hi a := by
      unfold Net.H
      rw [e]
      rfl
    change t ≤ S.net.H lo a
    rw [this]
    exact hia.1
  have hbits : ∀ k j, (k ≠ i ∨ j ≠ (m : ℤ)) → lo.2 k j = hi.2 k j := fun k j hkj => by
    change Function.update ω.2 i (Function.update (ω.2 i) (m : ℤ) false) k j
      = Function.update ω.2 i (Function.update (ω.2 i) (m : ℤ) true) k j
    by_cases hk : k = i
    · subst hk
      have hj := hkj.resolve_left fun h => h rfl
      simp [hj]
    · simp [hk]
  refine ⟨⟨fun h1 => h1.trans (hab i), fun h1 => ?_⟩, fun hi' => ?_, fun hi' => ?_⟩
  · by_cases hi' : a i = m
    · exact hi'.ge
    · rwa [hne hi'] at h1
  · funext k
    change lo.2 k (b k) = hi.2 k (a k)
    rw [hne hi']
    refine hbits k (a k) ?_
    by_cases hk : k = i
    · exact Or.inr (hk ▸ hi')
    · exact Or.inl hk
  · set ω' := S.after h hi with hω'
    have hbit : ω'.2 i 0 = true := by
      change hi.2 i (a i + 0) = true
      rw [add_zero, hi']
      simp [hi, Sys.setBit]
    set g := S.forcedEnv i ω' with hg
    have hg1 : g.1 = fun k l => ω.1 k (dL hi.2 a k + ((Pi.single i 1 : S.V → ℤ) k + l)) := rfl
    have hg2 : g.2 = shiftBits a lo.2 := by
      funext k j
      change (flipBit i ω').2 k (0 + j) = lo.2 k (a k + j)
      rw [zero_add]
      by_cases hk : k = i
      · subst hk
        by_cases hj : j = 0
        · subst hj
          rw [add_zero, hi']
          simp only [flipBit, Function.update_self, hbit]
          simp [lo, Sys.setBit]
        · rw [hbits k (a k + j) (Or.inr (by omega))]
          simp only [flipBit, Function.update_self, Function.update_of_ne hj]
          rfl
      · rw [hbits k (a k + j) (Or.inl hk)]
        simp only [flipBit, Function.update_of_ne hk]
        rfl
    have hdel : S.delivered i ω'
        = S.net.arr (fun k l => ω.1 k (dL hi.2 a k + l)) (Pi.single i 1) := by
      rw [delivered_eq]
      rfl
    have hHa : S.net.H hi a = t := (hls hi t a).2.2 hia
    have hiff : ∀ y, t ≤ S.net.H lo (a + y) ↔ S.delivered i ω' ≤ S.net.H g y := fun y => by
      rw [show S.net.H lo (a + y) = _ from H_forced S hcc ω i m hm a y hi' g hg1 hg2,
        ← hdel, show S.net.H (S.setBit i m true ω) a = t from hHa, add_sub_assoc,
        le_add_iff_nonneg_right, sub_nonneg]
    have hmin : IsLeast {y | S.delivered i ω' ≤ S.net.H g y} (b - a) := by
      refine ⟨(hiff _).1 ?_, fun y hy => ?_⟩
      · rw [add_sub_cancel]
        exact hib.1
      · exact sub_le_iff_le_add'.2 (hib.2 ((hiff y).2 hy))
    have hz : S.forcedZ i ω' = b - a :=
      (isLeast_zL S g _ ⟨_, hmin⟩).unique hmin
    funext k
    unfold Sys.forcedBits
    rw [ite_eq_left hbit]
    change lo.2 k (b k) = g.2 k (S.forcedZ i ω' k)
    rw [hz, hg2]
    simp [shiftBits]

end ArwLower
