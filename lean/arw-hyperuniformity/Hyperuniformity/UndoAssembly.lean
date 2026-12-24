/-
`le:undo`, l.447-466, from its parts. A sleeper at the site is taken back by the reverse step with
probability `s_i`. The push carries the states with no return onto the states with a sleeper, so
this part of the law is `u_i` times the law of the forced experiment, and the past does not see
the experiment.
-/
import Hyperuniformity.PushOnto

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

private lemma prod_bool {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (ν : Measure Bool) [IsFiniteMeasure ν] (s : Set (α × Bool)) :
    μ.prod ν s = ν {true} * μ {a | (a, true) ∈ s} + ν {false} * μ {a | (a, false) ∈ s} := by
  have hν : ν = ν {true} • Measure.dirac true + ν {false} • Measure.dirac false := by
    refine Measure.ext_of_singleton fun b => ?_
    cases b <;> simp
  have h : ∀ b : Bool, μ.prod (Measure.dirac b) s = μ {a | (a, b) ∈ s} := by
    intro b
    have he : MeasurableEmbedding fun a : α => (a, b) := by
      refine ⟨fun _ _ h => (Prod.ext_iff.1 h).1, measurable_prodMk_right, fun t ht => ?_⟩
      have : (fun a : α => (a, b)) '' t = t ×ˢ {b} := by
        ext ⟨x, c⟩
        simp [eq_comm]
      rw [this]
      exact ht.prod (measurableSet_singleton b)
    rw [Measure.prod_dirac, he.map_apply]
    rfl
  have hfin : ∀ b : Bool, ν {b} ≠ ∞ := fun b => measure_ne_top _ _
  conv_lhs => rw [hν]
  rw [Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply, h, h]
  rfl

namespace Sys

variable (S : Sys) (i : S.V)

private lemma finite_law : IsFiniteMeasure S.law := by
  have := ((BitLawsStationary_holds S.V).1 S.s).prob
  have : IsFiniteMeasure (S.net.law (iidBits S.s)) := by
    unfold Net.law Net.dirLaw
    infer_instance
  unfold Sys.law Net.lawG
  infer_instance

private lemma measurable_past : Measurable (past (V := S.V) (A := S.A)) := by
  unfold past
  fun_prop

private lemma measurable_bits0 : Measurable (bits0 (V := S.V) (A := S.A)) := by
  unfold bits0
  fun_prop

private lemma measurable_marked (mark : ∀ k, Finset (S.A k)) {y : Env S.A → S.V → ℤ}
    (hy : Measurable y) : Measurable fun ω => Net.marked mark ω (y ω) := by
  unfold Net.marked
  refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun a _ => ?_
  refine measurable_of_countable_index (c := fun ω : Env S.A => dL ω.2 (y ω) k)
    ((measurable_pi_apply k).comp (S.measurable_dLof hy))
    (g := fun n (ω : Env S.A) => ArwStacks.count (ω.1 k) {a} n) fun n => ?_
  have h : ∀ I : Finset ℤ, Measurable fun ω : Env S.A =>
      ∑ m ∈ I, if ω.1 k m ∈ ({a} : Set (S.A k)) then (1 : ℤ) else 0 := by
    intro I
    refine Finset.measurable_sum _ fun m _ => Measurable.ite ?_ measurable_const measurable_const
    have h1 : Measurable fun ω : Env S.A => ω.1 k m := by fun_prop
    exact h1 (measurableSet_singleton a)
  exact (h _).sub (h _)

/-- The count of the reverse step from a state with a sleeper which is taken back. -/
private noncomputable def backCount (mark : ∀ k, Finset (S.A k)) (ω : Env S.A) : ℤ :=
  (if ω.1 i 0 ∈ mark i then 1 else 0) - Net.marked mark ω (S.net.backward i ω)

private lemma measurable_backCount (mark : ∀ k, Finset (S.A k)) :
    Measurable (S.backCount i mark) := by
  refine Measurable.sub (Measurable.ite ?_ measurable_const measurable_const)
    (S.measurable_marked mark (S.measurable_backward i))
  have h1 : Measurable fun ω : Env S.A => ω.1 i 0 := by fun_prop
  exact h1 (Set.toFinite (mark i : Set (S.A i))).measurableSet

/-- A set of states with a sleeper has `u_i / s_i` times the mass of the states with no return
which the push carries into it. -/
private lemma law_of_sleeper (hmea : PushMeasure) (honto : PushOnto) (A : Set (Env S.A))
    (hAm : MeasurableSet A) (hA : ∀ ω ∈ A, ω.2 i 0 = false) :
    S.law A = ENNReal.ofReal ((1 - S.s i) / S.s i) *
      S.law ({ω | S.NoRet i ω} ∩ S.push i ⁻¹' A) := by
  have hsub : A =ᵐ[S.law] (A ∩ S.Pushed i : Set (Env S.A)) := by
    filter_upwards [honto S i] with ω hω
    exact propext ⟨fun h => ⟨h, hω (hA ω h)⟩, fun h => h.1⟩
  have h1 := hmea S i (A.indicator fun _ => 1) (measurable_const.indicator hAm)
  have h2 : (fun ω => {ω | S.NoRet i ω}.indicator
        (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) (S.push i ω)) ω)
      = ({ω | S.NoRet i ω} ∩ S.push i ⁻¹' A).indicator fun _ => 1 := by
    rw [← Set.indicator_indicator]
    rfl
  have hBm : MeasurableSet ({ω | S.NoRet i ω} ∩ S.push i ⁻¹' A) :=
    (S.measurableSet_noRet i).inter (S.measurable_push i hAm)
  rw [h2, lintegral_indicator_const hBm, one_mul, lintegral_indicator_const hAm, one_mul,
    Measure.restrict_apply hAm, ← measure_congr hsub] at h1
  exact h1.symm

/-- The part of the law which comes from taking a sleeper back. -/
private lemma law_taken (hinv : PushInverse) (hmea : PushMeasure) (honto : PushOnto)
    (mark : ∀ k, Finset (S.A k)) (E : Set ((∀ i, ℕ → S.A i) × (S.V → ℕ → Bool)))
    (hE : MeasurableSet E) (ξ η : S.V → Bool) (l : ℤ) (hη : η i = false) :
    S.law {ω | past (S.net.act i ω) ∈ E ∧ bits0 (S.net.act i ω) = ξ ∧ bits0 ω = η ∧
        S.backCount i mark ω = l}
      = ENNReal.ofReal ((1 - S.s i) / S.s i) *
        S.law {ω | ξ i = true ∧ past ω ∈ E ∧ bits0 ω = ξ ∧ S.net.Forced mark i η l ω} := by
  have hAm : MeasurableSet {ω | past (S.net.act i ω) ∈ E ∧ bits0 (S.net.act i ω) = ξ ∧
      bits0 ω = η ∧ S.backCount i mark ω = l} := by
    have h1 : Measurable fun ω : Env S.A => past (S.net.act i ω) :=
      S.measurable_past.comp (S.measurable_act i)
    have h2 : Measurable fun ω : Env S.A => bits0 (S.net.act i ω) :=
      S.measurable_bits0.comp (S.measurable_act i)
    exact (h1 hE).inter ((h2 (measurableSet_singleton ξ)).inter
      ((S.measurable_bits0 (measurableSet_singleton η)).inter
        (S.measurable_backCount i mark (measurableSet_singleton l))))
  rw [S.law_of_sleeper i hmea honto _ hAm fun ω h => (congrFun h.2.2.1 i).trans hη]
  congr 1
  refine measure_congr ?_
  filter_upwards [hinv S i] with ω hω
  refine propext ?_
  show (S.NoRet i ω ∧ past (S.net.act i (S.push i ω)) ∈ E ∧
      bits0 (S.net.act i (S.push i ω)) = ξ ∧ bits0 (S.push i ω) = η ∧
      S.backCount i mark (S.push i ω) = l) ↔
    (ξ i = true ∧ past ω ∈ E ∧ bits0 ω = ξ ∧ S.net.Forced mark i η l ω)
  have key : ω.2 i 0 = true → ((past (S.net.act i (S.push i ω)) ∈ E ∧
      bits0 (S.net.act i (S.push i ω)) = ξ ∧ bits0 (S.push i ω) = η ∧
      S.backCount i mark (S.push i ω) = l) ↔ past ω ∈ E ∧ bits0 ω = ξ ∧
      Function.update (fun k => ω.2 k (S.fz i ω k)) i false = η ∧
      (if ω.1 i 1 ∈ mark i then 1 else 0) + Net.marked mark ω (S.fz i ω) = l) := by
    intro hbit
    obtain ⟨hb, hact, hmk, hbits, hdir⟩ := hω hbit
    have hc : S.backCount i mark (S.push i ω)
        = (if ω.1 i 1 ∈ mark i then 1 else 0) + Net.marked mark ω (S.fz i ω) := by
      unfold backCount
      rw [hdir, hb, hmk, sub_neg_eq_add]
    rw [hact, hbits, hc]
  have hf : ∀ f : S.V → Bool,
      Function.update f i false = η ↔ ∀ k, k ≠ i → f k = η k := by
    intro f
    rw [Function.update_eq_iff]
    exact ⟨fun h => h.2, fun h => ⟨hη.symm, h⟩⟩
  constructor
  · rintro ⟨hnr, hmem⟩
    obtain ⟨hp, hb, hu, hc⟩ := (key hnr.1).1 hmem
    exact ⟨(congrFun hb i).symm.trans hnr.1, hp, hb, (hf _).1 hu, hη, hnr.2, hc⟩
  · rintro ⟨hξ, hp, hb, hag, -, hret, hc⟩
    have hbit : ω.2 i 0 = true := (congrFun hb i).trans hξ
    exact ⟨⟨hbit, hret⟩, (key hbit).2 ⟨hp, hb, (hf _).2 hag, hc⟩⟩

end Sys

open Sys in
/-- The reverse kernel of `le:undo` on one network. -/
private lemma undo_law (S : Sys) (i : S.V) (hinv : PushInverse) (hmea : PushMeasure)
    (honto : PushOnto) (hfp : ForcedPast) (mark : ∀ k, Finset (S.A k))
    (E : Set ((∀ i, ℕ → S.A i) × (S.V → ℕ → Bool))) (hE : MeasurableSet E)
    (ξ η : S.V → Bool) (l : ℤ) :
    (S.law.prod (coin (1 - S.s i)).toMeasure)
        {x | past (S.net.undo i x) ∈ E ∧ bits0 (S.net.undo i x) = ξ ∧ bits0 x.1 = η ∧
          S.net.undoCount mark i x = l}
      = S.law {ω | past ω ∈ E ∧ bits0 ω = ξ} * S.net.weight S.s mark i ξ l η := by
  have := S.finite_law
  have hs0 := S.s_pos i
  have hs1 := S.s_lt i
  have hct : (coin (1 - S.s i)).toMeasure {true} = ENNReal.ofReal (1 - S.s i) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change min (ENNReal.ofReal (1 - S.s i)) 1 = _
    exact min_eq_left (ENNReal.ofReal_le_one.2 (by linarith))
  have hcf : (coin (1 - S.s i)).toMeasure {false} = ENNReal.ofReal (S.s i) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change 1 - min (ENNReal.ofReal (1 - S.s i)) 1 = _
    rw [min_eq_left (ENNReal.ofReal_le_one.2 (by linarith)), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by linarith), sub_sub_cancel]
  set T := {ω : Env S.A | past ω ∈ E ∧ bits0 ω = ξ ∧ bits0 ω = η ∧ 0 = l} with hT
  have hTid : η = ξ → l = 0 → T = {ω | past ω ∈ E ∧ bits0 ω = ξ} := by
    intro h1 h2
    ext ω
    simp [hT, h1, h2]
  have hT0 : ¬(η = ξ ∧ l = 0) → T = ∅ := by
    intro h
    refine Set.eq_empty_of_forall_notMem fun ω hω => h ?_
    obtain ⟨-, hb, hb', h0⟩ := hω
    exact ⟨hb'.symm.trans hb, h0.symm⟩
  rw [prod_bool, hct, hcf]
  have htrue : {ω | (ω, true) ∈ {x : Env S.A × Bool | past (S.net.undo i x) ∈ E ∧
      bits0 (S.net.undo i x) = ξ ∧ bits0 x.1 = η ∧ S.net.undoCount mark i x = l}} = T := by
    ext ω
    simp [hT, Net.undo, Net.undoCount]
  rw [htrue]
  by_cases hη : η i = true
  · have hfalse : {ω | (ω, false) ∈ {x : Env S.A × Bool | past (S.net.undo i x) ∈ E ∧
        bits0 (S.net.undo i x) = ξ ∧ bits0 x.1 = η ∧ S.net.undoCount mark i x = l}} = T := by
      ext ω
      by_cases hω : ω.2 i 0 = false
      · have hne : bits0 ω ≠ η := fun h => by
          have h1 : ω.2 i 0 = true := (congrFun h i).trans hη
          simp [hω] at h1
        simp [hT, hne]
      · simp [hT, Net.undo, Net.undoCount, hω]
    have hsum : ENNReal.ofReal (1 - S.s i) + ENNReal.ofReal (S.s i) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hs0.le, sub_add_cancel, ENNReal.ofReal_one]
    rw [hfalse, ← add_mul, hsum, one_mul]
    unfold Net.weight
    by_cases h : η = ξ ∧ l = 0
    · have hξ : ξ i = true := h.1 ▸ hη
      rw [ite_eq_left h, ite_eq_left hξ, mul_one, hTid h.1 h.2]
    · have hF : {ω : Env S.A | bits0 ω = ξ ∧ S.net.Forced mark i η l ω} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        have h1 : η i = false := hω.2.2.1
        simp [hη] at h1
      rw [ite_eq_right h, hF, hT0 h, measure_empty]
      split_ifs <;> simp
  · rw [Bool.not_eq_true] at hη
    have hfalse : {ω | (ω, false) ∈ {x : Env S.A × Bool | past (S.net.undo i x) ∈ E ∧
          bits0 (S.net.undo i x) = ξ ∧ bits0 x.1 = η ∧ S.net.undoCount mark i x = l}}
        = {ω | past (S.net.act i ω) ∈ E ∧ bits0 (S.net.act i ω) = ξ ∧ bits0 ω = η ∧
            S.backCount i mark ω = l} := by
      ext ω
      by_cases hω : ω.2 i 0 = false
      · simp [Net.undo, Net.undoCount, backCount, hω]
      · have hne : bits0 ω ≠ η := fun h => hω ((congrFun h i).trans hη)
        simp [hne]
    have hmul : ENNReal.ofReal (S.s i) * ENNReal.ofReal ((1 - S.s i) / S.s i)
        = ENNReal.ofReal (1 - S.s i) := by
      rw [← ENNReal.ofReal_mul hs0.le, mul_div_cancel₀ _ hs0.ne']
    rw [hfalse, S.law_taken i hinv hmea honto mark E hE ξ η l hη, ← mul_assoc, hmul]
    unfold Net.weight
    by_cases h : η = ξ ∧ l = 0
    · have hξ : ξ i = false := h.1 ▸ hη
      rw [ite_eq_left h, ite_eq_right (by simp [hξ]), hTid h.1 h.2]
      simp [hξ, mul_comm]
    · rw [ite_eq_right h, hT0 h, measure_empty, mul_zero, zero_add]
      by_cases hξ : ξ i = true
      · rw [ite_eq_left hξ]
        simp only [hξ, true_and]
        set B := {ω | past ω ∈ E ∧ bits0 ω = ξ ∧ S.net.Forced mark i η l ω} with hB
        set X := {ω : Env S.A | past ω ∈ E ∧ bits0 ω = ξ}
        set Y := {ω : Env S.A | bits0 ω = ξ}
        set F := {ω : Env S.A | bits0 ω = ξ ∧ S.net.Forced mark i η l ω}
        change _ * S.law B = S.law X * (_ * (S.law F / S.law Y))
        have hfact : S.law B * S.law Y = S.law X * S.law F := hfp S mark i ξ η l E hE
        have hkey : S.law B = S.law X * (S.law F / S.law Y) := by
          by_cases hY : S.law Y = 0
          · have hBY : S.law B = 0 := measure_mono_null (fun ω hω => hω.2.1) hY
            have hXY : S.law X = 0 := measure_mono_null (fun ω hω => hω.2) hY
            rw [hBY, hXY, zero_mul]
          · rw [← mul_div_assoc, ← hfact, ENNReal.mul_div_cancel_right hY (measure_ne_top _ _)]
        rw [hkey]
        ring
      · rw [ite_eq_right hξ]
        simp [hξ]

theorem undoAll_of (hnr : NoReturn) (hinv : PushInverse) (hmea : PushMeasure)
    (honto : PushOnto) (hfp : ForcedPast) : UndoAll := by
  intro V _ _ A _ _ _ net htr hz s hs mark _ i
  set S : Sys :=
    { V := V, A := A, net := net, s := s, transient := htr, zeroDiag := hz,
      s_pos := fun k => (hs k).1, s_lt := fun k => (hs k).2 }
  exact ⟨hnr S i, fun E hE ξ η l => undo_law S i hinv hmea honto hfp mark E hE ξ η l⟩

theorem pieceU7_holds : PieceU7 := fun _ _ hnr hinv _ hmea honto hfp =>
  undoAll_of hnr hinv hmea honto hfp

end ArwLower
