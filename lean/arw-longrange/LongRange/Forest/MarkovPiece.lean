/-
`MarkovPiece`: each tree of the forest has the law of a tree among obstacles. The value of a state
keeps its expectation from one step to the next, so it has mean zero when the forest is finished.
-/
import LongRange.Forest.MarkovValue

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB TreeVisits

/-! ## The torus -/

variable {d N : ℕ} [NeZero N] {lam α r p : ℝ}

/-- The sleeper at `z` is independent of the moves. -/
lemma integral_bit (h : Laws d N lam α r p) (z : Torus d N)
    (f : Bool → TorusEnv d N → ℝ) (hf : ∀ b, Integrable (f b) (torusLaw d N lam α r p))
    (hind : ∀ b (ω ω' : TorusEnv d N), ω.2 = ω'.2 → f b ω = f b ω') :
    ∫ ω, f (ω.1 z) ω ∂torusLaw d N lam α r p
      = r * ∫ ω, f true ω ∂torusLaw d N lam α r p
        + (1 - r) * ∫ ω, f false ω ∂torusLaw d N lam α r p := by
  have := h.step
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob h.r01.1 h.r01.2
  have : IsProbabilityMeasure (coin p) := Short.MarkLaws.coin_prob h.p01.1 h.p01.2
  have : IsProbabilityMeasure (sleepLaw (torusStepLaw d N α) lam) :=
    TorusDominate.sleepLaw_prob _ (.of_discrete) h.lam0
  have hlaw := h.law
  unfold torusLaw keepLaw at hlaw hf ⊢
  set μ₁ := Measure.infinitePi fun _ : Torus d N => coin r with hμ₁
  set ν := (Measure.infinitePi fun _ : Torus d N => Measure.infinitePi fun _ : ℕ =>
      sleepLaw (torusStepLaw d N α) lam).prod
    (Measure.infinitePi fun _ : Torus d N => Measure.infinitePi fun _ : ℕ => coin p) with hν
  set F : Bool → _ → ℝ := fun b y => f b (fun _ => true, y) with hF
  have hfF : ∀ b ω, f b ω = F b ω.2 := fun b ω => hind b _ _ rfl
  have hFint : ∀ b, ∫ ω, f b ω ∂μ₁.prod ν = ∫ y, F b y ∂ν := by
    intro b
    simp only [hfF]
    rw [integral_fun_snd, probReal_univ, one_smul]
  have hint : Integrable (fun ω : TorusEnv d N => f (ω.1 z) ω) (μ₁.prod ν) := by
    have hm : MeasurableSet {ω : TorusEnv d N | ω.1 z = true} :=
      measurableSet_eq_fun ((measurable_pi_apply z).comp measurable_fst) measurable_const
    refine (Integrable.piecewise hm (hf true).integrableOn (hf false).integrableOn).congr
      (ae_of_all _ fun ω => ?_)
    by_cases hz : ω.1 z = true
    · rw [Set.piecewise_eq_of_mem _ _ _ (show ω ∈ {ω : TorusEnv d N | ω.1 z = true} from hz)]
      change f true ω = f (ω.1 z) ω
      rw [hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ (show ω ∉ {ω : TorusEnv d N | ω.1 z = true} from hz)]
      change f false ω = f (ω.1 z) ω
      rw [Bool.eq_false_of_not_eq_true hz]
  rw [hFint, hFint, integral_prod _ hint]
  simp only [hfF]
  have hmp := measurePreserving_eval_infinitePi (fun _ : Torus d N => coin r) z
  set k : Bool → ℝ := fun b => ∫ y, F b y ∂ν with hk
  change ∫ x, k (x z) ∂μ₁ = r * k true + (1 - r) * k false
  rw [← integral_map (f := k) hmp.measurable.aemeasurable
    (Measurable.of_discrete).aestronglyMeasurable, hmp.map_eq,
    integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have hb : ∀ b, (coin r).real {b} = if b then r else 1 - r := by
    intro b
    have hr1 : 0 ≤ 1 - r := sub_nonneg.2 h.r01.2
    cases b <;> simp [coin, Measure.real, h.r01.1, hr1]
  simp only [hb, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]

/-- A visit with the old bit, or with a new sleeper at a new site. -/
lemma integral_old (h : Laws d N lam α r p)
    (hS : ∀ᵐ ω ∂torusLaw d N lam α r p, Sinks (torusMoves ω)) (z : Torus d N)
    (U : Finset (Torus d N)) (bit : Torus d N → Bool)
    (F : Bool → Bool → List (Torus d N) → ℝ) :
    let X := fun ω : TorusEnv d N => visitAt (torusMoves ω) z 0 (if z ∈ U then bit z else ω.1 z)
    Integrable (fun ω => F (decide (z ∉ U)) (shown (X ω)).1 (shown (X ω)).2)
        (torusLaw d N lam α r p) ∧
      ∫ ω, F (decide (z ∉ U)) (shown (X ω)).1 (shown (X ω)).2 ∂torusLaw d N lam α r p
        = oldSum r (if z ∈ U then some (bit z) else none) fun a new =>
            emitSum (sOf lam) p a fun b k => listAvg (torusStep α) z k (F new b) := by
  intro X
  have int : ∀ (new a : Bool), Integrable (fun ω : TorusEnv d N =>
      F new (shown (visitAt (torusMoves ω) z 0 a)).1 (shown (visitAt (torusMoves ω) z 0 a)).2)
      (torusLaw d N lam α r p) := fun new a =>
    integrable_visit h z 0 a fun v => F new v.1 v.2
  by_cases hz : z ∈ U
  · have hd : decide (z ∉ U) = false := decide_eq_false (not_not.2 hz)
    simp only [X, ite_eq_left hz, hd]
    exact ⟨int _ _, integral_fresh h hS z (bit z) (F false)⟩
  · have hd : decide (z ∉ U) = true := decide_eq_true hz
    simp only [X, ite_eq_right hz, hd]
    constructor
    · have hm : MeasurableSet {ω : TorusEnv d N | ω.1 z = true} :=
        measurableSet_eq_fun ((measurable_pi_apply z).comp measurable_fst) measurable_const
      refine (Integrable.piecewise hm (int true true).integrableOn
        (int true false).integrableOn).congr (ae_of_all _ fun ω => ?_)
      by_cases hω : ω.1 z = true
      · rw [Set.piecewise_eq_of_mem _ _ _ (show ω ∈ {ω : TorusEnv d N | ω.1 z = true} from hω)]
        change _ = F true (shown (visitAt (torusMoves ω) z 0 (ω.1 z))).1
          (shown (visitAt (torusMoves ω) z 0 (ω.1 z))).2
        rw [hω]
      · rw [Set.piecewise_eq_of_notMem _ _ _
          (show ω ∉ {ω : TorusEnv d N | ω.1 z = true} from hω)]
        change _ = F true (shown (visitAt (torusMoves ω) z 0 (ω.1 z))).1
          (shown (visitAt (torusMoves ω) z 0 (ω.1 z))).2
        rw [Bool.eq_false_of_not_eq_true hω]
    · rw [integral_bit h z (fun a ω => F true (shown (visitAt (torusMoves ω) z 0 a)).1
        (shown (visitAt (torusMoves ω) z 0 a)).2) (int true)
        (fun a ω ω' e => by simp only [torusMoves, e]), integral_fresh h hS z true,
        integral_fresh h hS z false]
      rfl

omit [NeZero N] in
lemma visitAt_later (s : MStacks (Torus d N)) (c : Torus d N → ℕ) (y : Torus d N) (a : Bool) :
    visitAt (later s c) y (c y) a = visitAt s y 0 a := by
  have h1 : ∀ k, later s c y (c y + k) = s y k := fun k => by
    simp only [later, Nat.add_sub_cancel_left]
  have h0 : later s c y (c y) = s y 0 := h1 0
  have hn : nextJump (later s c) y (c y) = nextJump s y 0 := by
    classical
    have key : ∀ f g : ℕ → Option (Option (Torus d N)), f = g →
        (if h : ∃ j, f j ≠ none then Nat.find h else 0)
          = if h : ∃ j, g j ≠ none then Nat.find h else 0 := fun f g e => by
      subst e
      rfl
    unfold nextJump
    exact key (fun j => later s c y (c y + j)) (fun j => s y (0 + j))
      (funext fun j => (h1 j).trans (by rw [Nat.zero_add]))
  unfold visitAt oneLeft
  simp only [hn, h0, h1, add_assoc, Nat.zero_add]

/-- **One step keeps the mean of the value.** -/
lemma stateValue_step (h : Laws d N lam α r p)
    (hS : ∀ᵐ ω ∂torusLaw d N lam α r p, Sinks (torusMoves ω)) (H : ℕ)
    (g : Finset (Torus d N) → (ℕ → TCell (Torus d N)) → ℝ)
    (pay : Finset (Torus d N) → ℕ → (ℕ → TCell (Torus d N)) → Torus d N → ℝ)
    (σ : PState (Torus d N)) (hK : Kept H σ) :
    ∫ ω, stateValue (torusStep α) (sOf lam) r p H g pay
        (step H (later (torusMoves ω) fun y => σ.log.count y) (fill σ ω.1))
        ∂torusLaw d N lam α r p
      = stateValue (torusStep α) (sOf lam) r p H g pay σ := by
  have := h.law
  set c : Torus d N → ℕ := fun y => σ.log.count y with hc
  set Φ := stateValue (torusStep α) (sOf lam) r p H g pay with hΦ
  have const : (∀ ω : TorusEnv d N, Φ (step H (later (torusMoves ω) c) (fill σ ω.1)) = Φ σ) →
      ∫ ω, Φ (step H (later (torusMoves ω) c) (fill σ ω.1)) ∂torusLaw d N lam α r p = Φ σ :=
    fun e => by simp only [e, integral_const, probReal_univ, one_smul]
  have vis : ∀ (ω : TorusEnv d N) (z : Torus d N),
      (visitSite (later (torusMoves ω) c) (fill σ ω.1) z).2
        = shown (visitAt (torusMoves ω) z 0 (if z ∈ σ.used then σ.bit z else ω.1 z)) := by
    intro ω z
    rw [← visitAt_later (torusMoves ω) c]
    rfl
  rcases hcur : σ.cur with _ | e
  swap
  · have e1 : ∀ ω : TorusEnv d N, step H (later (torusMoves ω) c) (fill σ ω.1)
        = treeStep H (later (torusMoves ω) c) (fill σ ω.1) e := by
      intro ω
      have : (fill σ ω.1).cur = some e := hcur
      simp only [step, this]
    have he : e ∈ allTrees σ := by simp [allTrees, hcur]
    obtain ⟨h2, hle, hgood⟩ := hK.1.1.2.2.1 e he
    have hΦσ : Φ σ = (σ.done.map (gain (torusStep α) (sOf lam) r p H g pay)).sum
        + (paid pay e + ahead (torusStep α) (sOf lam) r p H g pay e
          - meanOf (torusStep α) (sOf lam) r p H g pay e) := by
      simp only [hΦ, stateValue, hcur, Option.elim_some]
    by_cases hnb : numBound H (Fintype.card (Torus d N)) ≤ e.next
    · refine const fun ω => ?_
      have ha : ahead (torusStep α) (sOf lam) r p H g pay e = g e.seen e.tree := by
        unfold ahead
        rw [Nat.sub_eq_zero_of_le hnb]
        rfl
      rw [e1, hΦσ, ha]
      unfold treeStep
      rw [ite_eq_left hnb]
      change ((σ.done ++ [e]).map _).sum + 0 = _
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_zero]
      unfold gain
      ring
    have hm : e.next < numBound H (Fintype.card (Torus d N)) := not_le.1 hnb
    have hl : List.range' e.next (numBound H (Fintype.card (Torus d N)) - e.next)
        = e.next :: List.range' (e.next + 1)
            (numBound H (Fintype.card (Torus d N)) - (e.next + 1)) := by
      rw [show numBound H (Fintype.card (Torus d N)) - e.next
        = numBound H (Fintype.card (Torus d N)) - (e.next + 1) + 1 by omega, List.range'_succ]
    set l' := List.range' (e.next + 1) (numBound H (Fintype.card (Torus d N)) - (e.next + 1))
      with hl'
    set cont := vfut (torusStep α) (sOf lam) r p H e.seen (pay e.seen) e.root (g e.seen) l'
      with hcont
    have ha : ahead (torusStep α) (sOf lam) r p H g pay e
        = tries (torusStep α) (sOf lam) r p H e.seen (pay e.seen) e.root e.next cont
            (e.todo (e.next / 2)) e.tree e.todo := by
      unfold ahead
      rw [hl]
      rfl
    have skip : (¬ Present e.tree e.next ∨ e.todo (e.next / 2) = []) → ∀ ω : TorusEnv d N,
        Φ { fill σ ω.1 with cur := some { e with next := e.next + 1 } } = Φ σ := by
      intro hsk ω
      have ha' : ahead (torusStep α) (sOf lam) r p H g pay e = cont e.tree e.todo := by
        rw [ha]
        rcases hsk with hp | hnil
        · rcases e.todo (e.next / 2) with _ | ⟨z, rest⟩
          · rfl
          · rw [tries, ite_eq_right hp]
        · rw [hnil]
          rfl
      rw [hΦσ, ha']
      rfl
    by_cases hp : Present e.tree e.next
    swap
    · refine const fun ω => ?_
      rw [e1]
      unfold treeStep
      rw [ite_eq_right hnb, ite_eq_left hp]
      exact skip (.inl hp) ω
    rcases htd : e.todo (e.next / 2) with _ | ⟨z, rest⟩
    · refine const fun ω => ?_
      rw [e1]
      unfold treeStep
      rw [ite_eq_right hnb, ite_eq_right (not_not.2 hp)]
      simp only [htd]
      exact skip (.inr htd) ω
    rw [htd] at ha
    set x := z - e.root - posOf e.tree (e.next / 2) with hx
    set td := Function.update e.todo (e.next / 2) rest with htd'
    by_cases hb : Blocked H e.seen e.tree e.next (z - e.root)
    · refine const fun ω => ?_
      rw [e1]
      unfold treeStep
      rw [ite_eq_right hnb, ite_eq_right (not_not.2 hp)]
      simp only [htd]
      rw [ite_eq_left hb]
      have ha' : ahead (torusStep α) (sOf lam) r p H g pay e
          = pay e.seen e.next e.tree x
            + tries (torusStep α) (sOf lam) r p H e.seen (pay e.seen) e.root e.next cont rest
              (dropKid e.tree e.next) td := by
        rw [ha, tries, ite_eq_left hp, ite_eq_left hb]
      have hnew : ahead (torusStep α) (sOf lam) r p H g pay
            { e with tree := dropKid e.tree e.next, todo := td,
                     blocked := e.blocked ++ [(e.next, e.tree, x)] }
          = tries (torusStep α) (sOf lam) r p H e.seen (pay e.seen) e.root e.next cont rest
              (dropKid e.tree e.next) td := by
        unfold ahead
        dsimp only
        rw [hl, vfut]
        simp only [htd', Function.update_self]
        rfl
      have hpaid : paid pay
            { e with tree := dropKid e.tree e.next, todo := td,
                     blocked := e.blocked ++ [(e.next, e.tree, x)] }
          = paid pay e + pay e.seen e.next e.tree x := by
        simp [paid]
      rw [hΦσ, ha']
      change (σ.done.map _).sum + (paid pay _ + ahead _ _ _ _ _ _ _ _ - meanOf _ _ _ _ _ _ _ _) = _
      rw [hnew, hpaid]
      change _ + (_ + _ - meanOf (torusStep α) (sOf lam) r p H g pay e) = _
      ring
    set F : Bool → Bool → List (Torus d N) → ℝ := fun new b l =>
      cont (Function.update e.tree e.next ⟨x, b, new, kidsOf l⟩) (Function.update td e.next l)
      with hFdef
    set A : ℝ := (σ.done.map (gain (torusStep α) (sOf lam) r p H g pay)).sum
      + (paid pay e - meanOf (torusStep α) (sOf lam) r p H g pay e) with hA
    have hstep : ∀ ω : TorusEnv d N, Φ (step H (later (torusMoves ω) c) (fill σ ω.1))
        = A + F (decide (z ∉ σ.used))
          (shown (visitAt (torusMoves ω) z 0 (if z ∈ σ.used then σ.bit z else ω.1 z))).1
          (shown (visitAt (torusMoves ω) z 0 (if z ∈ σ.used then σ.bit z else ω.1 z))).2 := by
      intro ω
      rw [e1]
      unfold treeStep
      rw [ite_eq_right hnb, ite_eq_right (not_not.2 hp)]
      simp only [htd]
      rw [ite_eq_right hb, ← vis]
      set v := visitSite (later (torusMoves ω) c) (fill σ ω.1) z with hv
      change (σ.done.map (gain (torusStep α) (sOf lam) r p H g pay)).sum
          + (paid pay e + cont (Function.update e.tree e.next
              ⟨x, v.2.1, decide (z ∉ σ.used), kidsOf v.2.2⟩) (Function.update td e.next v.2.2)
            - meanOf (torusStep α) (sOf lam) r p H g pay e)
        = A + cont (Function.update e.tree e.next
              ⟨x, v.2.1, decide (z ∉ σ.used), kidsOf v.2.2⟩) (Function.update td e.next v.2.2)
      rw [hA]
      ring
    obtain ⟨hint, hval⟩ := integral_old h hS z σ.used σ.bit F
    simp only [hstep]
    rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul, hval,
      hΦσ, ha, tries, ite_eq_left hp, ite_eq_right hb, hA]
    have hseen : z - e.root ∉ e.seen := fun hz => hb (.inl hz)
    rw [lastBitBack_eq_lastBit hb, hK.2.1 e hcur z hseen]
    have : (fun (a new : Bool) => emitSum (sOf lam) p a fun b k =>
          listAvg (torusStep α) z k (F new b))
        = fun a new => emitSum (sOf lam) p a fun b k => listAvg (torusStep α) z k fun l =>
            cont (Function.update e.tree e.next ⟨x, b, new, k⟩) (Function.update td e.next l) := by
      funext a new
      refine congrArg _ (funext₂ fun b k => listAvg_congr _ _ _ fun l hl => ?_)
      have : kidsOf l = k := Fin.ext (by
        change min l.length 2 = (k : ℕ)
        rw [hl]
        exact Nat.min_eq_left k.is_le)
      simp only [hFdef, this]
    rw [this]
    ring
  -- no current tree
  have other : ∀ τ : PState (Torus d N), τ.cur = none → τ.done = σ.done → Φ τ = Φ σ :=
    fun τ h1 h3 => by simp only [hΦ, stateValue, h1, h3, hcur]
  have hf : ∀ a : Torus d N → Bool, (fill σ a).cur = none := fun _ => hcur
  rcases hq : σ.queue with _ | ⟨y, q⟩
  swap
  · refine const fun ω => ?_
    have hq' : (fill σ ω.1).queue = y :: q := hq
    have e1 : step H (later (torusMoves ω) c) (fill σ ω.1)
        = queueStep (later (torusMoves ω) c) (fill σ ω.1) y q := by
      simp only [step, hf, hq']
    rw [e1]
    exact other _ hcur rfl
  have hq' : ∀ a : Torus d N → Bool, (fill σ a).queue = [] := fun _ => hq
  rcases hw : σ.waiting with _ | ⟨x, w⟩
  · refine const fun ω => ?_
    have hw' : (fill σ ω.1).waiting = [] := hw
    have e1 : step H (later (torusMoves ω) c) (fill σ ω.1) = fill σ ω.1 := by
      simp only [step, hf, hq', hw']
    rw [e1]
    exact other _ hcur rfl
  have hw' : ∀ a : Torus d N → Bool, (fill σ a).waiting = x :: w := fun _ => hw
  have hu : ∀ a : Torus d N → Bool, (fill σ a).used = σ.used := fun _ => rfl
  by_cases hx : x ∈ σ.used
  · refine const fun ω => ?_
    have e1 : step H (later (torusMoves ω) c) (fill σ ω.1)
        = { fill σ ω.1 with queue := [x], waiting := w } := by
      simp only [step, hf, hq', hw', hu, ite_eq_left hx]
    rw [e1]
    exact other _ hcur rfl
  set E := σ.used.image fun y => y - x with hE
  set F : Bool → Bool → List (Torus d N) → ℝ := fun _ b l =>
    vfut (torusStep α) (sOf lam) r p H E (pay E) x (g E)
      (List.range' 2 (numBound H (Fintype.card (Torus d N)) - 2))
      (Function.update (fun _ => blank) 1 ⟨0, b, true, kidsOf l⟩)
      (Function.update (fun _ => []) 1 l) with hFdef
  set A : ℝ := Φ σ - treeMean (torusStep α) (sOf lam) r p H E (pay E) (g E) with hA
  have hstep : ∀ ω : TorusEnv d N, Φ (step H (later (torusMoves ω) c) (fill σ ω.1))
      = A + F (decide (x ∉ σ.used))
        (shown (visitAt (torusMoves ω) x 0 (if x ∈ σ.used then σ.bit x else ω.1 x))).1
        (shown (visitAt (torusMoves ω) x 0 (if x ∈ σ.used then σ.bit x else ω.1 x))).2 := by
    intro ω
    have e1 : step H (later (torusMoves ω) c) (fill σ ω.1)
        = rootStep (later (torusMoves ω) c) (fill σ ω.1) x w := by
      simp only [step, hf, hq', hw', hu, ite_eq_right hx]
    rw [e1, ← vis]
    have hΦσ : Φ σ = (σ.done.map (gain (torusStep α) (sOf lam) r p H g pay)).sum := by
      simp only [hΦ, stateValue, hcur, Option.elim_none, add_zero]
    rw [hA, hΦσ]
    change (σ.done.map _).sum + (0 + F true _ _
      - treeMean (torusStep α) (sOf lam) r p H E (pay E) (g E)) = _
    change _ = _ + F true _ _
    ring
  obtain ⟨hint, hval⟩ := integral_old h hS x σ.used σ.bit F
  simp only [hstep]
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul, hval, hA,
    ite_eq_right hx, treeMean_eq h.P1]
  have : (fun (a new : Bool) => emitSum (sOf lam) p a fun b k =>
        listAvg (torusStep α) x k (F new b))
      = fun a _ => emitSum (sOf lam) p a fun b k => listAvg (torusStep α) x k fun l =>
          vfut (torusStep α) (sOf lam) r p H E (pay E) x (g E)
            (List.range' 2 (numBound H (Fintype.card (Torus d N)) - 2))
            (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)
            (Function.update (fun _ => []) 1 l) := by
    funext a new
    refine congrArg _ (funext₂ fun b k => listAvg_congr _ _ _ fun l hl => ?_)
    have : kidsOf l = k := Fin.ext (by
      change min l.length 2 = (k : ℕ)
      rw [hl]
      exact Nat.min_eq_left k.is_le)
    simp only [hFdef, this]
  rw [this]
  ring

theorem MarkovPiece_holds : MarkovPiece := by
  intro d N _ lam α r p hok H hH β g pay
  have h := laws_of_ok hok
  have := h.law
  set μ := torusLaw d N lam α r p with hμ
  have hS : ∀ᵐ ω ∂μ, Sinks (torusMoves ω) := LinkSinksPiece_holds d N lam α r p hok
  have hStop : LinkStopBound := LinkStopPiece_holds RunPiece_holds LinkGoodPiece_holds
    (LinkLegalPiece_holds RunPiece_holds LinkGoodPiece_holds
      (LinkTodoPiece_holds GoodFactsPiece_holds LinkGoodPiece_holds))
  set Φ := stateValue (torusStep α) (sOf lam) r p H g pay with hΦ
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Short.MarkLaws.sOf_nonneg h.lam0, (Short.MarkLaws.sOf_lt_one h.lam0).le⟩
  obtain ⟨M, hM⟩ := stateValue_bounded (torusStep α) (sOf lam) r p H g pay h.P0 h.P1 hs h.r01 h.p01
  have hK : ∀ (ω : TorusEnv d N) n, Kept H (run H β (torusMoves ω) ω.1 n) := by
    intro ω n
    induction n with
    | zero => exact kept_start H _ _
    | succ n ih =>
      rw [run_succ]
      exact kept_step ih
  have hzero : ∀ n, ∫ ω, Φ (run H β (torusMoves ω) ω.1 n) ∂μ = 0 := by
    intro n
    induction n with
    | zero =>
      have : ∀ ω : TorusEnv d N, Φ (run H β (torusMoves ω) ω.1 0) = 0 := fun ω =>
        stateValue_start _ _ _ _ _ _ _ _ _
      simp only [this, integral_zero]
    | succ n ih =>
      rw [markov_step h hS H β n Φ fun ω => (hM _ (hK ω (n + 1))).1, ← ih]
      exact integral_congr_ae (ae_of_all _ fun ω => stateValue_step h hS H g pay _ (hK ω n))
  have hfix : ∀ ω : TorusEnv d N, Sinks (torusMoves ω) →
      Done (proc H β ω) ∧ ∀ᶠ n in Filter.atTop, run H β (torusMoves ω) ω.1 n = proc H β ω := by
    intro ω hω
    classical
    have hex : ∃ n, Done ((step H (torusMoves ω))^[n] (start ω.1 β)) :=
      hStop (Torus d N) H (torusMoves ω) ω.1 β hH hω
    have hpr : proc H β ω = (step H (torusMoves ω))^[Nat.find hex] (start ω.1 β) := by
      unfold proc final
      rw [dite_eq_left hex]
    have hd : Done (proc H β ω) := hpr ▸ Nat.find_spec hex
    have hid : step H (torusMoves ω) (proc H β ω) = proc H β ω := by
      obtain ⟨h1, h2, h3⟩ := hd
      rw [Option.isNone_iff_eq_none] at h1
      simp only [step, h1, h2, h3]
    refine ⟨hd, Filter.eventually_atTop.2 ⟨Nat.find hex, fun n hn => ?_⟩⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    unfold run
    rw [Nat.add_comm, Function.iterate_add_apply, ← hpr]
    exact Function.iterate_fixed hid k
  have hcvrun := fun n => countValued_run (d := d) (N := N) H β n
  have hlim : Filter.Tendsto (fun n => ∫ ω, Φ (run H β (torusMoves ω) ω.1 n) ∂μ) Filter.atTop
      (nhds (∫ ω, Φ (proc H β ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun ω => (hM _ (hK ω n)).1) ?_
    · exact (integrable_cv (hcvrun n) Φ fun ω => (hM _ (hK ω n)).1).aestronglyMeasurable
    · filter_upwards [hS] with ω hω
      exact tendsto_nhds_of_eventually_eq ((hfix ω hω).2.mono fun n e => by rw [e])
  simp only [hzero] at hlim
  have h0 : ∫ ω, Φ (proc H β ω) ∂μ = 0 := (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  have hcv : CountValued fun ω : TorusEnv d N => proc H β ω := by
    have ha : CountValued fun ω : TorusEnv d N => ω.1 :=
      .of_countable fun v => measurable_fst (MeasurableSet.singleton v)
    exact countValued_final countValued_torusMoves H ha β
  have hKp : ∀ ω : TorusEnv d N, Kept H (proc H β ω) := by
    intro ω
    classical
    unfold proc final
    split_ifs with hex
    · exact hK ω (Nat.find hex)
    · exact kept_start H _ _
  have hi1 : Integrable (fun ω =>
      ((proc H β ω).done.map fun e => g e.seen e.tree + paid pay e).sum) μ :=
    integrable_cv hcv (fun σ => (σ.done.map fun e => g e.seen e.tree + paid pay e).sum)
      fun ω => (hM _ (hKp ω)).2.1
  have hi2 : Integrable (fun ω =>
      ((proc H β ω).done.map (meanOf (torusStep α) (sOf lam) r p H g pay)).sum) μ :=
    integrable_cv hcv (fun σ => (σ.done.map (meanOf (torusStep α) (sOf lam) r p H g pay)).sum)
      fun ω => (hM _ (hKp ω)).2.2
  have hae : (fun ω => Φ (proc H β ω)) =ᵐ[μ] fun ω =>
      ((proc H β ω).done.map fun e => g e.seen e.tree + paid pay e).sum
        - ((proc H β ω).done.map (meanOf (torusStep α) (sOf lam) r p H g pay)).sum := by
    filter_upwards [hS] with ω hω
    have hd := (hfix ω hω).1.1
    rw [Option.isNone_iff_eq_none] at hd
    have key : ∀ l : List (Epoch (Torus d N)),
        (l.map (gain (torusStep α) (sOf lam) r p H g pay)).sum
          = (l.map fun e => g e.seen e.tree + paid pay e).sum
            - (l.map (meanOf (torusStep α) (sOf lam) r p H g pay)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, ih, gain]
        ring
    simp only [hΦ, stateValue, hd, Option.elim_none, add_zero, key]
  rw [integral_congr_ae hae, integral_sub hi1 hi2, sub_eq_zero] at h0
  exact h0

end Forest
end ArwLongrange
