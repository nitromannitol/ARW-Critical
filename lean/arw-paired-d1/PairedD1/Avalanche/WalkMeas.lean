/-
Measurability of the walks on the lists (`Avalanche/Statements.lean`): one jump, one walk, its time and end, and
walks made one after another.
-/
import PairedD1.Avalanche.Statements

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwPaired

namespace Av.WalkMeas

theorem fair_prob : IsProbabilityMeasure fair := by unfold fair; infer_instance

attribute [local instance] fair_prob

/-! ### Measurability -/

lemma meas_read {α : Type*} [MeasurableSpace α] (f : α → Lists) (hf : Measurable f) (y _k : α → ℤ)
    (n : α → ℕ) (hy : Measurable y) (hn : Measurable n) :
    Measurable fun p => f p (y p) (n p) := by
  refine measurable_to_countable' fun b => ?_
  have e : (fun p => f p (y p) (n p)) ⁻¹' {b}
      = ⋃ z : ℤ, ⋃ m : ℕ, (y ⁻¹' {z} ∩ n ⁻¹' {m}) ∩ (fun p => f p z m) ⁻¹' {b} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨y p, n p, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨z, m, ⟨rfl, rfl⟩, h⟩
      exact h
  rw [e]
  refine MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun m => ?_
  have h1 : Measurable fun p => f p z m :=
    (measurable_pi_apply m).comp ((measurable_pi_apply z).comp hf)
  exact ((hy (MeasurableSet.singleton z)).inter (hn (MeasurableSet.singleton m))).inter
    (h1 (MeasurableSet.singleton b))

/-- Lists and a state of one walk. -/
abbrev LS : Type := Lists × (ℤ × (ℤ → ℕ))

lemma meas_jump (lo hi : ℤ) : Measurable fun p : LS => jump lo hi p.1 p.2 := by
  have hpos : Measurable fun p : LS => p.2.1 := measurable_fst.comp measurable_snd
  have hcnt : ∀ y : ℤ, Measurable fun p : LS => p.2.2 y := fun y =>
    (measurable_pi_apply y).comp (measurable_snd.comp measurable_snd)
  have hhere : Measurable fun p : LS => p.2.2 p.2.1 := by
    refine measurable_to_countable' fun b => ?_
    have e : (fun p : LS => p.2.2 p.2.1) ⁻¹' {b}
        = ⋃ z : ℤ, (fun p : LS => p.2.1) ⁻¹' {z} ∩ (fun p : LS => p.2.2 z) ⁻¹' {b} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨z, hz, h⟩ => by rw [hz]; exact h⟩
    rw [e]
    exact MeasurableSet.iUnion fun z =>
      (hpos (MeasurableSet.singleton z)).inter (hcnt z (MeasurableSet.singleton b))
  have hbit : Measurable fun p : LS => p.1 p.2.1 (p.2.2 p.2.1) :=
    meas_read (fun p : LS => p.1) measurable_fst (fun p => p.2.1) (fun p => p.2.1)
      (fun p => p.2.2 p.2.1) hpos hhere
  have hc : MeasurableSet {p : LS | lo < p.2.1 ∧ p.2.1 < hi} :=
    hpos (MeasurableSet.of_discrete (s := {z : ℤ | lo < z ∧ z < hi}))
  have h1 : Measurable fun p : LS => p.2.1 + cond (p.1 p.2.1 (p.2.2 p.2.1)) 1 (-1) :=
    hpos.add ((measurable_of_countable fun b : Bool => cond b (1 : ℤ) (-1)).comp hbit)
  have h2 : Measurable fun p : LS => Function.update p.2.2 p.2.1 (p.2.2 p.2.1 + 1) := by
    refine measurable_pi_iff.2 fun y => ?_
    have e : (fun p : LS => Function.update p.2.2 p.2.1 (p.2.2 p.2.1 + 1) y)
        = fun p => if p.2.1 = y then p.2.2 y + 1 else p.2.2 y := by
      funext p
      by_cases h : p.2.1 = y
      · subst h; simp
      · rw [ite_eq_right h, Function.update_of_ne (Ne.symm h)]
    rw [e]
    exact Measurable.ite (hpos (MeasurableSet.singleton y)) ((hcnt y).add_const 1) (hcnt y)
  unfold jump
  exact Measurable.ite hc (h1.prodMk h2) measurable_snd

lemma meas_iter (lo hi : ℤ) (t : ℕ) : Measurable fun p : LS => (jump lo hi p.1)^[t] p.2 := by
  induction t with
  | zero => exact measurable_snd
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    exact (meas_jump lo hi).comp (measurable_fst.prodMk ih)

lemma meas_out (lo hi : ℤ) (t : ℕ) : MeasurableSet {p : LS | t ∈ outTimes lo hi p.1 p.2} :=
  ((measurable_fst.comp (meas_iter lo hi t))
    (MeasurableSet.of_discrete (s := {z : ℤ | lo < z ∧ z < hi}))).compl

/-- The time at which the walk from `x` leaves. -/
noncomputable def exitTime (lo hi x : ℤ) (l : Lists) : ℕ := sInf (outTimes lo hi l (x, fun _ => 0))

/-- The end at which the walk from `x` leaves. -/
noncomputable def exitEnd (lo hi x : ℤ) (l : Lists) : ℤ := (walk lo hi l (x, fun _ => 0)).1

lemma meas_time (lo hi : ℤ) : Measurable fun p : LS => sInf (outTimes lo hi p.1 p.2) := by
  refine measurable_to_countable' fun n => ?_
  have e : (fun p : LS => sInf (outTimes lo hi p.1 p.2)) ⁻¹' {n}
      = ({p : LS | n ∈ outTimes lo hi p.1 p.2}
          ∩ ⋂ k, ⋂ _ : k < n, {p : LS | k ∈ outTimes lo hi p.1 p.2}ᶜ)
        ∪ ({_p : LS | n = 0} ∩ ⋂ k, {p : LS | k ∈ outTimes lo hi p.1 p.2}ᶜ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases hne : (outTimes lo hi p.1 p.2).Nonempty
      · refine Or.inl ⟨h ▸ Nat.sInf_mem hne, fun k hk => Nat.notMem_of_lt_sInf (h ▸ hk)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Nat.sInf_empty] at h
        exact Or.inr ⟨h.symm, fun k => by simp [hne]⟩
    · rintro (⟨hn, hk⟩ | ⟨hn, hk⟩)
      · refine le_antisymm (Nat.sInf_le hn) (le_of_not_gt fun h => ?_)
        exact hk _ h (Nat.sInf_mem ⟨n, hn⟩)
      · have : outTimes lo hi p.1 p.2 = ∅ := Set.eq_empty_of_forall_notMem hk
        rw [this, Nat.sInf_empty, hn]
  rw [e]
  refine ((meas_out lo hi n).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter
      fun _ => (meas_out lo hi k).compl)).union ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun k => (meas_out lo hi k).compl))

lemma meas_walkJ (lo hi : ℤ) : Measurable fun p : LS => walk lo hi p.1 p.2 := by
  intro A hA
  have e : (fun p : LS => walk lo hi p.1 p.2) ⁻¹' A
      = ⋃ n, (fun p : LS => sInf (outTimes lo hi p.1 p.2)) ⁻¹' {n}
          ∩ (fun p : LS => (jump lo hi p.1)^[n] p.2) ⁻¹' A := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => by subst hn; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (meas_time lo hi (MeasurableSet.singleton n)).inter (meas_iter lo hi n hA)

lemma meas_init (s : ℤ × (ℤ → ℕ)) : Measurable fun l : Lists => ((l, s) : LS) :=
  measurable_id.prodMk measurable_const

lemma meas_exitTime (lo hi x : ℤ) : Measurable (exitTime lo hi x) :=
  Measurable.comp (g := fun p : LS => sInf (outTimes lo hi p.1 p.2))
    (f := fun l : Lists => ((l, (x, fun _ : ℤ => 0)) : LS)) (meas_time lo hi) (meas_init _)

lemma meas_walk (lo hi x : ℤ) : Measurable fun l : Lists => walk lo hi l (x, fun _ => 0) :=
  Measurable.comp (g := fun p : LS => walk lo hi p.1 p.2)
    (f := fun l : Lists => ((l, (x, fun _ : ℤ => 0)) : LS)) (meas_walkJ lo hi) (meas_init _)

lemma meas_exitEnd (lo hi x : ℤ) : Measurable (exitEnd lo hi x) := measurable_fst.comp (meas_walk lo
    hi x)

lemma meas_walks (lo : ℤ) (ws : List (ℤ × ℤ)) (c : Lists → ℤ → ℕ) (hc : Measurable c)
    (d : ℤ × (ℤ → ℕ)) :
    (Measurable fun l => (walks lo l ws (c l)).2) ∧
      ∀ i : ℕ, Measurable fun l => (walks lo l ws (c l)).1[i]?.getD d := by
  induction ws generalizing c with
  | nil =>
    refine ⟨by simpa only [walks] using hc, fun i => ?_⟩
    simp only [walks, List.getElem?_nil, Option.getD_none]
    exact measurable_const
  | cons w ws ih =>
    have he : Measurable fun l => walk lo w.2 l (w.1, c l) :=
      (meas_walkJ lo w.2).comp ((measurable_id.prodMk (measurable_const.prodMk hc) :
        Measurable fun l : Lists => (l, (w.1, c l))))
    obtain ⟨i2, i1⟩ := ih (fun l => (walk lo w.2 l (w.1, c l)).2) (measurable_snd.comp he)
    refine ⟨by simpa only [walks] using i2, fun i => ?_⟩
    rcases i with _ | i
    · simp only [walks, List.getElem?_cons_zero, Option.getD_some]
      refine (measurable_fst.comp he).prodMk (measurable_pi_iff.2 fun y => ?_)
      exact (measurable_of_countable fun q : ℕ × ℕ => q.1 - q.2).comp
        (((measurable_pi_apply y).comp (measurable_snd.comp he)).prodMk
          ((measurable_pi_apply y).comp hc))
    · simpa only [walks, List.getElem?_cons_succ] using i1 i

lemma meas_pair (lo : ℤ) (ws : List (ℤ × ℤ)) :
    Measurable fun l : Lists =>
      ((fun i : Fin ws.length => (walks lo l ws fun _ => 0).1[i.1]?.getD (0, fun _ => 0)),
        unused l (walks lo l ws fun _ => 0).2) := by
  have h := meas_walks lo ws (fun _ _ => 0) measurable_const (0, fun _ => 0)
  refine (measurable_pi_iff.2 fun i : Fin ws.length => h.2 i.1).prodMk ?_
  refine measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun k => ?_
  exact meas_read (fun l : Lists => l) measurable_id (fun _ => y) (fun _ => y)
    (fun l => (walks lo l ws fun _ => 0).2 y + k) measurable_const
    (((measurable_pi_apply y).comp h.1).add_const k)

end Av.WalkMeas

end ArwPaired
