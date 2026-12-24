/-
A trial of a box is a measurable function of the marks: it takes countably many values and each of
them is taken on a measurable set. The exploration of level one reads countably many marks, each
with countably many values; the step from one level to the next is that of the exploration of a box.
-/
import LongRange.BoxTools

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace TrialMeasurablePiece

open BoxTools

variable {d : ℕ} (sc : Scale)

instance : Countable (State1 d) :=
  Function.Injective.countable (f := fun s : State1 d => (s.done, s.queue, s.out))
    (by
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)

private lemma fib_filter {Ω α : Type*} [MeasurableSpace Ω] [Countable α] (p : Ω → α → Bool)
    (hp : ∀ a, Fib fun x => p x a) (l : List α) : Fib fun x => l.filter (p x) := by
  induction l with
  | nil => exact Fib.const []
  | cons a l ih =>
    simp only [List.filter_cons]
    exact Fib.bind (hp a) (g := fun b x => if b = true then a :: l.filter (p x) else l.filter (p x))
      fun b => ih.comp fun r => if b = true then a :: r else r

private lemma fib_cat (n c : ℕ) (hc : c < 3) (l : List (Site d × ℕ)) :
    Fib fun ξ : Marks d => l.filter fun p => decide (cat ξ n p = ⟨c, hc⟩) :=
  fib_filter _ (fun p => (fib_cat_vv n p).comp fun a => decide (a.1 = ⟨c, hc⟩)) l

private lemma fib_sigma (x : Site d) (j : ℕ) : Fib fun ξ : Marks d => sigma ξ x j := by
  have : Measurable fun ξ : Marks d => ξ.2 x j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_snd)
  apply Fib.of_measurable
  unfold sigma
  fun_prop

private lemma fib_first (x : Site d) :
    Fib fun ξ : Marks d => sInf {j : ℕ | sigma ξ x j = false} := by
  intro t
  have h : {ξ : Marks d | sInf {j : ℕ | sigma ξ x j = false} = t}
      = ({ξ | sigma ξ x t = false} ∪ {ξ | t = 0 ∧ ∀ j, ¬sigma ξ x j = false}) ∩
        ⋂ j, ⋂ _ : j < t, {ξ | sigma ξ x j = false}ᶜ := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iInter,
      Set.mem_compl_iff]
    set S := {j : ℕ | sigma ξ x j = false} with hS
    change sInf S = t ↔ (t ∈ S ∨ (t = 0 ∧ ∀ j, j ∉ S)) ∧ ∀ j, j < t → j ∉ S
    constructor
    · rintro rfl
      refine ⟨?_, fun j hj => Nat.notMem_of_lt_sInf hj⟩
      rcases S.eq_empty_or_nonempty with h0 | h0
      · exact Or.inr ⟨by rw [h0, Nat.sInf_empty], by simp [h0]⟩
      · exact Or.inl (Nat.sInf_mem h0)
    · rintro ⟨h1 | ⟨h1, h2⟩, h3⟩
      · exact le_antisymm (Nat.sInf_le h1)
          (not_lt.1 fun h => h3 _ h (Nat.sInf_mem ⟨t, h1⟩))
      · rw [Set.eq_empty_iff_forall_notMem.2 h2, Nat.sInf_empty, h1]
  have hm : ∀ j, MeasurableSet {ξ : Marks d | sigma ξ x j = false} := fun j => fib_sigma x j false
  rw [h]
  refine ((hm t).union ((MeasurableSet.const (t = 0)).inter ?_)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)
  show MeasurableSet {ξ : Marks d | ∀ j, ¬sigma ξ x j = false}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => (hm j).compl

private lemma fib_emit (x : Site d) (γ : Bool) : Fib fun ξ : Marks d => emit ξ x γ := by
  unfold emit
  cases γ
  · exact (fib_sigma x 0).comp fun b => if b = true then [] else [(x, 0)]
  · exact Fib.bind (fib_first x)
      (g := fun τ ξ => (x, τ) :: if sigma ξ x (τ + 1) = true then [] else [(x, τ + 1)])
      fun τ => (fib_sigma x (τ + 1)).comp fun b =>
        (x, τ) :: if b = true then [] else [(x, τ + 1)]

private lemma fib_step1 (s : State1 d) : Fib fun ξ : Marks d => step1 sc ξ s := by
  unfold step1
  by_cases hK : s.done.length < sc.K
  swap
  · simp only [ite_eq_right hK]
    exact Fib.const s
  simp only [ite_eq_left hK]
  cases s.queue with
  | nil => exact Fib.const s
  | cons q rest =>
    dsimp only
    refine Fib.bind ((fib_cat_vv 1 q).comp Prod.snd) (g := fun v ξ =>
      if q.1 + v ∈ s.done then (⟨s.done, rest, s.out⟩ : State1 d) else
        ⟨(q.1 + v) :: s.done, rest ++ (emit ξ (q.1 + v) (ξ.1 (q.1 + v))).filter
          (fun p => decide (cat ξ 1 p = 0)), s.out ++ emit ξ (q.1 + v) (ξ.1 (q.1 + v))⟩) fun v => ?_
    by_cases hv : q.1 + v ∈ s.done
    · simp only [ite_eq_left hv]
      exact Fib.const _
    simp only [ite_eq_right hv]
    have hbit : Fib fun ξ : Marks d => ξ.1 (q.1 + v) :=
      Fib.of_measurable ((measurable_pi_apply _).comp measurable_fst)
    have hnew : Fib fun ξ : Marks d => emit ξ (q.1 + v) (ξ.1 (q.1 + v)) :=
      Fib.bind hbit (g := fun γ ξ => emit ξ (q.1 + v) γ) fun γ => fib_emit _ γ
    exact Fib.bind hnew (g := fun new ξ => (⟨(q.1 + v) :: s.done,
      rest ++ new.filter (fun p => decide (cat ξ 1 p = 0)), s.out ++ new⟩ : State1 d))
      fun new => (fib_cat 1 0 (by norm_num) new).comp fun r =>
        (⟨(q.1 + v) :: s.done, rest ++ r, s.out ++ new⟩ : State1 d)

private lemma fib_run1 (e : Site d) : Fib fun ξ : Marks d => run1 sc ξ e := by
  have hiter : ∀ (k : ℕ) (s : State1 d), Fib fun ξ : Marks d => (step1 sc ξ)^[k] s := by
    intro k
    induction k with
    | zero => exact fun s => Fib.const s
    | succ k ih =>
      intro s
      simp only [Function.iterate_succ_apply']
      exact Fib.bind (ih s) (g := fun u ξ => step1 sc ξ u) (fib_step1 sc)
  unfold run1
  exact Fib.bind (fib_emit e false) (g := fun new ξ => (step1 sc ξ)^[2 * sc.K + 1]
      ⟨[e], new.filter (fun p => decide (cat ξ 1 p = 0)), new⟩)
    fun new => Fib.bind (fib_cat 1 0 (by norm_num) new)
      (g := fun r ξ => (step1 sc ξ)^[2 * sc.K + 1] ⟨[e], r, new⟩) fun r => hiter _ _

private lemma fib_trial1 (e : Site d) : Fib fun ξ : Marks d => trial1 sc ξ e := by
  unfold trial1 long1
  refine Fib.bind (fib_run1 sc e) (g := fun s ξ =>
    let l := (s.out.take (sc.K - 1)).filter fun p => decide (cat ξ 1 p = 1)
    if s.done.length = sc.K ∧ mOut d sc 1 ≤ l.length then some (l.take (mOut d sc 1)) else none)
    fun s => ?_
  exact (fib_cat 1 1 (by norm_num) (s.out.take (sc.K - 1))).comp fun l =>
    if s.done.length = sc.K ∧ mOut d sc 1 ≤ l.length then some (l.take (mOut d sc 1)) else none

private lemma fib_trial (n : ℕ) : ∀ e : Site d, Fib fun ξ : Marks d => trial d sc ξ n e := by
  induction n with
  | zero => exact fun _ => Fib.const none
  | succ n ih =>
    cases n with
    | zero => exact fib_trial1 sc
    | succ n =>
      intro e
      simp only [trial]
      refine Fib.bind (ih e) (g := fun o ξ => o.bind fun L₀ =>
        let s := runUp sc ξ (n + 1) (trial d sc ξ (n + 1)) e L₀
        if s.done.length = kn sc (n + 2) ∧ mOut d sc (n + 2) ≤ (longUp sc ξ (n + 1) s).length
        then some ((longUp sc ξ (n + 1) s).take (mOut d sc (n + 2))) else none) fun o => ?_
      cases o with
      | none => exact Fib.const none
      | some L₀ =>
        refine Fib.bind (fib_runUp sc (n := n + 1) (child := fun ξ => trial d sc ξ (n + 1)) ih e L₀)
          (g := fun s ξ =>
            if s.done.length = kn sc (n + 2) ∧ mOut d sc (n + 2) ≤ (longUp sc ξ (n + 1) s).length
            then some ((longUp sc ξ (n + 1) s).take (mOut d sc (n + 2))) else none) fun s => ?_
        unfold longUp
        exact (fib_cat (n + 2) 1 (by norm_num)
          (s.done.flatMap fun L => L.drop (mOut d sc (n + 1) / 2))).comp fun l =>
            if s.done.length = kn sc (n + 2) ∧ mOut d sc (n + 2) ≤ l.length
            then some (l.take (mOut d sc (n + 2))) else none

end TrialMeasurablePiece

theorem TrialMeasurablePiece_holds : TrialMeasurablePiece :=
  fun _ sc n e => TrialMeasurablePiece.fib_trial sc n e

end Short
end ArwLongrange
