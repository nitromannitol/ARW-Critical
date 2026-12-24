/-
Measurability for the weak stabilization with killing and held sites. On a countable vertex set,
the event that a legal stabilizing list exists, the event that a site is visited, and the events
that the final state or the final instruction count at a site takes a given value are measurable
for the product σ-algebra on the environments.

For a fixed list of topplings, the instruction counts do not depend on the environment, and the
state at a site after one more toppling is a function of finitely many coordinates with countably
many values. Hence every event about the state after a fixed list is measurable, and the events
above are countable unions and intersections of such events. For the final state we use that any
legal stabilizing list gives the same result (least action).
-/
import HighDimSeeded.Proofs.LeastW
import HighDimSeeded.Proofs.Shared.RunK
import Mathlib.Logic.Equiv.List

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

section MeasW

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Every event about the state at a site after a fixed list is measurable. -/
private lemma pred_state (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (l : List V) (x : V)
    (p : Option ℕ → Prop) : MeasurableSet {κ : KEnvV V d | p ((runListK nxt α κ l).1 x)} := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  exact ((measurable_pi_apply x).comp (RunK.measurable_run l))
    (MeasurableSpace.measurableSet_top (s := {o | p o}))

variable (nxt : V → Fin d × Bool → V) (D H : Set V) (α : V →₀ ℕ)

private lemma meas_legal (l : List V) :
    MeasurableSet {κ : KEnvV V d | LegalW nxt D H α κ l} := by
  simp only [LegalW, Set.ofPred_forall, Set.ofPred_and]
  exact .iInter fun k => .iInter fun hk => (MeasurableSet.const _).inter
    (pred_state nxt α (l.take k) l[k] (fun o => keepsW H l[k] < actives o))

private lemma meas_stable [Countable V] (l : List V) :
    MeasurableSet {κ : KEnvV V d | StableW nxt D H α κ l} := by
  simp only [StableW, Set.ofPred_forall]
  exact .iInter fun x => .iInter fun _ =>
    pred_state nxt α l x (fun o => actives o ≤ keepsW H x)

private lemma meas_exists [Countable V] :
    MeasurableSet {κ : KEnvV V d | ∃ l, LegalW nxt D H α κ l ∧ StableW nxt D H α κ l} := by
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact .iUnion fun l => (meas_legal nxt D H α l).inter (meas_stable nxt D H α l)

/-- An event about the result of the weak stabilization is measurable as soon as the same event
about the result of every fixed list is measurable. -/
private lemma meas_hold [Countable V] (P : Conf V × (V → ℕ) → Prop)
    (hP : ∀ l, MeasurableSet {κ : KEnvV V d | P (runListK nxt α κ l)}) :
    MeasurableSet {κ : KEnvV V d | P (holdK nxt D H α κ)} := by
  have e : {κ : KEnvV V d | P (holdK nxt D H α κ)} =
      (⋃ l, {κ | LegalW nxt D H α κ l} ∩ {κ | StableW nxt D H α κ l} ∩
        {κ | P (runListK nxt α κ l)}) ∪
      ({κ | ∃ l, LegalW nxt D H α κ l ∧ StableW nxt D H α κ l}ᶜ ∩
        {κ | P (runListK nxt α κ [])}) := by
    ext κ
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    by_cases h : ∃ l, LegalW nxt D H α κ l ∧ StableW nxt D H α κ l
    · obtain ⟨l₀, h0L, h0S⟩ := h
      have hl : ∀ l, LegalW nxt D H α κ l → StableW nxt D H α κ l →
          holdK nxt D H α κ = runListK nxt α κ l := fun l hL hS =>
        (LeastWStmt_holds V d nxt D H α κ l hL hS).2.1
      constructor
      · intro hp
        exact Or.inl ⟨l₀, ⟨h0L, h0S⟩, by rwa [← hl l₀ h0L h0S]⟩
      · rintro (⟨l, ⟨hL, hS⟩, hp⟩ | ⟨hn, _⟩)
        · rwa [hl l hL hS]
        · exact absurd ⟨l₀, h0L, h0S⟩ hn
    · have hh : holdK nxt D H α κ = runListK nxt α κ [] := by
        rw [holdK, dite_eq_right h]
      constructor
      · intro hp
        exact Or.inr ⟨h, by rwa [← hh]⟩
      · rintro (⟨l, ⟨hL, hS⟩, _⟩ | ⟨_, hp⟩)
        · exact absurd ⟨l, hL, hS⟩ h
        · rwa [hh]
  rw [e]
  exact (MeasurableSet.iUnion fun l =>
    ((meas_legal nxt D H α l).inter (meas_stable nxt D H α l)).inter (hP l)).union
    ((meas_exists nxt D H α).compl.inter (hP []))

end MeasW

/-- On a countable vertex set, the existence of a legal stabilizing list, the visited sites, and
the final states and instruction counts of the weak stabilization are measurable functions of the
environment. -/
theorem MeasWStmt_holds : MeasWStmt := by
  intro V _ _ d nxt D H α
  refine ⟨meas_exists nxt D H α, fun x => ⟨?_, fun o => ?_, fun k => ?_⟩⟩
  · show MeasurableSet {κ : KEnvV V d | x ∈ D ∧ ∃ l, LegalW nxt D H α κ l ∧
        0 < actives ((runListK nxt α κ l).1 x)}
    simp only [Set.ofPred_and, Set.ofPred_exists]
    exact (MeasurableSet.const _).inter (.iUnion fun l =>
      (meas_legal nxt D H α l).inter (pred_state nxt α l x (fun o => 0 < actives o)))
  · exact meas_hold nxt D H α (fun s => s.1 x = o) fun l => pred_state nxt α l x (· = o)
  · refine meas_hold nxt D H α (fun s => s.2 x = k) fun l => ?_
    simp only [RunK.run_count]
    exact MeasurableSet.const _

end ArwHighDim.Seeded
