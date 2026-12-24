/-
A system of moves read on a set of sites, given by an injective map into the sites: jumps out of the
set go to the sink. A visit of the system read this way is a visit of the large one, and with killing
outside the set nothing else is visited inside it.
-/
import LongRange.ModelPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace SetRead

/-! ## Reading a system on a set of sites -/

section Pull

variable {V G : Type} [DecidableEq V] [DecidableEq G] (e : V → G)

/-- A move read through `e`: a jump to a site outside the image goes to the sink. -/
noncomputable def pull : Move G → Move V
  | none => none
  | some none => some none
  | some (some g) => open Classical in if h : ∃ v, e v = g then some (some h.choose) else some none

variable {e} (he : Function.Injective e)
include he

omit [DecidableEq V] [DecidableEq G] in
lemma pull_eq_jump (m : Move G) (z : V) : pull e m = some (some z) ↔ m = some (some (e z)) := by
  rcases m with _ | _ | g
  · simp [pull]
  · simp [pull]
  · by_cases h : ∃ v, e v = g
    · have hc := h.choose_spec
      simp only [pull, dite_eq_left h, Option.some.injEq]
      exact ⟨fun H => by rw [← H, hc], fun H => he (hc.trans H)⟩
    · simp only [pull, dite_eq_right h, Option.some.injEq, reduceCtorEq, false_iff]
      exact fun H => h ⟨z, H.symm⟩

omit [DecidableEq V] [DecidableEq G] he in
lemma pull_eq_sleep (m : Move G) : pull e m = none ↔ m = none := by
  rcases m with _ | _ | g
  · simp [pull]
  · simp [pull]
  · simp only [pull]
    split <;> simp

lemma move_pull (v : V) (m : Move G) (η : Conf G) :
    move (e v) m η ∘ e = move v (pull e m) (η ∘ e) := by
  have hl : leave η (e v) ∘ e = leave (η ∘ e) v := Function.update_comp_eq_of_injective _ he _ _
  rcases m with _ | _ | g
  · exact Function.update_comp_eq_of_injective _ he _ _
  · exact hl
  · by_cases h : ∃ w, e w = g
    · obtain ⟨w, rfl⟩ := h
      rw [(pull_eq_jump he _ w).2 rfl]
      show Function.update (leave η (e v)) (e w) (arrive (leave η (e v) (e w))) ∘ e
        = Function.update (leave (η ∘ e) v) w (arrive (leave (η ∘ e) v w))
      rw [Function.update_comp_eq_of_injective _ he, hl, ← hl]
      rfl
    · have hp : pull e (some (some g)) = some none := by simp only [pull, dite_eq_right h]
      rw [hp]
      show Function.update (leave η (e v)) g (arrive (leave η (e v) g)) ∘ e = leave (η ∘ e) v
      rw [Function.update_comp_eq_of_forall_ne _ _ fun w hw => h ⟨w, hw⟩, hl]

variable (hR : RunPiece) (s : MStacks G) (η : Conf G)
include hR

lemma mrun_pull (l : List V) :
    (mrun (fun v j => pull e (s (e v) j)) (η ∘ e) l).1 = (mrun s η (l.map e)).1 ∘ e := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.map_append, List.map_singleton, (hR V _ _).2.1, (hR G s η).2.1, ih,
      List.count_map_of_injective _ _ he, move_pull he]

lemma legal_pull {θ : G → ℕ∞} (hθ : ∀ v, θ (e v) = 1) (l : List V) :
    TLegal (fun _ => 1) (fun v j => pull e (s (e v) j)) (η ∘ e) l ↔ TLegal θ s η (l.map e) := by
  have key : ∀ (k : ℕ) (h : k < l.length),
      (mrun (fun v j => pull e (s (e v) j)) (η ∘ e) (l.take k)).1 l[k]
        = (mrun s η ((l.map e).take k)).1 ((l.map e)[k]'(by simpa using h)) := by
    intro k h
    rw [mrun_pull he hR, List.getElem_map, List.map_take]
    rfl
  have one : ∀ (k : ℕ) (h : k < (l.map e).length), θ (l.map e)[k] = 1 := fun k h => by
    rw [List.getElem_map, hθ]
  constructor
  · intro H k h
    have h' : k < l.length := by simpa using h
    have := H k h'
    rw [key k h'] at this
    rw [one k h]
    exact this
  · intro H k h
    have := H k (by simpa using h)
    rw [one k (by simpa using h), ← key k h] at this
    exact this

/-- A visit of the system read through `e` is a visit of the large system. -/
lemma visited_pull {θ : G → ℕ∞} (hθ : ∀ v, θ (e v) = 1) :
    e '' visitedSites (fun _ => 1) (fun v j => pull e (s (e v) j)) (η ∘ e)
      ⊆ visitedSites θ s η := by
  rintro _ ⟨v, ⟨l, hl, hv⟩, rfl⟩
  refine ⟨l.map e, (legal_pull he hR s η hθ l).1 hl, ?_⟩
  rwa [mrun_pull he hR] at hv

/-- With killing outside the image nothing else is visited inside it. -/
lemma visited_box {W : Set G} (hW : W = Set.range e) :
    visitedSites (inside W fun _ => 1) s η ∩ W
      ⊆ e '' visitedSites (fun _ => 1) (fun v j => pull e (s (e v) j)) (η ∘ e) := by
  subst hW
  rintro g ⟨⟨l, hl, hg⟩, v, rfl⟩
  have hin : ∀ x ∈ l, x ∈ Set.range e := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    by_contra hn
    have := hl k hk
    rw [inside, ite_eq_right hn] at this
    exact absurd this (by simp)
  obtain ⟨l', rfl⟩ : ∃ l' : List V, l'.map e = l := by
    have : l ∈ Set.range (List.map e) := by rw [Set.range_list_map]; exact hin
    exact this
  refine ⟨v, ⟨l', (legal_pull he hR s η (fun w => ?_) l').2 hl, ?_⟩, rfl⟩
  · rw [inside, ite_eq_left (Set.mem_range_self w)]
  · rw [mrun_pull he hR]
    exact hg

end Pull

end SetRead
end ArwLongrange
