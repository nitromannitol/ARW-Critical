import Sphere.Graph
import Sphere.Rotor

/-!
# The ordinary empty-background sandpile
Firing counts encode a sequence of legal single-vertex moves. The first-excess
bound implies uniqueness and monotonicity. A set of distinct ready vertices
may be fired as a block by a sequence of such moves.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace Sphere
open Kind

abbrev Field := V → ℤ
def origin : V := (0,H)
def initial (N : ℕ) (v : V) : ℤ := if v = origin then N else 0
def chips (N : ℕ) (u : Field) (v : V) := initial N v + graphLap u v
def boost (u : Field) (s : Finset V) : Field :=
  fun v => u v + if v ∈ s then 1 else 0

inductive Legal (N : ℕ) : Field → Prop
  | zero : Legal N 0
  | fire {u} (l : Legal N u) (v : V) (ready : degree v ≤ chips N u v) :
      Legal N (boost u {v})

structure Pile (N : ℕ) (u : Field) : Prop where
  legal : Legal N u
  stable : ∀ v, chips N u v < degree v

variable {N M : ℕ} {u w : Field}

@[simp] lemma no_counts (N : ℕ) (v : V) : chips N 0 v = initial N v := by
  simp [chips, graphLap, traceSum]

open scoped Classical in
lemma step_chips (N : ℕ) (u : Field) (v w : V) :
    chips N (boost u {v}) w = chips N u w +
      (if Adj v w then 1 else 0) - (if w = v then degree w else 0) := by
  have he : ∑ p : Port w.2, (if nbr w p = v then (1:ℤ) else 0) =
      if Adj v w then 1 else 0 := by
    by_cases h : Adj v w
    · obtain ⟨q,hq⟩ := reverse v w h
      rw [if_pos h, sum_eq_single_of_mem q (mem_univ _) (by
        intro p _ hp
        exact if_neg fun h => hp (nbr_inj w (h.trans hq.symm))), if_pos hq]
    · rw [if_neg h]
      exact sum_eq_zero fun p _ => if_neg (fun e => h (reverse w v ⟨p,e⟩))
  unfold chips graphLap traceSum boost
  simp only [mem_singleton, sum_add_distrib, he]
  by_cases h : w = v <;> simp [h] <;> ring

lemma boost_ge (u : Field) (s : Finset V) (v : V) : u v ≤ boost u s v := by
  unfold boost
  split <;> omega

lemma chips_le (hn : N ≤ M) (le : ∀ v, u v ≤ w v) (v : V) (he : u v = w v) :
    chips N u v ≤ chips M w v := by
  have hi : initial N v ≤ initial M v := by unfold initial; split <;> omega
  have ht : traceSum u v ≤ traceSum w v := sum_le_sum (fun _ _ => le _)
  unfold chips graphLap
  rw [he]
  omega

lemma Legal.batch (l : Legal N u) (s : Finset V)
    (h : ∀ v ∈ s, degree v ≤ chips N u v) : Legal N (boost u s) := by
  induction s using Finset.induction_on with
  | empty =>
    convert l using 1
    funext v
    simp [boost]
  | @insert a s ha ih =>
    have l' := ih (fun v hv => h v (mem_insert_of_mem hv))
    have e : boost u (insert a s) = boost (boost u s) {a} := by
      funext v
      by_cases he : v = a
      · subst v
        simp [boost,ha]
      · simp [boost,he]
    rw [e]
    apply l'.fire
    exact (h a (mem_insert_self _ _)).trans
      (chips_le le_rfl (boost_ge u s) a (by simp [boost,ha]))

lemma Legal.nn (l : Legal N u) (v : V) : 0 ≤ u v := by
  induction l with
  | zero => simp
  | fire _ _ _ ih => exact ih.trans (boost_ge _ _ _)

lemma Legal.support (l : Legal N u) : ∃ s : Finset V, ∀ v, v ∉ s → u v = 0 := by
  induction l with
  | zero => exact ⟨∅,fun _ _ => rfl⟩
  | fire _ x _ ih =>
    obtain ⟨s,h⟩ := ih
    refine ⟨insert x s,?_⟩
    intro v hv
    simp only [mem_insert, not_or] at hv
    simp [boost,h v hv.2,hv.1]

lemma Legal.least (l : Legal N u) (hn : N ≤ M) (b : ∀ v, 0 ≤ w v)
    (st : ∀ v, chips M w v < degree v) : ∀ v, u v ≤ w v := by
  induction l with
  | zero => exact b
  | @fire u _ v h ih =>
    intro x
    by_cases e : x = v
    · subst x
      have neq : u v ≠ w v := fun he => (st v).not_ge (h.trans (chips_le hn ih v he))
      specialize ih v
      simp only [boost, mem_singleton, if_true]
      omega
    · simpa [boost,e] using ih x

lemma Pile.mono (p : Pile N u) (q : Pile M w) (hn : N ≤ M) :
    ∀ v, u v ≤ w v := p.legal.least hn q.legal.nn q.stable

lemma Pile.unique (p : Pile N u) (q : Pile N w) : u = w :=
  funext (fun v => (p.mono q le_rfl v).antisymm (q.mono p le_rfl v))

lemma Pile.smaller (q : Pile M w) (hn : N ≤ M) : ∃ u, Pile N u := by
  obtain ⟨s,hs⟩ := q.legal.support
  obtain ⟨u,l,h⟩ := maximal_under (Legal.zero (N := N)) w s hs (fun _ r v =>
    ⟨r.nn v, r.least hn q.legal.nn q.stable v⟩)
  refine ⟨u,l,?_⟩
  intro v
  by_contra! hv
  have e := h _ (l.fire v hv) (boost_ge u {v}) v
  simp [boost] at e

end Sphere
