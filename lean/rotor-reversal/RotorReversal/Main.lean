import RotorReversal.Support.Passage
import RotorReversal.Support.NoRepeat

/-!
# Reversal for the boundary routing of a single walker

This file uses the definitions of Rotor.Routing and the elementary routing
lemmas from rotor-23. It does not change the definitions or any frozen files.

We include one complete turn at each sink, including internal edges of the
sink set. The resulting list of directed edges is balanced for a complete
routing. If the opposite routing starts on an avoided set, no legal prefix
of it can exceed the unused numbers of exits.
-/

open Finset

namespace Rotor
namespace Reversal

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Number of departures, with a full turn added at every seed. -/
private noncomputable def sent (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V)
    (p : List V) (v : V) : ℕ :=
  (if v ∈ S then G.degree v else 0) + p.count v

open Classical in
private noncomputable def fromSeed (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (S.filter (fun x => G.Adj x v)).card

private noncomputable def received (π : Mechanism G) (ρ : Config G)
    (S : Finset V) (p : List V) (v : V) : ℕ :=
  fromSeed G S v + arrivals π S (boundaryInit S ρ) p v

private theorem list_mass (U : Finset V) (p : List V)
    (hp : ∀ v ∈ p, v ∈ U) : (∑ v ∈ U, p.count v) = p.length := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have hx : x ∈ U := hp x (by simp)
    have hp' : ∀ v ∈ p, v ∈ U := fun v hv => hp v (List.mem_cons_of_mem x hv)
    have hc : ∀ v : V, (x :: p).count v = p.count v + if v = x then 1 else 0 := by
      intro v
      by_cases h : v = x
      · subst v
        simp
      · rw [List.count_cons_of_ne (Ne.symm h), if_neg h, Nat.add_zero]
    simp only [hc, Finset.sum_add_distrib, ih hp', List.length_cons]
    simp [hx]

private theorem seed_mass (S U : Finset V)
    (hs : ∀ x ∈ S, G.neighborFinset x ⊆ U) :
    (∑ v ∈ U, fromSeed G S v) = ∑ x ∈ S, G.degree x := by
  classical
  have h1 : ∀ v : V, fromSeed G S v = ∑ x ∈ S, if G.Adj x v then 1 else 0 := by
    intro v
    rw [← Finset.sum_filter]
    simp [fromSeed]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have h2 : U.filter (fun v => G.Adj x v) = G.neighborFinset x := by
    ext v
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨hs x hx ((G.mem_neighborFinset x v).mpr h), h⟩⟩
  rw [← Finset.sum_filter, h2]
  simp [SimpleGraph.card_neighborFinset_eq_degree]

private theorem mass_eq (π : Mechanism G) (ρ : Config G) (S : Finset V)
    (p : List V) (x : V) :
    ∃ U : Finset V, x ∈ U ∧
      (∑ v ∈ U, received π ρ S p v) = ∑ v ∈ U, sent G S p v := by
  classical
  let t := traversed π S (boundaryInit S ρ) p
  let a := t.map Prod.snd
  let U := insert x (S ∪ (S.biUnion (fun w => G.neighborFinset w)) ∪ p.toFinset ∪ a.toFinset)
  have hs : S ⊆ U := by
    intro v hv
    simp [U, hv]
  have hp : ∀ v ∈ p, v ∈ U := by
    intro v hv
    simp [U, hv]
  have ha : ∀ v ∈ a, v ∈ U := by
    intro v hv
    simp [U, hv]
  have hn : ∀ v ∈ S, G.neighborFinset v ⊆ U := by
    intro v hv w hw
    have hw' : w ∈ S.biUnion (fun w => G.neighborFinset w) := Finset.mem_biUnion.mpr ⟨v, hv, hw⟩
    simp only [U, Finset.mem_insert, Finset.mem_union, hw', or_true, true_or]
  have hf : U.filter (fun v => v ∈ S) = S := by
    ext v
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hs h, h⟩⟩
  have harr : ∀ v, arrivals π S (boundaryInit S ρ) p v = a.count v := by
    intro v
    dsimp [a, t]
    rw [List.count_eq_countP, List.countP_map] <;> rfl
  have hal : a.length = p.length := by simp [a, t, length_traversed]
  refine ⟨U, Finset.mem_insert_self _ _, ?_⟩
  simp only [received, sent, harr, Finset.sum_add_distrib]
  rw [seed_mass S U hn, list_mass U a ha, hal, list_mass U p hp,
      ← Finset.sum_filter, hf]

/-- A uniform bound on incoming edges for any list of distinct traversals
from outside the seed. -/
private theorem incoming_le (S : Finset V) (l : List (V × V))
    (hn : l.Nodup) (ha : ∀ e ∈ l, G.Adj e.1 e.2)
    (hs : ∀ e ∈ l, e.1 ∉ S) (v : V) :
    fromSeed G S v + l.countP (fun e => decide (e.2 = v)) ≤ G.degree v := by
  classical
  have hh := countP_head_le (G := G) S l hn v ha hs
  rw [degree_eq_card_add (G := G) S v]
  exact Nat.add_le_add_left hh _

private theorem received_le (π : Mechanism G) (ρ : Config G) (S : Finset V)
    (p : List V) (hl : IsLegal π S (boundaryInit S ρ) p) (v : V) :
    received π ρ S p v ≤ G.degree v := by
  refine incoming_le S _ (traversed_nodup π S ρ p hl)
    (adj_of_mem_traversed π S _ p) ?_ v
  intro e he
  exact IsLegal.not_mem_sink π S _ p hl e.1 (fst_mem_of_mem_traversed π S _ p e he)

private theorem off_seed (π : Mechanism G) (ρ : Config G) (S : Finset V)
    (p : List V) (hl : IsLegal π S (boundaryInit S ρ) p) (v : V) (hv : v ∉ S) :
    received π ρ S p v = sent G S p v + (run π S (boundaryInit S ρ) p).σ v := by
  classical
  have h := run_σ_eq π S (boundaryInit S ρ) p v hv hl
  have hi : (boundaryInit S ρ).σ v = fromSeed G S v := by
    simp [boundaryInit, hv, fromSeed]
  rw [hi] at h
  unfold received sent
  rw [if_neg hv]
  omega

/-- Conservation at every site, including the seed vertices. -/
private theorem balanced (π : Mechanism G) (ρ : Config G) (S : Finset V)
    (p : List V) (hc : IsComplete π S (boundaryInit S ρ) p) (x : V) :
    received π ρ S p x = sent G S p x := by
  have hle : ∀ v, received π ρ S p v ≤ sent G S p v := by
    intro v
    by_cases hv : v ∈ S
    · have h := received_le π ρ S p hc.1 v
      unfold sent
      rw [if_pos hv]
      omega
    · rw [off_seed π ρ S p hc.1 v hv, hc.2 v hv, Nat.add_zero]
  refine le_antisymm (hle x) (le_of_not_gt ?_)
  intro hlt
  obtain ⟨U, hx, heq⟩ := mass_eq π ρ S p x
  have hsum : (∑ v ∈ U, received π ρ S p v) < ∑ v ∈ U, sent G S p v :=
    Finset.sum_lt_sum (fun v _ => hle v) ⟨x, hx, hlt⟩
  exact (ne_of_lt hsum) heq

/-- Disjoint initial segments of two lists read in opposite orders. -/
def Opposite (π : Mechanism G) (ρ : Config G) (κ : Mechanism G)
    (σ : Config G) : Prop :=
  ∀ (v : V) (i j : ℕ), 0 < i → 0 < j → i + j ≤ G.degree v →
    ((π.next v) ^ i) (ρ v) ≠ ((κ.next v) ^ j) (σ v)

theorem Opposite.symm {π : Mechanism G} {ρ : Config G} {κ : Mechanism G} {σ : Config G}
    (h : Opposite π ρ κ σ) : Opposite κ σ π ρ := by
  intro v i j hi hj hij
  exact (h v j i hj hi (by omega)).symm

/-- Reverse the cyclic order. -/
def backward (π : Mechanism G) : Mechanism G where
  next v := (π.next v)⁻¹
  cyclic v a b := by
    obtain ⟨k, hk⟩ := π.cyclic v b a
    refine ⟨k, ?_⟩
    rw [← hk, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel] <;> rfl
  nonempty := π.nonempty

/-- The reversed list must start with the original last exit. -/
def backStart (π : Mechanism G) (ρ : Config G) : Config G :=
  fun v => π.next v (ρ v)

theorem opposite_backward (π : Mechanism G) (ρ : Config G) :
    Opposite π ρ (backward π) (backStart π ρ) := by
  intro v i j hi hj hij heq
  change ((π.next v) ^ i) (ρ v) = (((π.next v)⁻¹) ^ j) (π.next v (ρ v)) at heq
  have hp : ((π.next v) ^ 1) (ρ v) = ((π.next v) ^ (j + i)) (ρ v) := by
    rw [pow_one, pow_add, Equiv.Perm.mul_apply, heq, inv_pow,
      ← Equiv.Perm.mul_apply, mul_inv_cancel] <;> rfl
  have := Mechanism.card_le_of_pow_eq π v (ρ v) 1 (j + i) (by omega) hp
  omega

section Routing

variable {π κ : Mechanism G} {ρ σ : Config G} {S T : Finset V} {p q : List V}

/-- Actuated vertices cannot be seeds of the opposite process if
the two counts together fit in one turn. -/
private theorem avoids_seed
    (h : ∀ v, sent G S p v + sent G T q v ≤ G.degree v) (v : V) (hv : v ∈ p) :
    v ∉ T := by
  intro hvT
  have he := h v
  have hp := List.count_pos_iff.mpr hv
  unfold sent at he
  rw [if_pos hvT] at he
  omega

private theorem no_collision (ho : Opposite π ρ κ σ)
    (h : ∀ v, sent G S p v + sent G T q v ≤ G.degree v)
    (e : V × V) (he : e ∈ traversed π S (boundaryInit S ρ) p)
    (he' : e ∈ traversed κ T (boundaryInit T σ) q) : False := by
  obtain ⟨p₁, p₂, hp, hp'⟩ :=
    exists_split_of_mem_traversed π S (boundaryInit S ρ) p e he
  obtain ⟨q₁, q₂, hq, hq'⟩ :=
    exists_split_of_mem_traversed κ T (boundaryInit T σ) q e he'
  have hh := h e.1
  unfold sent at hh
  rw [hp, hq, List.count_append, List.count_append, List.count_cons_self,
      List.count_cons_self] at hh
  apply ho e.1 (p₁.count e.1 + 1) (q₁.count e.1 + 1)
    (Nat.succ_pos _) (Nat.succ_pos _) (by omega)
  exact Subtype.ext (hp'.symm.trans hq')

private theorem fromSeed_union (G : SimpleGraph V) (hd : Disjoint S T) (v : V) :
    fromSeed G (S ∪ T) v = fromSeed G S v + fromSeed G T v := by
  classical
  unfold fromSeed
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro w hw hw'
  exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw').1

private theorem mixed_le (ho : Opposite π ρ κ σ)
    (hp : IsLegal π S (boundaryInit S ρ) p)
    (hq : IsLegal κ T (boundaryInit T σ) q)
    (hd : Disjoint S T)
    (h : ∀ v, sent G S p v + sent G T q v ≤ G.degree v) (v : V) :
    received π ρ S p v + received κ σ T q v ≤ G.degree v := by
  let l := traversed π S (boundaryInit S ρ) p
  let r := traversed κ T (boundaryInit T σ) q
  have hn : (l ++ r).Nodup := by
    rw [List.nodup_append]
    refine ⟨traversed_nodup π S ρ p hp, traversed_nodup κ T σ q hq, ?_⟩
    intro e he b hb heq
    subst b
    exact no_collision ho h e he hb
  have hadj : ∀ e ∈ l ++ r, G.Adj e.1 e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact adj_of_mem_traversed π S _ p e he
    · exact adj_of_mem_traversed κ T _ q e he
  have hs : ∀ e ∈ l ++ r, e.1 ∉ S ∪ T := by
    intro e he hem
    rcases List.mem_append.mp he with he | he
    · have hm := fst_mem_of_mem_traversed π S _ p e he
      exact (Finset.mem_union.mp hem).elim
        (IsLegal.not_mem_sink π S _ p hp _ hm) (avoids_seed h _ hm)
    · have hm := fst_mem_of_mem_traversed κ T _ q e he
      have h' : ∀ x, sent G T q x + sent G S p x ≤ G.degree x := by
        intro x
        rw [add_comm]
        exact h x
      exact (Finset.mem_union.mp hem).elim
        (avoids_seed h' _ hm) (IsLegal.not_mem_sink κ T _ q hq _ hm)
  have hsum := incoming_le (S ∪ T) (l ++ r) hn hadj hs v
  rw [fromSeed_union G hd, List.countP_append] at hsum
  change fromSeed G S v + l.countP (fun e => decide (e.2 = v)) +
    (fromSeed G T v + r.countP (fun e => decide (e.2 = v))) ≤ G.degree v
  omega

/-- Least action against the complementary turn. The reverse routing
can be an arbitrary legal prefix. -/
private theorem complement (ho : Opposite π ρ κ σ)
    (hp : IsComplete π S (boundaryInit S ρ) p)
    (hq : IsLegal κ T (boundaryInit T σ) q)
    (hd : Disjoint (S ∪ p.toFinset) T) :
    ∀ v, sent G S p v + sent G T q v ≤ G.degree v := by
  have hd' : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact Finset.disjoint_left.mp hd (Finset.mem_union.mpr (Or.inl hw)) hw'
  induction q using List.reverseRecOn with
  | nil =>
    intro v
    by_cases hv : v ∈ T
    · have hn : v ∈ S ∪ p.toFinset → v ∈ T → False := fun a b => Finset.disjoint_left.mp hd a b
      have h1 : v ∉ S := fun h => hn (Finset.mem_union.mpr (Or.inl h)) hv
      have h2 : v ∉ p := fun h =>
        hn (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr h))) hv
      simp [sent, hv, h1, List.count_eq_zero_of_not_mem h2]
    · have hle := received_le π ρ S p hp.1 v
      rw [balanced π ρ S p hp v] at hle
      simpa [sent, hv] using hle
  | append_singleton l u ih =>
    obtain ⟨hl, hu⟩ := (isLegal_append κ T (boundaryInit T σ) l [u]).mp hq
    rw [isLegal_cons] at hu
    have hl' := ih hl
    intro v
    by_cases he : u = v
    · subst v
      have hut : u ∉ T := hu.1
      have hpos : 0 < (run κ T (boundaryInit T σ) l).σ u := hu.2.1
      have hinc := mixed_le ho hp.1 hl hd' hl' u
      rw [balanced π ρ S p hp u, off_seed κ σ T l hl u hut] at hinc
      have hstep : sent G T (l ++ [u]) u = sent G T l u + 1 := by
        simp [sent, List.count_append, Nat.add_assoc]
      rw [hstep]
      omega
    · have hstep : sent G T (l ++ [u]) v = sent G T l v := by
        simp [sent, List.count_append, he, Ne.symm he]
      rw [hstep]
      exact hl' v

private theorem reverse_avoidance (ho : Opposite π ρ κ σ)
    (hp : Terminates π S ρ) (hq : Terminates κ T σ)
    (hd : Disjoint (Φ π ρ S) T) : Disjoint S (Φ κ σ T) := by
  rw [Φ_of_terminates π ρ S hp] at hd
  rw [Φ_of_terminates κ σ T hq]
  have h := complement ho (Classical.choose_spec hp) (Classical.choose_spec hq).1 hd
  have h' : ∀ v, sent G T (Classical.choose hq) v +
      sent G S (Classical.choose hp) v ≤ G.degree v := by
    intro v
    rw [add_comm]
    exact h v
  rw [Finset.disjoint_left]
  intro v hv hw
  rcases Finset.mem_union.mp hw with hT | hqv
  · exact Finset.disjoint_left.mp hd (Finset.mem_union.mpr (Or.inl hv)) hT
  · exact avoids_seed h' v (List.mem_toFinset.mp hqv) hv

/-- One-round reversal, with no assumption about other seeds. -/
theorem one_round (ho : Opposite π ρ κ σ)
    (hp : Terminates π S ρ) (hq : Terminates κ T σ) :
    Disjoint (Φ π ρ S) T ↔ Disjoint S (Φ κ σ T) := by
  refine ⟨reverse_avoidance ho hp hq, ?_⟩
  intro hd
  exact (reverse_avoidance ho.symm hq hp hd.symm).symm

/-- Reversal of the entire finite-seed evolution. -/
theorem iterate (ho : Opposite π ρ κ σ)
    (hp : AllTerminate π ρ) (hq : AllTerminate κ σ)
    (hS : S.Nonempty) (hT : T.Nonempty) (n : ℕ) :
    Disjoint ((Φ π ρ)^[n] S) T ↔ Disjoint S ((Φ κ σ)^[n] T) := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply (Φ κ σ)]
    rw [one_round ho (hp _ (nonempty_Φ_iterate π ρ S hS n)) (hq _ hT)]
    apply ih
    exact hT.mono (subset_Φ κ σ T)

theorem reach_iff (ho : Opposite π ρ κ σ)
    (hp : AllTerminate π ρ) (hq : AllTerminate κ σ) (x y : V) (n : ℕ) :
    y ∈ (Φ π ρ)^[n] {x} ↔ x ∈ (Φ κ σ)^[n] {y} := by
  have h := iterate ho hp hq (Finset.singleton_nonempty x) (Finset.singleton_nonempty y) n
  simpa only [Finset.disjoint_singleton_right, Finset.disjoint_singleton_left,
    not_not] using not_congr h

theorem union_property (ho : Opposite π ρ κ σ)
    (hp : AllTerminate π ρ) (hq : AllTerminate κ σ)
    (hS : S.Nonempty) (y : V) (n : ℕ) :
    y ∈ (Φ π ρ)^[n] S ↔ ∃ x ∈ S, y ∈ (Φ π ρ)^[n] {x} := by
  have h := iterate ho hp hq hS (Finset.singleton_nonempty y) n
  constructor
  · intro hy
    by_contra hn
    have hd : Disjoint S ((Φ κ σ)^[n] {y}) := by
      rw [Finset.disjoint_left]
      intro x hx hxy
      exact hn ⟨x, hx, (reach_iff ho hp hq x y n).mpr hxy⟩
    exact (Finset.disjoint_singleton_right.mp (h.mpr hd)) hy
  · rintro ⟨x, hx, hxy⟩
    by_contra hn
    have hd := h.mp (Finset.disjoint_singleton_right.mpr hn)
    exact Finset.disjoint_left.mp hd hx ((reach_iff ho hp hq x y n).mp hxy)

/-- Passage between points is transposed, for the actual definition of τ. -/
theorem passage (ho : Opposite π ρ κ σ)
    (hp : AllTerminate π ρ) (hq : AllTerminate κ σ) (x y : V) :
    τ π ρ x y = τ κ σ y x := by
  rw [τ_of_allTerminate π ρ hp, τ_of_allTerminate κ σ hq]
  have h : {n : ℕ | y ∈ (Φ π ρ)^[n] {x}} =
      {n : ℕ | x ∈ (Φ κ σ)^[n] {y}} := by
    ext n
    exact reach_iff ho hp hq x y n
  rw [h]

/-- The opposite lists are constructed, not supplied by an extra ordering axiom. -/
theorem passage_backward (π : Mechanism G) (ρ : Config G)
    (hp : AllTerminate π ρ) (hq : AllTerminate (backward π) (backStart π ρ))
    (x y : V) :
    τ π ρ x y = τ (backward π) (backStart π ρ) y x :=
  passage (opposite_backward π ρ) hp hq x y

end Routing
end Reversal
end Rotor
