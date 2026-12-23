/-
A least supersolution, seen on a set of sites, is the least supersolution of the restricted network with the
arrivals from outside added to the source.
-/
import ArwStacks.LeastSolves

open scoped Classical

namespace ArwStacks

universe u v

open Least

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [Fintype V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
private lemma restrict_head (S : Finset V) (i j : S) (a : A i.1) :
    (net.restrict S).head i a = some j ↔ net.head i.1 a = some j.1 := by
  change (net.head i.1 a).bind (fun k => if h : k ∈ S then some (⟨k, h⟩ : S) else none) = some j ↔ _
  constructor
  · intro e
    obtain ⟨k, hk, hkj⟩ := Option.bind_eq_some_iff.1 e
    by_cases hks : k ∈ S
    · rw [dite_eq_left hks, Option.some_inj] at hkj
      rw [hk, ← hkj]
    · rw [dite_eq_right hks] at hkj
      exact absurd hkj (by simp)
  · intro e
    rw [e, Option.bind_some, dite_eq_left j.2]

private lemma arr_split (S : Finset V) (e : Dirs A) (y : V → ℤ) (j : S) :
    net.arr e y j.1 = (net.restrict S).arr (fun i : S => e i.1) (fun i : S => y i.1) j +
      ∑ i ∈ Sᶜ, count (e i) {a | net.head i a = some j.1} (y i) := by
  unfold Net.arr
  rw [← Finset.sum_add_sum_compl S]
  congr 1
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : {a : A i.1 | (net.restrict S).head i a = some j}
      = {a : A i.1 | net.head i.1 a = some j.1} := by
    ext a
    exact restrict_head net S i j a
  exact (congrArg (fun s => count (e i.1) s (y i.1)) hs).symm

theorem LeastRestrict_holds : LeastRestrict net := by
  intro S ω t z hz
  have hdep : ∀ w : S → ℤ, ∀ y : V → ℤ, (∀ i : S, y i.1 = w i) →
      (fun i : S => dep ω.2 y i.1) = dep (restrictEnv S ω).2 w := by
    intro w y h
    funext i
    simp only [dep, bit, Pi.sub_apply, h]
    rfl
  constructor
  · intro j
    have h := hz.1 j.1
    rw [arr_split net S, hdep (fun i => z i.1) z fun _ => rfl] at h
    change t j.1 + _ + (net.restrict S).arr (fun i : S => ω.1 i.1) _ j ≤ z j.1
    omega
  · intro w hw j
    set y : V → ℤ := fun i => if h : i ∈ S then min (w ⟨i, h⟩) (z i) else z i with hy
    have hyz : y ≤ z := fun i => by
      simp only [hy]
      split_ifs with h
      · exact min_le_right _ _
      · exact le_rfl
    have hmem : net.Super ω t y := by
      intro k
      have hmono : t k + net.arr ω.1 (dep ω.2 y) k ≤ z k :=
        (add_le_add le_rfl (arr_mono net _ (Compare.dep_mono _ hyz) k)).trans (hz.1 k)
      by_cases hk : k ∈ S
      · have hyk : y k = min (w ⟨k, hk⟩) (z k) := by simp only [hy, dite_eq_left hk]
        rw [hyk]
        refine le_min ?_ hmono
        have h1 := hw ⟨k, hk⟩
        rw [arr_split net S ω.1 (dep ω.2 y) ⟨k, hk⟩,
          hdep (fun i => y i.1) y fun _ => rfl]
        have h2 : (net.restrict S).arr (fun i : S => ω.1 i.1)
              (dep (restrictEnv S ω).2 fun i => y i.1) ⟨k, hk⟩
            ≤ (net.restrict S).arr (fun i : S => ω.1 i.1) (dep (restrictEnv S ω).2 w) ⟨k, hk⟩ := by
          refine arr_mono _ _ (Compare.dep_mono _ fun i => ?_) _
          simp only [hy, dite_eq_left i.2]
          exact min_le_left _ _
        have h3 : ∑ i ∈ Sᶜ, count (ω.1 i) {a | net.head i a = some k} (dep ω.2 y i)
            = ∑ i ∈ Sᶜ, count (ω.1 i) {a | net.head i a = some k} (dep ω.2 z i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hiS : i ∉ S := Finset.mem_compl.1 hi
          have hyi : y i = z i := by simp only [hy, dite_eq_right hiS]
          simp only [dep, bit, Pi.sub_apply, hyi]
        rw [h3]
        change t k + _ + (net.restrict S).arr (fun i : S => ω.1 i.1)
          (dep (restrictEnv S ω).2 w) ⟨k, hk⟩ ≤ w ⟨k, hk⟩ at h1
        change (_ : ℤ) ≤ w ⟨k, hk⟩
        dsimp only at *
        omega
      · have hyk : y k = z k := by simp only [hy, dite_eq_right hk]
        rw [hyk]
        exact hmono
    have h := hz.2 hmem j.1
    refine h.trans ?_
    simp only [hy, dite_eq_left j.2]
    exact min_le_left _ _

end ArwStacks
