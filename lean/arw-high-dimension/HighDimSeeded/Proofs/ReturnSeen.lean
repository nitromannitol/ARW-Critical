/-
A return to the starting site is a live vertex of the tree at the starting position.

Along a legal list of topplings from a state with `v` held, every jump which the list uses at a
site is also used by the walk at that site. A particle which comes back to `v` then arrives along
a jump which the walk uses, and the child in the tree stands at the origin.
-/
import HighDimSeeded.Proofs.Shared.ReturnTree

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

open ReturnTree in
theorem ReturnSeenStmt_holds : ReturnSeenStmt := by
  intro _ d v η ξ ω' _ hη _ S hS
  obtain ⟨l, -, hleg, hend⟩ := hS
  have hL : Legal η ξ (v :: l) := hleg
  obtain ⟨K, hK⟩ := dominated v η ξ ω' hη (v :: l) hL
  have I := book η ξ (v :: l).toFinset (v :: l) (fun y hy => List.mem_toFinset.2 hy) hL
  obtain ⟨T, hT, hT0, hTs⟩ :=
    arrivals v η ξ ω' (v :: l).toFinset (used ξ (v :: l)) K hK v
  by_cases hne : T.Nonempty
  · obtain ⟨k, hk⟩ := hne
    obtain ⟨hkr, hkp⟩ := Finset.mem_filter.1 (hTs hk)
    obtain ⟨⟨y, l'⟩, hnode, hy⟩ := Option.map_eq_some_iff.1 hkp
    have hk0 : k ≠ 0 := fun h => hT0 (h ▸ hk)
    have hstep : (walkAfter false (envFrom η v ξ) ω' (k + 1)).node k = some (y, l') := by
      rw [← (walkAfter_stable false (envFrom η v ξ) ω' (Finset.mem_range.1 hkr)).1]
      exact hnode
    obtain ⟨h1, h2⟩ := WalkMatchStmt_holds d false (envFrom η v ξ) ω' k
    refine ⟨k, hk0, h1.2 (by rw [hstep]; rfl), ?_⟩
    rw [(h2 y l' hstep).1]
    exact hy.trans (sub_self v)
  · -- nothing arrives at `v`, so after its first toppling `v` cannot be active
    exfalso
    have harr : arr ξ (v :: l).toFinset (used ξ (v :: l)) v = 0 := by
      rw [← hT, Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.1 hne
    obtain ⟨n, hn, hn0⟩ : ∃ n, (runFrom η ξ (v :: l)).1 v = some n ∧ 0 < n := by
      cases h : (runFrom η ξ (v :: l)).1 v with
      | none => rw [h] at hend; exact absurd hend (by simp [actives])
      | some n => rw [h] at hend; exact ⟨n, rfl, by simpa [actives] using hend⟩
    have hm := I.mass v
    rw [hn, harr, hη.1] at hm
    change n + used ξ (v :: l) v = 1 at hm
    have hu : used ξ (v :: l) v = 0 := by omega
    have hc : (v :: l).count v = l.count v + 1 := List.count_cons_self
    have hs : Slept η ξ v ((v :: l).count v) := by
      refine Or.inr ⟨l.count v, hc, ?_⟩
      by_contra hk
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hk
      unfold used at hu
      rw [hc, jc_succ_some he] at hu
      omega
    have := (I.good v).2 hs n hn
    omega

end ArwHighDim.Seeded
