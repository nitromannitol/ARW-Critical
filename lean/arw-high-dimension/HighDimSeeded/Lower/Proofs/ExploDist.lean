/-
Every accepted vertex at a site is within `2 H` of the first one.
-/
import HighDimSeeded.Lower.Proofs.Shared.ExploInv

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- Two vertices of one tree, the deeper one `b` leaving the path of `a` at most `H` above itself,
are within `2 H`. -/
private lemma dist_le (H : ℕ) (a b : Vtx) (hr : a.1 = b.1) (hl : a.2.length ≤ b.2.length)
    (hp : b.2.take (b.2.length - H) <+: a.2) : distg a b ≤ (2 * H : ℕ) := by
  set m := b.2.length - H with hm
  have hma : m ≤ a.2.length := by
    have h := hp.length_le
    rw [List.length_take] at h
    omega
  have htake : ∀ k ≤ m, a.2.take k <+: b.2 := by
    intro k hk
    have h1 : b.2.take m = a.2.take m := by
      have h := List.prefix_iff_eq_take.1 hp
      rwa [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)] at h
    have h2 : a.2.take k = b.2.take k := by
      have h := congrArg (List.take k) h1
      rw [List.take_take, List.take_take, Nat.min_eq_left hk] at h
      exact h.symm
    rw [h2]
    exact List.take_prefix _ _
  have hcount : m + 1
      ≤ ((List.range (a.2.length + 1)).filter fun k => decide (a.2.take k <+: b.2)).length := by
    have h1 : (List.range (m + 1)).filter (fun k => decide (a.2.take k <+: b.2))
        = List.range (m + 1) := by
      refine List.filter_eq_self.2 fun k hk => decide_eq_true (htake k ?_)
      rw [List.mem_range] at hk
      omega
    have h2 := ((List.range_sublist.2 (Nat.succ_le_succ hma)).filter
      fun k => decide (a.2.take k <+: b.2)).length_le
    rw [h1, List.length_range] at h2
    exact h2
  unfold distg
  rw [ite_eq_left hr]
  refine Nat.cast_le.2 ?_
  omega

theorem ExploDistStmt_holds : ExploDistStmt := by
  intro d n H κ α k x v w hv hw
  have I := exploInv_run κ H α k
  set E := exploRun κ H α k with hE
  unfold Exp.first at hv
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hv
  obtain ⟨hqx, l₁, l₂, hsplit, hfirst⟩ := List.find?_eq_some_iff_append.1 hq
  have hqx' : q.1 = x := of_decide_eq_true hqx
  rw [hsplit, List.mem_append, List.mem_cons] at hw
  rcases hw with hw | hw | hw
  · have h := hfirst _ hw
    simp at h
  · have e : w = q.2 := congrArg Prod.snd hw
    rw [e]
    refine dist_le H q.2 q.2 rfl le_rfl (List.take_prefix _ _)
  · have h1 := I.acc_len
    have h2 := I.acc_rule
    rw [hsplit, List.pairwise_append, List.pairwise_cons] at h1 h2
    have hr := h2.2.1.1 _ hw hqx'
    exact dist_le H q.2 w hr.1 (h1.2.1.1 _ hw hr.1) hr.2

end ArwHighDim.Seeded.Lower.LowerCut
