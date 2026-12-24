/-
The activated walk makes at most as many jumps from a site as the free walks with the same
directions use instructions there.
-/
import ArwPoint.PiecesA
import ArwPoint.Toppling

open ArwMonotonicity ArwDensity

namespace ArwPoint

theorem JumpsLeWalk_holds : JumpsLeWalk := by
  intro d _ lam Q h ins hinf x
  have key : ∀ l, Legal d Q (h, ins) l →
      (jumpsOut d (h, ins) x (l.count x) : ℕ∞) ≤ walkOdo d Q h ((arwModel d lam).arrow ins) x := by
    intro l hl
    obtain ⟨l', h1, h2, -⟩ := drop_sleeps Q h ins l hl
    rw [← h2 x]
    exact le_iSup₂_of_le l' h1 le_rfl
  have large : ∀ k : ℕ, (k : ℕ∞) < odoV d Q (h, ins) x →
      ∃ l, Legal d Q (h, ins) l ∧ k < l.count x := by
    intro k hk
    obtain ⟨l, hl⟩ := lt_iSup_iff.1 hk
    obtain ⟨hleg, hc⟩ := lt_iSup_iff.1 hl
    exact ⟨l, hleg, by exact_mod_cast hc⟩
  change (if odoV d Q (h, ins) x = ⊤ then ⊤
    else (jumpsOut d (h, ins) x (odoV d Q (h, ins) x).toNat : ℕ∞)) ≤ _
  split_ifs with htop
  · have hx : x ∈ Q := by
      by_contra hx
      rw [odoV_eq_zero_of_notMem (h, ins) hx] at htop
      exact ENat.zero_ne_top htop
    refine le_of_eq (ENat.eq_top_iff_forall_ge.2 fun N => ?_).symm
    obtain ⟨t, ht, hcard⟩ := (hinf x hx).exists_subset_card_eq N
    obtain ⟨l, hl, hc⟩ := large (t.sup id + 1) (by rw [htop]; exact ENat.natCast_lt_top _)
    refine le_trans (Nat.cast_le.2 ?_) (key l hl)
    rw [← hcard]
    refine Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ht hj⟩
    have : j ≤ t.sup id := Finset.le_sup (f := id) hj
    omega
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hn, ENat.toNat_natCast]
    cases n with
    | zero => simp [jumpsOut]
    | succ n =>
      obtain ⟨l, hl, hc⟩ := large n (by rw [← hn]; exact_mod_cast n.lt_succ_self)
      have hle : (l.count x : ℕ∞) ≤ odoV d Q (h, ins) x := le_iSup₂_of_le l hl le_rfl
      rw [← hn] at hle
      have : l.count x = n + 1 := le_antisymm (by exact_mod_cast hle) hc
      rw [← this]
      exact key l hl

end ArwPoint
