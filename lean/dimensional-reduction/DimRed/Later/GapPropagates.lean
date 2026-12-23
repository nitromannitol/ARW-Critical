/-
A gap between `u(s, 0)` and `u(s, 1)` at one `s` spreads to all of `[a, J]`.
-/
module

public import DimRed.Later.PointBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem gapPropagates_holds : RadFacts → SourceMonotone → GapPropagates := by
  intro hR hS n S a _ hA ha haS hF s0 hs0 hne
  set J := S / 2 with hJ
  have hJS : J ≤ S := Nat.div_le_self _ _
  set gap : ℕ → Prop := fun s => pu n s 0 = pu n s 1 + 1 with hgapdef
  have hg0 : ¬ gap 0 := by
    simp only [hgapdef, Nat.cast_zero, point_pu_zero hR]
    omega
  have hdown : ∀ s : ℕ, s ≤ S → pu n s 0 = pu n s 1 + 1
      ∨ pu n s 0 = pu n s 1 := by
    intro s hs
    have h1 := point_pu_one_le hS n s
    have h2 := point_asc hA hs (Nat.zero_le 1)
    simp only [Nat.cast_zero, Nat.cast_one, point_tri_zero, point_tri_one] at h2
    omega
  -- a neighbour with `V(b) = A`, `b ≥ 1`, has a gap
  have hpass : ∀ t b : ℕ, t ≤ S → 1 ≤ b → pu n t b + tri b ≤ pu n t 0 → gap t := by
    intro t b ht hb h
    have h1 := point_asc hA ht hb
    have h2 := point_asc hA ht (Nat.zero_le 1)
    simp only [Nat.cast_zero, Nat.cast_one, point_tri_zero, point_tri_one] at h1 h2
    simp only [hgapdef]
    omega
  have hstep : ∀ k : ℕ, k + 1 < J → gap (k + 1) →
      (k + 1 ≠ a → gap k ∧ gap (k + 2)) ∧ (gap k ∨ gap (k + 2)) := by
    intro k hk hg
    have hkS : k + 1 < S := by omega
    obtain ⟨b, hb, hb1⟩ := point_contact hR hS hA (Nat.succ_pos k) hkS
    have hb1 := hb1 hg
    have c1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    have c2 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [c1, c2] at hb
    have hl := point_asc hA (s := k) (by omega) (Nat.zero_le b)
    have hr := point_asc hA (s := k + 2) (by omega) (Nat.zero_le b)
    simp only [Nat.cast_zero, point_tri_zero, add_zero] at hl hr
    have F0 := hF k (by omega)
    have F1 := hF (k + 1) (by omega)
    have F2 := hF (k + 2) (by omega)
    have t1 := point_tri_succ (k : ℤ)
    have t2 := point_tri_succ ((k : ℤ) + 1)
    have d1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    have d2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 1 + 1 := by push_cast; ring
    rw [d1] at F1 hb
    rw [d2] at F2 hb hr
    have gl : pu n k b + tri b ≤ pu n k 0 → gap k := hpass k b (by omega) hb1
    have gr : pu n ((k + 2 : ℕ) : ℤ) b + tri b ≤ pu n ((k + 2 : ℕ) : ℤ) 0 → gap (k + 2) :=
      hpass (k + 2) b (by omega) hb1
    rw [d2] at gr
    constructor
    · intro hne
      exact ⟨gl (by omega), gr (by omega)⟩
    · by_cases h : pu n k b + tri b ≤ pu n k 0
      · exact Or.inl (gl h)
      · exact Or.inr (gr (by omega))
  have hlow : ∀ s : ℕ, s < a → s < J → ¬ gap s := by
    intro s
    induction s with
    | zero => intro _ _; exact hg0
    | succ s ih =>
      intro hsa hsJ hg
      exact ih (by omega) (by omega) ((hstep s hsJ hg).1 (by omega)).1
  have hgs0 : gap s0 := by
    rcases hdown s0 (by omega) with h | h
    · exact h
    · exact absurd h hne
  have has0 : a ≤ s0 := by
    by_contra h
    exact hlow s0 (by omega) hs0 hgs0
  have htoa : ∀ s : ℕ, a ≤ s → s < J → gap s → gap a := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun _ h => h
    | succ s hs ih =>
      intro hsJ hg
      exact ih (by omega) ((hstep s hsJ hg).1 (by omega)).1
  have hga : gap a := htoa s0 has0 hs0 hgs0
  have haJ : a < J := by omega
  have hga1 : gap (a + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rcases (hstep k haJ hga).2 with h | h
    · exact absurd h (hlow k (by omega) (by omega))
    · exact h
  have hup : ∀ s : ℕ, a + 1 ≤ s → s ≤ J → gap s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun _ => hga1
    | succ s hs ih =>
      intro hsJ
      have hg := ih (by omega)
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
      exact ((hstep k (by omega) hg).1 (by omega)).2
  refine ⟨has0, fun s hs hsJ => ?_⟩
  rcases eq_or_lt_of_le hs with rfl | h
  · exact hga
  · exact hup s h hsJ

end DimRed.Later
