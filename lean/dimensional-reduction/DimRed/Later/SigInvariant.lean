/-
The final configuration of the point source has the symmetries of the square.
-/
module

public import DimRed.Later.PointBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem sigInvariant_holds : SourceMonotone → SigInvariant := by
  intro hS n x y σ h
  have hpv : ∀ a b a' b' : ℤ, |a| = |a'| → |b| = |b'| → pv n ![a, b] = pv n ![a', b'] := by
    intro a b a' b' ha hb
    refine le_antisymm (hS n _ _ _ 1 fun i => ?_) (hS n _ _ _ 1 fun i => ?_) <;>
      fin_cases i <;> simp [ha, hb]
  have hswap : ∀ a b : ℤ, pv n ![b, a] = pv n ![a, b] := by
    intro a b
    refine le_antisymm (hS n _ _ _ (Equiv.swap 0 1) fun i => ?_)
      (hS n _ _ _ (Equiv.swap 0 1) fun i => ?_) <;>
      fin_cases i <;> simp
  have habs : ∀ a b : ℤ, sig 2 n ![a, b] = sig 2 n ![|a|, |b|] := by
    intro a b
    have key : ∀ a b : ℤ, sig 2 n ![-a, b] = sig 2 n ![a, b] ∧ sig 2 n ![a, -b] = sig 2 n ![a, b] := by
      intro a b
      have hsrc : ∀ a b a' b' : ℤ, |a| = |a'| → |b| = |b'| →
          source 2 n ![a, b] = source 2 n ![a', b'] := by
        intro a b a' b' ha hb
        have h0 : ∀ a b : ℤ, (![a, b] : Site 2) = 0 ↔ |a| = 0 ∧ |b| = 0 := by
          intro a b
          rw [abs_eq_zero, abs_eq_zero]
          constructor
          · intro h
            exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
          · rintro ⟨rfl, rfl⟩
            funext i
            fin_cases i <;> rfl
        rw [point_source, point_source]
        unfold Sandpile.dirac
        simp only [h0, ha, hb]
      have hn : ∀ z : ℤ, |(-z) + 1| = |z - 1| ∧ |(-z) - 1| = |z + 1| := by
        intro z
        constructor
        · rw [← abs_neg (z - 1)]; congr 1; ring
        · rw [← abs_neg (z + 1)]; congr 1; ring
      constructor
      · rw [point_sig, point_sig, point_lap, point_lap, hsrc (-a) b a b (abs_neg a) rfl,
          hpv (-a + 1) b (a - 1) b (hn a).1 rfl, hpv (-a - 1) b (a + 1) b (hn a).2 rfl,
          hpv (-a) (b + 1) a (b + 1) (abs_neg a) rfl, hpv (-a) (b - 1) a (b - 1) (abs_neg a) rfl,
          hpv (-a) b a b (abs_neg a) rfl]
        ring
      · rw [point_sig, point_sig, point_lap, point_lap, hsrc a (-b) a b rfl (abs_neg b),
          hpv a (-b + 1) a (b - 1) rfl (hn b).1, hpv a (-b - 1) a (b + 1) rfl (hn b).2,
          hpv (a + 1) (-b) (a + 1) b rfl (abs_neg b), hpv (a - 1) (-b) (a - 1) b rfl (abs_neg b),
          hpv a (-b) a b rfl (abs_neg b)]
        ring
    have h1 : ∀ b : ℤ, sig 2 n ![|a|, b] = sig 2 n ![a, b] := by
      intro b
      rcases abs_choice a with h | h <;> rw [h]
      exact (key a b).1
    have h2 : sig 2 n ![|a|, |b|] = sig 2 n ![|a|, b] := by
      rcases abs_choice b with h | h <;> rw [h]
      exact (key |a| b).2
    rw [h2, h1]
  have hsw : ∀ a b : ℤ, sig 2 n ![b, a] = sig 2 n ![a, b] := by
    intro a b
    have hsrc : source 2 n ![b, a] = source 2 n ![a, b] := by
      have h0 : (![b, a] : Site 2) = 0 ↔ (![a, b] : Site 2) = 0 := by
        constructor <;> intro h <;> funext i <;> have h0 := congrFun h 0 <;>
          have h1 := congrFun h 1 <;> fin_cases i <;> simp_all
      rw [point_source, point_source]
      unfold Sandpile.dirac
      simp only [h0]
    rw [point_sig, point_sig, point_lap, point_lap, hsrc, hswap a (b + 1), hswap a (b - 1),
      hswap (a + 1) b, hswap (a - 1) b, hswap a b]
    ring
  have h0 := h 0
  have h1 := h 1
  have hinj : σ 0 ≠ σ 1 := fun h => by
    have := σ.injective h
    exact absurd this (by decide)
  rw [point_eta x, point_eta y, habs (x 0), habs (y 0)]
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
  rcases two (σ 0) with e0 | e0 <;> rcases two (σ 1) with e1 | e1
  · exact absurd (e0.trans e1.symm) hinj
  · rw [e0] at h0
    rw [e1] at h1
    rw [h0, h1]
  · rw [e0] at h0
    rw [e1] at h1
    rw [h0, h1, hsw]
  · exact absurd (e0.trans e1.symm) hinj

end DimRed.Later
