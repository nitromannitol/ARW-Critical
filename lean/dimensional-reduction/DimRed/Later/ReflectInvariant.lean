/-
Invariance of the odometer under the reflection of one coordinate.
-/
module

public import DimRed.Later.Pieces
public import DimRed.Support.Recursion

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem reflectInvariant_holds : ReflectInvariant := by
  intro d N s₀ i hs t
  set σ : Site d → Site d := fun p => Function.update p i (loCoord N + hiCoord N - p i) with hσ
  have hsame : ∀ p : Site d, σ p i = loCoord N + hiCoord N - p i := fun p => by
    simp [hσ]
  have hother : ∀ (p : Site d) (k : Fin d), k ≠ i → σ p k = p k := fun p k hk => by
    simp [hσ, hk]
  have hcube : ∀ p : Site d, inCube d N (σ p) ↔ inCube d N p := by
    intro p
    constructor
    · intro h k
      have := h k
      by_cases hk : k = i
      · subst hk; rw [hsame] at this; omega
      · rwa [hother p k hk] at this
    · intro h k
      have := h k
      by_cases hk : k = i
      · subst hk; rw [hsame]; omega
      · rwa [hother p k hk]
  have hadd : ∀ (p : Site d) (k : Fin d), k ≠ i →
      σ p + unit k = σ (p + unit k) ∧ σ p - unit k = σ (p - unit k) := by
    intro p k hk
    constructor <;> funext l <;> by_cases hl : l = i
    · subst hl; simp [hσ, unit, hk.symm]
    · simp [hσ, unit, hl]
    · subst hl; simp [hσ, unit, hk.symm]
    · simp [hσ, unit, hl]
  have hflip : ∀ p : Site d, σ p + unit i = σ (p - unit i) ∧ σ p - unit i = σ (p + unit i) := by
    intro p
    constructor <;> funext l <;> by_cases hl : l = i
    · subst hl; simp [hσ, unit]; ring
    · simp [hσ, unit, hl]
    · subst hl; simp [hσ, unit]; ring
    · simp [hσ, unit, hl]
  change ∀ p : Site d, odo d N s₀ t (σ p) = odo d N s₀ t p
  induction t with
  | zero => intro p; rfl
  | succ n ih =>
    intro p
    have hnb : nbrSum (odo d N s₀ n) (σ p) = nbrSum (odo d N s₀ n) p := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · subst hk
        rw [(hflip p).1, (hflip p).2, ih, ih, add_comm]
      · rw [(hadd p k hk).1, (hadd p k hk).2, ih, ih]
    have hsand : sandp d N s₀ n (σ p) = sandp d N s₀ n p := by
      simp only [sandp, lap, hnb, ih p]
      rw [show s₀ (σ p) = s₀ p from hs p]
    by_cases hp : inCube d N p
    · rw [odo_succ_eq d N s₀ n _ ((hcube p).2 hp), odo_succ_eq d N s₀ n _ hp, hsand, ih p]
    · rw [odo_eq_zero_outside d N s₀ (n + 1) _ (fun h => hp ((hcube p).1 h)),
        odo_eq_zero_outside d N s₀ (n + 1) _ hp]

end DimRed.Later
