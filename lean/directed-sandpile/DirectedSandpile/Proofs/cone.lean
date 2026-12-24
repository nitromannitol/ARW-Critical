/-
Example critical: the cone of steps.  With `g` the staircase of steps down from `step_down`
(started at `39`) and `h` the staircase of steps up from `step_up` (started at `0`), the
solution is `b + min g 0 + min h 0`.  The bounds on the positions keep the steps down to the
right of `3` and the steps up to the left of `-4`, so that near every point only one of the
two staircases is not constant.
-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.StepProfiles

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

private theorem cone_eta (Y z : Pt 1) : 0 ≤ shift Y eta0 z ∧ shift Y eta0 z ≤ 2 := by
  simp only [shift, eta0]
  split_ifs <;> norm_num

/-- `T` in one dimension, for a function of the time and of the coordinate. -/
private theorem cone_T (F : ℤ → ℤ → ℤ) (z : Pt 1) :
    T (fun w : Pt 1 => F w.1 (w.2 0)) z =
      -3 * F z.1 (z.2 0) + F (z.1 - 1) (z.2 0) +
        (F (z.1 - 1) (z.2 0 + 1) + F (z.1 - 1) (z.2 0 - 1)) := by
  simp only [T, nbr, Fin.sum_univ_one, unit, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
  norm_num

/-- The ceiling of the staircases, as an integer division. -/
private theorem cone_ceil (a c : ℤ) : ⌈((a : ℝ) - c) / 40⌉ = (a - c + 39) / 40 := by
  rw [Int.ceil_eq_iff]
  have h1 : 40 * ((a - c + 39) / 40) - 40 < a - c := by omega
  have h2 : a - c ≤ 40 * ((a - c + 39) / 40) := by omega
  have h1' : (40 : ℝ) * ((a - c + 39) / 40 : ℤ) - 40 < (a : ℝ) - c := by exact_mod_cast h1
  have h2' : (a : ℝ) - c ≤ 40 * ((a - c + 39) / 40 : ℤ) := by exact_mod_cast h2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_le_iff₀ (by norm_num)]
    linarith

/-- The cone of steps. -/
theorem cone (Y : Pt 1) (t1 b : ℤ) (ht1 : 0 ≤ t1) :
    ∃ u : Pt 1 → ℤ, (∀ x : Site 1, u (t1, x) = b - |x 0| / 40) ∧
      (∀ z : Pt 1, t1 < z.1 → 0 ≤ T u z + shift Y eta0 z ∧ T u z + shift Y eta0 z ≤ 2) ∧
      ∀ z : Pt 1, t1 ≤ z.1 → (b : ℝ) - |(z.2 0 : ℝ)| / 40 - 1 ≤ u z := by
  obtain ⟨D, hD0, hDb, hDsol⟩ := DirectedSandpile.step_down Y t1 39 ht1
  obtain ⟨E, hE0, hEb, hEsol⟩ := DirectedSandpile.step_up Y t1 0 ht1
  set G : ℤ → ℤ → ℤ := fun t x => -((x - D t + 39) / 40) with hG
  set H : ℤ → ℤ → ℤ := fun t x => (x - E t + 39) / 40 with hH
  set F : ℤ → ℤ → ℤ := fun t x => b + min (G t x) 0 + min (H t x) 0 with hF
  have hg : ∀ z : Pt 1, t1 < z.1 →
      0 ≤ T (fun w : Pt 1 => G w.1 (w.2 0)) z + shift Y eta0 z ∧
        T (fun w : Pt 1 => G w.1 (w.2 0)) z + shift Y eta0 z ≤ 2 :=
    hDsol _ fun z => by simp only [hG, cone_ceil]
  have hh : ∀ z : Pt 1, t1 < z.1 →
      0 ≤ T (fun w : Pt 1 => H w.1 (w.2 0)) z + shift Y eta0 z ∧
        T (fun w : Pt 1 => H w.1 (w.2 0)) z + shift Y eta0 z ≤ 2 :=
    hEsol _ fun z => by simp only [hH, cone_ceil]
  have hDlow : ∀ t, t1 ≤ t → 3 ≤ D t := by
    intro t ht
    have := (hDb t t1 le_rfl ht).1
    omega
  have hEup : ∀ t, t1 ≤ t → E t ≤ 36 := by
    intro t ht
    have := (hEb t t1 le_rfl ht).1
    omega
  -- in one step a position moves by at most five
  have hDstep : ∀ t, t1 < t → D (t - 1) - 5 ≤ D t ∧ D t ≤ D (t - 1) + 5 := by
    intro t ht
    have key : ∀ a : ℤ, (a = D (t - 1) - 5 ∨ a = D (t - 1) + 5) → G t a = G (t - 1) a := by
      intro a ha
      have h1 := hg (t, fun _ => a) ht
      have h2 := cone_eta Y (t, fun _ => a)
      rw [cone_T] at h1
      simp only [hG] at h1 ⊢
      omega
    have k1 := key _ (Or.inl rfl)
    have k2 := key _ (Or.inr rfl)
    simp only [hG] at k1 k2
    omega
  have hEstep : ∀ t, t1 < t → E (t - 1) - 5 ≤ E t ∧ E t ≤ E (t - 1) + 5 := by
    intro t ht
    have key : ∀ a : ℤ, (a = E (t - 1) - 5 ∨ a = E (t - 1) + 5) → H t a = H (t - 1) a := by
      intro a ha
      have h1 := hh (t, fun _ => a) ht
      have h2 := cone_eta Y (t, fun _ => a)
      rw [cone_T] at h1
      simp only [hH] at h1 ⊢
      omega
    have k1 := key _ (Or.inl rfl)
    have k2 := key _ (Or.inr rfl)
    simp only [hH] at k1 k2
    omega
  refine ⟨fun w => F w.1 (w.2 0), ?_, ?_, ?_⟩
  · intro x
    show F t1 (x 0) = b - |x 0| / 40
    simp only [hF, hG, hH, hD0, hE0]
    rcases abs_cases (x 0) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega
  · intro z hz
    have hη := cone_eta Y z
    have ht' : t1 ≤ z.1 - 1 := by omega
    have d1 := hDlow z.1 hz.le
    have d0 := hDlow (z.1 - 1) ht'
    have e1 := hEup z.1 hz.le
    have e0 := hEup (z.1 - 1) ht'
    have ds := hDstep z.1 hz
    have es := hEstep z.1 hz
    rw [cone_T]
    rcases le_or_gt 0 (z.2 0) with hx | hx
    · -- to the right of the origin the steps up do not matter
      by_cases hc : z.2 0 + 1 ≤ D (z.1 - 1) ∧ z.2 0 ≤ D z.1
      · have a1 : F z.1 (z.2 0) = b := by simp only [hF, hG, hH]; omega
        have a2 : F (z.1 - 1) (z.2 0) = b := by simp only [hF, hG, hH]; omega
        have a3 : F (z.1 - 1) (z.2 0 + 1) = b := by simp only [hF, hG, hH]; omega
        have a4 : F (z.1 - 1) (z.2 0 - 1) = b := by simp only [hF, hG, hH]; omega
        omega
      · have a1 : F z.1 (z.2 0) = b + G z.1 (z.2 0) := by simp only [hF, hG, hH]; omega
        have a2 : F (z.1 - 1) (z.2 0) = b + G (z.1 - 1) (z.2 0) := by
          simp only [hF, hG, hH]; omega
        have a3 : F (z.1 - 1) (z.2 0 + 1) = b + G (z.1 - 1) (z.2 0 + 1) := by
          simp only [hF, hG, hH]; omega
        have a4 : F (z.1 - 1) (z.2 0 - 1) = b + G (z.1 - 1) (z.2 0 - 1) := by
          simp only [hF, hG, hH]; omega
        have h1 := hg z hz
        rw [cone_T] at h1
        omega
    · -- to the left of the origin the steps down do not matter
      by_cases hc : E (z.1 - 1) - 39 ≤ z.2 0 - 1 ∧ E z.1 - 39 ≤ z.2 0
      · have a1 : F z.1 (z.2 0) = b := by simp only [hF, hG, hH]; omega
        have a2 : F (z.1 - 1) (z.2 0) = b := by simp only [hF, hG, hH]; omega
        have a3 : F (z.1 - 1) (z.2 0 + 1) = b := by simp only [hF, hG, hH]; omega
        have a4 : F (z.1 - 1) (z.2 0 - 1) = b := by simp only [hF, hG, hH]; omega
        omega
      · have a1 : F z.1 (z.2 0) = b + H z.1 (z.2 0) := by simp only [hF, hG, hH]; omega
        have a2 : F (z.1 - 1) (z.2 0) = b + H (z.1 - 1) (z.2 0) := by
          simp only [hF, hG, hH]; omega
        have a3 : F (z.1 - 1) (z.2 0 + 1) = b + H (z.1 - 1) (z.2 0 + 1) := by
          simp only [hF, hG, hH]; omega
        have a4 : F (z.1 - 1) (z.2 0 - 1) = b + H (z.1 - 1) (z.2 0 - 1) := by
          simp only [hF, hG, hH]; omega
        have h1 := hh z hz
        rw [cone_T] at h1
        omega
  · intro z hz
    have d1 := hDlow z.1 hz
    have e1 := hEup z.1 hz
    have key : 40 * b - |z.2 0| - 40 ≤ 40 * F z.1 (z.2 0) := by
      simp only [hF, hG, hH]
      rcases abs_cases (z.2 0) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega
    have key' : (40 : ℝ) * b - |(z.2 0 : ℝ)| - 40 ≤ 40 * (F z.1 (z.2 0) : ℝ) := by
      exact_mod_cast key
    show (b : ℝ) - |(z.2 0 : ℝ)| / 40 - 1 ≤ (F z.1 (z.2 0) : ℝ)
    linarith

end DirectedSandpile
