/-
Stabilization on a finite interval terminates, almost surely for all inputs at once.
-/
import ExtremalInterval.Pieces
import PointSource
import ArwExcursions.Stabilizes
import ArwExcursions.Run
import ArwExcursions.RunLink
import ArwExcursions.LeastAction

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwExcursions

namespace ArwExtremal

private lemma one_input (lam : ℝ) (hlam : 0 < lam) (n : ℕ) (z : Site 1 → ℕ)
    (hz : Supported (cube 1 n) z) :
    ∀ᵐ I ∂instrMeasure lam, ∃ l, Legal 1 (cube 1 n) (z, I) l ∧
      ∀ x ∈ cube 1 n, actives ((runList 1 (z, I) l).1 x) = 0 := by
  classical
  set a0 : Stabilizes.State 1 := (fun x => some (z x), none) with ha0
  have h0 : Stabilizes.Total (mass (cube 1 n) z) a0.1 := by
    refine ⟨cube 1 n, fun x hx => ?_, ?_⟩
    · simp [ha0, hz x hx]
    · simp [ha0, mass, count]
  filter_upwards [Stabilizes.ae_stops run_holds le_rfl hlam a0 h0] with I hI
  obtain ⟨k, hk⟩ := hI
  obtain ⟨l0, -, -, hlegal, -, hstop⟩ := runLink_holds 1 (Stabilizes.State 1) Stabilizes.pick
    (Stabilizes.next le_rfl) a0 Prod.fst z rfl (fun a x h => Stabilizes.pick_pos h)
    (fun a x i h => by simp only [Stabilizes.next, h]) I k
  have hstable := hstop (fun a h x => Stabilizes.pick_eq_none h x) hk
  have hbound : ∀ l, Legal 1 (cube 1 n) (z, I) l → l.length ≤ l0.length := by
    intro l hl
    have hcount : ∀ x, l.count x ≤ l0.count x := by
      intro x
      have h1 := leastAction_holds 1 (z, I) l0.toFinset l0
        (hlegal _ fun y hy => List.mem_toFinset.2 hy) hstable x
      have h2 : (l.count x : ℕ∞) ≤ odometer 1 (z, I) x := by
        unfold odometer odoV
        exact le_iSup_of_le (cube 1 n) (le_iSup₂_of_le l hl le_rfl)
      rw [h1] at h2
      exact_mod_cast h2
    have h3 : (l : Multiset (Site 1)) ≤ (l0 : Multiset (Site 1)) :=
      Multiset.le_iff_count.2 fun x => by simpa using hcount x
    simpa using Multiset.card_le_card h3
  set P : ℕ → Prop := fun j => ∃ l, Legal 1 (cube 1 n) (z, I) l ∧ l.length = j with hP
  have h00 : P 0 := ⟨[], fun j hj => by simp at hj, rfl⟩
  have hmax : P (Nat.findGreatest P l0.length) := Nat.findGreatest_spec (Nat.zero_le _) h00
  obtain ⟨l, hl, hlen⟩ := hmax
  refine ⟨l, hl, fun x hx => ?_⟩
  by_contra h
  have hl' : Legal 1 (cube 1 n) (z, I) (l ++ [x]) :=
    (legal_snoc _ _ _ _).2 ⟨hl, hx, Nat.pos_of_ne_zero h⟩
  have h4 : l.length + 1 ≤ Nat.findGreatest P l0.length :=
    Nat.le_findGreatest (by simpa using hbound _ hl') ⟨l ++ [x], hl', by simp⟩
  omega

theorem pStabilize_holds : pStabilize := by
  intro lam hlam n
  classical
  set ext : (cube 1 n → ℕ) → Site 1 → ℕ := fun v x => if h : x ∈ cube 1 n then v ⟨x, h⟩ else 0
    with hext
  have hall : ∀ᵐ I ∂instrMeasure lam, ∀ v : cube 1 n → ℕ, ∃ l, Legal 1 (cube 1 n) (ext v, I) l ∧
      ∀ x ∈ cube 1 n, actives ((runList 1 (ext v, I) l).1 x) = 0 :=
    ae_all_iff.2 fun v => one_input lam hlam n (ext v) fun x hx => dite_eq_right hx
  filter_upwards [hall] with I hI z hz
  have e : ext (fun x => z x) = z := by
    funext x
    by_cases h : x ∈ cube 1 n
    · exact dite_eq_left h
    · rw [hz x h]
      exact dite_eq_right h
  have h := hI fun x => z x
  rwa [e] at h

end ArwExtremal
