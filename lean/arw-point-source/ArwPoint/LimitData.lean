/-
Along a subsequence the domains, the seeds and the occupations of a sequence of admissible
tuples all have limits.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

/-- Convergence of the faces passes to subsequences. -/
theorem facesTo_comp {d : ℕ} {W : ℕ → Set (Site d)} {R : ℕ → ℕ} {lo hi : Fin d → EReal}
    (h : FacesTo W R lo hi) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    FacesTo (fun k => W (φ k)) (fun k => R (φ k)) lo hi := by
  rcases h with ⟨hW, hlo, hhi⟩ | ⟨z, n, hW, hlim⟩
  · exact Or.inl ⟨fun k => hW _, hlo, hhi⟩
  · exact Or.inr ⟨fun k => z (φ k), fun k => n (φ k), fun k => hW _, fun i =>
      ⟨(hlim i).1.comp hφ.tendsto_atTop, (hlim i).2.comp hφ.tendsto_atTop⟩⟩

/-- Along a subsequence the seeds, which are empty or cubes, have a limit source. -/
private lemma exists_seedLimit (hfaces : FaceLimits) {d : ℕ} (S : ℕ → Finset (Site d))
    (R : ℕ → ℕ) (hS : ∀ k, S k = ∅ ∨ IsCube (S k)) (hR : ∀ k, 1 ≤ R k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qs : E d → ℝ,
      SeedLimit (fun k => S (φ k)) (fun k => R (φ k)) qs := by
  by_cases hempty : ∃ᶠ k in atTop, S k = ∅
  · obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hempty
    exact ⟨φ, hφ, 0, Or.inl ⟨h, rfl⟩⟩
  rw [not_frequently, eventually_atTop] at hempty
  obtain ⟨k0, hk0⟩ := hempty
  have hW : ∀ k, (∃ Q : Finset (Site d), IsCube Q ∧ (S (k + k0) : Set (Site d)) = ↑Q) ∨
      (S (k + k0) : Set (Site d)) = Set.univ := by
    intro k
    rcases hS (k + k0) with h | h
    · exact absurd h (hk0 _ (Nat.le_add_left _ _))
    · exact Or.inl ⟨_, h, rfl⟩
  obtain ⟨ψ, hψ, lo, hi, h⟩ := hfaces d (fun k => (S (k + k0) : Set (Site d)))
    (fun k => R (k + k0)) hW fun k => hR _
  exact ⟨fun k => ψ k + k0, fun _ _ hab => Nat.add_lt_add_right (hψ hab) _, _,
    Or.inr ⟨lo, hi, h, rfl⟩⟩

theorem LimitData_holds : LimitData := by
  intro hfaces heta d m A M hA s hR hR1 hstab
  obtain ⟨ψ1, h1, lo, hi, hV⟩ := hfaces d (fun k => (s.t k).V) s.R (fun k => (hstab k).domain) hR1
  obtain ⟨ψ2, h2, qs, hq⟩ := exists_seedLimit hfaces (fun k => (s.t (ψ1 k)).S)
    (fun k => s.R (ψ1 k)) (fun k => (hstab (ψ1 k)).seed) fun k => hR1 _
  obtain ⟨ψ3, h3, ηb, hm, h01, hw⟩ := heta d A hA (fun k => s.R (ψ1 (ψ2 k)))
    (fun k => (s.t (ψ1 (ψ2 k))).η) (hR.comp (h1.comp h2).tendsto_atTop)
  refine ⟨fun k => ψ1 (ψ2 (ψ3 k)), h1.comp (h2.comp h3),
    ⟨lo, hi, facesTo_comp hV (h2.comp h3)⟩, ⟨qs, ?_⟩, ηb, hm, h01, hw⟩
  rcases hq with ⟨he, rfl⟩ | ⟨lo', hi', hf, rfl⟩
  · exact Or.inl ⟨fun k => he _, rfl⟩
  · exact Or.inr ⟨lo', hi', facesTo_comp hf h3, rfl⟩

end ArwPoint
