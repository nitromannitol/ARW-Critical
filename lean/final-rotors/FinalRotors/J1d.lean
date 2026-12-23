/- `A` against a third reference. -/
import FinalRotors.J1Aux

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

theorem j1_ref_holds : j1_ref := by
  intro q m T _ k k2
  have hint : ∀ i x, ∃ n : ℤ, ∀ ζ : ℂ, T.E ζ k2 i x - T.E ζ k i x = n := by
    intro i x
    obtain ⟨⟨a0, h0⟩, ⟨a1, h1⟩⟩ := E_class T 0 k x
    obtain ⟨⟨b0, g0⟩, ⟨b1, g1⟩⟩ := E_class T 0 k2 x
    have key : ∃ n : ℤ, T.E 0 k2 i x - T.E 0 k i x = n := by
      fin_cases i
      · refine ⟨b0 - a0, ?_⟩
        simp only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
        push_cast; linarith
      · refine ⟨b1 - a1, ?_⟩
        simp only [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
        push_cast; linarith
    obtain ⟨n, hn⟩ := key
    exact ⟨n, fun ζ => by rw [E_sub_E, ← E_sub_E T 0, hn]⟩
  have hR : ∀ (ζ : ℂ) i x, (ARef T k k2 i x : ℝ) = T.E ζ k2 i x - T.E ζ k i x := by
    intro ζ i x
    obtain ⟨n, hn⟩ := hint i x
    unfold ARef
    rw [hn ζ, hn 0, round_intCast]
  refine ⟨hR, fun v => ?_, ?_⟩
  · refine sum_flowZ_eq_zero _ _ ?_
    have e : (fun i x => (ARef T k k2 i x : ℝ)) = fun i x => T.E 0 k2 i x - T.E 0 k i x := by
      funext i x; exact hR 0 i x
    have d : divg (fun i x => T.E 0 k2 i x - T.E 0 k i x) v
        = divg (T.E 0 k2) v - divg (T.E 0 k) v := by
      simp only [divg]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, d, divg_E, divg_E, sub_zero]
  · obtain ⟨P, _, hP⟩ := T.al0_grad k
    obtain ⟨P2, _, hP2⟩ := T.al0_grad k2
    set b : ℂ := (toC k - toC k2) / (starRingEnd ℂ) (toC q) with hb
    set L : Z2 → ℝ := fun x => b.re * (x 0 : ℝ) + b.im * (x 1 : ℝ) with hL
    have hlin : ∀ i x, constField b i x = L (x + unitStep i) - L x := by
      intro i x
      fin_cases i
      · simp only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
        simp [constField, hL, unitStep]; ring
      · simp only [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
        simp [constField, hL, unitStep]; ring
    have hself : ∀ a : Z2, Compatible a a := fun a _ => Or.inl (sub_self _)
    refine no_dirCircuit (η := etaRef T k2 k2) (η' := etaRef T k k)
      (G := fun x => P2 x - P x - L x) ?_ (fun i x _ _ => T.half k2 k2 (hself k2) i x)
      (fun i x _ _ => T.half k k (hself k) i x) ?_ ?_
    · intro i x _ _
      have e : ∀ a : Z2, (toC a + hhalf - toC a) / (starRingEnd ℂ) (toC q)
          = hhalf / (starRingEnd ℂ) (toC q) := fun a => by ring
      have h1 := hlin i x
      have h2 := hP i x
      have h3 := hP2 i x
      rw [hR 0, E_sub_E, ← hb]
      unfold etaRef
      rw [e k, e k2]
      linarith
    · rintro ⟨n, l, _, hpos⟩
      exact (T.excl k2 k2 (hself k2)).1 ⟨n, l, hpos⟩
    · rintro ⟨n, l, _, hpos⟩
      exact (T.excl k k (hself k)).1 ⟨n, l, hpos⟩

#print axioms j1_ref_holds

end FinalRotors
