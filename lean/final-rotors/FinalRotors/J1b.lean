/- The unit change between neighbouring labels and the two orientations. -/
import FinalRotors.J1Aux

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

/-- Among the first `n` indices at most one satisfies `P`, so the count is 0 or 1. -/
private lemma count_le_one (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ a b, a < n → b < n → P a → P b → a = b) :
    ∑ a ∈ Finset.range n, (if P a then (1 : ℝ) else 0) = 0 ∨
    ∑ a ∈ Finset.range n, (if P a then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_boole]
  have : ((Finset.range n).filter P).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    exact h a b ha.1 hb.1 ha.2 hb.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]

lemma mulG_sub (q a b : Z2) : mulG q (a - b) = mulG q a - mulG q b := by
  funext i
  fin_cases i <;> simp [mulG] <;> ring

/-- The unit flow of a torus cycle takes the values -1, 0, 1. -/
lemma flow_unit {q h : Z2} (c : TorusCycle q h) (i : Fin 2) (y : Z2) :
    ∃ n : ℤ, c.flow i y = n ∧ |n| ≤ 1 := by
  classical
  have cong : ∀ a b : ℕ, a < c.len → b < c.len → ∀ z z' : Z2, ∀ p : Z2,
      c.x a = p + mulG q z → c.x b = p + mulG q z' → a = b := by
    intro a b ha hb z z' p h1 h2
    refine c.simple a b ha hb ⟨z - z', ?_⟩
    rw [h1, h2, mulG_sub]; abel
  set P : ℕ → Prop := fun n => (∃ z, c.x n = y + mulG q z) ∧ c.d n = ![(0 : Fin 4), 1] i with hP
  set Q : ℕ → Prop := fun n => (∃ z, c.x (n + 1) = y + mulG q z) ∧ c.d n = ![(2 : Fin 4), 3] i with hQ
  have e : c.flow i y = ∑ n ∈ Finset.range c.len, (if P n then (1 : ℝ) else 0)
      - ∑ n ∈ Finset.range c.len, (if Q n then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    unfold TorusCycle.flow
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Set.indicator_apply, Set.mem_setOf_eq, hP, hQ]
  have h1 := count_le_one c.len P (by
    rintro a b ha hb ⟨⟨z, hz⟩, _⟩ ⟨⟨z', hz'⟩, _⟩
    exact cong a b ha hb z z' y hz hz')
  have h2 := count_le_one c.len Q (by
    rintro a b ha hb ⟨⟨z, hz⟩, da⟩ ⟨⟨z', hz'⟩, db⟩
    refine cong a b ha hb z z' (y - step (![(2 : Fin 4), 3] i)) ?_ ?_
    · rw [c.next, da] at hz
      rw [eq_sub_of_add_eq hz]; abel
    · rw [c.next, db] at hz'
      rw [eq_sub_of_add_eq hz']; abel)
  rw [e]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨-1, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨0, by simp, by simp⟩

/-- The difference of the fields of two neighbouring labels is a unit, at every parameter. -/
lemma E_unit {q m : Z2} (T : TorusFields q m) {k0 k1 : Z2} (h : Nbr k0 k1) (i : Fin 2) (x : Z2) :
    ∃ n : ℤ, (∀ ζ : ℂ, T.E ζ k1 i x - T.E ζ k0 i x = n) ∧ |n| ≤ 1 := by
  obtain ⟨j, h | h⟩ := h
  · obtain ⟨cyc, hc⟩ := T.unit_E k0 j
    obtain ⟨n, hn, hle⟩ := flow_unit cyc i x
    refine ⟨n, fun ζ => ?_, hle⟩
    have e : (toC k0 - toC k1) / (starRingEnd ℂ) (toC q)
        = -(toC (unitStep j)) / (starRingEnd ℂ) (toC q) := by
      rw [h, toC_add']; ring
    rw [E_sub_E, e, ← hn, ← hc i x, h]
    ring
  · obtain ⟨cyc, hc⟩ := T.unit_E k1 j
    obtain ⟨n, hn, hle⟩ := flow_unit cyc i x
    refine ⟨-n, fun ζ => ?_, by rwa [abs_neg]⟩
    have e : (toC k0 - toC k1) / (starRingEnd ℂ) (toC q)
        = 0 - -(toC (unitStep j)) / (starRingEnd ℂ) (toC q) := by
      rw [h, toC_add']; ring
    have z : constField 0 i x = 0 := by unfold constField; split_ifs <;> simp
    rw [E_sub_E, e, constField_sub, z, Int.cast_neg, ← hn, ← hc i x, h]
    ring

theorem j1_unit_holds : j1_unit := by
  intro q m T _ k0 k1 ℓ hn h0 _
  have hC : ∀ (ζ : ℂ) i x, (CtOf T k0 k1 i x : ℝ) = T.E ζ k1 i x - T.E ζ k0 i x := by
    intro ζ i x
    obtain ⟨n, h, _⟩ := E_unit T hn i x
    rw [h ζ]
    unfold CtOf
    rw [h 0, round_intCast]
  refine ⟨hC, fun i x => ?_, fun v => ?_, fun i x => ?_, fun i x => T.half k0 ℓ h0 i x, ?_⟩
  · obtain ⟨n, h, hle⟩ := E_unit T hn i x
    unfold CtOf
    rw [h 0, round_intCast]
    exact hle
  · refine sum_flowZ_eq_zero _ _ ?_
    have e : (fun i x => (CtOf T k0 k1 i x : ℝ)) = fun i x => T.E 0 k1 i x - T.E 0 k0 i x := by
      funext i x; exact hC 0 i x
    have d : divg (fun i x => T.E 0 k1 i x - T.E 0 k0 i x) v
        = divg (T.E 0 k1) v - divg (T.E 0 k0) v := by
      simp only [divg]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, d, divg_E, divg_E, sub_zero]
  · have e : (toC ℓ + hhalf - toC k1) / (starRingEnd ℂ) (toC q)
        = (toC ℓ + hhalf - toC k0) / (starRingEnd ℂ) (toC q)
          + (toC k0 - toC k1) / (starRingEnd ℂ) (toC q) := by ring
    rw [hC 0, E_sub_E]
    unfold etaRef
    rw [e, constField_add]
    ring
  · rintro ⟨n, l, _, hp⟩
    exact (T.excl k0 ℓ h0).1 ⟨n, l, hp⟩

#print axioms j1_unit_holds

end FinalRotors
