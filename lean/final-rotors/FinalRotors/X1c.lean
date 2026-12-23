/-
The orientation of the arrow tree and its dual tree has no simple clockwise dual directed circuit.
-/
import FinalRotors.X1a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit X1a

/-- A clockwise dual circuit would trap the primal vertices inside it: no arrow crosses it outwards. -/
theorem eta_no_cw_holds : eta_no_cw := by
  intro P Q w par η hac hO ⟨n, l, hmem, hneg⟩
  have : NeZero n := ⟨by have := l.three; omega⟩
  set V : Set Z2 := {v | l.wind (v - 1) ≠ 0} with hV
  have hVin : ∀ v ∈ V, v ∈ Set.Icc P Q ∧ ∀ d : Fin 4, v + step d ∈ Set.Icc P Q := by
    intro v hv
    have h := mem_box.1 (wind_inside l hmem hv)
    simp only [Pi.sub_apply, Pi.one_apply] at h
    refine ⟨mem_box.2 (by omega), fun d => mem_box.2 ?_⟩
    fin_cases d <;> simp [step] <;> omega
  refine not_acyclicOn_of_closed (u := w) (R := Set.Icc P Q) V ?_ ?_ (fun v hv => (hVin v hv).1) ?_ hac
  · exact (Set.finite_Icc P Q).subset fun v hv => (hVin v hv).1
  · refine ⟨Loop.face (l.x 0) (l.d 0) + 1, ?_⟩
    rw [hV, Set.mem_setOf_eq, add_sub_cancel_right, l.wind_left, l.wind_right, zero_add]
    exact one_ne_zero
  intro v hv
  set d := topDir (w v) with hd
  have htop : topSite w v = v + step d := rfl
  rw [htop]
  have hval : stepVal η v d = 1 / 2 := hO.2.1 v (hVin v hv).1 (htop ▸ (hVin v hv).2 d)
  set a := v - 1 + corner d with ha
  have c1 : ∀ d : Fin 4, corner d = (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d - 1 - 1) := by
    decide
  have c2 : ∀ d : Fin 4, corner d - (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d - 1) = step d := by
    decide
  have c3 : ∀ d : Fin 4, corner d + corner (d - 1) - 1 = step d := by decide
  have hf : Loop.face a (d - 1 - 1) = v - 1 := by rw [Loop.face, ha, c1, add_sub_cancel_right]
  have hg : Loop.face a (d - 1) = v + step d - 1 := by
    rw [Loop.face, ha, add_sub_assoc, c2]
    abel
  have hdual : stepVal (dualRot η) a (d - 1) = -(1 / 2) := by
    have e : a + corner (d - 1) = v + step d := by
      rw [ha, ← c3 d]
      abel
    have e' : ∀ d : Fin 4, d - 1 - 1 = d + 2 := by decide
    rw [stepVal_dual, e, e', stepVal_rev, hval]
  have hj := l.wind_jump a (d - 1)
  rw [hg, hf, Finset.sum_eq_zero, sub_eq_zero] at hj
  · change l.wind (v + step d - 1) ≠ 0
    rwa [hj]
  intro j _
  have h1 : ¬(l.d j = d - 1 ∧ l.x j = a) := by
    rintro ⟨e1, e2⟩
    apply hv
    have h := l.wind_right j
    rwa [e1, e2, hf] at h
  have h2 : ¬(l.d j = d - 1 + 2 ∧ l.x j = a + step (d - 1)) := by
    rintro ⟨e1, e2⟩
    have h := hneg j
    rw [e1, e2, stepVal_rev, hdual] at h
    norm_num at h
  rw [if_neg h1, if_neg h2, sub_zero]

end FinalRotors

#print axioms FinalRotors.eta_no_cw_holds
