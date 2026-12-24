/-
Two marked sites of the truncated stabilization run by the priority rule. A sleep read at the first
time at which the pair holds one particle ends the run with that particle in the pair. A used pair
which ends empty has had such a time.
-/
import ArwPoint.CapPriority

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwPoint

variable {d : ℕ} {V : Finset (Site d)} {K : ℕ} {rk : Site d → ℕ}

/-! ### One step -/

private lemma partCount_state {ω : Stacks d} {l : List (Site d)} (hl : Legal d V ω l)
    (z : Site d) : partCount d ω (fun a => l.count a) z = count ((runList d ω l).1 z) := by
  have := count_add_jumpsOut V ω l hl z
  simp only [partCount]
  omega

/-- One use of `a` changes the number of particles at `z` by the jump into `z` minus the jump out
of `z`. -/
private lemma partCount_step {ω : Stacks d} {w : List (Site d)} {a : Site d}
    (hl : CapLegal d V K ω (w ++ [a])) (z : Site d) :
    partCount d ω (fun b => (w ++ [a]).count b) z
        + (if z = a ∧ ω.2 a (w.count a) ≠ none then 1 else 0)
      = partCount d ω (fun b => w.count b) z
        + (if ∃ p, ω.2 a (w.count a) = some p ∧ nbr a p = z then 1 else 0) := by
  have h := (capLegal_snoc _ _ _ _ _).1 hl
  have hs : (runList d ω (w ++ [a])).1 =
      useInstr d a (ω.2 a (w.count a)) (runList d ω w).1 := by
    rw [runList_snoc, toppleAt, runList_snd]
  rw [partCount_state hl.1, partCount_state h.1.1, hs]
  exact count_useInstr a z _ _ h.2.2.1

/-! ### A sleep at the first time -/

/-- After a sleep read at such a time no site can be used, and the pair keeps one particle. -/
lemma sleep_stops {x y z : Site d} (hxy : x ≠ y)
    (hlast : ∀ a ∈ V, ¬ (a = x ∨ a = y) → ∀ z, (z = x ∨ z = y) → rk a < rk z)
    {ω : Stacks d} {w : List (Site d)} (hw : Follows V K rk ω w) (hz : IsNext V K rk ω w z)
    (hzp : z = x ∨ z = y) (h1 : pairCount ω w x y = 1) (hs : ω.2 z (w.count z) = none) :
    Follows V K rk ω (w ++ [z]) ∧ (∀ a, ¬ IsNext V K rk ω (w ++ [z]) a) ∧
      pairCount ω (w ++ [z]) x y = 1 := by
  have hw' : Follows V K rk ω (w ++ [z]) := (follows_snoc _ _ _).2 ⟨hw, hz⟩
  have hsame : ∀ a, partCount d ω (fun b => (w ++ [z]).count b) a
      = partCount d ω (fun b => w.count b) a := fun a => by
    have := partCount_step hw'.capLegal a
    simpa [hs] using this
  have hpair : pairCount ω (w ++ [z]) x y = 1 := by
    unfold pairCount
    rw [hsame, hsame]
    exact h1
  refine ⟨hw', fun a ha => ?_, hpair⟩
  obtain ⟨haV, hae, -⟩ := ha
  have hzpos : 0 < partCount d ω (fun b => w.count b) z := hz.2.1.1.1
  by_cases hap : a = x ∨ a = y
  · by_cases haz : a = z
    · subst haz
      have hzero : partCount d ω (fun b => w.count b) a = 1 := by
        unfold pairCount at h1
        rcases hzp with rfl | rfl <;> omega
      refine hae.1.2 ⟨⟨w.count a, by simp, hs⟩, ?_⟩
      rw [hsame, hzero]
    · have hzero : partCount d ω (fun b => w.count b) a = 0 := by
        unfold pairCount at h1
        rcases hzp with rfl | rfl <;> rcases hap with rfl | rfl <;>
          first | exact absurd rfl haz | omega
      have := hae.1.1
      rw [hsame, hzero] at this
      exact lt_irrefl _ this
  · have haz : a ≠ z := fun h => hap (h ▸ hzp)
    have hc : (w ++ [z]).count a = w.count a := by simp [Ne.symm haz]
    have hew : Elig K ω (fun b => w.count b) a := by
      refine ⟨⟨by rw [← hsame]; exact hae.1.1, fun hsl => hae.1.2 ?_⟩, ?_⟩
      · exact ⟨by simpa only [hc] using hsl.1, by rw [hsame]; exact hsl.2⟩
      · have := hae.2
        simpa only [hc] using this
    exact absurd (hz.2.2 a haV hew) (not_le.2 (hlast a haV hap z hzp))

/-! ### A used pair which ends empty -/

lemma exists_hit {x y : Site d} (hxy : x ≠ y) {ω : Stacks d} {w : List (Site d)}
    (hw : Follows V K rk ω w) (hu : 0 < w.count x ∨ 0 < w.count y)
    (h0 : pairCount ω w x y = 0) : ∃ k < w.length, Hit V K rk ω x y (w.take k) := by
  induction w using List.reverseRecOn with
  | nil => simp at hu
  | append_singleton p a ih =>
    have hstep := partCount_step hw.capLegal
    rw [follows_snoc] at hw
    obtain ⟨hp, ha⟩ := hw
    unfold pairCount at h0
    by_cases hap : a = x ∨ a = y
    · have hapos : 0 < partCount d ω (fun b => p.count b) a := ha.2.1.1.1
      have h1 : pairCount ω p x y = 1 := by
        have key : ∀ b, b ≠ a → partCount d ω (fun c => (p ++ [a]).count c) a = 0 →
            partCount d ω (fun c => (p ++ [a]).count c) b = 0 →
            partCount d ω (fun c => p.count c) a + partCount d ω (fun c => p.count c) b = 1 := by
          intro b hb ha0 hb0
          have e1 := hstep a
          have e2 := hstep b
          have hne : ¬ ∃ q, ω.2 a (p.count a) = some q ∧ nbr a q = a := fun ⟨q, _, h⟩ =>
            nbr_ne a q h
          rw [ha0, ite_eq_right hne] at e1
          rw [hb0, ite_eq_right (show ¬ (b = a ∧ ω.2 a (p.count a) ≠ none) from fun h => hb h.1)]
            at e2
          split_ifs at e1 e2 <;> omega
        unfold pairCount
        rcases hap with rfl | rfl
        · exact key y (Ne.symm hxy) (by omega) (by omega)
        · rw [add_comm]
          exact key x hxy (by omega) (by omega)
      refine ⟨p.length, by simp, ?_⟩
      rw [List.take_left]
      exact ⟨h1, a, hap, ha⟩
    · have hx : a ≠ x := fun h => hap (Or.inl h)
      have hy : a ≠ y := fun h => hap (Or.inr h)
      have ex := hstep x
      have ey := hstep y
      rw [ite_eq_right (show ¬ (x = a ∧ ω.2 a (p.count a) ≠ none) from fun h => hx h.1.symm)]
        at ex
      rw [ite_eq_right (show ¬ (y = a ∧ ω.2 a (p.count a) ≠ none) from fun h => hy h.1.symm)]
        at ey
      have h0' : pairCount ω p x y = 0 := by
        unfold pairCount
        omega
      have hu' : 0 < p.count x ∨ 0 < p.count y := by
        simpa [hx, hy] using hu
      obtain ⟨k, hk, hh⟩ := ih hp hu' h0'
      refine ⟨k, by rw [List.length_append]; omega, ?_⟩
      rwa [List.take_append_of_le_length hk.le]

end ArwPoint
