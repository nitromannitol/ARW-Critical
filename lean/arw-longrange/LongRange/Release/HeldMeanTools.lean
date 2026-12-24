/-
The means with held sites (line 213): where `E` is occupied the mean with nothing on `E` vanishes,
and elsewhere on the held set it does not tell a sleeper from a held particle. Also the facts on
one instruction at a held site which the fresh bits use.
-/
import LongRange.StageBReleaseHeld
import LongRange.Release.PatMean

open ArwMonotonicity ArwLongrange.StepOne Function

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V} {S : Finset V}

/-! ### Instructions and the site `i` -/

lemma held_keeps_active {i c : V} (hi : i ∈ S) {η : Conf V} (hc : two S c ≤ actives (η c))
    (h : 0 < actives (η i)) (m : Move V) : 0 < actives (move c m η i) := by
  by_cases hic : i = c
  · subst hic
    have h2 : two S i = 2 := by simp [two, hi]
    exact active_of_two (h2 ▸ hc) m
  · exact active_move hic h m

omit [Fintype V] in
lemma held_move_update_off {c i : V} (h : c ≠ i) (η : Conf V) (v : Option ℕ) (m : Move V)
    (hm : m ≠ some (some i)) : move c m (update η i v) = update (move c m η) i v := by
  have hl : leave (update η i v) c = update (leave η c) i v := by
    unfold leave
    rw [update_of_ne h, update_comm h.symm]
  match m, hm with
  | none, _ =>
    change update (update η i v) c (sleepTry (update η i v c)) =
      update (update η c (sleepTry (η c))) i v
    rw [update_of_ne h, update_comm h.symm]
  | some none, _ => exact hl
  | some (some k), hm =>
    have hk : i ≠ k := fun e => hm (by rw [e])
    change update (leave (update η i v) c) k (arrive (leave (update η i v) c k)) =
      update (update (leave η c) k (arrive (leave η c k))) i v
    rw [hl, update_of_ne hk.symm, update_comm hk]

omit [Fintype V] in
private lemma held_move_update_onto {c i : V} (h : c ≠ i) (η : Conf V) (v : Option ℕ) :
    move c (some (some i)) (update η i v) = update (leave η c) i (arrive v) := by
  have hl : leave (update η i v) c = update (leave η c) i v := by
    unfold leave
    rw [update_of_ne h, update_comm h.symm]
  change update (leave (update η i v) c) i (arrive (leave (update η i v) c i)) = _
  rw [hl, update_self, update_idem]

/-- A step from `η` is the sum of two steps if every instruction splits in this way. -/
lemma held_topple_split (c : V) (x y : ℝ) {F G : Conf V → ℝ} {η η₁ η₂ : Conf V}
    (h : ∀ m : Move V, F (move c m η) = x * G (move c m η₁) + y * G (move c m η₂)) :
    ArwMonotonicity.topple N c F η =
      x * ArwMonotonicity.topple N c G η₁ + y * ArwMonotonicity.topple N c G η₂ := by
  have ha : F (attempt η c) = x * G (attempt η₁ c) + y * G (attempt η₂ c) := h none
  have hl : F (leave η c) = x * G (leave η₁ c) + y * G (leave η₂ c) := h (some none)
  have hj : ∀ k, F (jump η c k) = x * G (jump η₁ c k) + y * G (jump η₂ c k) :=
    fun k => h (some (some k))
  unfold ArwMonotonicity.topple
  simp only [ha, hl, hj, mul_add, Finset.sum_add_distrib, mul_left_comm (N.P c _), ← Finset.mul_sum]
  ring

/-! ### The mean with nothing on `E` -/

lemma heldZero_obsE (hN : Admissible N) (r : ℝ) (E C : Finset V) (hES : E ⊆ S) :
    HeldZero E (stabAt N (two S) Finset.univ (obsE r E C)) := by
  intro η i hi ha
  rw [stabAt_congr_closed (f' := fun _ => 0) (fun ζ => 0 < actives (ζ i))
    (fun ζ c _ hc h m => held_keeps_active (hES hi) hc h m) (fun ζ h => ?_) ha]
  · exact stabAt_zero StabSpecAt_holds StabUniqueAt_holds hN (two_pos S) η
  · have : ¬ ∀ k ∈ E, actives (ζ k) = 0 := fun h0 => h.ne' (h0 i hi)
    simp [obsE, this]

private lemma obsE_update (r : ℝ) {E C : Finset V} {i : V} (h1 : i ∉ E) (h2 : i ∉ C)
    (η : Conf V) (v : Option ℕ) : obsE r E C (update η i v) = obsE r E C η := by
  have hE : ∀ x ∈ E, update η i v x = η x := fun x hx => update_of_ne (fun e => h1 (by rw [← (e : x = i)]; exact hx)) _ _
  have hC : ∀ x ∈ C, update η i v x = η x := fun x hx => update_of_ne (fun e => h2 (by rw [← (e : x = i)]; exact hx)) _ _
  unfold obsE
  congr 1
  · exact if_congr (forall₂_congr fun x hx => by rw [hE x hx]) rfl rfl
  · exact Finset.prod_congr rfl fun x hx => by rw [hC x hx]

lemma heldSame_obsE (hN : Admissible N) (r : ℝ) (E C : Finset V) (hSC : Disjoint S C) :
    HeldSame S E (stabAt N (two S) Finset.univ (obsE r E C)) := by
  intro η i hiS hiE
  have hiC : i ∉ C := Finset.disjoint_left.1 hSC hiS
  have h2 : two S i = 2 := by simp [two, hiS]
  have hsp := StabSpecAt_holds V N hN (two S) (two_pos S) Finset.univ (obsE r E C)
  set H := stabAt N (two S) Finset.univ (obsE r E C) with hH
  set G : Conf V → ℝ := fun ζ => if ζ i = none then H (update ζ i (some 1)) else H ζ with hG
  have hGH : G = H := by
    refine StabUniqueAt_holds V N hN (two S) (two_pos S) Finset.univ G (obsE r E C) ?_ ?_
    · intro ζ c hc ha
      have h1 : 0 < actives (ζ c) := (two_pos S c).trans ha
      by_cases hi : ζ i = none
      · have hci : c ≠ i := by
          rintro rfl
          rw [hi] at h1
          exact absurd h1 (by decide)
        have hζ : update ζ i none = ζ := by rw [← hi, update_eq_self]
        have ha' : two S c ≤ actives (update ζ i (some 1) c) := by rwa [update_of_ne hci]
        have key : ∀ m : Move V, G (move c m ζ) = H (move c m (update ζ i (some 1))) := by
          intro m
          by_cases hm : m = some (some i)
          · subst hm
            have e : move c (some (some i)) ζ = move c (some (some i)) (update ζ i (some 1)) := by
              conv_lhs => rw [← hζ]
              rw [held_move_update_onto hci, held_move_update_onto hci]
              rfl
            have hne : move c (some (some i)) ζ i ≠ none := by
              intro h0
              have := active_jump ζ c i
              rw [h0] at this
              exact absurd this (by decide)
            rw [← e]
            simp only [hG, ite_eq_right hne]
          · have h0 : move c m ζ i = none := by
              conv_lhs => rw [← hζ, held_move_update_off hci ζ none m hm]
              rw [update_self]
            simp only [hG, ite_eq_left h0, held_move_update_off hci ζ (some 1) m hm]
        have hGζ : G ζ = H (update ζ i (some 1)) := ite_eq_left hi
        rw [hGζ, ← hsp.1 _ c hc ha']
        have := held_topple_split (N := N) c 1 0 (F := G) (G := H) (η := ζ)
          (η₁ := update ζ i (some 1)) (η₂ := update ζ i (some 1)) (fun m => by rw [key m]; ring)
        simpa using this
      · have key : ∀ m : Move V, G (move c m ζ) = H (move c m ζ) := by
          intro m
          have hne : move c m ζ i ≠ none := by
            intro h0
            by_cases hci : c = i
            · subst hci
              have := active_of_two (h2 ▸ ha) m
              rw [h0] at this
              exact absurd this (by decide)
            · by_cases hm : m = some (some i)
              · subst hm
                have := active_jump ζ c i
                rw [h0] at this
                exact absurd this (by decide)
              · exact hi ((isSome_move hci hm).symm.trans h0)
          exact ite_eq_right hne
        have hGζ : G ζ = H ζ := ite_eq_right hi
        rw [hGζ, ← hsp.1 ζ c hc ha]
        exact topple_move_congr c key
    · intro ζ hζ
      by_cases hi : ζ i = none
      · have hst : StableAt (two S) Finset.univ (update ζ i (some 1)) := by
          intro x hx
          by_cases hxi : x = i
          · subst hxi
            rw [update_self, h2]
            exact Nat.one_lt_two
          · rw [update_of_ne hxi]
            exact hζ x hx
        have : G ζ = H (update ζ i (some 1)) := ite_eq_left hi
        rw [this, hsp.2 _ hst, obsE_update r hiE hiC]
      · have : G ζ = H ζ := ite_eq_right hi
        rw [this, hsp.2 ζ hζ]
  have h0 : update η i none i = none := update_self ..
  calc H (update η i none) = G (update η i none) := by rw [hGH]
    _ = H (update (update η i none) i (some 1)) := ite_eq_left h0
    _ = H (update η i (some 1)) := by rw [update_idem]

end Release
end StageB
end ArwLongrange
