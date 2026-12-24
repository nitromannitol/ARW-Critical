/-
Fresh bits at held sites (line 213): the bit of an unoccupied held site can be drawn again, at one
site, then on a set of sites, under the mean over the initial pattern.
-/
import LongRange.Release.HeldMeanTools

open ArwMonotonicity ArwLongrange.StepOne Function

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V} {S : Finset V}

/-! ### A fresh bit at one held site -/

/-- A fresh sleeper bit at `i` where `i` is unoccupied. -/
noncomputable def heldRefresh1 (r : ℝ) (i : V) (f : Conf V → ℝ) : Conf V → ℝ := fun ζ =>
  if actives (ζ i) = 0 then
    r * f (update ζ i none) + (1 - r) * f (update ζ i (some 0))
  else f ζ

/-- Averaged over the first bit at an unoccupied held site, the fresh bit changes nothing. -/
lemma held_fresh_site (hN : Admissible N) {i : V} (hi : i ∈ S) (r : ℝ) (f : Conf V → ℝ)
    (Δ : Conf V → ℝ) (hΔ : Δ = fun η => stabAt N (two S) Finset.univ f η -
      stabAt N (two S) Finset.univ (heldRefresh1 r i f) η) :
    (∀ η, 0 < actives (η i) → Δ η = 0) ∧
      ∀ η, actives (η i) = 0 →
        r * Δ (update η i none) + (1 - r) * Δ (update η i (some 0)) = 0 := by
  have h2 : two S i = 2 := by simp [two, hi]
  have hf := StabSpecAt_holds V N hN (two S) (two_pos S) Finset.univ f
  have hg := StabSpecAt_holds V N hN (two S) (two_pos S) Finset.univ (heldRefresh1 r i f)
  have hzero : ∀ η, 0 < actives (η i) → Δ η = 0 := by
    intro η ha
    simp only [hΔ]
    refine sub_eq_zero.2 (stabAt_congr_closed (fun ζ => 0 < actives (ζ i))
      (fun ζ c _ hc h m => held_keeps_active hi hc h m) (fun ζ h => ?_) ha)
    exact (ite_eq_right h.ne').symm
  refine ⟨hzero, fun η hη => ?_⟩
  have hharm : ∀ ζ, ∀ c, two S c ≤ actives (ζ c) → ArwMonotonicity.topple N c Δ ζ = Δ ζ := by
    intro ζ c ha
    have h1 := hf.1 ζ c (Finset.mem_univ c) ha
    have h3 := hg.1 ζ c (Finset.mem_univ c) ha
    unfold ArwMonotonicity.topple at h1 h3 ⊢
    simp only [hΔ, mul_sub, Finset.sum_sub_distrib]
    linear_combination h1 - h3
  set M : Conf V → ℝ := fun ζ => if actives (ζ i) = 0 then
    r * Δ (update ζ i none) + (1 - r) * Δ (update ζ i (some 0)) else 0 with hM
  have hM0 : M = stabAt N (two S) Finset.univ (fun _ => 0) := by
    refine StabUniqueAt_holds V N hN (two S) (two_pos S) Finset.univ M _ ?_ ?_
    · intro ζ c hc ha
      have h1 : 0 < actives (ζ c) := (two_pos S c).trans ha
      by_cases h0 : actives (ζ i) = 0
      · have hci : c ≠ i := fun e => by rw [e] at h1; omega
        have ha' : ∀ v, two S c ≤ actives (update ζ i v c) := fun v => by rwa [update_of_ne hci]
        have key : ∀ m : Move V, M (move c m ζ) =
            r * Δ (move c m (update ζ i none)) + (1 - r) * Δ (move c m (update ζ i (some 0))) := by
          intro m
          by_cases hm : m = some (some i)
          · subst hm
            have h3 : 0 < actives (move c (some (some i)) ζ i) := active_jump ζ c i
            have h4 : ∀ v, 0 < actives (move c (some (some i)) (update ζ i v) i) :=
              fun v => active_jump _ c i
            rw [hzero _ (h4 _), hzero _ (h4 _)]
            simp only [hM, ite_eq_right h3.ne', mul_zero, add_zero]
          · have h3 : actives (move c m ζ i) = 0 := by rw [isSome_move hci hm, h0]
            simp only [hM, ite_eq_left h3, held_move_update_off hci ζ _ m hm]
        have hMζ : M ζ = r * Δ (update ζ i none) + (1 - r) * Δ (update ζ i (some 0)) := ite_eq_left h0
        rw [hMζ, held_topple_split (N := N) c r (1 - r) key, hharm _ c (ha' _), hharm _ c (ha' _)]
      · have key : ∀ m : Move V, M (move c m ζ) =
            0 * M (move c m ζ) + 0 * M (move c m ζ) := by
          intro m
          have h3 := held_keeps_active hi ha (Nat.pos_of_ne_zero h0) m
          simp only [hM, ite_eq_right h3.ne', mul_zero, add_zero]
        have hMζ : M ζ = 0 := ite_eq_right h0
        rw [hMζ, held_topple_split (N := N) c 0 0 key, zero_mul, add_zero]
    · intro ζ hζ
      by_cases h0 : actives (ζ i) = 0
      · have hst : ∀ v : Option ℕ, actives v = 0 → StableAt (two S) Finset.univ (update ζ i v) := by
          intro v hv x hx
          by_cases hxi : x = i
          · subst hxi
            rw [update_self, h2, hv]
            exact Nat.two_pos
          · rw [update_of_ne hxi]
            exact hζ x hx
        have hv : ∀ v : Option ℕ, actives v = 0 → Δ (update ζ i v) =
            f (update ζ i v) - (r * f (update ζ i none) + (1 - r) * f (update ζ i (some 0))) := by
          intro v hv
          have h3 : actives (update ζ i v i) = 0 := by rw [update_self, hv]
          have h4 : heldRefresh1 r i f (update ζ i v) =
              r * f (update ζ i none) + (1 - r) * f (update ζ i (some 0)) := by
            unfold heldRefresh1
            rw [ite_eq_left h3, update_idem, update_idem]
          simp only [hΔ, hf.2 _ (hst v hv), hg.2 _ (hst v hv), h4]
        have hMζ : M ζ = r * Δ (update ζ i none) + (1 - r) * Δ (update ζ i (some 0)) := ite_eq_left h0
        rw [hMζ, hv none rfl, hv (some 0) rfl]
        ring
      · exact ite_eq_right h0
  have h := congrFun hM0 η
  rw [stabAt_zero StabSpecAt_holds StabUniqueAt_holds hN (two_pos S)] at h
  have hMη : M η = r * Δ (update η i none) + (1 - r) * Δ (update η i (some 0)) := ite_eq_left hη
  rwa [hMη] at h

end Release
end StageB
end ArwLongrange
