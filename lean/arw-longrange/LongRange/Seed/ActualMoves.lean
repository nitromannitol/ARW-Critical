/-
One instruction of a stack, and the jumps of one site listed by their targets.
-/
import LongRange.Seed.ActualPath
import LongRange.Model.BridgePiece

set_option autoImplicit false

open ArwMonotonicity ArwDensity
open ArwLongrange.StageB.BoxLegal (departures_ofSteps)

namespace ArwLongrange.StageB.Actual

variable {d : ℕ}

lemma move_sleep (ins : Site d → ℕ → Step d) (η : Conf (Site d)) (x y : Site d) (t : ℕ)
    (h : ins x t = none) :
    move x (ofSteps ins x t) η y = if y = x then sleepTry (η x) else η y := by
  simp [ofSteps, h, move, attempt, Function.update_apply]

lemma move_jump (ins : Site d → ℕ → Step d) (η : Conf (Site d)) (x y v : Site d) (t : ℕ)
    (h : ins x t = some v) :
    move x (ofSteps ins x t) η y
      = if y = x + v then arrive (leave η x y) else leave η x y := by
  have : ofSteps ins x t = some (some (x + v)) := by simp [ofSteps, h]
  rw [this]
  change Function.update (leave η x) (x + v) (arrive (leave η x (x + v))) y = _
  rw [Function.update_apply]
  split
  · rename_i e; rw [e]
  · rfl

lemma ofSteps_eq_some (ins : Site d → ℕ → Step d) (x y : Site d) (j : ℕ) :
    ofSteps ins x j = some (some y) ↔ ∃ v, ins x j = some v ∧ x + v = y := by
  unfold ofSteps
  cases h : ins x j <;> simp

/-- The jumps of `x` from `t` to the `c`-th jump after `t`, by their targets. -/
lemma hits_eq_countP (ins : Site d → ℕ → Step d) (x y : Site d)
    (hf : {j | ins x j ≠ none}.Infinite) (w : List (Fin 2)) (t c D r : ℕ)
    (ht : departures (ofSteps ins) x t = D)
    (hT : departures (ofSteps ins) x (t + r) = D + c) :
    hits ins x y t r
      = ((List.range c).map fun i =>
          (w ++ [Fin.ofNat 2 i], x + gapDir (ins x) (D + i))).countP
            fun q => decide (q.2 = y) := by
  rw [departures_ofSteps] at ht hT
  set p : ℕ → Prop := fun i => ins x i ≠ none with hp
  change Nat.count p t = D at ht
  change Nat.count p (t + r) = D + c at hT
  have hset : ((Finset.Ico t (t + r)).filter fun j => ofSteps ins x j = some (some y))
      = ((Finset.range c).filter fun i => x + gapDir (ins x) (D + i) = y).image
          fun i => Nat.nth p (D + i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range,
      ofSteps_eq_some]
    constructor
    · rintro ⟨⟨h1, h2⟩, v, hv, hy⟩
      have hpj : p j := by simp [hp, hv]
      have hD : D ≤ Nat.count p j := ht ▸ Nat.count_monotone p h1
      have hlt : Nat.count p j < D + c := hT ▸ Nat.count_strict_mono hpj h2
      have hn : Nat.nth p (D + (Nat.count p j - D)) = j := by
        rw [Nat.add_sub_cancel' hD]; exact Nat.nth_count hpj
      refine ⟨Nat.count p j - D, ⟨by omega, ?_⟩, hn⟩
      have : gapDir (ins x) (D + (Nat.count p j - D)) = v := by
        change (ins x (Nat.nth p (D + (Nat.count p j - D)))).getD 0 = v
        rw [hn, hv]; rfl
      rw [this]; exact hy
    · rintro ⟨i, ⟨hi, hy⟩, rfl⟩
      have hmem : p (Nat.nth p (D + i)) := Nat.nth_mem_of_infinite hf _
      have hc : Nat.count p (Nat.nth p (D + i)) = D + i := Nat.count_nth_of_infinite hf _
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_contra h
        have := Nat.count_strict_mono hmem (not_le.1 h)
        omega
      · by_contra h
        have := Nat.count_monotone p (not_lt.1 h)
        omega
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hmem
        refine ⟨v, hv, ?_⟩
        have : gapDir (ins x) (D + i) = v := by
          change (ins x (Nat.nth p (D + i))).getD 0 = v
          rw [hv]; rfl
        rwa [this] at hy
  unfold hits
  rw [hset, Finset.card_image_of_injective _ fun i i' h =>
    Nat.add_left_cancel (Nat.nth_injective hf h), List.countP_map, List.countP_eq_length_filter]
  rfl

lemma jumpCount_eq_sum (a : Site d → Bool) (ins : Site d → ℕ → Step d) (l : List (Site d))
    (U : Finset (Site d)) (h : l.toFinset ⊆ U) :
    jumpCount ins l = ∑ z ∈ U, departures (ofSteps ins) z (l.count z) := by
  rw [(BridgePiece_holds d (seedInit a) ins).2.2.1]
  refine Finset.sum_subset h fun z _ hz => ?_
  rw [List.count_eq_zero.2 fun H => hz (List.mem_toFinset.2 H)]
  simp [departures]

end ArwLongrange.StageB.Actual
