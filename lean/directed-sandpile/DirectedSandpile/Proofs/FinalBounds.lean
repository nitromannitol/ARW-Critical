/-
Proves final_bounds, abs_final_le, abs_final_sub_le, odo_le.
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.Comparison

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

private theorem final_bounds_layer_nonneg (η : Config d) (n k : ℕ) (x : Site d) :
    0 ≤ layer η n k x := by
  cases k with
  | zero => simp [layer]
  | succ k =>
    simp only [layer]
    exact Int.ediv_nonneg (le_max_left _ _) (by omega)

private theorem final_bounds_odo_nonneg (η : Config d) (n : ℕ) (z : Pt d) : 0 ≤ odo η n z := by
  unfold odo
  split_ifs
  · exact le_rfl
  · exact final_bounds_layer_nonneg _ _ _ _

private theorem final_bounds_odo_prev (η : Config d) (n k : ℕ) (y : Site d) :
    odo η n ((k : ℤ) - 1, y) = layer η n k y := by
  cases k with
  | zero => simp [odo, layer]
  | succ j =>
    have h : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
    rw [h]
    simp [odo]

/-- The number `m` of the proof: the chips that a site has before it topples. -/
private theorem final_bounds_eq (η : Config d) (n : ℕ) (z : Pt d) (hz : 0 ≤ z.1) :
    ∃ m : ℤ, odo η n z = max 0 m / (2 * (d : ℤ) + 1) ∧
      final η n z = m - (2 * (d : ℤ) + 1) * odo η n z ∧ η z ≤ m := by
  obtain ⟨t, x⟩ := z
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  refine ⟨η ((k : ℤ), x) + chips n ((k : ℤ), x) + layer η n k x + nbr (layer η n k) x,
    ?_, ?_, ?_⟩
  · simp [odo, layer]
  · have h1 : (fun y => odo η n ((k : ℤ) - 1, y)) = layer η n k :=
      funext fun y => final_bounds_odo_prev η n k y
    unfold final T
    simp only
    rw [h1, final_bounds_odo_prev]
    ring
  · have h1 : 0 ≤ chips n (((k : ℤ), x) : Pt d) := by
      unfold chips
      split_ifs <;> omega
    have h2 : 0 ≤ layer η n k x := final_bounds_layer_nonneg _ _ _ _
    have h3 : 0 ≤ nbr (layer η n k) x :=
      Finset.sum_nonneg fun i _ =>
        add_nonneg (final_bounds_layer_nonneg _ _ _ _) (final_bounds_layer_nonneg _ _ _ _)
    omega

theorem final_bounds (η : Config d) (n : ℕ) (z : Pt d) (hz : 0 ≤ z.1) :
    final η n z ≤ 2 * (d : ℤ) ∧ (0 < odo η n z → 0 ≤ final η n z) ∧
      (odo η n z = 0 → η z ≤ final η n z) := by
  obtain ⟨m, ho, hf, hm⟩ := final_bounds_eq η n z hz
  have hq : (0 : ℤ) < 2 * (d : ℤ) + 1 := by omega
  have h1 := Int.emod_nonneg (max 0 m) hq.ne'
  have h2 := Int.emod_lt_of_pos (max 0 m) hq
  rw [Int.emod_def, ← ho] at h1 h2
  have h3 : m ≤ max 0 m := le_max_right _ _
  refine ⟨by linarith, fun hv => ?_, fun hv => ?_⟩
  · have hm0 : 0 < m := by
      by_contra h
      rw [max_eq_left (not_lt.mp h), Int.zero_ediv] at ho
      omega
    rw [max_eq_right hm0.le] at h1
    linarith
  · rw [hf, hv]
    linarith

theorem abs_final_le (η : Config d) (n : ℕ) (ηmin ηmax : ℤ) (hη : Bdd ηmin ηmax η)
    (hmax : ηmax ≤ 2 * (d : ℤ)) (z : Pt d) : |final η n z| ≤ 2 * (d : ℤ) + |ηmin| := by
  have h1 : -|ηmin| ≤ ηmin := neg_abs_le _
  have h2 : 0 ≤ |ηmin| := abs_nonneg _
  have h3 := (hη z).1
  have h4 := (hη z).2
  rw [abs_le]
  by_cases hz : 0 ≤ z.1
  · obtain ⟨ha, hb, hc⟩ := final_bounds η n z hz
    refine ⟨?_, by omega⟩
    rcases (final_bounds_odo_nonneg η n z).eq_or_lt with h | h
    · have := hc h.symm
      omega
    · have := hb h
      omega
  · have h0 : odo η n z = 0 := by simp [odo, not_le.mp hz]
    have h0' : ∀ y, odo η n (z.1 - 1, y) = 0 := fun y => by
      have : z.1 - 1 < 0 := by omega
      simp [odo, this]
    have hc : chips n z = 0 := by
      have : z ≠ 0 := fun h => hz (by rw [h]; exact le_rfl)
      simp [chips, this]
    have hf : final η n z = η z := by
      simp [final, T, nbr, h0, h0', hc]
    omega

theorem abs_final_sub_le (η : Config d) (n : ℕ) (ηmin ηmax : ℤ) (hη : Bdd ηmin ηmax η)
    (hmax : ηmax ≤ 2 * (d : ℤ)) (z : Pt d) (hz : 0 ≤ z.1) :
    |final η n z - η z| ≤ 2 * (d : ℤ) + |ηmin| := by
  have h1 : -|ηmin| ≤ ηmin := neg_abs_le _
  have h2 : 0 ≤ |ηmin| := abs_nonneg _
  have h3 := (hη z).1
  have h4 := (hη z).2
  obtain ⟨ha, hb, hc⟩ := final_bounds η n z hz
  rw [abs_le]
  refine ⟨?_, by omega⟩
  rcases (final_bounds_odo_nonneg η n z).eq_or_lt with h | h
  · have := hc h.symm
    omega
  · have := hb h
    omega

theorem odo_le (η : Config d) (n : ℕ) (A : Set (Pt d)) (hA : ∀ z ∈ A, 0 ≤ z.1) (g : Pt d → ℤ)
    (hg : ∀ z ∈ A, T g z + η z + chips n z ≤ 2 * (d : ℤ)) (hg0 : ∀ z ∈ A, 0 ≤ g z)
    (hb : ∀ z ∈ A, ∀ w ∈ parents z, w ∉ A → odo η n w ≤ g w) : ∀ z ∈ A, odo η n z ≤ g z := by
  intro z hz
  by_contra hcon
  have key : ∀ y ∈ {y | y ∈ A ∧ g y < odo η n y}, odo η n y ≤ g y := by
    refine comparison {y | y ∈ A ∧ g y < odo η n y} 0 (fun y hy => hA y hy.1)
      (fun y => η y + chips n y) (odo η n) g (fun y hy => ?_) (fun y hy => ?_)
      (fun y hy w hw hwB => ?_)
    · have h1 := (final_bounds η n y (hA y hy.1)).2.1 ((hg0 y hy.1).trans_lt hy.2)
      unfold final at h1
      linarith
    · have h1 := hg y hy.1
      linarith
    · by_cases hwA : w ∈ A
      · exact not_lt.mp fun h => hwB ⟨hwA, h⟩
      · exact hb y hy.1 w hw hwA
  exact hcon (key z ⟨hz, not_le.mp hcon⟩)

end DirectedSandpile
