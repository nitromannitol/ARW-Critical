/-
A point of the open cube which is not in the limit box of domains that are cubes is a limit of
lattice points outside the domains.
-/
import ArwPoint.KilledBoxAux

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

/-- Points to the left of the faces `a k / R k`, whose limit is at least `c`, and close to `c`. -/
private lemma tendsto_min_face {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hR1 : ∀ k, 1 ≤ R k)
    {a : ℕ → ℤ} {l : EReal} (ha : Tendsto (fun k => (((a k : ℝ) / R k : ℝ) : EReal)) atTop (𝓝 l))
    {c : ℝ} (hc : (c : EReal) ≤ l) :
    Tendsto (fun k => (min ⌊(R k : ℝ) * c⌋ (a k - 1) : ℝ) / R k) atTop (𝓝 c) := by
  have hR0 : ∀ k, (0 : ℝ) < R k := fun k => by exact_mod_cast hR1 k
  have hf := tendsto_floor_div hR hR1 c
  have h1 : Tendsto (fun k => (1 : ℝ) / R k) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hR
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hm : (((b + c) / 2 : ℝ) : EReal) < l :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) hc
    filter_upwards [hf.eventually_const_lt hb, ha.eventually_const_lt hm,
      h1.eventually_lt_const (show (0 : ℝ) < (c - b) / 2 by linarith)] with k k1 k2 k3
    rw [EReal.coe_lt_coe_iff] at k2
    rw [← min_div_div_right (hR0 k).le]
    refine lt_min k1 ?_
    rw [sub_div]
    linarith
  · filter_upwards [hf.eventually_lt_const hb] with k hk
    refine lt_of_le_of_lt ?_ hk
    exact div_le_div_of_nonneg_right (min_le_left _ _) (hR0 k).le

/-- The same to the right of faces whose limit is at most `c`. -/
private lemma tendsto_max_face {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hR1 : ∀ k, 1 ≤ R k)
    {a : ℕ → ℤ} {l : EReal} (ha : Tendsto (fun k => (((a k : ℝ) / R k : ℝ) : EReal)) atTop (𝓝 l))
    {c : ℝ} (hc : l ≤ (c : EReal)) :
    Tendsto (fun k => (max ⌊(R k : ℝ) * c⌋ (a k) : ℝ) / R k) atTop (𝓝 c) := by
  have hR0 : ∀ k, (0 : ℝ) < R k := fun k => by exact_mod_cast hR1 k
  have hf := tendsto_floor_div hR hR1 c
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hf.eventually_const_lt hb] with k hk
    refine lt_of_lt_of_le hk ?_
    exact div_le_div_of_nonneg_right (le_max_left _ _) (hR0 k).le
  · have hm : l < (b : EReal) := lt_of_le_of_lt hc (EReal.coe_lt_coe_iff.2 hb)
    filter_upwards [hf.eventually_lt_const hb, ha.eventually_lt_const hm] with k k1 k2
    rw [EReal.coe_lt_coe_iff] at k2
    rw [← max_div_div_right (hR0 k).le]
    exact max_lt k1 k2

theorem FacesOutside_holds : FacesOutside := by
  intro d A W R lo hi hR hfaces x hx hout
  rcases hfaces with ⟨-, hlo, hhi⟩ | ⟨z0, n, hW, hlim⟩
  · exact absurd (fun i => by rw [hlo i, hhi i]; exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩)
      hout
  obtain ⟨i, hi'⟩ : ∃ i, (x i : EReal) ≤ lo i ∨ hi i ≤ (x i : EReal) := by
    by_contra h
    push Not at h
    exact hout h
  -- the scales may vanish at finitely many places
  set R' : ℕ → ℕ := fun k => max (R k) 1 with hR'
  have hR'1 : ∀ k, 1 ≤ R' k := fun k => le_max_right _ _
  have hRR : ∀ᶠ k in atTop, R' k = R k :=
    (hR.eventually_ge_atTop 1).mono fun k hk => max_eq_left hk
  have hR't : Tendsto R' atTop atTop := hR.congr' (hRR.mono fun k hk => hk.symm)
  -- the coordinate which leaves the domain
  obtain ⟨w, hwt, hwW⟩ : ∃ w : ℕ → ℤ, Tendsto (fun k => (w k : ℝ) / R' k) atTop (𝓝 (x i)) ∧
      ∀ k, w k < z0 k i ∨ z0 k i + n k ≤ w k := by
    rcases hi' with h | h
    · refine ⟨fun k => min ⌊(R' k : ℝ) * x i⌋ (z0 k i - 1), ?_, fun k => Or.inl ((min_le_right _ _).trans_lt (by omega))⟩
      have ha : Tendsto (fun k => (((z0 k i : ℝ) / R' k : ℝ) : EReal)) atTop (𝓝 (lo i)) :=
        (hlim i).1.congr' (hRR.mono fun k hk => by simp only [hk])
      simpa using tendsto_min_face hR't hR'1 ha h
    · refine ⟨fun k => max ⌊(R' k : ℝ) * x i⌋ (z0 k i + n k), ?_,
        fun k => Or.inr (le_max_right _ _)⟩
      have ha : Tendsto (fun k => ((((z0 k i + n k : ℤ) : ℝ) / R' k : ℝ) : EReal)) atTop
          (𝓝 (hi i)) := (hlim i).2.congr'
          (hRR.mono fun k hk => by simp only [hk, Int.cast_add, Int.cast_natCast])
      simpa using tendsto_max_face hR't hR'1 ha h
  refine ⟨fun k => Function.update (fun j => ⌊(R' k : ℝ) * x j⌋) i (w k), fun k => ?_, ?_⟩
  · rw [(hW k).2]
    intro h
    have hmem : ∀ j, z0 k j ≤ Function.update (fun j => ⌊(R' k : ℝ) * x j⌋) i (w k) j ∧
        Function.update (fun j => ⌊(R' k : ℝ) * x j⌋) i (w k) j < z0 k j + n k := by
      intro j
      simp only [ArwDensity.shift, cube, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Fintype.mem_piFinset, Finset.mem_Ico] at h
      obtain ⟨y, hy, e⟩ := h
      rw [← e]
      have := hy j
      simp only [Equiv.toEmbedding_apply, Equiv.coe_addRight, Pi.add_apply]
      omega
    have := hmem i
    rw [Function.update_self] at this
    rcases hwW k with h | h <;> omega
  have hz : Tendsto (fun k => scaled (R' k)
      (Function.update (fun j => ⌊(R' k : ℝ) * x j⌋) i (w k))) atTop (𝓝 x) := by
    refine ((PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).tendsto (WithLp.ofLp x)).comp
      (tendsto_pi_nhds.2 fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simpa using hwt
    · simpa [Function.update_of_ne hj] using tendsto_floor_div hR't hR'1 (x j)
  exact hz.congr' (hRR.mono fun k hk => by simp only [hk])

end ArwPoint
