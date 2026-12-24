/-
Domains which contain the box of half side `A R` have a limit box which contains the cube of
half side `A`.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

theorem FacesCover_holds : FacesCover := by
  intro d A W R lo hi hR hF hsub x hx
  rcases hF with ⟨_, hlo, hhi⟩ | ⟨z, n, hW, hlim⟩
  · intro i
    rw [hlo i, hhi i]
    exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
  have hpos : ∀ᶠ k in atTop, 0 < (R k : ℝ) := by
    filter_upwards [hR.eventually_ge_atTop 1] with k hk
    exact_mod_cast hk
  have hbox : ∀ (k : ℕ) (i : Fin d), z k i ≤ -((A * R k : ℕ) : ℤ) ∧
      ((A * R k : ℕ) : ℤ) ≤ z k i + n k := by
    intro k i
    have key : ∀ t : ℤ, -((A * R k : ℕ) : ℤ) ≤ t → t ≤ ((A * R k : ℕ) : ℤ) →
        z k i ≤ t ∧ t < z k i + n k := by
      intro t ht1 ht2
      have hmem : (fun _ : Fin d => t) ∈ nbox (0 : Site d) (A * R k) := by
        simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub, zero_add]
        exact fun _ => ⟨ht1, ht2⟩
      have h := hsub k (Finset.mem_coe.2 hmem)
      rw [(hW k).2, Finset.mem_coe, ArwDensity.shift, Finset.mem_map] at h
      obtain ⟨w, hw, he⟩ := h
      have hwi := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hw i)
      have hei : w i + z k i = t := congrFun he i
      omega
    have h0 : (0 : ℤ) ≤ ((A * R k : ℕ) : ℤ) := Int.natCast_nonneg _
    exact ⟨(key _ le_rfl (by omega)).1, (key _ (by omega) le_rfl).2.le⟩
  intro i
  have h1 : lo i ≤ ((-(A : ℝ) : ℝ) : EReal) := by
    refine le_of_tendsto (hlim i).1 ?_
    filter_upwards [hpos] with k hk
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hk]
    have : ((z k i : ℤ) : ℝ) ≤ ((-((A * R k : ℕ) : ℤ) : ℤ) : ℝ) := Int.cast_le.2 (hbox k i).1
    push_cast at this
    linarith
  have h2 : (((A : ℝ)) : EReal) ≤ hi i := by
    refine ge_of_tendsto (hlim i).2 ?_
    filter_upwards [hpos] with k hk
    rw [EReal.coe_le_coe_iff, le_div_iff₀ hk]
    have : ((((A * R k : ℕ) : ℤ)) : ℝ) ≤ ((z k i + n k : ℤ) : ℝ) := Int.cast_le.2 (hbox k i).2
    push_cast at this
    linarith
  have hxi := abs_lt.1 (hx i)
  exact ⟨h1.trans_lt (EReal.coe_lt_coe_iff.2 hxi.1),
    (EReal.coe_lt_coe_iff.2 hxi.2).trans_le h2⟩

end ArwPoint
