import StoredChips.Network
import StoredChips.FirstCut
import ArwStacks.GreenBasic

/-
Taken from `lean/arw-stacks/ArwStacks/FirstLimit.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
`Limit` of `FirstCut.lean`: the constants of Step 1 have a limit in `[0, 1]` (l.611-613).
-/

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

open ArwStacks

namespace HeightStacks

namespace Fi

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

/-- A potential which dominates `t` times the potential of one has `D` at least `t D(1)`. -/
private lemma mul_dAbs_one_le {d : ℕ} (r : ℕ) (A : Finset (Site d)) (v : A → ℝ) (t : ℝ)
    (hG : ∀ i j, 0 ≤ greenMat d A i j) (hv : ∀ x, t ≤ v x) (_ht : 0 ≤ t) :
    t * dAbs r A (fun _ => 1) ≤ dAbs r A v := by
  unfold dAbs
  rw [← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  have h1 : 0 ≤ pot d A (fun _ => 1) x := by
    unfold pot Matrix.mulVec dotProduct
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hG x j) zero_le_one
  have h2 : t * pot d A (fun _ => 1) x ≤ pot d A v x := by
    unfold pot Matrix.mulVec dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (hv j) (hG x j)
  rw [abs_of_nonneg h1]
  exact h2.trans (le_abs_self _)

private lemma dAbs_neg {d : ℕ} (r : ℕ) (A : Finset (Site d)) (v : A → ℝ) :
    dAbs r A (fun x => -v x) = dAbs r A v := by
  unfold dAbs pot
  rw [show (fun x => -v x) = -v from rfl, Matrix.mulVec_neg]
  simp only [Pi.neg_apply, abs_neg]

/-- Changing the constant costs at most its change times `D(1)`. -/
private lemma dAbs_shift {d : ℕ} (r : ℕ) (A : Finset (Site d)) (u : A → ℝ) (a b : ℝ) :
    dAbs r A (fun x => u x - b) ≤ dAbs r A (fun x => u x - a) + |a - b| * dAbs r A (fun _ => 1) := by
  unfold dAbs
  rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  have h : pot d A (fun x => u x - b) x
      = pot d A (fun x => u x - a) x + (a - b) * pot d A (fun _ => 1) x := by
    have : (fun x => u x - b) = (fun x => u x - a) + (a - b) • fun _ : A => (1 : ℝ) := by
      funext y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    unfold pot
    rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, ← abs_mul]
  exact abs_add_le _ _

theorem Limit_of : ArwStacks.Fi.MassBounds → Limit Ht := by
  intro hMass d _ hd ν hProb hConc
  obtain ⟨c1, C1, hc1, r0, hmass⟩ := hMass d hd
  obtain ⟨CG, -, hGB⟩ := GreenBasicAll_holds d hd
  have hG : ∀ r : ℕ, 1 ≤ r → ∀ i j, 0 ≤ greenMat d (cube d r) i j := fun r hr i j =>
    ((hGB r hr 0 (cube d r) fun x hx => Finset.mem_map.2 ⟨x, hx, by simp⟩).2 i j).1
  set p : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 2) with hp
  have hp0 : ∀ j, 0 < p j := fun j => by simp only [hp]; positivity
  have hp2 : ∀ j, p j ≤ 1 / 2 := fun j =>
    one_div_le_one_div_of_le two_pos (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hplim : Tendsto p atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun j => ?_
    simp only [Function.comp, hp, Nat.cast_add, Nat.cast_one]
    ring
  have hstep : ∀ j : ℕ, ∃ r ≥ max j (max r0 1), ∃ c : ℝ,
      ENNReal.ofReal (1 - p j)
        < law d ν (cube d r) (close d r (cube d r) c (2 * p j)) := fun j =>
    hConc (p j) (p j) (hp0 j) (by linarith [hp2 j]) (hp0 j) (by linarith [hp2 j]) _
  choose r hr c hc using hstep
  have hrj : ∀ j, j ≤ r j := fun j => le_trans (le_max_left _ _) (hr j)
  have hr1 : ∀ j, 1 ≤ r j := fun j =>
    le_trans (le_trans (le_max_right r0 1) (le_max_right j _)) (hr j)
  have hm := fun j => hmass (r j) (le_trans (le_trans (le_max_left r0 1) (le_max_right j _)) (hr j))
  -- the constants are close to `[0, 1]`
  set dist : ℝ → ℝ := fun t => max (max (-t) (t - (topHgt Ht : ℝ))) 0 with hdist
  have hdc : ∀ j, dist (c j) * c1 ≤ 2 * p j := by
    intro j
    obtain ⟨ζ, hζ⟩ : (close (Ht := Ht) d (r j) (cube d (r j)) (c j) (2 * p j)).Nonempty := by
      refine nonempty_of_measure_ne_zero (μ := law d ν (cube d (r j))) fun h => ?_
      have := hc j
      rw [h] at this
      exact not_lt_zero this
    have hζ' : dAbs (r j) (cube d (r j)) (fun x => bitReal (ζ x) - c j) ≤ 2 * p j := hζ
    have hbit : ∀ b : Ht, 0 ≤ bitReal b ∧ bitReal b ≤ (topHgt Ht : ℝ) := fun b =>
      ⟨Nat.cast_nonneg _, Nat.cast_le.2 (hgt_le b)⟩
    have h0 : 0 ≤ dAbs (r j) (cube d (r j)) (fun _ => 1) := le_trans hc1.le (hm j).1
    have key : ∀ t : ℝ, 0 ≤ t → (t ≤ -c j ∨ t ≤ c j - (topHgt Ht : ℝ)) → t * c1 ≤ 2 * p j := by
      intro t ht h
      refine (mul_le_mul_of_nonneg_left (hm j).1 ht).trans ?_
      rcases h with h | h
      · exact (mul_dAbs_one_le _ _ _ t (hG _ (hr1 j))
          (fun x => by linarith [(hbit (ζ x)).1]) ht).trans hζ'
      · refine (mul_dAbs_one_le _ _ (fun x => -(bitReal (ζ x) - c j)) t (hG _ (hr1 j))
          (fun x => by linarith [(hbit (ζ x)).2]) ht).trans ?_
        rwa [dAbs_neg]
    have hcase : dist (c j) = 0 ∨ dist (c j) ≤ -c j ∨ dist (c j) ≤ c j - (topHgt Ht : ℝ) := by
      simp only [hdist]
      rcases max_choice (max (-c j) (c j - (topHgt Ht : ℝ))) 0 with h | h
      · rcases max_choice (-c j) (c j - (topHgt Ht : ℝ)) with h' | h'
        · exact Or.inr (Or.inl (h.trans h').le)
        · exact Or.inr (Or.inr (h.trans h').le)
      · exact Or.inl h
    rcases hcase with h | h
    · rw [h, zero_mul]
      linarith [hp0 j]
    · exact key _ (le_max_right _ _) h
  have hcI : ∀ j, c j ∈ Set.Icc (-(1 / c1)) ((topHgt Ht : ℝ) + 1 / c1) := by
    intro j
    have h1 : dist (c j) ≤ 1 / c1 := by
      rw [le_div_iff₀ hc1]
      linarith [hdc j, hp2 j]
    have h2 : -c j ≤ dist (c j) := le_trans (le_max_left _ _) (le_max_left _ _)
    have h3 : c j - (topHgt Ht : ℝ) ≤ dist (c j) := le_trans (le_max_right _ _) (le_max_left _ _)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ρ, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hcI
  have hρ : ρ ∈ Set.Icc (0 : ℝ) (topHgt Ht) := by
    have h1 : Tendsto (fun j => dist (c (φ j))) atTop (𝓝 (dist ρ)) := by
      have hcont : Continuous dist :=
        (continuous_neg.max (continuous_id.sub continuous_const)).max continuous_const
      exact (hcont.tendsto ρ).comp hlim
    have h2 : Tendsto (fun j => dist (c (φ j))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun j => 2 * p (φ j) / c1) atTop (𝓝 0) := by
        simpa using ((hplim.comp hφ.tendsto_atTop).const_mul 2).div_const c1
      exact squeeze_zero (fun j => le_max_right _ _)
        (fun j => (le_div_iff₀ hc1).2 (hdc (φ j))) h3
    have h4 := tendsto_nhds_unique h1 h2
    have h5 : -ρ ≤ dist ρ := le_trans (le_max_left _ _) (le_max_left _ _)
    have h6 : ρ - (topHgt Ht : ℝ) ≤ dist ρ := le_trans (le_max_right _ _) (le_max_left _ _)
    exact ⟨by linarith, by linarith⟩
  refine ⟨ρ, hρ, fun j => r (φ j),
    tendsto_atTop_mono (fun j => le_trans hφ.le_apply (hrj (φ j))) tendsto_id, fun ε hε => ?_⟩
  have herr : Tendsto (fun j => 2 * p (φ j) + |c (φ j) - ρ| * C1) atTop (𝓝 0) := by
    have h1 := (hplim.comp hφ.tendsto_atTop).const_mul 2
    have h2 := ((hlim.sub_const ρ).abs).mul_const C1
    simpa using h1.add h2
  have hzero : Tendsto (fun j => ENNReal.ofReal (p (φ j))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hplim.comp hφ.tendsto_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [herr.eventually_le_const hε] with j hj
  set k := φ j with hk
  have hsub : {η : cube d (r k) → Ht | ε < meanPot d (r k) ρ η}
      ⊆ (close d (r k) (cube d (r k)) (c k) (2 * p k))ᶜ := by
    intro η hη hmem
    have h1 : dAbs (r k) (cube d (r k)) (fun x => bitReal (η x) - c k) ≤ 2 * p k := hmem
    have h2 := dAbs_shift (r k) (cube d (r k)) (fun x => bitReal (η x)) (c k) ρ
    have h3 : |c k - ρ| * dAbs (r k) (cube d (r k)) (fun _ => 1) ≤ |c k - ρ| * C1 :=
      mul_le_mul_of_nonneg_left (hm k).2 (abs_nonneg _)
    have h4 : meanPot d (r k) ρ η
        = dAbs (r k) (cube d (r k)) (fun x => bitReal (η x) - ρ) := rfl
    have h5 : ε < meanPot d (r k) ρ η := hη
    linarith
  have := hProb (cube d (r k))
  refine (measure_mono hsub).trans ?_
  rw [prob_compl_eq_one_sub (Set.toFinite _).measurableSet, tsub_le_iff_left]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 - p k) + ENNReal.ofReal (p k) := by
        rw [← ENNReal.ofReal_add (by linarith [hp2 k]) (hp0 k).le, sub_add_cancel,
          ENNReal.ofReal_one]
    _ ≤ _ := by gcongr; exact (hc k).le

end Fi

end HeightStacks
