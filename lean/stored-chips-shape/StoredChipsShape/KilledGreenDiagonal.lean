import StoredChipsShape.Claims
import StoredChipsThreshold.Claims

/-!
# The diagonal sequence and the fields on the cells (S l.376)
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

/-- One sequence which is eventually a subsequence of a good sequence for every property. -/
lemma greenLimit_diag (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ j (f : ℕ → ℕ), StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧ P j (f ∘ g)) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧ ∀ j, ∃ f τ : ℕ → ℕ,
      P j f ∧ Tendsto τ atTop atTop ∧ ∀ᶠ k in atTop, δ k = f (τ k) := by
  choose σ hσm hσP using hstep
  let Φ : ℕ → {f : ℕ → ℕ // StrictMono f} :=
    Nat.rec ⟨id, strictMono_id⟩ fun j f => ⟨f.1 ∘ σ j f.1 f.2, f.2.comp (hσm j f.1 f.2)⟩
  have hsub : ∀ j m, j ≤ m → ∃ h : ℕ → ℕ, StrictMono h ∧ (Φ m).1 = (Φ j).1 ∘ h := by
    intro j m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ m _ ih =>
      obtain ⟨h, hh, e⟩ := ih
      refine ⟨h ∘ σ m (Φ m).1 (Φ m).2, hh.comp (hσm _ _ _), ?_⟩
      change (Φ m).1 ∘ σ m (Φ m).1 (Φ m).2 = _
      conv_lhs => arg 1; rw [e]
      rfl
  refine ⟨fun k => (Φ (k + 1)).1 k, strictMono_nat_of_lt_succ fun k => ?_, fun j => ?_⟩
  · exact (Φ (k + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self k) ((hσm (k + 1) _ _).id_le (k + 1)))
  have h : ∀ k, ∃ m, k ≥ j → k ≤ m ∧ (Φ (k + 1)).1 k = (Φ (j + 1)).1 m := by
    intro k
    by_cases hk : k ≥ j
    · obtain ⟨h, hh, e⟩ := hsub (j + 1) (k + 1) (Nat.succ_le_succ hk)
      exact ⟨h k, fun _ => ⟨hh.id_le k, congrFun e k⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose τ hτ using h
  refine ⟨(Φ (j + 1)).1, τ, hσP j (Φ j).1 (Φ j).2,
    tendsto_atTop_mono' atTop ?_ tendsto_id, ?_⟩
  · filter_upwards [eventually_ge_atTop j] with k hk using (hτ k hk).1
  · filter_upwards [eventually_ge_atTop j] with k hk using (hτ k hk).2

variable {d J : ℕ}

/-- The scale tends to infinity. -/
lemma greenLimit_scale [NeZero d] : Tendsto (fun n : ℕ => scale d n) atTop atTop :=
  (tendsto_rpow_atTop (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))))).comp
    tendsto_natCast_atTop_atTop

lemma greenLimit_mem {n : ℕ} {z : Site d} :
    z ∈ killBox d J n ↔ ∀ i, -(⌈(J : ℝ) * scale d n⌉₊ : ℤ) < z i ∧
      z i < (⌈(J : ℝ) * scale d n⌉₊ : ℤ) := by
  simp [killBox, StoredChips.centred, Fintype.mem_piFinset]

private lemma green_nonneg [NeZero d] (h0 : KilledWalkGreenBounds) (n : ℕ) (x y : Site d) :
    0 ≤ greenAt d (killBox d J n) x y := by
  obtain ⟨C, -, h⟩ := (h0 d).1
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈(J : ℝ) * scale d n⌉₊ := ⟨_, rfl⟩
  refine ((h (2 * m + 1) (by omega) (fun _ => -(m : ℤ)) (killBox d J n) ?_).2 x y).1
  intro z hz
  rw [greenLimit_mem, ← hm] at hz
  refine Finset.mem_map.2 ⟨fun i => z i + m, Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
  · have := hz i
    exact Finset.mem_Ico.2 ⟨by omega, by push_cast; omega⟩
  · funext i
    show z i + m + -(m : ℤ) = z i
    omega

lemma greenLimit_nonneg [NeZero d] (h0 : KilledWalkGreenBounds) (n : ℕ) (y : Pt d) :
    0 ≤ scaledGreen d J n y :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (green_nonneg h0 _ _ _)

lemma greenLimit_out {n : ℕ} {z : Site d} (hz : z ∉ killBox d J n) : greenS d J n z = 0 := by
  unfold greenS greenAt
  rw [dite_eq_right (fun h => hz h.2), mul_zero]

/-- A function of the cell that vanishes off the box is integrable. -/
lemma greenLimit_step [NeZero d] (h0a : CellsAndLaplacian) {n : ℕ} (hn : 1 ≤ n) (f : Site d → ℝ)
    (hf : ∀ z ∉ killBox d J n, f z = 0) :
    Measurable (fun y : Pt d => f (cellOf (scale d n) y)) ∧
      Integrable (fun y : Pt d => f (cellOf (scale d n) y)) := by
  have hR : 0 < scale d n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have e : (fun y : Pt d => f (cellOf (scale d n) y)) = fun y => ∑ z ∈ killBox d J n,
      {y : Pt d | cellOf (scale d n) y = z}.indicator (fun _ => f z) y := by
    funext y
    by_cases hy : cellOf (scale d n) y ∈ killBox d J n
    · rw [Finset.sum_eq_single_of_mem _ hy fun z _ hz => ?_]
      · exact (Set.indicator_of_mem (show y ∈ {y' : Pt d | cellOf (scale d n) y'
          = cellOf (scale d n) y} from rfl)
          (fun _ => f (cellOf (scale d n) y))).symm
      · exact Set.indicator_of_notMem (fun h => hz (Eq.symm h)) _
    · rw [hf _ hy, Finset.sum_eq_zero fun z hz => ?_]
      exact Set.indicator_of_notMem (fun h => hy ((show cellOf (scale d n) y = z from h) ▸ hz)) _
  have hc := (h0a d).1 _ hR
  rw [e]
  refine ⟨Finset.measurable_sum _ fun z _ => measurable_const.indicator (hc z).1,
    integrable_finsetSum _ fun z _ => ?_⟩
  refine (integrable_indicator_iff (hc z).1).2 (integrableOn_const ?_)
  rw [(hc z).2]
  exact ENNReal.ofReal_ne_top

end HeightStacks.Shape
