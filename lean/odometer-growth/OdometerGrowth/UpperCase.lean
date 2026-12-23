import OdometerGrowth.ManyHighContacts
import OdometerGrowth.FrontierCount
import OdometerGrowth.BallVanish
import RandomSandpile.Proofs.Sec5.MuBounded

/-!
# The first case: the open odometer is `o(n²)`

A value of order `n²` gives slopes of volume of order `n^d`, all touching at sites where the value
is at least half as high. Such sites lie in one of finitely many small balls inside `W`, where the
volume of their slopes is `o(n^d)`, or near the boundary of `n W`, where there are few sites and
each has bounded volume of slopes.
-/

noncomputable section

open MeasureTheory Metric Filter
open scoped Pointwise ENNReal

namespace OdometerGrowth

variable {d : ℕ}

/-- A ball around a point of `W` which is not contained in `W` contains a boundary point. -/
private theorem exists_mem_frontier_of_not_ball_subset {W : Set (Rd d)} {y : Rd d} {ρ : ℝ}
    (hρ : 0 < ρ) (hy : y ∈ W) (h : ¬ ball y ρ ⊆ W) : ∃ f ∈ frontier W, dist y f ≤ ρ := by
  by_contra hcon
  have hfr : ∀ f ∈ ball y ρ, f ∉ frontier W := fun f hf hff =>
    hcon ⟨f, hff, by rw [dist_comm]; exact (mem_ball.mp hf).le⟩
  have hsub : ball y ρ ⊆ interior W ∪ (closure W)ᶜ := by
    intro f hf
    by_cases hc : f ∈ closure W
    · exact Or.inl (by_contra fun hi => hfr f hf ⟨hc, hi⟩)
    · exact Or.inr hc
  have hyi : y ∈ interior W :=
    by_contra fun hi => hfr y (mem_ball_self hρ) ⟨subset_closure hy, hi⟩
  have := (convex_ball y ρ).isPreconnected.subset_left_of_subset_union isOpen_interior
    isClosed_closure.isOpen_compl
    (Set.disjoint_compl_right_iff_subset.mpr (interior_subset.trans subset_closure)) hsub
    ⟨y, mem_ball_self hρ, hyi⟩
  exact h (this.trans interior_subset)

/-- In the first case the open odometer is `o(n²)`. -/
theorem upperCase : UpperCase := by
  classical
  intro d hd M η hη hU W hW hfr ε hε
  obtain ⟨K, κ5, -, hκ5, h5⟩ := manyHighContacts d hd M W hW
  obtain ⟨C, R₀, hbd⟩ := RandomSandpile.freeOdometerUpperBound_of_oneDim
    RandomSandpile.oneDimToppling d hd W hW M
  have hηM : ∀ x, η x ≤ M := fun x => (le_abs_self _).trans (hη x)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set B : ℝ := (|(M : ℝ)| / d) ^ d with hB
  have hB0 : 0 ≤ B := by positivity
  set β : ℝ := (κ5 * ε) ^ d with hβ
  have hβ0 : 0 < β := pow_pos (mul_pos hκ5 hε) d
  set κ4 : ℝ := β / (4 * (B + 1)) with hκ4
  have hκ40 : 0 < κ4 := by positivity
  obtain ⟨ρ4, hρ4, hF⟩ := frontierCount d (by omega) W hW hfr κ4 hκ40
  obtain ⟨α, hα, h6'⟩ := ballVanish d hd M (ε / 2) (by positivity)
  set ρ : ℝ := min α ρ4 with hρ
  have hρ0 : 0 < ρ := lt_min hα hρ4
  set S : Set (Rd d) := {y | ball y ρ4 ⊆ W} with hS
  have hStb : TotallyBounded S := by
    have hSW : S ⊆ W := fun y hy => hy (mem_ball_self hρ4)
    exact (hW.subset hSW).isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨t, htS, htfin, hcov⟩ := finite_approx_of_totallyBounded hStb ρ hρ0
  set T := htfin.toFinset with hT
  set κ6 : ℝ := β / (4 * (T.card + 1)) with hκ6
  have hκ60 : 0 < κ6 := by positivity
  have htW : ∀ a ∈ T, ball a ρ ⊆ W := fun a ha =>
    (ball_subset_ball (min_le_right _ _)).trans (htS (htfin.mem_toFinset.mp ha))
  have hballs := (eventually_all_finset T).mpr fun a ha =>
    h6' η hη hU W hW a ρ hρ0 (min_le_left _ _) (htW a ha) κ6 hκ60
  filter_upwards [hF, hballs, eventually_ge_atTop 1] with n hFn hBn hn
  intro x₀
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨hsub, h5'⟩ := h5 η hη n hn
  obtain ⟨hne, -, -⟩ := hbd η hηM n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set v : Site d → ℤ := vOpen η (discretize W n) with hv
  set D : Set (Site d) := boxZ (K * n) with hD
  have hx₀ : 0 < v x₀ := by
    have h : (0 : ℝ) < v x₀ := lt_of_le_of_lt (by positivity) hcon
    exact_mod_cast h
  have hlow := h5' x₀ hx₀
  set X : Set (Site d) := {x | x ∈ discretize W n ∧ v x₀ ≤ 2 * v x} with hX
  set F := hFn.1.toFinset.filter (fun x => x ∈ X) with hFdef
  set w : Site d → ℝ := fun y => (v y : ℝ) with hw
  have hcover : (⋃ x ∈ X, supGrad w x D) ⊆
      (⋃ a ∈ T, ⋃ x ∈ {x | x ∈ discretize (ball a ρ) n ∧ ε / 2 * (n : ℝ) ^ 2 ≤ (v x : ℝ)},
        supGrad w x D) ∪ ⋃ x ∈ F, supGrad w x D := by
    intro p hp
    obtain ⟨x, hx, hp⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨y, hyW, hy⟩ := Set.mem_smul_set.mp hx.1
    by_cases hball : ball y ρ4 ⊆ W
    · obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.mp (hcov hball)
      refine Or.inl (Set.mem_iUnion₂.mpr ⟨a, htfin.mem_toFinset.mpr ha,
        Set.mem_iUnion₂.mpr ⟨x, ⟨Set.mem_smul_set.mpr ⟨y, hya, hy⟩, ?_⟩, hp⟩⟩)
      have h : (v x₀ : ℝ) ≤ 2 * (v x : ℝ) := by exact_mod_cast hx.2
      linarith
    · obtain ⟨f, hf, hdist⟩ := exists_mem_frontier_of_not_ball_subset hρ4 hyW hball
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨?_, hx⟩, hp⟩)
      exact hFn.1.mem_toFinset.mpr
        (Set.mem_smul_set.mpr ⟨y, mem_cthickening_of_dist_le y f ρ4 _ hf hdist, hy⟩)
  have hfirst : volume (⋃ a ∈ T,
      ⋃ x ∈ {x | x ∈ discretize (ball a ρ) n ∧ ε / 2 * (n : ℝ) ^ 2 ≤ (v x : ℝ)},
        supGrad w x D) ≤ ENNReal.ofReal (T.card * (κ6 * (n : ℝ) ^ d)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
    exact hBn a ha D ((show discretize (ball a ρ) n ⊆ discretize W n from
      fun x hx => Set.smul_set_mono (htW a ha) hx).trans hsub)
  have hone : ∀ x ∈ F, volume (supGrad w x D) ≤ ENNReal.ofReal B := by
    intro x hx
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).2
    refine (RandomSandpile.supGradVolumeLe d D w x (hsub hxX.1)).1.trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hvx : 0 < v x := by have := hxX.2; omega
    have hlap : -M ≤ lap v x := by
      rcases RandomSandpile.neg_le_lap_freeOdometer hne x with h | h
      · have h' : -(discretize W n).indicator η x ≤ lap v x := h
        have h0 : (discretize W n).indicator η x = η x := Set.indicator_of_mem hxX.1 η
        rw [h0] at h'
        have := hηM x
        omega
      · have h' : v x = 0 := h
        omega
    have hcast : RandomSandpile.lapR w x = (lap v x : ℝ) := by
      simp [RandomSandpile.lapR, LatticeProb.nbrSum, lap, hw, LatticeProb.unit, unit]
    have hle : max (-RandomSandpile.lapR w x) 0 ≤ |(M : ℝ)| := by
      refine max_le ?_ (abs_nonneg _)
      rw [hcast]
      have h : -(M : ℝ) ≤ (lap v x : ℝ) := by exact_mod_cast hlap
      linarith [le_abs_self (M : ℝ)]
    exact pow_le_pow_left₀ (div_nonneg (le_max_right _ _) hd0.le)
      (div_le_div_of_nonneg_right hle hd0.le) d
  have hsecond : volume (⋃ x ∈ F, supGrad w x D) ≤
      ENNReal.ofReal (κ4 * (n : ℝ) ^ d * B) := by
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ hone).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_trans ?_ hFn.2) hB0)
    rw [Set.ncard_eq_toFinset_card _ hFn.1]
    exact_mod_cast Finset.card_filter_le _ _
  have htotal : volume (⋃ x ∈ X, supGrad w x D) ≤
      ENNReal.ofReal (T.card * (κ6 * (n : ℝ) ^ d) + κ4 * (n : ℝ) ^ d * B) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add hfirst hsecond))
  have hbelow : β * (n : ℝ) ^ d ≤ (κ5 * (v x₀ : ℝ) / n) ^ d := by
    rw [hβ, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [le_div_iff₀ hn0]
    have := mul_le_mul_of_nonneg_left hcon.le hκ5.le
    nlinarith
  have hfinal := (ENNReal.ofReal_le_ofReal hbelow).trans (hlow.trans htotal)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfinal
  have h1 : (T.card : ℝ) * κ6 ≤ β / 4 := by
    rw [hκ6, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hβ0]
  have h2 : κ4 * B ≤ β / 4 := by
    rw [hκ4, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hβ0, hB0]
  have hnd : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hn0 d
  have h3 := mul_le_mul_of_nonneg_right h1 hnd.le
  have h4' := mul_le_mul_of_nonneg_right h2 hnd.le
  nlinarith [mul_pos hβ0 hnd]

end OdometerGrowth

#print axioms OdometerGrowth.upperCase
