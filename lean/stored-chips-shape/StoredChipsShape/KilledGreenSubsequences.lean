import StoredChipsShape.KilledGreenDiagonal

/-!
# Subsequential limits of the rescaled Green function (S l.376)

Clamping a point to the closed cube changes `S_R` by at most `C / R`. So `S_R` is equicontinuous on
every compact set without the origin, and a diagonal subsequence converges there. With the bound on
the integral over small balls the convergence holds in `L¹`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d J : ℕ}

/-- Every point clamped to the closed cube. -/
private noncomputable def clamp (J : ℕ) (y : Pt d) : Pt d :=
  WithLp.toLp 2 fun i => max (-(J : ℝ)) (min (J : ℝ) (y i))

private lemma clamp_dist (y y' : Pt d) : dist (clamp J y) (clamp J y') ≤ dist y y' := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2)
  show |max (-(J : ℝ)) (min (J : ℝ) (y i)) - max (-(J : ℝ)) (min (J : ℝ) (y' i))|
    ≤ |y i - y' i|
  rw [max_comm (-(J : ℝ)) (min (J : ℝ) (y i)), max_comm (-(J : ℝ)) (min (J : ℝ) (y' i))]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

private lemma clamp_ne (hJ : 1 ≤ J) {y : Pt d} (hy : y ≠ 0) : clamp J y ≠ 0 := by
  intro h
  refine hy (PiLp.ext fun i => ?_)
  have hi : max (-(J : ℝ)) (min (J : ℝ) (y i)) = 0 := congrArg (fun p : Pt d => p i) h
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  show y i = 0
  rcases le_total (J : ℝ) (y i) with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith)] at hi
    linarith
  · rw [min_eq_right h1] at hi
    rcases le_total (-(J : ℝ)) (y i) with h2 | h2
    · rwa [max_eq_right h2] at hi
    · rw [max_eq_left h2] at hi
      linarith

/-- Near the faces of the cube and outside it `S_R` is at most `C / R`. -/
lemma greenLimit_face [NeZero d] (h3b : KilledGreenRegularity) (hd : 2 ≤ d) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ y : Pt d, (∃ i, (J : ℝ) ≤ |y i|) →
      scaledGreen d J n y ≤ C / scale d n := by
  obtain ⟨⟨C, hC, h⟩, -⟩ := h3b d hd J hJ
  refine ⟨C, hC, ?_⟩
  filter_upwards [(greenLimit_scale (d := d)).eventually_ge_atTop 2, eventually_ge_atTop 1]
    with n hR hn y hy
  obtain ⟨i, hi⟩ := hy
  have hR0 : 0 < scale d n := by linarith
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJR : 2 ≤ (J : ℝ) * scale d n := by nlinarith
  by_cases hx : cellOf (scale d n) y ∈ killBox d J n
  swap
  · unfold scaledGreen
    rw [greenLimit_out hx]
    exact (div_pos hC hR0).le
  have hm1 := Nat.le_ceil ((J : ℝ) * scale d n)
  have hm2 := Nat.ceil_lt_add_one (show 0 ≤ (J : ℝ) * scale d n by linarith)
  obtain ⟨hlo, hhi⟩ := greenLimit_mem.1 hx i
  rcases le_abs.1 hi with hpos | hneg
  · have h1 : (J : ℝ) * scale d n ≤ scale d n * y i := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hpos hR0.le
    have h2 : (⌈(J : ℝ) * scale d n⌉₊ : ℤ) - 1 ≤ cellOf (scale d n) y i := by
      refine Int.le_floor.2 ?_
      push_cast
      linarith
    have h3 : cellOf (scale d n) y i = (⌈(J : ℝ) * scale d n⌉₊ : ℤ) - 1 := by omega
    have h4 : |(cellOf (scale d n) y i : ℝ)| = (⌈(J : ℝ) * scale d n⌉₊ : ℝ) - 1 := by
      rw [h3]
      push_cast
      exact abs_of_nonneg (by linarith)
    refine (h n hn _ hx i (by rw [h4]; linarith)).trans_eq ?_
    rw [h4]
    ring
  · exfalso
    have h1 : scale d n * y i ≤ -((J : ℝ) * scale d n) := by
      have := mul_le_mul_of_nonneg_left (show y i ≤ -(J : ℝ) by linarith) hR0.le
      linarith
    have h2 : (cellOf (scale d n) y i : ℝ) ≤ scale d n * y i := Int.floor_le _
    have h3 : -(⌈(J : ℝ) * scale d n⌉₊ : ℤ) + 1 ≤ cellOf (scale d n) y i := by omega
    have h4 : -(⌈(J : ℝ) * scale d n⌉₊ : ℝ) + 1 ≤ (cellOf (scale d n) y i : ℝ) := by
      exact_mod_cast h3
    linarith

/-- `S_R` is bounded and equicontinuous on every compact set without the origin. -/
private lemma equi [NeZero d] (h3b : KilledGreenRegularity) (h0 : KilledWalkGreenBounds)
    (hd : 2 ≤ d) (hJ : 1 ≤ J)
    (K : Set (Pt d)) (hK : IsCompact K) (hK0 : (0 : Pt d) ∉ K) :
    AsymEquicont K (scaledGreen d J) := by
  obtain ⟨C, hC, hface⟩ := greenLimit_face h3b hd hJ
  have hcont : Continuous (clamp (d := d) J) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
      rw [NNReal.coe_one, one_mul]
      exact clamp_dist y y').continuous
  obtain ⟨⟨M, hM⟩, heq⟩ := (h3b d hd J hJ).2 (clamp J '' K) (hK.image hcont)
    (by
      rintro x ⟨y, -, rfl⟩ i
      show |max (-(J : ℝ)) (min (J : ℝ) (y i))| ≤ J
      have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    (by
      rintro ⟨y, hy, h⟩
      exact clamp_ne hJ (fun h' => hK0 (by rwa [h'] at hy)) h)
  have hsmall : ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, ∀ y : Pt d,
      |scaledGreen d J n y - scaledGreen d J n (clamp J y)| ≤ e := by
    intro e he
    have htend : Tendsto (fun n : ℕ => C / scale d n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop greenLimit_scale
    filter_upwards [hface, htend.eventually (Iic_mem_nhds he)] with n hn hne y
    by_cases hy : ∀ i, |y i| ≤ J
    · have : clamp J y = y := by
        refine PiLp.ext fun i => ?_
        obtain ⟨h1, h2⟩ := abs_le.1 (hy i)
        show max (-(J : ℝ)) (min (J : ℝ) (y i)) = y i
        rw [min_eq_right h2, max_eq_right h1]
      rw [this, sub_self, abs_zero]
      exact he.le
    · push Not at hy
      obtain ⟨i, hi⟩ := hy
      have hc : (J : ℝ) ≤ |clamp J y i| := by
        show (J : ℝ) ≤ |max (-(J : ℝ)) (min (J : ℝ) (y i))|
        have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
        rcases lt_abs.1 hi with h | h
        · rw [min_eq_left h.le, max_eq_right (by linarith), abs_of_nonneg hJ0]
        · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_of_nonneg hJ0]
      have a := hn y ⟨i, hi.le⟩
      have b := hn (clamp J y) ⟨i, hc⟩
      have a0 := greenLimit_nonneg h0 (J := J) n y
      have b0 := greenLimit_nonneg h0 (J := J) n (clamp J y)
      have hne' : C / scale d n ≤ e := hne
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨M + 1, ?_⟩, fun e he => ?_⟩
  · filter_upwards [hM, hsmall 1 one_pos] with n h1 h2 y hy
    have a := h1 _ (Set.mem_image_of_mem _ hy)
    have b := h2 y
    rw [abs_le] at a b ⊢
    exact ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩
  · obtain ⟨η, hη, h⟩ := heq (e / 3) (by positivity)
    refine ⟨η, hη, ?_⟩
    filter_upwards [h, hsmall (e / 4) (by positivity)] with n h1 h2 x hx y hy hxy
    have a := h1 _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hy)
      (lt_of_le_of_lt (clamp_dist x y) hxy)
    have b := h2 x
    have c := h2 y
    rw [abs_lt] at a ⊢
    rw [abs_le] at b c
    exact ⟨by linarith [a.1, b.1, c.2], by linarith [a.2, b.2, c.1]⟩

/-- Every subsequence has a further one that converges to a function continuous off the origin. -/
lemma greenLimit_sub [NeZero d] (h3b : KilledGreenRegularity) (h0 : KilledWalkGreenBounds)
    (h0b : CompactnessAndLine) (hd : 2 ≤ d) (hJ : 1 ≤ J)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ S : Pt d → ℝ, ContinuousOn S {0}ᶜ ∧
      (∀ x : Pt d, x ≠ 0 → Tendsto (fun k => scaledGreen d J (φ (ψ k)) x) atTop (𝓝 (S x))) ∧
      TendstoLocallyUniformlyOn (fun k => scaledGreen d J (φ (ψ k))) S atTop {0}ᶜ := by
  set K : ℕ → Set (Pt d) := fun j =>
    Metric.closedBall 0 (j + 1) ∩ {x | ((j : ℝ) + 1)⁻¹ ≤ ‖x‖} with hKdef
  have hKc : ∀ j, IsCompact (K j) := fun j =>
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hK0 : ∀ j, (0 : Pt d) ∉ K j := by
    intro j h
    have h1 : ((j : ℝ) + 1)⁻¹ ≤ ‖(0 : Pt d)‖ := h.2
    rw [norm_zero] at h1
    exact absurd h1 (not_le.2 (by positivity))
  obtain ⟨ψ, hψ, hdiag⟩ := greenLimit_diag (fun j f => ∃ G : Pt d → ℝ, ContinuousOn G (K j) ∧
      TendstoUniformlyOn (fun k => scaledGreen d J (φ (f k))) G atTop (K j)) (fun j f hf => by
    have h := equi h3b h0 hd hJ (K j) (hKc j) (hK0 j)
    have ht := (hφ.comp hf).tendsto_atTop
    obtain ⟨g, hg, G, hG, hu⟩ := h0b.1 d (K j) (hKc j) (fun k => scaledGreen d J (φ (f k)))
      ⟨h.1.imp fun M hM => ht.eventually hM, fun e he => by
        obtain ⟨η, hη, hh⟩ := h.2 e he
        exact ⟨η, hη, ht.eventually hh⟩⟩
    exact ⟨g, hg, G, hG, hu⟩)
  have hlim : ∀ j, ∃ G : Pt d → ℝ, ContinuousOn G (K j) ∧
      TendstoUniformlyOn (fun k => scaledGreen d J (φ (ψ k))) G atTop (K j) := by
    intro j
    obtain ⟨f, τ, ⟨G, hG, hu⟩, hτ, heq⟩ := hdiag j
    refine ⟨G, hG, fun u hu' => ?_⟩
    filter_upwards [hτ.eventually (hu u hu'), heq] with k hk he x hx
    rw [he]
    exact hk x hx
  choose G hGc hGu using hlim
  have hmem : ∀ x : Pt d, x ≠ 0 → ∀ᶠ j : ℕ in atTop, K j ∈ 𝓝 x := by
    intro x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (max ‖x‖ ‖x‖⁻¹)] with j hj
    have h1 : ‖x‖ < (j : ℝ) + 1 := by linarith [le_max_left ‖x‖ ‖x‖⁻¹]
    have h2 : ((j : ℝ) + 1)⁻¹ < ‖x‖ :=
      inv_lt_of_inv_lt₀ hx0 (by linarith [le_max_right ‖x‖ ‖x‖⁻¹])
    refine Filter.inter_mem (mem_of_superset (Metric.isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 h1)) Metric.ball_subset_closedBall) ?_
    exact mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds h2)
      fun y (hy : ((j : ℝ) + 1)⁻¹ < ‖y‖) => hy.le
  set S : Pt d → ℝ := fun x => limUnder atTop fun k => scaledGreen d J (φ (ψ k)) x with hS
  have hSG : ∀ j, ∀ x ∈ K j, S x = G j x := fun j x hx => ((hGu j).tendsto_at hx).limUnder_eq
  have hcont : ContinuousOn S {0}ᶜ := by
    intro x hx
    obtain ⟨j, hj⟩ := (hmem x hx).exists
    have h1 : ContinuousAt (G j) x := (hGc j).continuousAt hj
    exact (h1.congr (mem_of_superset hj fun y hy => (hSG j y hy).symm)).continuousWithinAt
  refine ⟨ψ, hψ, S, hcont, fun x hx => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := (hmem x hx).exists
    have h := (hGu j).tendsto_at (mem_of_mem_nhds hj)
    rwa [← hSG j x (mem_of_mem_nhds hj)] at h
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton).2
      fun L hL hLc => ?_
    refine hLc.induction_on (p := fun t =>
      TendstoUniformlyOn (fun k => scaledGreen d J (φ (ψ k))) S atTop t)
      (fun u hu => by simp) (fun s t hst h => h.mono hst)
      (fun s t hs ht => fun u hu => by
        filter_upwards [hs u hu, ht u hu] with k h1 h2 x hx
        exact hx.elim (h1 x) (h2 x)) fun x hx => ?_
    obtain ⟨j, hj⟩ := (hmem x (hL hx)).exists
    exact ⟨K j, mem_nhdsWithin_of_mem_nhds hj,
      ((hGu j).congr_right fun y hy => (hSG j y hy).symm)⟩

end HeightStacks.Shape
