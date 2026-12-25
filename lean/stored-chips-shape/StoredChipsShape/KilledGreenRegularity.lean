import StoredChipsShape.KilledGreenSteps
import ArwPoint.OscInteriorSteps

/-! # `S_R` near the faces and away from the origin (`KilledGreenRegularity`, S l.373)

Away from the faces and from the origin the difference estimate for harmonic functions gives a
Lipschitz bound; near a face both values are small. The first clause of `PotentialCompactness` is
not used. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (centred)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

/-- Proof of `KilledGreenRegularity`. -/
theorem killedGreenRegularity_holds : KilledGreenBounds → KilledGreenRegularity := by
  intro h3a d hd J hJ
  have : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hface⟩ := killedGreen_face h3a d hd J hJ
  refine ⟨⟨A, hA, hface⟩, fun K hK hcube h0 => ?_⟩
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 h0
  set c : ℝ := ρ / d with hc
  have hc0 : 0 < c := div_pos hρ hd0
  have hcoord : ∀ x ∈ K, ∃ k, c ≤ |x k| := by
    intro x hx
    by_contra hcon
    have hlt : ∀ k, x k ^ 2 ≤ c ^ 2 := by
      intro k
      have h : |x k| < c := not_le.1 fun h => hcon ⟨k, h⟩
      exact sq_le_sq' (abs_lt.1 h).1.le (abs_lt.1 h).2.le
    have h1 : ‖x‖ ^ 2 ≤ d * c ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum fun k _ => hlt k).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (d : ℝ) * c ^ 2 < ρ ^ 2 := by
      have e : (d : ℝ) * c ^ 2 = ρ ^ 2 / d := by rw [hc]; field_simp
      rw [e]
      exact div_lt_self (pow_pos hρ 2) (by linarith)
    have h3 : ‖x‖ < ρ := by
      have := abs_lt_of_sq_lt_sq (h1.trans_lt h2) hρ.le
      rwa [abs_norm] at this
    exact hball (mem_ball_zero_iff.2 h3) hx
  obtain ⟨H, hH0, hH⟩ := killedGreen_far h3a d hd J hJ (c / 2) (by positivity)
  have hfloor : ∀ (R t : ℝ), |((⌊R * t⌋ : ℤ) : ℝ) - R * t| ≤ 1 := by
    intro R t
    have h1 := Int.floor_le (R * t)
    have h2 := Int.lt_floor_add_one (R * t)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hlow : ∀ (R t : ℝ), 0 < R → c ≤ |t| → R * c - 1 ≤ |((⌊R * t⌋ : ℤ) : ℝ)| := by
    intro R t hR ht
    have h1 : R * c ≤ |R * t| := by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left ht hR.le
    have h2 := abs_sub_abs_le_abs_sub (R * t) ((⌊R * t⌋ : ℤ) : ℝ)
    rw [abs_sub_comm (R * t)] at h2
    have := hfloor R t
    linarith
  have hsup : ∀ (z : Site d) (k : Fin d), |(z k : ℝ)| ≤ (supNorm z : ℝ) := by
    intro z k
    have h : (z k).natAbs ≤ supNorm z :=
      Finset.le_sup (f := fun k => (z k).natAbs) (Finset.mem_univ k)
    have h' : (((z k).natAbs : ℕ) : ℝ) ≤ (supNorm z : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  have hscale : Tendsto (fun n : ℕ => scale d n) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.2 hd0)).comp tendsto_natCast_atTop_atTop
  refine ⟨⟨H, ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn x hx
    have hR : 0 < scale d n := lt_of_lt_of_le one_pos (killedGreen_scale d hn)
    obtain ⟨k, hk⟩ := hcoord x hx
    change |greenS d J n (cellOf (scale d n) x)| ≤ H
    rw [abs_of_nonneg (killedGreen_nonneg hJ hn _)]
    refine hH n hn _ ?_
    have h1 := hlow _ _ hR hk
    have h2 := hsup (cellOf (scale d n) x) k
    change |((⌊scale d n * x k⌋ : ℤ) : ℝ)| ≤ _ at h2
    have : 0 ≤ c * scale d n := (mul_pos hc0 hR).le
    have : c / 2 * scale d n = c * scale d n / 2 := by ring
    have : scale d n * c = c * scale d n := mul_comm _ _
    linarith
  obtain ⟨CH, hCH, hHD⟩ := HarmDiff_holds d (by omega) 1 le_rfl
  set K0 : ℝ := CH * H * d with hK0
  have hK0pos : 0 < K0 := mul_pos (mul_pos hCH hH0) hd0
  set θ : ℝ := min ((J : ℝ) / 8) (min (ε / (4 * A)) (c / 2)) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hθJ : θ ≤ J / 8 := min_le_left _ _
  have hθε : θ ≤ ε / (4 * A) := (min_le_right _ _).trans (min_le_left _ _)
  have hθc : θ ≤ c / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set η : ℝ := min (θ / 4) (min (c / 8) (ε * (θ / 4) / (8 * K0))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηθ : η ≤ θ / 4 := min_le_left _ _
  have hηc : η ≤ c / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hηε : η ≤ ε * (θ / 4) / (8 * K0) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη0, ?_⟩
  set N : ℝ := 4 + 4 * A / ε + 12 / c + 6 / θ + 5 / (θ / 4) + 8 * K0 / (ε * (θ / 4)) + 1 with hN
  filter_upwards [eventually_ge_atTop 1, hscale.eventually_ge_atTop N] with n hn hRN x hx y hy hxy
  have hR : 0 < scale d n := lt_of_lt_of_le one_pos (killedGreen_scale d hn)
  set R : ℝ := scale d n with hRdef
  have p1 : 0 < 4 * A / ε := by positivity
  have p2 : 0 < 12 / c := by positivity
  have p3 : 0 < 6 / θ := by positivity
  have p4 : 0 < 5 / (θ / 4) := by positivity
  have p5 : 0 < 8 * K0 / (ε * (θ / 4)) := by positivity
  have r1 : 4 ≤ R := by linarith
  have r2 : 4 * A < R * ε := (div_lt_iff₀ hε).1 (by linarith)
  have r3 : 12 ≤ R * c := (div_le_iff₀ hc0).1 (by linarith)
  have r4 : 6 ≤ R * θ := (div_le_iff₀ hθ0).1 (by linarith)
  have r5 : 5 ≤ R * (θ / 4) := (div_le_iff₀ (by positivity)).1 (by linarith)
  have r6 : 8 * K0 < R * (ε * (θ / 4)) := (div_lt_iff₀ (by positivity)).1 (by linarith)
  set M : ℕ := ⌈(J : ℝ) * R⌉₊ with hM
  have hJM : (J : ℝ) * R ≤ M := Nat.le_ceil _
  set X : Site d := cellOf R x with hX
  set Y : Site d := cellOf R y with hY
  change |greenS d J n X - greenS d J n Y| < ε
  have hXY : ∀ k, |(X k : ℝ) - (Y k : ℝ)| ≤ R * η + 1 := by
    intro k
    have h1 : |x k - y k| ≤ η := by
      have h := PiLp.norm_apply_le (x - y) k
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h
      exact h.trans hxy.le
    have h2 : |R * x k - R * y k| ≤ R * η := by
      rw [← mul_sub, abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left h1 hR.le
    have h3 := Int.floor_le (R * x k)
    have h4 := Int.lt_floor_add_one (R * x k)
    have h5 := Int.floor_le (R * y k)
    have h6 := Int.lt_floor_add_one (R * y k)
    have h7 := abs_le.1 h2
    change |((⌊R * x k⌋ : ℤ) : ℝ) - ((⌊R * y k⌋ : ℤ) : ℝ)| ≤ R * η + 1
    exact abs_le.2 ⟨by linarith [h7.1], by linarith [h7.2]⟩
  have hclosed : ∀ u ∈ K, ∀ k, |((cellOf R u k : ℤ) : ℝ)| ≤ M := by
    intro u hu k
    have h1 := abs_le.1 (hcube u hu k)
    have h2 : R * u k ≤ M := by
      have := mul_le_mul_of_nonneg_left h1.2 hR.le
      linarith [mul_comm R (J : ℝ)]
    have h3 : -(M : ℝ) ≤ R * u k := by
      have := mul_le_mul_of_nonneg_left h1.1 hR.le
      linarith [mul_comm R (J : ℝ), mul_neg R (J : ℝ)]
    have h4 : (-(M : ℤ)) ≤ ⌊R * u k⌋ := Int.le_floor.2 (by exact_mod_cast h3)
    have h5 : -(M : ℝ) ≤ ((⌊R * u k⌋ : ℤ) : ℝ) := by exact_mod_cast h4
    exact abs_le.2 ⟨h5, (Int.floor_le _).trans h2⟩
  by_cases hnear : ∃ k, (M : ℝ) - R * θ ≤ |(X k : ℝ)|
  · obtain ⟨k, hk⟩ := hnear
    have hsmall : ∀ z : Site d, (M : ℝ) - (2 * (R * θ) + 1) ≤ |(z k : ℝ)| →
        greenS d J n z ≤ A * (2 * θ + 1 / R) := by
      intro z hz
      by_cases hzV : z ∈ killBox d J n
      · have h1 : (J : ℝ) * R / 2 ≤ |(z k : ℝ)| := by
          have h2 : R * θ ≤ R * (J / 8) := mul_le_mul_of_nonneg_left hθJ hR.le
          have h3 : 4 ≤ R * (J : ℝ) := by nlinarith
          linarith [mul_comm R (J : ℝ)]
        refine (hface n hn z hzV k h1).trans ?_
        rw [← hRdef, ← hM, div_le_iff₀ hR]
        have e : A * (2 * θ + 1 / R) * R = A * (2 * (R * θ) + 1) := by field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left (by linarith) hA.le
      · rw [killedGreen_off hzV]
        have : 0 ≤ 1 / R := (one_div_pos.2 hR).le
        exact mul_nonneg hA.le (by linarith)
    have hRη : R * η ≤ R * θ := mul_le_mul_of_nonneg_left (by linarith) hR.le
    have hRθ : 0 ≤ R * θ := (mul_pos hR hθ0).le
    have h1 := hsmall X (by linarith)
    have h2 := hsmall Y (by
      have h3 := abs_sub_abs_le_abs_sub (X k : ℝ) (Y k : ℝ)
      have := hXY k
      linarith)
    have hlt : A * (2 * θ + 1 / R) < ε := by
      have h3 : θ * (4 * A) ≤ ε := (le_div_iff₀ (by positivity)).1 hθε
      have h4 : A * (1 / R) < ε / 4 := by
        rw [mul_one_div, div_lt_iff₀ hR]
        linarith [mul_comm R ε]
      linarith
    have n1 := killedGreen_nonneg hJ hn X
    have n2 := killedGreen_nonneg hJ hn Y
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have hin : ∀ k, |(X k : ℝ)| < (M : ℝ) - R * θ := fun k =>
      not_le.1 fun h => hnear ⟨k, h⟩
    obtain ⟨k0, hk0⟩ := hcoord x hx
    have hXk0 : R * c - 1 ≤ |(X k0 : ℝ)| := hlow _ _ hR hk0
    set s : ℕ := ⌊R * (θ / 4)⌋₊ with hs
    have hsle : (s : ℝ) ≤ R * (θ / 4) := Nat.floor_le (by positivity)
    have hsge : R * (θ / 4) - 1 ≤ s := (Nat.sub_one_lt_floor _).le
    have hs4 : 4 ≤ s := Nat.le_floor (by push_cast; linarith)
    have hs0 : (0 : ℝ) < s := by
      have : (4 : ℝ) ≤ s := by exact_mod_cast hs4
      linarith
    set lo : Site d := fun i => min (X i) (Y i) with hlo
    set hi : Site d := fun i => max (X i) (Y i) with hhi
    have hgood : ∀ w : Site d, (∀ i, lo i ≤ w i ∧ w i ≤ hi i) → ∀ z : Site d,
        (∀ i, |z i - w i| ≤ (s : ℤ) + 1) →
        z ∈ killBox d J n ∧ z ≠ 0 ∧ c / 2 * R ≤ 1 + (supNorm z : ℝ) := by
      intro w hw z hz
      have hzX : ∀ i, |(z i : ℝ) - (X i : ℝ)| ≤ R * η + 1 + (s + 1) := by
        intro i
        have h1 : |w i - X i| ≤ |Y i - X i| := by
          have h := hw i
          simp only [hlo, hhi] at h
          rcases le_total (X i) (Y i) with e | e
          · rw [min_eq_left e, max_eq_right e] at h
            rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
            omega
          · rw [min_eq_right e, max_eq_left e] at h
            rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
            omega
        have h2 : |(w i : ℝ) - (X i : ℝ)| ≤ |(Y i : ℝ) - (X i : ℝ)| := by exact_mod_cast h1
        rw [abs_sub_comm (Y i : ℝ)] at h2
        have h3 : |(z i : ℝ) - (w i : ℝ)| ≤ (s : ℝ) + 1 := by exact_mod_cast hz i
        have h4 := abs_sub_le (z i : ℝ) (w i : ℝ) (X i : ℝ)
        have := hXY i
        linarith
      have hRη : R * η ≤ R * (θ / 4) := mul_le_mul_of_nonneg_left hηθ hR.le
      have hfar' : R * c / 2 ≤ |(z k0 : ℝ)| := by
        have h1 := abs_sub_abs_le_abs_sub (X k0 : ℝ) (z k0 : ℝ)
        rw [abs_sub_comm (X k0 : ℝ)] at h1
        have h2 := hzX k0
        have h3 : R * η ≤ R * (c / 8) := mul_le_mul_of_nonneg_left hηc hR.le
        have h4 : R * θ ≤ R * (c / 2) := mul_le_mul_of_nonneg_left hθc hR.le
        linarith
      have hmem : z ∈ killBox d J n := by
        refine killedGreen_mem.2 fun i => ?_
        have h1 := abs_sub_abs_le_abs_sub (z i : ℝ) (X i : ℝ)
        have h2 := hzX i
        have h3 := hin i
        have h4 : |(z i : ℝ)| < (M : ℝ) := by linarith
        rw [← hRdef, ← hM]
        exact_mod_cast h4
      refine ⟨hmem, fun e => ?_, ?_⟩
      · rw [e, Pi.zero_apply, Int.cast_zero, abs_zero] at hfar'
        linarith
      · have h1 := hsup z k0
        have e : c / 2 * R = R * c / 2 := by ring
        linarith
    have hstep : ∀ w : Site d, ∀ k : Fin d, (∀ i, lo i ≤ w i ∧ w i ≤ hi i) → w k + 1 ≤ hi k →
        |greenS d J n (w + Pi.single k 1) - greenS d J n w| ≤ CH * H / s := fun w k hw _ =>
      killedGreen_step hJ hn hH0 hHD hs4 w k fun z hz =>
        ⟨(hgood w hw z hz).1, (hgood w hw z hz).2.1, hH n hn z (hgood w hw z hz).2.2⟩
    have hpath := ArwPoint.box_path (greenS d J n) lo hi (CH * H / s) hstep X Y
      (fun i => ⟨min_le_left _ _, le_max_left _ _⟩) (fun i => ⟨min_le_right _ _, le_max_right _ _⟩)
    have hsum : ∑ i, (((X i - Y i).natAbs : ℕ) : ℝ) ≤ d * (R * η + 1) := by
      refine (Finset.sum_le_card_nsmul _ _ (R * η + 1) fun i _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      exact hXY i
    refine hpath.trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hsum (div_nonneg (mul_pos hCH hH0).le hs0.le)).trans_lt ?_
    have e : CH * H / s * (d * (R * η + 1)) = K0 * (R * η + 1) / s := by rw [hK0]; ring
    rw [e, div_lt_iff₀ hs0]
    have h1 : K0 * η ≤ ε * (θ / 4) / 8 := by
      have h := (le_div_iff₀ (by positivity)).1 hηε
      linarith
    have h2 : R * (K0 * η) ≤ R * (ε * (θ / 4) / 8) := mul_le_mul_of_nonneg_left h1 hR.le
    have h3 : R * (θ / 4) / 2 ≤ s := by linarith
    have h4 : ε * (R * (θ / 4) / 2) ≤ ε * s := mul_le_mul_of_nonneg_left h3 hε.le
    linarith

end HeightStacks.Shape
