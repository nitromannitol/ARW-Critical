/-
Asymptotic equicontinuity of the rescaled odometers (l.835-849): two near points lie together in a
small cube inside the domain, where the oscillation bound applies, or both lie near a point outside it,
where the odometer is small.
-/
import ArwPoint.PiecesB

open Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology

namespace ArwPoint

variable {d : ℕ}

/-- A compact subset of the open cube stays away from its faces. -/
private lemma exists_margin {A : ℝ} {Kc : Set (E d)} (hKc : IsCompact Kc) (hKO : Kc ⊆ openCube d A) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Kc, ∀ i, |x i| ≤ A - η := by
  have hopen : IsOpen (openCube d A) := by
    have h : openCube d A = ⋂ i, {x : E d | |x i| < A} := by
      ext x
      simp [openCube]
    rw [h]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const
  obtain ⟨r, hr, hrO⟩ := hKc.exists_cthickening_subset_open hopen hKO
  refine ⟨r, hr, fun x hx i => ?_⟩
  set v : ℝ := if 0 ≤ x i then r else -r with hv
  have hmem : x + EuclideanSpace.single i v ∈ openCube d A := by
    refine hrO (Metric.mem_cthickening_of_dist_le _ x r Kc hx ?_)
    rw [dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs, hv]
    split_ifs <;> simp [abs_of_pos hr]
  have h : |x i + v| < A := by simpa using hmem i
  have hsum : |x i + v| = |x i| + r := by
    rw [hv]
    split_ifs with h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    · rw [abs_of_neg (not_le.1 h0), abs_of_neg (by linarith [not_le.1 h0]), neg_add, neg_neg]
  linarith

theorem Equicont_holds : Equicont := by
  intro hO hN d _ hd m A M p hA hM hp s hs Kc hKc hKO ε hε
  obtain ⟨C1, h1⟩ := hO d hd m A M p hA hM hp s hs
  obtain ⟨C2, h2⟩ := hN d hd m A M p hA hM hp s hs
  obtain ⟨η, hη, hmar⟩ := exists_margin hKc hKO
  set C := max (max C1 C2) 1 with hC
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC1 : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  set w := ε / (8 * C) with hw
  have hw0 : 0 < w := by positivity
  have hCw : C * w = ε / 8 := by rw [hw]; field_simp
  -- the scale `a1` near the outside, the smaller scale `b0` of the cube, and the distance `θ`
  set a1 := min (min 1 (η / 2)) (min w (w ^ 2)) with ha1
  have ha10 : 0 < a1 := lt_min (lt_min one_pos (by positivity)) (lt_min hw0 (by positivity))
  have ha11 : a1 ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have ha1η : a1 ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have ha1w : a1 ≤ w := (min_le_right _ _).trans (min_le_left _ _)
  have ha1w2 : a1 ≤ w ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  set τ := min (1 / 16 : ℝ) w with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) hw0
  have hτ1 : τ ≤ 1 / 16 := min_le_left _ _
  have hτw : τ ≤ w := min_le_right _ _
  set b0 := a1 * τ with hb0
  have hb00 : 0 < b0 := mul_pos ha10 hτ0
  have hb0a : b0 ≤ a1 / 16 := by
    have := mul_le_mul_of_nonneg_left hτ1 ha10.le
    rw [hb0]; linarith
  have hsmall (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ a1) : C * Real.sqrt t ≤ ε / 8 ∧ C * t ^ 2 ≤ ε / 8 := by
    constructor
    · rw [← hCw]
      refine mul_le_mul_of_nonneg_left ?_ hC0.le
      rw [Real.sqrt_le_left hw0.le]
      exact ht.trans ha1w2
    · rw [← hCw]
      refine mul_le_mul_of_nonneg_left ?_ hC0.le
      have : t ^ 2 ≤ t := by
        have := mul_le_mul_of_nonneg_left (ht.trans ha11) ht0
        rw [sq]; linarith
      exact this.trans (ht.trans ha1w)
  refine ⟨b0 * τ, mul_pos hb00 hτ0, ?_⟩
  have hR : Tendsto (fun k => (s.R k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.1
  filter_upwards [h1 (ε / 8) (by positivity) b0 hb00 (by linarith),
    h2 (ε / 8) (by positivity) a1 ha10 ha11,
    hR.eventually_ge_atTop (8 / b0), hR.eventually_ge_atTop (4 / η)] with k hk1 hk2 hRb hRη
  intro x y hx hy hxy
  set R : ℝ := (s.R k : ℝ) with hRdef
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hRb
  have hbR : 8 ≤ b0 * R := by rw [mul_comm]; exact (div_le_iff₀ hb00).1 hRb
  have hηR : 4 ≤ η * R := by rw [mul_comm]; exact (div_le_iff₀ hη).1 hRη
  have haR : 16 * (b0 * R) ≤ a1 * R := by
    have := mul_le_mul_of_nonneg_right hb0a hR0.le
    linarith
  have haη : a1 * R ≤ η * R / 2 := by
    have := mul_le_mul_of_nonneg_right ha1η hR0.le
    linarith
  set b : ℕ := ⌊b0 * R⌋₊ with hb
  set a : ℕ := ⌊a1 * R⌋₊ with ha
  have hbu : (b : ℝ) ≤ b0 * R := Nat.floor_le (by positivity)
  have hbl : b0 * R < b + 1 := Nat.lt_floor_add_one _
  have hau : (a : ℝ) ≤ a1 * R := Nat.floor_le (by positivity)
  have hal : a1 * R < a + 1 := Nat.lt_floor_add_one _
  have hb4 : 4 ≤ b := Nat.le_floor (by push_cast; linarith)
  have h4b : 4 * b ≤ a := Nat.le_floor (by push_cast; linarith)
  -- coordinates of the two sites
  have hbdd (z : Site d) (hz : scaled (s.R k) z ∈ Kc) (i : Fin d) : |(z i : ℝ)| ≤ (A - η) * R := by
    have h := hmar _ hz i
    simp only [scaled] at h
    rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0] at h
    exact h
  have hdiff (i : Fin d) : |(y i : ℝ) - x i| ≤ b0 * τ * R := by
    have h := (PiLp.norm_apply_le (scaled (s.R k) x - scaled (s.R k) y) i).trans hxy
    simp only [scaled, PiLp.sub_apply, Real.norm_eq_abs] at h
    rw [← hRdef, ← sub_div, abs_div, abs_of_pos hR0, div_le_iff₀ hR0, abs_sub_comm] at h
    exact h
  have hτR : b0 * τ * R ≤ b0 * R / 16 := by
    have := mul_le_mul_of_nonneg_left hτ1 (mul_pos hb00 hR0).le
    linarith
  have hyx (i : Fin d) : 8 * |y i - x i| ≤ (b : ℤ) := by
    have h : 8 * |(y i : ℝ) - x i| ≤ b := by
      have : (4 : ℝ) ≤ b := by exact_mod_cast hb4
      linarith [hdiff i]
    exact_mod_cast h
  -- the cube of side `b` around the two sites
  set z : Site d := fun i => x i - (b / 2 : ℕ) with hz
  have hcube (u : Site d) (hu : u ∈ ArwDensity.shift d z (cube d b)) (i : Fin d) :
      z i ≤ u i ∧ u i < z i + b := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hu
    have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hv i)
    simp only [Equiv.toEmbedding_apply, Equiv.coe_addRight, Pi.add_apply]
    omega
  have hin : ∀ u ∈ ArwDensity.shift d z (cube d b),
      u ∈ nbox (0 : Site d) (⌈A * R⌉₊ - 1) := by
    intro u hu
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have hxu : |u i - x i| ≤ (b : ℤ) := by
      have := hcube u hu i
      rw [abs_le]; simp only [hz] at this; omega
    have hu1 : |(u i : ℝ)| + 1 ≤ (⌈A * R⌉₊ : ℝ) := by
      have h3 : |(u i : ℝ) - x i| ≤ b := by exact_mod_cast hxu
      have h4 := abs_sub_abs_le_abs_sub (u i : ℝ) (x i)
      have h5 : A * R ≤ (⌈A * R⌉₊ : ℝ) := Nat.le_ceil _
      linarith [hbdd x hx i]
    have hu2 : |u i| + 1 ≤ (⌈A * R⌉₊ : ℤ) := by exact_mod_cast hu1
    have := abs_le.1 (le_refl |u i|)
    simp only [Pi.zero_apply]
    omega
  have hmid (u : Site d) (hu : ∀ i, 8 * |u i - x i| ≤ (b : ℤ)) :
      ∀ i, (z i : ℝ) + b / 4 ≤ u i ∧ (u i : ℝ) ≤ z i + 3 * b / 4 := by
    intro i
    have h := hu i
    have h' : |u i - x i| * 8 ≤ (b : ℤ) := by omega
    have habs := abs_le.1 (le_refl |u i - x i|)
    have key : 4 * z i + (b : ℤ) ≤ 4 * u i ∧ 4 * u i ≤ 4 * z i + 3 * (b : ℤ) := by
      simp only [hz]
      omega
    have k1 : 4 * (z i : ℝ) + b ≤ 4 * u i := by exact_mod_cast key.1
    have k2 : 4 * (u i : ℝ) ≤ 4 * z i + 3 * b := by exact_mod_cast key.2
    constructor <;> linarith
  have hsup (u v : Site d) (n : ℕ) (h : ∀ i, |u i - v i| ≤ (n : ℤ)) : supNorm (u - v) ≤ n :=
    Finset.sup_le fun i _ => by
      have := abs_le.1 (h i)
      simp only [Pi.sub_apply]
      omega
  have hR2 : (0 : ℝ) ≤ R ^ 2 := by positivity
  by_cases hsub : (ArwDensity.shift d z (cube d b) : Set (Site d)) ⊆ (s.t k).V
  · have h := hk1 z hin hsub x y (hmid x fun i => by simp) (hmid y hyx)
    refine h.trans (?_ : R ^ 2 * _ ≤ ε * R ^ 2)
    rw [mul_comm ε]
    refine mul_le_mul_of_nonneg_left ?_ hR2
    obtain ⟨e1, e2⟩ := hsmall b0 hb00.le (by linarith)
    have e3 : C * ((supNorm (x - y) : ℝ) / b) ≤ ε / 4 := by
      have hn : (supNorm (x - y) : ℝ) ≤ b0 * τ * R := by
        have h : supNorm (x - y) ≤ ⌊b0 * τ * R⌋₊ := hsup x y _ fun i => by
          have h : (((x i - y i).natAbs : ℕ) : ℝ) ≤ b0 * τ * R := by
            rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, abs_sub_comm]
            exact hdiff i
          rw [Int.abs_eq_natAbs]
          exact_mod_cast Nat.le_floor h
        exact (Nat.cast_le.2 h).trans (Nat.floor_le (by positivity))
      have hb1 : (4 : ℝ) ≤ b := by exact_mod_cast hb4
      have hr : (supNorm (x - y) : ℝ) / b ≤ 2 * w := by
        rw [div_le_iff₀ (by positivity)]
        have e4 : b0 * τ * R ≤ b0 * R * w := by
          have := mul_le_mul_of_nonneg_left hτw (mul_pos hb00 hR0).le
          linarith
        have e5 : b0 * R * w ≤ 2 * b * w :=
          mul_le_mul_of_nonneg_right (by linarith) hw0.le
        linarith
      have := mul_le_mul_of_nonneg_left hr hC0.le
      linarith
    have f1 : C1 * Real.sqrt b0 ≤ C * Real.sqrt b0 :=
      mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg _)
    have f2 : C1 * b0 ^ 2 ≤ C * b0 ^ 2 := mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)
    have f3 : C1 * (supNorm (x - y) : ℝ) / b ≤ C * ((supNorm (x - y) : ℝ) / b) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hC1 (by positivity)
    change C1 * Real.sqrt b0 + C1 * b0 ^ 2 + C1 * (supNorm (x - y) : ℝ) / b + ε / 8 ≤ ε
    linarith
  · obtain ⟨q, hq, hqV⟩ := Set.not_subset.1 hsub
    have hsmallu (u : Site d) (hu : scaled (s.R k) u ∈ Kc) (huq : ∀ i, |u i - q i| ≤ (b : ℤ)) :
        ((s.t k).u u : ℝ) ≤ ε * R ^ 2 := by
      have hbox (i : Fin d) : |u i| + (a : ℤ) + 2 ≤ (⌈A * R⌉₊ : ℤ) := by
        have h : |(u i : ℝ)| + a + 2 ≤ (⌈A * R⌉₊ : ℝ) := by
          have h5 : A * R ≤ (⌈A * R⌉₊ : ℝ) := Nat.le_ceil _
          linarith [hbdd u hu i]
        exact_mod_cast h
      have hsn := hsup u q b huq
      have h := hk2 u q hbox hqV (show 4 * supNorm (u - q) ≤ a by omega)
      refine h.trans (?_ : R ^ 2 * _ ≤ ε * R ^ 2)
      rw [mul_comm ε]
      refine mul_le_mul_of_nonneg_left ?_ hR2
      obtain ⟨e1, e2⟩ := hsmall a1 ha10.le le_rfl
      have e3 : C * ((supNorm (u - q) : ℝ) / a) ≤ ε / 4 := by
        have ha1' : (16 : ℝ) ≤ a := by
          have : 16 ≤ a := by omega
          exact_mod_cast this
        have hr : (supNorm (u - q) : ℝ) / a ≤ 2 * w := by
          rw [div_le_iff₀ (by positivity)]
          have hn : (supNorm (u - q) : ℝ) ≤ b := by exact_mod_cast hsn
          have e4 : b0 * R ≤ a1 * R * w := by
            have := mul_le_mul_of_nonneg_left hτw (mul_pos ha10 hR0).le
            rw [hb0]; linarith
          have e5 : a1 * R * w ≤ 2 * a * w :=
            mul_le_mul_of_nonneg_right (by linarith) hw0.le
          linarith
        have := mul_le_mul_of_nonneg_left hr hC0.le
        linarith
      have f1 : C2 * Real.sqrt a1 ≤ C * Real.sqrt a1 :=
        mul_le_mul_of_nonneg_right hC2 (Real.sqrt_nonneg _)
      have f2 : C2 * a1 ^ 2 ≤ C * a1 ^ 2 := mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
      have f3 : C2 * (supNorm (u - q) : ℝ) / a ≤ C * ((supNorm (u - q) : ℝ) / a) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hC2 (by positivity)
      change C2 * a1 ^ 2 + C2 * Real.sqrt a1 + ε / 8 + C2 * (supNorm (u - q) : ℝ) / a ≤ ε
      linarith
    have hux := hsmallu x hx fun i => by
      have := hcube q hq i
      rw [abs_le]; simp only [hz] at this; omega
    have huy := hsmallu y hy fun i => by
      have := hcube q hq i
      have h8 := hyx i
      have habs := abs_le.1 (le_refl |y i - x i|)
      rw [abs_le]; simp only [hz] at this; omega
    have h0x : (0 : ℝ) ≤ (s.t k).u x := Nat.cast_nonneg _
    have h0y : (0 : ℝ) ≤ (s.t k).u y := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith

end ArwPoint
