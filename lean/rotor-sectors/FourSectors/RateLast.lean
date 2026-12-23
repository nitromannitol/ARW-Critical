import FourSectors.StatementsRate
import FourSectors.Last
import FourSectors.Sizes

/-! # The angular error from the intermediate statements

Let a site far from the origin make an angle with the nearest ray which is large compared with `√(log ρ / ρ)`.
A first entry from another direction is moved inwards by `⌈√(r log r)⌉` repetitions, to a site with one visit
whose depth is a large multiple of `log r`, where the gradient estimate forces more than one visit. -/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter

namespace RateLastProofs

private lemma toC_sub' (a b : Z2) : toC (a - b) = toC a - toC b := by
  apply Complex.ext <;> simp [toC]

private lemma inner_toC' (a b : Z2) : Inner.inner ℝ (toC a) (toC b) = (a 0 : ℝ) * b 0 + (a 1 : ℝ) * b 1 := by
  simp [Complex.inner, toC]
  ring

private lemma beta_le (θ : ℝ) (h : |θ| ≤ Real.pi) : beta θ ≤ Real.pi / 2 := by
  have hpi := Real.pi_pos
  unfold beta
  refine (min_le_left _ _).trans ?_
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total 0 θ with h0 | h0
  · refine (min_le_left _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  · refine (min_le_right _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)

/-- A sector keeps a margin of a quarter of the distance to the rays. -/
private lemma inSector_margin (θ : ℝ) (σ : Fin 4) (h : InSector 0 θ σ) (hb : 0 < beta θ) :
    InSector (beta θ / 4) θ σ := by
  have hpi := Real.pi_pos
  have h1 : beta θ ≤ |θ - Real.pi / 2| := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : beta θ ≤ |θ + Real.pi / 2| := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : beta θ ≤ |θ - 3 * Real.pi / 4| := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : beta θ ≤ |θ + 3 * Real.pi / 4| := (min_le_right _ _).trans (min_le_right _ _)
  match σ, h with
  | 0, h =>
    have h' : |θ| < Real.pi / 2 - 0 := h
    show |θ| < Real.pi / 2 - beta θ / 4
    obtain ⟨a, b⟩ := abs_lt.1 h'
    rw [abs_of_nonpos (by linarith)] at h1
    rw [abs_of_nonneg (by linarith)] at h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  | 1, h =>
    have h' : Real.pi / 2 + 0 < θ ∧ θ < 3 * Real.pi / 4 - 0 := h
    show Real.pi / 2 + beta θ / 4 < θ ∧ θ < 3 * Real.pi / 4 - beta θ / 4
    obtain ⟨a, b⟩ := h'
    rw [abs_of_nonneg (by linarith)] at h1
    rw [abs_of_nonpos (by linarith)] at h3
    exact ⟨by linarith, by linarith⟩
  | 2, h =>
    have h' : 3 * Real.pi / 4 + 0 < |θ| := h
    show 3 * Real.pi / 4 + beta θ / 4 < |θ|
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0] at h' ⊢
      rw [abs_of_nonneg (by linarith)] at h3
      linarith
    · rw [abs_of_nonpos h0] at h' ⊢
      rw [abs_of_nonpos (by linarith)] at h4
      linarith
  | 3, h =>
    have h' : -(3 * Real.pi / 4) + 0 < θ ∧ θ < -(Real.pi / 2) - 0 := h
    show -(3 * Real.pi / 4) + beta θ / 4 < θ ∧ θ < -(Real.pi / 2) - beta θ / 4
    obtain ⟨a, b⟩ := h'
    rw [abs_of_nonpos (by linarith)] at h2
    rw [abs_of_nonneg (by linarith)] at h4
    exact ⟨by linarith, by linarith⟩

/-- All thresholds on the radius. -/
private lemma large (rB r2 r3 Cs : ℝ) (hCs : 0 < Cs) : ∀ᶠ r : ℝ in atTop,
    100 ≤ r ∧ rB ≤ r ∧ r2 + 1 ≤ r ∧ r3 ≤ r ∧ 1 ≤ Real.log r ∧ 2304 * Real.log r ≤ r
      ∧ Cs * Real.log r + 1 ≤ r / 4 := by
  have h0 := Real.isLittleO_log_id_atTop.bound (c := 1 / 2304) (by positivity)
  have h1 := Real.isLittleO_log_id_atTop.bound (c := 1 / (8 * Cs)) (by positivity)
  filter_upwards [h0, h1, eventually_ge_atTop (100 : ℝ), eventually_ge_atTop rB, eventually_ge_atTop (r2 + 1),
    eventually_ge_atTop r3, Real.tendsto_log_atTop.eventually_ge_atTop 1] with r h0 h1 h100 hR h2 h3 hlog
  have hl0 : 0 ≤ Real.log r := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  rw [Real.norm_of_nonneg hl0, id, Real.norm_of_nonneg hr0] at h0 h1
  refine ⟨h100, hR, h2, h3, hlog, by linarith, ?_⟩
  have h4 : Cs * Real.log r ≤ Cs * (1 / (8 * Cs) * r) := mul_le_mul_of_nonneg_left h1 hCs.le
  have h5 : Cs * (1 / (8 * Cs) * r) = r / 8 := by field_simp
  linarith

/-- A depth which is a large multiple of the logarithm contradicts an odometer equal to zero. -/
private lemma depth_contra {K H h : ℝ} (hK : 0 < K) (hH : 1 ≤ H) (hh : (4 * K + 4) * H ≤ h)
    (hle : h ^ 2 / 2 ≤ K * (1 + (h + H) * H)) : False := by
  have hH0 : 0 ≤ H := by linarith
  have hh0 : 0 ≤ h := (mul_nonneg (by linarith) hH0).trans hh
  have h1 : h * ((4 * K + 4) * H) ≤ h * h := mul_le_mul_of_nonneg_left hh hh0
  have h2 : (K + 2) * H * ((4 * K + 4) * H) ≤ (K + 2) * H * h :=
    mul_le_mul_of_nonneg_left hh (mul_nonneg (by linarith) hH0)
  have hHH : 1 ≤ H * H := one_le_mul_of_one_le_of_one_le hH hH
  have h3 : K * 1 ≤ K * (H * H) := mul_le_mul_of_nonneg_left hHH hK.le
  have h4 : 0 ≤ K * K * (H * H) := mul_nonneg (mul_nonneg hK.le hK.le) (mul_nonneg hH0 hH0)
  nlinarith

end RateLastProofs

set_option maxHeartbeats 1000000 in
-- one long assembly with many linear estimates
open RateLastProofs LastProofs EntryProofs StepProofs SizesAux in
/-- **The angular error** from the intermediate statements. -/
theorem rate_of (hS : ShapeLog) (hF : FineGradient) (hD : DirectionRate) (hE : Entry) (hC : ColourChain) :
    RateTheorem := by
  have hpi := Real.pi_pos
  obtain ⟨Cs, r2, hCs, hr2, hshape⟩ := hS
  obtain ⟨K, r3, hK, hfine⟩ := hF
  have hdir : ∀ w ∈ allShifts, ∃ C r₀ : ℝ, 0 < C ∧ ∀ G : Agg, r₀ ≤ G.r → ∀ x : Z2, G.r / 2 ≤ zdNorm x →
      x ∈ Dset G w → Inner.inner ℝ (toC x) (toC w) / zdNorm x ≤ C * Real.sqrt (Real.log G.r / G.r) :=
    fun w hw => hD w (allShifts_spec w hw).1
  choose C1 r1 hC1 hr1 using hdir
  obtain ⟨CB, hCB⟩ : ∃ CB : ℝ, CB = ∑ w ∈ allShifts.attach, C1 w.1 w.2 := ⟨_, rfl⟩
  obtain ⟨rB, hrB⟩ : ∃ rB : ℝ, rB = ∑ w ∈ allShifts.attach, |r1 w.1 w.2| := ⟨_, rfl⟩
  have hCB0 : 0 ≤ CB := by
    rw [hCB]
    exact Finset.sum_nonneg fun w _ => (hC1 w.1 w.2).le
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = 8 * Real.pi * (3 * CB + 18) + 4 * Real.pi * (4 * K + 4 + Cs + 8) := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by
    rw [hCf]
    positivity
  obtain ⟨rs, hrs⟩ := eventually_atTop.1 (RateLastProofs.large rB r2 r3 Cs hCs)
  -- the finitely many small aggregates
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, N0 = ⌈Real.pi * rs ^ 2⌉₊ + 1 := ⟨_, rfl⟩
  have hfin : (⋃ n ∈ Finset.range N0, EntryProofs.occ n).Finite :=
    (Finset.range N0).finite_toSet.biUnion fun n _ => occ_finite n
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ x ∈ hfin.toFinset, zdNorm x := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine ⟨Cf, M + 1, fun z hz σ hσ hnot => ?_⟩
  by_contra hbeta
  push Not at hbeta
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : zdNorm (0 : Z2) = 0 := by simp [zdNorm]
    linarith
  obtain ⟨⟨d, hd, -⟩, hbirth⟩ := hE z hz0
  have hds : d ≠ σ := fun h => hnot (h ▸ hd)
  obtain ⟨G, H, hn, hG, hH⟩ := hbirth d hd
  have hzA : z ∈ G.A := hG.2.1
  have hr : rs ≤ G.r := by
    by_contra h
    push Not at h
    have hr0 : 0 ≤ G.r := Real.sqrt_nonneg _
    have h1 : (G.n : ℝ) / Real.pi < rs ^ 2 := by
      have : G.r ^ 2 = (G.n : ℝ) / Real.pi := Real.sq_sqrt (by positivity)
      rw [← this]
      exact pow_lt_pow_left₀ h hr0 two_ne_zero
    have h2 : G.n < N0 := by
      have h3 : (G.n : ℝ) < Real.pi * rs ^ 2 := by
        rw [div_lt_iff₀ hpi] at h1
        linarith
      have h4 := h3.trans_le (Nat.le_ceil _)
      have : G.n < ⌈Real.pi * rs ^ 2⌉₊ := by exact_mod_cast h4
      omega
    have h5 : z ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 h2)) ?_
      rw [← (G.isAgg.unique (occ_spec G.n).2).1]
      exact hzA
    have : zdNorm z ≤ M := by
      rw [hM]
      exact Finset.single_le_sum (f := zdNorm) (fun _ _ => Real.sqrt_nonneg _) h5
    linarith
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = G.r := ⟨_, rfl⟩
  obtain ⟨h100, hR, h2, h3, hlog1, hlogr, hlogC⟩ := hrs r (hrdef ▸ hr)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log r := ⟨_, rfl⟩
  rw [← hL] at hlog1 hlogr hlogC
  have hr0 : 0 < r := by linarith
  have hL0 : 0 < L := by linarith
  -- the radius of the previous aggregate
  have hHr1 : r - 1 ≤ H.r := by
    have h1 : (G.n : ℝ) / Real.pi ≤ (H.n : ℝ) / Real.pi + 1 := by
      have : (G.n : ℝ) = H.n + 1 := by exact_mod_cast hn.symm
      rw [this, add_div]
      have : (1 : ℝ) / Real.pi ≤ 1 := by
        rw [div_le_one hpi]
        linarith [Real.pi_gt_three]
      linarith
    have h5 : r ≤ H.r + 1 := by
      rw [hrdef]
      refine Real.sqrt_le_iff.2 ⟨by linarith [show 0 ≤ H.r from Real.sqrt_nonneg _], h1.trans ?_⟩
      have : H.r ^ 2 = (H.n : ℝ) / Real.pi := Real.sq_sqrt (by positivity)
      nlinarith [show 0 ≤ H.r from Real.sqrt_nonneg _]
    linarith
  have hHr2 : H.r ≤ r := by
    rw [hrdef]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : H.n ≤ G.n)) hpi.le)
  have hzhi : zdNorm z < r + Cs * L := by
    rw [hL, hrdef]
    exact (hshape G (by rw [← hrdef]; linarith)).2 hzA
  have hzlo : r - 1 - Cs * L ≤ zdNorm z := by
    have h5 : H.r - Cs * Real.log H.r ≤ zdNorm z := by
      by_contra h
      push Not at h
      exact hH ((hshape H (by linarith)).1 h)
    have h6 : Real.log H.r ≤ L := by
      rw [hL]
      exact Real.log_le_log (by linarith) hHr2
    have h7 := mul_le_mul_of_nonneg_left h6 hCs.le
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = zdNorm z := ⟨_, rfl⟩
  rw [← hρ] at hzhi hzlo hbeta
  have hρlo : 3 * r / 4 ≤ ρ := by linarith
  have hρhi : ρ ≤ 2 * r := by linarith
  have hρ0 : 0 < ρ := by linarith
  -- the two scales `p = √(log r / r)` and `q = r p`
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Real.sqrt (L / r) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact Real.sqrt_nonneg _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = r * p := ⟨_, rfl⟩
  have hqp : q * p = L := by
    have hpp : p * p = L / r := by
      rw [hp]
      exact Real.mul_self_sqrt (div_nonneg hL0.le hr0.le)
    rw [hq, mul_assoc, hpp]
    field_simp
  have hq0 : 0 ≤ q := by rw [hq]; exact mul_nonneg hr0.le hp0
  have hqq : q ^ 2 = r * L := by
    have : q ^ 2 = r * (q * p) := by rw [hq]; ring
    rw [this, hqp]
  have hq10 : 10 ≤ q := by
    refine (abs_le_of_sq_le_sq' ?_ hq0).2
    have := mul_le_mul_of_nonneg_left hlog1 hr0.le
    rw [hqq]
    linarith
  have hq48 : q ≤ r / 48 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity : (0 : ℝ) ≤ r / 48)).2
    have := mul_le_mul_of_nonneg_left hlogr hr0.le
    rw [hqq, div_pow, sq r]
    linarith
  -- the margin of the sector
  have hrpρ : p ≤ 2 * Real.sqrt (Real.log ρ / ρ) := by
    have h1 : L ≤ 2 * Real.log ρ := by
      have h4 : r ≤ ρ ^ 2 := by
        have h5 : r / 2 ≤ ρ := by linarith
        have h6 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ r / 2) h5 2
        have h7 := mul_le_mul_of_nonneg_right h100 hr0.le
        have h8 : (r / 2) ^ 2 = r * r / 4 := by ring
        linarith
      have := Real.log_le_log hr0 h4
      rw [Real.log_pow] at this
      rw [hL]
      exact_mod_cast this
    have hlρ : 0 ≤ Real.log ρ := by linarith
    have h2' : L / r ≤ 4 * (Real.log ρ / ρ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hr0 hρ0]
      have h4 := mul_le_mul h1 hρhi hρ0.le (by positivity)
      linarith
    have h3' := Real.sqrt_le_sqrt h2'
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)] at h3'
    rw [hp]
    exact h3'
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = beta (angle z) := ⟨_, rfl⟩
  rw [← hβ] at hbeta
  have hβ0 : 0 < β := lt_of_le_of_lt (mul_nonneg hCf0 (Real.sqrt_nonneg _)) hbeta
  have hβhi : β ≤ Real.pi / 2 := by
    rw [hβ]
    exact beta_le _ (Complex.abs_arg_le_pi (toC z))
  have he0 : 0 ≤ β / 4 := by linarith
  have he8 : β / 4 ≤ Real.pi / 8 := by linarith
  have hσ' : InSector (β / 4) (angle z) σ := by
    rw [hβ]
    exact inSector_margin _ σ hσ (hβ ▸ hβ0)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sin (β / 4) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sin_nonneg_of_nonneg_of_le_pi he0 (by linarith)
  have hs1 : s ≤ 1 := by rw [hs]; exact Real.sin_le_one _
  have hsp : (6 * CB + 36) * p + (4 * K + 4 + Cs + 8) * p ≤ s := by
    have h1 : β / (2 * Real.pi) ≤ s := by
      have := Real.mul_le_sin he0 (by linarith : β / 4 ≤ Real.pi / 2)
      rw [hs]
      refine le_trans (le_of_eq ?_) this
      field_simp
      ring
    have h4 : Cf * p / 2 ≤ β := by
      have := mul_le_mul_of_nonneg_left hrpρ hCf0
      linarith
    have h5 : Cf * p / 2 / (2 * Real.pi) = (6 * CB + 36) * p + (4 * K + 4 + Cs + 8) * p := by
      rw [hCf]
      field_simp
      ring
    rw [← h5]
    exact (div_le_div_of_nonneg_right h4 (by positivity)).trans h1
  have hsp1 : (6 * CB + 36) * p ≤ s := by
    have : 0 ≤ (4 * K + 4 + Cs + 8) * p := mul_nonneg (by linarith) hp0
    linarith
  have hsp2 : (4 * K + 4 + Cs + 8) * p ≤ s := by
    have : 0 ≤ (6 * CB + 36) * p := mul_nonneg (by linarith) hp0
    linarith
  -- the number of repetitions
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈q⌉₊ := ⟨_, rfl⟩
  have hNq : q ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have hNq2 : (N : ℝ) ≤ 2 * q := by
    have := (Nat.ceil_lt_add_one hq0).le
    rw [← hN] at this
    linarith
  have hN10 : 10 ≤ N := by exact_mod_cast hq10.trans hNq
  have hN0' : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hz3N : 3 * (N : ℝ) + 5 < zdNorm z := by
    rw [← hρ]
    linarith
  have hmono : Mono G σ z N := by
    intro y hy w hw
    have hw' := mem_allShifts hw
    have hrw : r1 w hw' ≤ G.r := by
      rw [← hrdef]
      refine (le_abs_self _).trans (le_trans ?_ hR)
      rw [hrB]
      exact Finset.single_le_sum (f := fun w : allShifts => |r1 w.1 w.2|) (fun _ _ => abs_nonneg _)
        (Finset.mem_attach _ ⟨w, hw'⟩)
    have hCw : C1 w hw' ≤ CB := by
      rw [hCB]
      exact Finset.single_le_sum (f := fun w : allShifts => C1 w.1 w.2) (fun w _ => (hC1 w.1 w.2).le)
        (Finset.mem_attach _ ⟨w, hw'⟩)
    have hyz : ‖toC y - toC z‖ ≤ 3 * N := by rw [← toC_sub', norm_toC_eq_zdNorm]; exact hy
    have hylo : ρ - 3 * N ≤ zdNorm y := by
      rw [hρ, ← norm_toC_eq_zdNorm y, ← norm_toC_eq_zdNorm z]
      have := norm_sub_norm_le (toC z) (toC y)
      rw [norm_sub_rev] at this
      linarith
    have hyhi : zdNorm y ≤ ρ + 3 * N := by
      rw [hρ, ← norm_toC_eq_zdNorm y, ← norm_toC_eq_zdNorm z]
      have := norm_sub_norm_le (toC y) (toC z)
      linarith
    have hy2 : r / 2 ≤ zdNorm y := by linarith
    have hyr : G.r / 2 ≤ zdNorm y := by rw [← hrdef]; exact hy2
    have hy0 : 0 < zdNorm y := by linarith
    have hinner : CB * p * zdNorm y < Inner.inner ℝ (toC y) (toC w) := by
      have hdz := dot_ge he0 he8 hσ' hw
      rw [norm_toC_eq_zdNorm, ← hs, ← hρ] at hdz
      have hw3 : ‖toC w‖ ≤ (3 : ℕ) := norm_toC_le (by simpa using (allShifts_spec w hw').2)
      have herr : |Inner.inner ℝ (toC y - toC z) (toC w)| ≤ 3 * N * 3 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hyz (by exact_mod_cast hw3) (norm_nonneg _) (by positivity))
      rw [inner_sub_left] at herr
      have h5 := (abs_le.1 herr).1
      have h6 : CB * p * zdNorm y ≤ CB * p * (3 * r) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCB0 hp0)
      have h7 : CB * p * (3 * r) = 3 * CB * q := by rw [hq]; ring
      have h8 : 3 * r / 4 * ((6 * CB + 36) * p) ≤ ρ * s :=
        mul_le_mul hρlo hsp1 (mul_nonneg (by linarith) hp0) hρ0.le
      have h9 : 3 * r / 4 * ((6 * CB + 36) * p) = 9 / 2 * (CB * q) + 27 * q := by rw [hq]; ring
      have h10 : 0 ≤ CB * q := mul_nonneg hCB0 hq0
      linarith
    have hnD : y ∉ Dset G w := by
      intro hD'
      have h4 := hr1 w hw' G hrw y hyr hD'
      rw [← hrdef, ← hL, ← hp, div_le_iff₀ hy0] at h4
      have h5 : C1 w hw' * p * zdNorm y ≤ CB * p * zdNorm y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCw hp0) hy0.le
      linarith
    exact not_lt.1 hnD
  obtain ⟨hσ3, hsingle⟩ := hC G σ d z N hds hN10 hz3N hmono hG
  -- the shifted site
  obtain ⟨hrep, hrep4⟩ := rep_spec σ hσ3
  obtain ⟨z', hz'⟩ : ∃ z' : Z2, z' = z - (N : ℤ) • rep σ := ⟨_, rfl⟩
  rw [← hz'] at hsingle
  have hrep2 : ‖toC (rep σ)‖ ≤ (2 : ℕ) := norm_toC_le (by simpa using hrep4)
  have hrepsq : ‖toC (rep σ)‖ ^ 2 ≤ 2 := by
    have h5 : ∀ τ : Fin 4, rep τ 0 * rep τ 0 + rep τ 1 * rep τ 1 ≤ 2 := by decide
    rw [← real_inner_self_eq_norm_sq, inner_toC']
    exact_mod_cast h5 σ
  have htz' : toC z' = toC z - (N : ℝ) • toC (rep σ) := by rw [hz', toC_sub', toC_nsmul]
  have hz'lo : ρ - 2 * N ≤ zdNorm z' := by
    rw [hρ, ← norm_toC_eq_zdNorm z', ← norm_toC_eq_zdNorm z, htz']
    have h5 := norm_sub_norm_le (toC z) (toC z - (N : ℝ) • toC (rep σ))
    rw [sub_sub_cancel, norm_smul, Real.norm_natCast] at h5
    have h6 := mul_le_mul_of_nonneg_left hrep2 hN0'
    push_cast at h6
    linarith
  have hz'hi : zdNorm z' ≤ ρ - N * s + (N : ℝ) ^ 2 / ρ := by
    have hNs : (N : ℝ) * s ≤ N := mul_le_of_le_one_right hN0' hs1
    have h5 : 0 ≤ ρ - N * s + (N : ℝ) ^ 2 / ρ := by
      have : 0 ≤ (N : ℝ) ^ 2 / ρ := div_nonneg (sq_nonneg _) hρ0.le
      linarith
    have h6 : ‖toC z'‖ ^ 2 ≤ (ρ - N * s + (N : ℝ) ^ 2 / ρ) ^ 2 := by
      have hdz := dot_ge he0 he8 hσ' hrep
      rw [← hs, norm_toC_eq_zdNorm, ← hρ] at hdz
      rw [htz', norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_natCast, mul_pow,
        norm_toC_eq_zdNorm z, ← hρ]
      have h7 := mul_le_mul_of_nonneg_left hdz hN0'
      have h8 := mul_le_mul_of_nonneg_left hrepsq (sq_nonneg (N : ℝ))
      have h9 : (ρ - N * s + (N : ℝ) ^ 2 / ρ) ^ 2
          = ρ ^ 2 - 2 * (N * (ρ * s)) + 2 * (N : ℝ) ^ 2 + ((N : ℝ) * s - (N : ℝ) ^ 2 / ρ) ^ 2 := by
        field_simp
        ring
      rw [h9]
      linarith [sq_nonneg ((N : ℝ) * s - (N : ℝ) ^ 2 / ρ)]
    rw [← norm_toC_eq_zdNorm z']
    exact (abs_le_of_sq_le_sq' h6 h5).2
  have hN2ρ : (N : ℝ) ^ 2 / ρ ≤ 8 * L := by
    rw [div_le_iff₀ hρ0]
    have h5 := pow_le_pow_left₀ hN0' hNq2 2
    have h6 : (2 * q) ^ 2 = 4 * (r * L) := by rw [mul_pow, hqq]; ring
    have h7 := mul_le_mul_of_nonneg_left hρlo (by positivity : (0 : ℝ) ≤ 8 * L)
    have h8 : 0 ≤ r * L := mul_nonneg hr0.le hL0.le
    linarith
  -- the depth
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = r - zdNorm z' := ⟨_, rfl⟩
  have hdepth : (4 * K + 4) * L ≤ h := by
    have h5 : q * ((4 * K + 4 + Cs + 8) * p) ≤ N * s :=
      mul_le_mul hNq hsp2 (mul_nonneg (by linarith) hp0) hN0'
    have h6 : q * ((4 * K + 4 + Cs + 8) * p) = (4 * K + 4) * L + Cs * L + 8 * L := by
      rw [← hqp]
      ring
    linarith
  have hh0 : 0 ≤ h := (mul_nonneg (by linarith) hL0.le).trans hdepth
  have hz'r : zdNorm z' ≤ r := by linarith
  have hz'3 : r / 3 ≤ zdNorm z' := by linarith
  have hU : G.U z' = 0 := by
    rw [Agg.U, hsingle.2.2.1]
    simp
  have hlow := prof_sub_ge hr0 hz'3 hz'r le_rfl
  rw [prof_self r hr0.ne', sub_self, ← hh] at hlow
  have hf := (hfine G (by rw [← hrdef]; exact h3)).2 z' (by rw [← hrdef]; exact hz'3)
    (by rw [← hrdef]; linarith)
  rw [hU, zero_sub, abs_neg, ← hrdef, ← hL, ← hh, max_eq_left hh0] at hf
  have hle := (le_abs_self _).trans hf
  refine depth_contra hK hlog1 hdepth (le_trans ?_ hle)
  linarith [show h ^ 2 - (0 : ℝ) ^ 2 = h ^ 2 by ring]

end AlignedRotor.FourSectors
