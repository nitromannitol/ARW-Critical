/-
The growth step below the density: outside an event that is negligible in `M`, a site with `M`
jumps in any finite domain has a site near it with at least `(1 + κ) M` jumps. The only random
event concerns one test with a constant exterior count.
-/
import StoredChipsThreshold.Claims
import StoredChipsThreshold.InputLaw

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-- The jump counts in `V` depend only on the input in `V`. -/
private lemma jumps_congr {B : ℕ} (V : Finset (Site d)) (t t' : Site d → ℕ)
    (h : ∀ x ∈ V, t x = t' x) (e : DirSt d) (b : Site d → ℕ → Fin (B + 1)) :
    jumps V t e b = jumps V t' e b := by
  have : required V t e b = required V t' e b := by
    funext u x
    unfold required
    split
    · rename_i hx
      rw [h x hx]
    · rfl
  unfold jumps
  rw [this]

/-- Almost surely all jump counts, for all finite domains and all inputs, are finite. -/
private lemma ae_jumps_ne_top [NeZero d] (h1 : JumpCountEquation) (R : Rule) :
    ∀ᵐ ω ∂stackLaw R d (fun _ => 0), ∀ (V : Finset (Site d)) (t : Site d → ℕ) (x : Site d),
      jumps V t ω.1 ω.2 x ≠ ⊤ := by
  have h : ∀ᵐ ω ∂stackLaw R d (fun _ => 0), ∀ (V : Finset (Site d)) (f : V → ℕ) (x : Site d),
      jumps V (extend f 0) ω.1 ω.2 x ≠ ⊤ := by
    rw [ae_all_iff]
    intro V
    rw [ae_all_iff]
    intro f
    exact ((h1 R d).2.2.2.1 V (extend f 0) (fun _ => 0)).2.1
  filter_upwards [h] with ω hω V t x
  rw [jumps_congr V t (extend (fun y : V => t y) 0) (fun y hy => by simp [extend, hy])]
  exact hω V _ x

private lemma supNorm_lt_of_mem (x y : Site d) (L : ℕ) (hL : 1 ≤ L) (hy : y ∈ centred x L) :
    supNorm (y - x) < L := by
  refine (Finset.sup_lt_iff (show ⊥ < L from hL)).2 fun i _ => ?_
  have := Fintype.mem_piFinset.1 hy i
  rw [Finset.mem_Ioo] at this
  simp only [Pi.sub_apply]
  omega

private lemma supNorm_le_of_mem_outerBd (x y : Site d) (L : ℕ) (hy : y ∈ outerBd (centred x L)) :
    supNorm (y - x) ≤ L := by
  obtain ⟨z, hz, h⟩ := Finset.mem_biUnion.1 (Finset.mem_sdiff.1 hy).1
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
  refine Finset.sup_le fun i _ => ?_
  have := Fintype.mem_piFinset.1 hz i
  rw [Finset.mem_Ioo] at this
  simp only [Pi.sub_apply, ArwMonotonicity.nbr, Function.update_apply]
  split_ifs with h1 h2
  all_goals (try subst h1); omega

theorem growthEstimate_holds (t4 : Iid.ResponseEstimate) (t9 : UpperTest)
    (killedWalkGreenBounds : KilledWalkGreenBounds) (h3 : HarmonicExtension)
    (h1 : JumpCountEquation) :
    Iid.GrowthEstimate := by
  intro R d _ ρ hc ν p hν hpρ
  obtain ⟨C₁, hC₁, h4⟩ := t4 d R.B
  set D := C₁ + 2 with hD
  set g := ρ - p with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  have hD0 : 0 < D := by linarith
  refine ⟨g / (16 * D), by positivity, fun N => ?_⟩
  obtain ⟨C, hC⟩ := h4 R rfl ρ hc ν p hν (4 * D + g + 1) (g / 4) (2 * N) (by positivity)
  set M0 : ℝ := max D (8 * D / g) with hM0
  refine ⟨max (max C 0 * (4 * D) ^ N) (M0 ^ N), fun M hM x => ?_⟩
  have := hν.prob
  have : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw
    infer_instance
  have : IsProbabilityMeasure (iidLaw R d ν) := by
    unfold iidLaw iidInput stackLaw dirLaw heightLaw
    infer_instance
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rcases lt_or_ge (M : ℝ) M0 with hsmall | hbig
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_left₀ hMpos.le hsmall.le N).trans (le_max_right _ _)
  have hDM : D ≤ M := (le_max_left _ _).trans hbig
  have hgM : 8 * D ≤ g * M := by
    have := (le_max_right D (8 * D / g)).trans hbig
    rwa [div_le_iff₀' hg0] at this
  set L := ⌊Real.sqrt (M / D)⌋₊ with hL
  have hL1 : 1 ≤ L := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, Real.one_le_sqrt, one_le_div₀ hD0]
    exact hDM
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLsq : (L : ℝ) ^ 2 ≤ M / D := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg (M / D))) 2
    rwa [Real.sq_sqrt (by positivity), ← hL] at h
  have hLlt : (M : ℝ) / D < ((L : ℝ) + 1) ^ 2 :=
    (Real.sqrt_lt' (by positivity)).1 (Nat.lt_floor_add_one (Real.sqrt (M / D)))
  have h1M : D * (L : ℝ) ^ 2 ≤ M := by
    rw [le_div_iff₀ hD0] at hLsq
    linarith
  have h2M : (M : ℝ) ≤ 4 * D * (L : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hD0] at hLlt
    have h := pow_le_pow_left₀ (by positivity) (show (L : ℝ) + 1 ≤ 2 * L by linarith) 2
    have := mul_le_mul_of_nonneg_right h hD0.le
    linarith
  set b := ⌈(M : ℝ) + g * (L : ℝ) ^ 2 / 4⌉₊ with hb
  have hb1 : (M : ℝ) + g * (L : ℝ) ^ 2 / 4 ≤ b := Nat.le_ceil _
  have hb2 : (b : ℝ) < M + g * (L : ℝ) ^ 2 / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1'
  have hgL : 2 ≤ g * (L : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2M hg0.le
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 4 * D by positivity)
    linarith
  have hbd : ∀ y ∈ outerBd (centred x L),
      C₁ * (L : ℝ) ^ 2 ≤ (b : ℝ) ∧ (b : ℝ) ≤ (4 * D + g + 1) * (L : ℝ) ^ 2 := by
    intro y _
    constructor
    · have := mul_le_mul_of_nonneg_right (show C₁ ≤ D by linarith) (sq_nonneg (L : ℝ))
      have : 0 ≤ g * (L : ℝ) ^ 2 := by positivity
      linarith
    · have : 0 ≤ g * (L : ℝ) ^ 2 := by positivity
      linarith
  have hE := hC L hL1 x (fun _ => b) hbd
  have hdir : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hch : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw; infer_instance
  have hht : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
    unfold heightLaw; infer_instance
  have hst : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by unfold stackLaw; infer_instance
  have hfin : ∀ᵐ ω ∂iidLaw R d ν, ∀ (V : Finset (Site d)) (t : Site d → ℕ) (y : Site d),
      jumps V t ω.2.1 ω.2.2 y ≠ ⊤ := by
    unfold iidLaw
    exact (Measure.quasiMeasurePreserving_snd (μ := iidInput d ν)
      (ν := stackLaw R d fun _ => 0)).ae (ae_jumps_ne_top h1 R)
  refine le_trans (measure_mono_ae ?_) (hE.trans (ENNReal.ofReal_le_ofReal ?_))
  swap
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (M : ℝ) ^ N ≤ (4 * D) ^ N * ((L : ℝ) ^ 2) ^ N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hMpos.le h2M N
    refine (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (le_max_right _ _)
  filter_upwards [hfin] with ω hω hmem
  obtain ⟨W, t, ht, hM', hW⟩ := hmem
  by_contra hgood
  have hxQ : x ∈ centred x L := by
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ?_
    omega
  obtain ⟨r, hr, hrb⟩ : ∃ r : ℕ, testJumps (centred x L) ω.1 (fun _ => b) ω.2.1 ω.2.2 x = r ∧
      |(r : ℝ) - (harm (centred x L) (fun _ => (b : ℝ)) x
        + (p - ρ) * gpot (centred x L) 1 x)| ≤ g / 4 * (L : ℝ) ^ 2 := by
    by_contra h
    exact hgood ⟨x, hxQ, h⟩
  have hharm : harm (centred x L) (fun _ => (b : ℝ)) x = b := by
    have h := (h3 d (centred x L)).2.2.1 (fun _ => (b : ℝ)) b b (fun _ _ => ⟨le_rfl, le_rfl⟩) x hxQ
    exact le_antisymm h.2 h.1
  have hrM : r < M := by
    have hτ := ((killedWalkGreenBounds d).2.2 x L hL1).1
    have := mul_le_mul_of_nonneg_left hτ hg0.le
    rw [hharm, show (p : ℝ) - ρ = -g by rw [hg]; ring] at hrb
    have h := (abs_le.1 hrb).2
    have : (r : ℝ) < M := by linarith
    exact_mod_cast this
  have hLM : (L : ℝ) < Real.sqrt M := by
    rw [Real.lt_sqrt (Nat.cast_nonneg _)]
    have := mul_lt_mul_of_pos_right (show (1 : ℝ) < D by linarith)
      (show (0 : ℝ) < (L : ℝ) ^ 2 by positivity)
    linarith
  have hκ : (1 + g / (16 * D)) * (M : ℝ) ≤ b := by
    have h : g / (16 * D) * (M : ℝ) ≤ g * (L : ℝ) ^ 2 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h2M hg0.le
      linarith
    linarith
  have hfinW : ∀ y, jumps W t ω.2.1 ω.2.2 y = (madeJumps W t ω.2 y : ℕ∞) := fun y =>
    (ENat.natCast_toNat (hω W t y)).symm
  have h9 := t9 R d x L W ω.1 t (fun _ => b) ω.2.1 ω.2.2
    (fun y hy _ => ht y (lt_trans (by exact_mod_cast supNorm_lt_of_mem x y L hL1 hy) hLM))
    (fun y hy => by
      have h := hW y (le_trans (by exact_mod_cast supNorm_le_of_mem_outerBd x y L hy) hLM.le)
      rw [hfinW y]
      exact_mod_cast (h.le.trans hκ)) x hxQ
  rw [hfinW x, hM', hr] at h9
  exact absurd (show M ≤ r by exact_mod_cast h9) (not_le.2 hrM)

end HeightStacks.Threshold
