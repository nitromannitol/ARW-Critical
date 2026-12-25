import StoredChipsShape.Claims
import StoredChipsThreshold.JumpCountFacts
import StoredChipsThreshold.TestBasics

/-!
# The limit density is `ρ` where the limit of the counts is positive (S l.383-385)

`SmallCubeAverages` is applied with the input law the point mass at `n` particles at the origin, at
the whole scale `⌊R⌋`, and summed over `n`. `WeakLimitDensity` is then applied on the open set where
`u = S - W > 0` off the origin.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape

namespace HeightStacks.Shape

open HeightStacks.Threshold

/-- The small cubes at the real scale `r` and at the whole scale `⌊r⌋` have the same side. -/
private lemma side_floor (d : ℕ) [NeZero d] {r : ℝ} (hr : 0 ≤ r) :
    realSide d r = side d ⌊r⌋₊ := by
  have h2 : 2 * d ≠ 0 := by
    have := NeZero.ne d
    omega
  have e : 1 / (2 * (d : ℝ)) = (((2 * d : ℕ)) : ℝ)⁻¹ := by
    push_cast
    rw [one_div]
  unfold realSide side
  rw [e]
  refine le_antisymm (Nat.le_floor ?_) (Nat.floor_le_floor
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hr) (by positivity)))
  have h1 : ((⌊r ^ (((2 * d : ℕ)) : ℝ)⁻¹⌋₊ : ℕ) : ℝ) ^ (2 * d) ≤ r := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (Real.rpow_nonneg hr (((2 * d : ℕ)) : ℝ)⁻¹)) (2 * d)
    rwa [Real.rpow_inv_natCast_pow hr h2] at this
  have h3 : ⌊r ^ (((2 * d : ℕ)) : ℝ)⁻¹⌋₊ ^ (2 * d) ≤ ⌊r⌋₊ :=
    Nat.le_floor (by exact_mod_cast h1)
  calc ((⌊r ^ (((2 * d : ℕ)) : ℝ)⁻¹⌋₊ : ℕ) : ℝ)
      = (((⌊r ^ (((2 * d : ℕ)) : ℝ)⁻¹⌋₊ : ℕ) : ℝ) ^ (2 * d)) ^ (((2 * d : ℕ)) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) h2).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h3) (by positivity)

private lemma card_centred_le (d A : ℕ) : (centred (0 : Site d) A).card ≤ (2 * A) ^ d := by
  unfold StoredChips.centred
  rw [Fintype.card_piFinset]
  calc ∏ i : Fin d, (Finset.Ioo ((0 : Site d) i - (A : ℤ)) ((0 : Site d) i + A)).card
      ≤ ∏ _i : Fin d, 2 * A := Finset.prod_le_prod fun i _ => by
        rw [Int.card_Ioo, Pi.zero_apply]
        omega
    _ = (2 * A) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The sizes at the number `n ≥ 1` of particles, with `R = scale d n` and `L = ⌊R⌋`. -/
private lemma sizes (d n : ℕ) [NeZero d] (hn : 1 ≤ n) :
    1 ≤ ⌊scale d n⌋₊ ∧ (⌊scale d n⌋₊ : ℝ) ≤ scale d n ∧ scale d n ≤ 2 * (⌊scale d n⌋₊ : ℝ) ∧
      n ≤ (2 * ⌊scale d n⌋₊) ^ d := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ scale d n := Real.one_le_rpow hn1 (by positivity)
  have hL : 1 ≤ ⌊scale d n⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have hLr : (⌊scale d n⌋₊ : ℝ) ≤ scale d n := Nat.floor_le (zero_le_one.trans h1)
  have hrL : scale d n ≤ 2 * (⌊scale d n⌋₊ : ℝ) := by
    have h2 := Nat.lt_floor_add_one (scale d n)
    have h3 : (1 : ℝ) ≤ ⌊scale d n⌋₊ := by exact_mod_cast hL
    linarith
  refine ⟨hL, hLr, hrL, ?_⟩
  have hpow : scale d n ^ d = n :=
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (NeZero.ne d)
  have := pow_le_pow_left₀ (zero_le_one.trans h1) hrL d
  rw [hpow] at this
  exact_mod_cast this

/-- The bad event of `SmallCubeAverages` at the number `n` of particles. -/
private def bad (R : Rule) (d J n A : ℕ) (ρ δ : ℝ) : Set ((Site d → ℕ) × Env R d) :=
  {ω | ∃ z : Site d,
    let Q := ArwDensity.shift d z (cube d (side d ⌊scale d n⌋₊))
    let t := testInput (killBox d J n) ω.1 0 ω.2.1
    Q ⊆ killBox d J n ∧
      (∀ y ∈ Q, δ * (⌊scale d n⌋₊ : ℝ) ^ 2 ≤ (madeJumps (killBox d J n) t ω.2 y : ℝ)) ∧
      (∀ y ∈ Q, deliver (killBox d J n \ Q) ω.2.1 (madeJumps (killBox d J n) t ω.2) y
        ≤ ⌊scale d n⌋₊ ^ A) ∧
      δ < |(∑ y ∈ Q, ((terminal (killBox d J n) t ω.2 y : ℕ) : ℝ)) / (Q.card : ℝ) - ρ|}

private lemma testInput_zero {d : ℕ} [NeZero d] (V : Finset (Site d)) (t : Site d → ℕ)
    (e : DirSt d) : testInput V t 0 e = t := by
  funext x
  simp [testInput, Threshold.deliver, sentTo]

/-- For one `δ`: almost surely the mean height is near `ρ` on all cubes with many jumps, for all
large `n`. -/
private lemma density_one (h4 : PotentialEquation) (h11b : SmallCubeAverages) (R : Rule) (d : ℕ)
    [NeZero d] (ρ : ℝ)
    (J : ℕ) (hs : Setting R d ρ J) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ᶠ n in atTop,
      LocalDensity ρ δ (scale d n) (boxMade J n ω) (boxEta J n ω) := by
  obtain ⟨C4, h4b⟩ := (h4 R d ρ J hs).2
  set A : ℕ := 2 * J + d * (C4 + 1) + 1 with hA
  obtain ⟨C, hC⟩ := h11b R d ρ hs.2.1 δ A (2 * d) hδ
  have hstack : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by
    have hc : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
      unfold chainLaw; infer_instance
    have hp : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
    have hq : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
      unfold heightLaw; infer_instance
    unfold stackLaw
    infer_instance
  let F : ℕ → Set (Env R d) := fun n => {ω | 1 ≤ n ∧ (source d n, ω) ∈ bad R d J n A ρ δ}
  have hF : ∀ n, stackLaw R d (fun _ => 0) (F n)
      ≤ ENNReal.ofReal (|C| * 4 ^ d * (1 / (n : ℝ) ^ 2)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · have : F n = ∅ := by
        ext ω
        simp [F, h0]
      rw [this, measure_empty]
      exact bot_le
    obtain ⟨hL, hLr, hrL, hnL⟩ := sizes d n hn
    have hW : killBox d J n ⊆ centred (0 : Site d) (A * ⌊scale d n⌋₊) := by
      have hm : ⌈(J : ℝ) * scale d n⌉₊ ≤ A * ⌊scale d n⌋₊ := by
        have h1 : ⌈(J : ℝ) * scale d n⌉₊ ≤ 2 * J * ⌊scale d n⌋₊ := by
          refine Nat.ceil_le.2 ?_
          have := mul_le_mul_of_nonneg_left hrL (Nat.cast_nonneg (α := ℝ) J)
          push_cast
          linarith
        exact h1.trans (Nat.mul_le_mul_right _ (by omega))
      intro y hy
      unfold killBox StoredChips.centred at hy
      unfold StoredChips.centred
      rw [Fintype.mem_piFinset] at hy ⊢
      intro i
      have h := Finset.mem_Ioo.1 (hy i)
      have hm' : (⌈(J : ℝ) * scale d n⌉₊ : ℤ) ≤ ((A * ⌊scale d n⌋₊ : ℕ) : ℤ) := by
        exact_mod_cast hm
      exact Finset.mem_Ioo.2 ⟨by omega, by omega⟩
    have hb : (Measure.dirac (source d n)).prod (stackLaw R d fun _ => 0) (bad R d J n A ρ δ)
        ≤ ENNReal.ofReal (C / (⌊scale d n⌋₊ : ℝ) ^ (2 * d)) :=
      hC ⌊scale d n⌋₊ hL 0 (killBox d J n) hW (Measure.dirac (source d n)) 0
    have hsub : F n ⊆ Prod.mk (source d n) ⁻¹' bad R d J n A ρ δ :=
      fun ω (hω : 1 ≤ n ∧ (source d n, ω) ∈ bad R d J n A ρ δ) => hω.2
    have h1 : stackLaw R d (fun _ => 0) (F n)
        ≤ (Measure.dirac (source d n)).prod (stackLaw R d fun _ => 0) (bad R d J n A ρ δ) := by
      rw [Measure.dirac_prod]
      exact (measure_mono hsub).trans
        (Measure.le_map_apply measurable_prodMk_left.aemeasurable _)
    refine h1.trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : (0 : ℝ) < ⌊scale d n⌋₊ := by exact_mod_cast hL
    have hsq : (n : ℝ) ^ 2 ≤ 4 ^ d * (⌊scale d n⌋₊ : ℝ) ^ (2 * d) := by
      have h2 : (n : ℝ) ≤ (2 * (⌊scale d n⌋₊ : ℝ)) ^ d := by exact_mod_cast hnL
      refine (pow_le_pow_left₀ hn0.le h2 2).trans (le_of_eq ?_)
      rw [← pow_mul, mul_pow, mul_comm d 2, pow_mul 2 2 d]
      norm_num
    rw [mul_one_div, div_le_div_iff₀ (pow_pos hL0 _) (pow_pos hn0 2)]
    calc C * (n : ℝ) ^ 2 ≤ |C| * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (4 ^ d * (⌊scale d n⌋₊ : ℝ) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_left hsq (abs_nonneg C)
      _ = _ := by ring
  have hsum : (∑' n, stackLaw R d (fun _ => 0) (F n)) ≠ ∞ := by
    have hS : Summable fun n : ℕ => |C| * 4 ^ d * (1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
    have h0 : ∀ n : ℕ, 0 ≤ |C| * 4 ^ d * (1 / (n : ℝ) ^ 2) := fun n => by positivity
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hF)
    rw [← ENNReal.ofReal_tsum_of_nonneg h0 hS]
    exact ENNReal.ofReal_ne_top
  have hsc : Tendsto (fun n : ℕ => scale d n) atTop atTop := by
    have hd : (0 : ℝ) < (d : ℝ)⁻¹ := by
      have : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
      positivity
    exact (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ n : ℕ in atTop, (((4 * J + 1) ^ d * 2 ^ (d * C4) : ℕ) : ℝ) ≤ scale d n :=
    hsc.eventually_ge_atTop _
  filter_upwards [ae_eventually_notMem hsum, h4b] with ω hbad hpoly
  filter_upwards [hbad, hpoly, hbig, eventually_ge_atTop 1] with n hnb hp hK hn
  obtain ⟨hL, hLr, hrL, hnL⟩ := sizes d n hn
  intro z hz
  have hr0 : 0 ≤ scale d n := (Nat.cast_nonneg _).trans hLr
  rw [side_floor d hr0] at hz ⊢
  by_contra hcon
  apply hnb
  show 1 ≤ n ∧ (source d n, ω) ∈ bad R d J n A ρ δ
  refine ⟨hn, ?_⟩
  unfold bad
  rw [Set.mem_ofPred_eq]
  refine ⟨z, ?_⟩
  have hmade : ∀ y, boxMade J n ω y = (madeJumps (killBox d J n) (source d n) ω y : ℝ) :=
    fun y => rfl
  have hpos : (0 : ℝ) < δ * scale d n ^ 2 := by
    have h1 : (0 : ℝ) < scale d n := lt_of_lt_of_le (by exact_mod_cast hL) hLr
    positivity
  have hQ : ArwDensity.shift d z (cube d (side d ⌊scale d n⌋₊)) ⊆ killBox d J n := by
    intro y hy
    by_contra hy'
    have h := hz y hy
    have h0 : boxMade J n ω y = 0 := by
      rw [hmade]
      unfold madeJumps
      rw [jumps_of_notMem (killBox d J n) (source d n) ω.1 ω.2 hy']
      simp
    rw [h0] at h
    exact absurd h (not_le.2 hpos)
  dsimp only
  rw [testInput_zero]
  refine ⟨hQ, fun y hy => ?_, fun y _ => ?_, ?_⟩
  · have h := hz y hy
    rw [hmade] at h
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hLr 2) hδ.le
  · refine (deliver_le _ _ _ _).trans ?_
    have hmn : ∀ w, madeJumps (killBox d J n) (source d n) ω w ≤ n ^ C4 := fun w => by
      have := hp w
      rw [hmade] at this
      exact_mod_cast this
    have hcard : (killBox d J n \ ArwDensity.shift d z (cube d (side d ⌊scale d n⌋₊))).card
        ≤ ((4 * J + 1) * ⌊scale d n⌋₊) ^ d := by
      have hm : ⌈(J : ℝ) * scale d n⌉₊ ≤ 2 * J * ⌊scale d n⌋₊ := by
        refine Nat.ceil_le.2 ?_
        have := mul_le_mul_of_nonneg_left hrL (Nat.cast_nonneg (α := ℝ) J)
        push_cast
        linarith
      refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
      refine (card_centred_le d _).trans (Nat.pow_le_pow_left ?_ d)
      calc 2 * ⌈(J : ℝ) * scale d n⌉₊ ≤ 2 * (2 * J * ⌊scale d n⌋₊) :=
            Nat.mul_le_mul_left 2 hm
        _ = 4 * J * ⌊scale d n⌋₊ := by ring
        _ ≤ (4 * J + 1) * ⌊scale d n⌋₊ := Nat.mul_le_mul_right _ (by omega)
    have hKL : (4 * J + 1) ^ d * 2 ^ (d * C4) ≤ ⌊scale d n⌋₊ := Nat.le_floor hK
    have hnC : n ^ C4 ≤ 2 ^ (d * C4) * ⌊scale d n⌋₊ ^ (d * C4) := by
      refine (Nat.pow_le_pow_left hnL C4).trans (le_of_eq ?_)
      rw [← pow_mul, mul_pow]
    calc ∑ w ∈ killBox d J n \ ArwDensity.shift d z (cube d (side d ⌊scale d n⌋₊)),
          madeJumps (killBox d J n) (source d n) ω w
        ≤ ((4 * J + 1) * ⌊scale d n⌋₊) ^ d * n ^ C4 := by
          refine (Finset.sum_le_card_nsmul _ _ (n ^ C4) fun w _ => hmn w).trans ?_
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right _ hcard
      _ ≤ ((4 * J + 1) * ⌊scale d n⌋₊) ^ d *
            (2 ^ (d * C4) * ⌊scale d n⌋₊ ^ (d * C4)) := Nat.mul_le_mul_left _ hnC
      _ = ((4 * J + 1) ^ d * 2 ^ (d * C4)) * ⌊scale d n⌋₊ ^ (d * (C4 + 1)) := by
          rw [mul_pow, Nat.mul_add, Nat.mul_one, pow_add]
          ring
      _ ≤ ⌊scale d n⌋₊ * ⌊scale d n⌋₊ ^ (d * (C4 + 1)) := Nat.mul_le_mul_right _ hKL
      _ = ⌊scale d n⌋₊ ^ (d * (C4 + 1) + 1) := (pow_succ' _ _).symm
      _ ≤ ⌊scale d n⌋₊ ^ A := Nat.pow_le_pow_right hL (by omega)
  · have hsumeq : (∑ y ∈ ArwDensity.shift d z (cube d (side d ⌊scale d n⌋₊)),
          ((terminal (killBox d J n) (source d n) ω y : ℕ) : ℝ))
        = ∑ y ∈ ArwDensity.shift d z (cube d (side d ⌊scale d n⌋₊)), boxEta J n ω y :=
      Finset.sum_congr rfl fun y hy => by
        unfold boxEta
        rw [ite_eq_left (hQ hy)]
    rw [hsumeq, card_shift_cube, Nat.cast_pow]
    exact not_le.1 hcon

/-- Proof of `DensityOnPositiveSet` (S l.383-385). -/
theorem densityOnPositiveSet_holds : PotentialEquation → BoxSubsequences → SmallCubeAverages →
    WeakLimitDensity → DensityOnPositiveSet := by
  intro h4 h5 h11b h11c2 R d _ ρ J hs
  obtain ⟨-, S, hS, -, -, hae⟩ := h5 R d ρ J hs
  have hdens : ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ j : ℕ, ∀ᶠ n in atTop,
      LocalDensity ρ (1 / ((j : ℝ) + 1)) (scale d n) (boxMade J n ω) (boxEta J n ω) :=
    ae_all_iff.2 fun j => density_one h4 h11b R d ρ J hs _ (by positivity)
  filter_upwards [hae, hdens] with ω hω hd φ f u hφ hf hu
  obtain ⟨W, hW, -, hconv, -⟩ := hω φ f hφ hf
  have heq : ∀ x : Pt d, x ≠ 0 → u x = S x - W x := fun x hx =>
    tendsto_nhds_unique (hu.2.1.tendsto_at (mem_compl_singleton_iff.2 hx))
      (hconv.2.1.tendsto_at (mem_compl_singleton_iff.2 hx))
  have hcont : ContinuousOn u {0}ᶜ :=
    (hS.1.sub hW.1.continuousOn).congr fun x hx => heq x (mem_compl_singleton_iff.1 hx)
  set O : Set (Pt d) := {0}ᶜ ∩ u ⁻¹' Ioi 0 with hO
  have hOo : IsOpen O := hcont.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi
  have hL : Tendsto (fun k => scale d (φ k)) atTop atTop := by
    have hd0 : (0 : ℝ) < (d : ℝ)⁻¹ := by
      have : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
      positivity
    exact (tendsto_rpow_atTop hd0).comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hbd : ∀ k x, 0 ≤ boxEta J (φ k) ω x ∧ boxEta J (φ k) ω x ≤ (R.B : ℝ) := by
    intro k x
    unfold boxEta
    split
    · refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast Nat.lt_succ_iff.1
        (terminal (killBox d J (φ k)) (source d (φ k)) ω x).isLt
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  have hloc : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, LocalDensity ρ δ (scale d (φ k))
      (boxMade J (φ k) ω) (boxEta J (φ k) ω) := by
    intro δ hδ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    filter_upwards [hφ.tendsto_atTop.eventually (hd j)] with k hk z hz
    refine (hk z fun y hy => le_trans ?_ (hz y hy)).trans hj.le
    exact mul_le_mul_of_nonneg_right hj.le (sq_nonneg _)
  have hres : ∀ᵐ x, x ∈ O → f x = ρ :=
    h11c2 d ρ (fun k => scale d (φ k)) (fun k => boxMade J (φ k) ω)
      (fun k => boxEta J (φ k) ω) (R.B : ℝ) u f O hL hbd hloc hOo
      (hcont.mono inter_subset_left) (fun x hx => hx.2)
      (hu.2.1.mono inter_subset_left) hf
  have : Nontrivial (Pt d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos d)
  filter_upwards [hres, Measure.ae_ne volume (0 : Pt d)] with x hx hx0 hux
  exact hx ⟨mem_compl_singleton_iff.2 hx0, hux⟩

end HeightStacks.Shape
