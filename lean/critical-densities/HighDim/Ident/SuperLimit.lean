/-
The limit above the critical density for the stochastic sandpile (l.220). If the particle-density
of jumps in the box vanishes in the mean and no site passes `M n²`, then no site reaches `c n²`
with a probability bounded below. Otherwise one sample carries a sequence of stabilizations which
satisfies the hypotheses of the compactness lemma, along which some rescaled odometer value stays
above `c`; the limit is positive on a ball, which contradicts the vanishing of the averages.
-/
import HighDim.Ident.Pieces
import ArwPoint.InterpProps
import ArwDensity.StackProb
import ArwPoint.KilledEqCells

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

variable {d : ℕ}

private lemma arrows_prob [NeZero d] : IsProbabilityMeasure (arrowMeasure d) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have : IsProbabilityMeasure (arrowLaw d) := by
    refine ⟨?_⟩
    unfold arrowLaw
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    push_cast
    field_simp
  unfold arrowMeasure
  infer_instance

/-- Exponentially small events occur for finitely many scales. -/
private lemma ae_of_expSmall {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : ℕ → Set α}
    {c C : ℝ} (hc : 0 < c)
    (h : ∀ R : ℕ, 1 ≤ R → μ (S R) ≤ ENNReal.ofReal (C * Real.exp (-c * R))) :
    ∀ᵐ x ∂μ, ∀ᶠ R in atTop, x ∉ S R := by
  have hg : Summable fun n : ℕ => |C| * Real.exp (-c) * Real.exp (-c) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (by rw [Real.exp_lt_one_iff]; linarith)).mul_left _
  have hsum : ∑' n : ℕ, μ (S (n + 1)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ,
      ENNReal.ofReal (|C| * Real.exp (-c) * Real.exp (-c) ^ n)) ?_ ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hg]
      exact ENNReal.ofReal_ne_top
    · refine ENNReal.tsum_le_tsum fun n => (h (n + 1) (by omega)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have he : Real.exp (-c * ((n + 1 : ℕ) : ℝ)) = Real.exp (-c) * Real.exp (-c) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [he, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  filter_upwards [ae_eventually_notMem hsum] with x hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  refine eventually_atTop.2 ⟨N + 1, fun R hR => ?_⟩
  have := hN (R - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ R)] at this

/-- Events of probability at least `δ` occur infinitely often at a typical point of a set of
positive measure. -/
private lemma exists_frequently {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {E : ℕ → Set α} (hE : ∀ k, MeasurableSet (E k)) {δ : ℝ≥0∞} (hδ : 0 < δ)
    (h : ∀ k, δ ≤ μ (E k)) {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∃ x, p x ∧ ∃ᶠ k in atTop, x ∈ E k := by
  set T : ℕ → Set α := fun N => ⋃ i, E (i + N) with hT
  have hanti : Antitone T := by
    intro a b hab x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨i + (b - a), ?_⟩
    have : i + (b - a) + a = i + b := by omega
    rwa [this]
  have hle : δ ≤ μ (⋂ N, T N) := by
    rw [hanti.measure_iInter (fun N => (MeasurableSet.iUnion fun i => hE _).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩]
    refine le_iInf fun N => (h N).trans (measure_mono ?_)
    intro x hx
    exact Set.mem_iUnion.2 ⟨0, by rwa [zero_add]⟩
  obtain ⟨x, hx, hpx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (lt_of_lt_of_le hδ hle).ne' (ae_restrict_of_ae hp)
  refine ⟨x, hpx, frequently_atTop.2 fun N => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 hx N)
  exact ⟨i + N, by omega, hi⟩

private lemma isOpen_openCube (A : ℝ) : IsOpen (openCube d A) := by
  have : openCube d A = ⋂ i : Fin d, {x : E d | |x i| < A} := by
    ext x
    simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs continuous_const

/-- The number of lattice points of a cube of side `2ρ` at scale `R`. -/
private lemma card_cell (x0 : E d) (ρ : ℝ) (R : ℕ) (hR : 1 ≤ ρ * R) :
    (ρ * R) ^ d ≤ ((Fintype.piFinset fun i : Fin d =>
      Finset.Icc ⌈(R : ℝ) * (x0 i - ρ)⌉ ⌊(R : ℝ) * (x0 i + ρ)⌋).card : ℝ) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have : (ρ * R) ^ d = ∏ _i : Fin d, ρ * R := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [this]
  refine Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i _ => ?_
  have h1 := Int.ceil_lt_add_one ((R : ℝ) * (x0 i - ρ))
  have h2 := Int.sub_one_lt_floor ((R : ℝ) * (x0 i + ρ))
  have h3 : (R : ℝ) * (x0 i + ρ) = (R : ℝ) * (x0 i - ρ) + 2 * (ρ * R) := by ring
  have hlt : (⌈(R : ℝ) * (x0 i - ρ)⌉ : ℝ) < (⌊(R : ℝ) * (x0 i + ρ)⌋ : ℝ) := by linarith
  have hle : ⌈(R : ℝ) * (x0 i - ρ)⌉ ≤ ⌊(R : ℝ) * (x0 i + ρ)⌋ + 1 := by
    have : ⌈(R : ℝ) * (x0 i - ρ)⌉ < ⌊(R : ℝ) * (x0 i + ρ)⌋ := by exact_mod_cast hlt
    omega
  have hc : (((⌊(R : ℝ) * (x0 i + ρ)⌋ + 1 - ⌈(R : ℝ) * (x0 i - ρ)⌉).toNat : ℕ) : ℝ)
      = (⌊(R : ℝ) * (x0 i + ρ)⌋ : ℝ) + 1 - (⌈(R : ℝ) * (x0 i - ρ)⌉ : ℝ) := by
    have h0 : (0 : ℤ) ≤ ⌊(R : ℝ) * (x0 i + ρ)⌋ + 1 - ⌈(R : ℝ) * (x0 i - ρ)⌉ := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    push_cast
    ring
  rw [Int.card_Icc, hc]
  linarith

private lemma dist_le_of_coord (x x0 : E d) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i - x0 i| ≤ r / d) (hd : 1 ≤ d) : dist x x0 ≤ r := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left hr]
  have h1 : ∀ i, dist (x i) (x0 i) ^ 2 ≤ (r / d) ^ 2 := fun i => by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (d : ℝ) * (r / d) ^ 2 = r ^ 2 / d := by
    field_simp
  rw [h2]
  exact div_le_self (sq_nonneg r) hd'

/-- Averages of `min 1 (u / R²)` which vanish force the limit of `u / R²` to vanish inside the
unit cube. -/
private lemma not_pos_of_averages (hd : 1 ≤ d) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (u : ℕ → Site d → ℕ) (U : E d → ℝ)
    (hconv : TendstoLocallyUniformlyOn
      (fun k x => interp (fun z => ((u k z : ℝ))) (R k) x / (R k : ℝ) ^ 2) U atTop (openCube d 2))
    (hcont : ContinuousOn U (openCube d 2))
    (havg : Tendsto (fun k => (∑ x ∈ nbox (0 : Site d) (R k),
      min 1 (ENNReal.ofReal ((u k x : ℝ) / (R k : ℝ) ^ 2))) / (nbox (0 : Site d) (R k)).card)
      atTop (𝓝 0))
    (x0 : E d) (hx0 : ∀ i, |x0 i| < 1) (hpos : 0 < U x0) : False := by
  set η : ℝ := U x0 / 2 with hη
  have hη0 : 0 < η := by positivity
  have hx0mem : x0 ∈ openCube d 2 := fun i => (hx0 i).trans (by norm_num)
  have hat : ContinuousAt U x0 := hcont.continuousAt ((isOpen_openCube 2).mem_nhds hx0mem)
  -- a closed ball on which `U` exceeds `η`
  obtain ⟨r1, hr1, hball⟩ := Metric.eventually_nhds_iff.1
    (hat.eventually_const_lt (show η < U x0 by rw [hη]; linarith))
  have hgap : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin d, |x0 i| + r < 1 := by
    refine eventually_all.2 fun i => ?_
    have : Tendsto (fun r : ℝ => |x0 i| + r) (𝓝[>] 0) (𝓝 (|x0 i| + 0)) :=
      (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
    rw [add_zero] at this
    exact this.eventually_lt_const (hx0 i)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < r1 :=
    (eventually_lt_nhds hr1).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨hrgap, hrr1⟩, hr0 : 0 < r⟩ :=
    ((hgap.and hsmall).and self_mem_nhdsWithin).exists
  set K : Set (E d) := Metric.closedBall x0 r with hK
  set ρ : ℝ := r / d with hρ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ0 : 0 < ρ := div_pos hr0 (by positivity)
  have hρr : ρ ≤ r := div_le_self hr0.le hd'
  have hKU : ∀ x ∈ K, η < U x := fun x hx =>
    hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hx) hrr1)
  have hKsub : K ⊆ openCube d 2 := by
    intro x hx i
    have h1 : |x i - x0 i| ≤ r := by
      have := PiLp.norm_apply_le (x - x0) i
      rw [Real.norm_eq_abs, ← dist_eq_norm] at this
      exact le_trans this (Metric.mem_closedBall.1 hx)
    have h2 := abs_sub_abs_le_abs_sub (x i) (x0 i)
    have := hrgap i
    linarith
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_openCube 2)).1 hconv K
    hKsub (isCompact_closedBall x0 r)
  have h1 := Metric.tendstoUniformlyOn_iff.1 hunif (η / 2) (by positivity)
  set q : ℝ≥0∞ := min 1 (ENNReal.ofReal (η / 2)) * ENNReal.ofReal ((ρ / 3) ^ d) with hq
  have hq0 : 0 < q := by
    refine ENNReal.mul_pos ?_ ?_
    · exact (lt_min one_pos (ENNReal.ofReal_pos.2 (by positivity))).ne'
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h2 : ∀ᶠ k in atTop, q ≤ (∑ x ∈ nbox (0 : Site d) (R k),
      min 1 (ENNReal.ofReal ((u k x : ℝ) / (R k : ℝ) ^ 2))) / (nbox (0 : Site d) (R k)).card := by
    have hbig : ∀ᶠ k in atTop, 1 ≤ ρ * (R k : ℝ) ∧ 1 ≤ R k := by
      have : Tendsto (fun k => ρ * (R k : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hR).const_mul_atTop hρ0
      exact (this.eventually_ge_atTop 1).and (hR.eventually_ge_atTop 1)
    filter_upwards [h1, hbig] with k hk hkR
    obtain ⟨hρR, hR1⟩ := hkR
    have hRpos : (0 : ℝ) < R k := by exact_mod_cast hR1
    set Z : Finset (Site d) := Fintype.piFinset fun i : Fin d =>
      Finset.Icc ⌈(R k : ℝ) * (x0 i - ρ)⌉ ⌊(R k : ℝ) * (x0 i + ρ)⌋ with hZ
    have hcoord : ∀ z ∈ Z, ∀ i, |(z i : ℝ) / R k - x0 i| ≤ ρ := by
      intro z hz i
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz i)
      have ha := Int.ceil_le.1 this.1
      have hb := Int.le_floor.1 this.2
      rw [abs_sub_le_iff]
      constructor
      · rw [sub_le_iff_le_add, div_le_iff₀ hRpos]
        linarith
      · rw [sub_le_comm, le_div_iff₀ hRpos]
        linarith
    have hZsub : Z ⊆ nbox (0 : Site d) (R k) := by
      intro z hz
      have hz' : ∀ i, -((R k : ℕ) : ℤ) ≤ z i ∧ z i ≤ (R k : ℕ) := by
        intro i
        have h3 := hcoord z hz i
        have h4 := abs_sub_abs_le_abs_sub ((z i : ℝ) / R k) (x0 i)
        have h5 : |(z i : ℝ) / R k| ≤ 1 := by
          have := hrgap i
          linarith
        rw [abs_div, abs_of_pos hRpos, div_le_one hRpos, abs_le] at h5
        exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
      simpa [nbox, Fintype.mem_piFinset] using hz'
    have hval : ∀ z ∈ Z, min 1 (ENNReal.ofReal (η / 2))
        ≤ min 1 (ENNReal.ofReal ((u k z : ℝ) / (R k : ℝ) ^ 2)) := by
      intro z hz
      have hzK : scaled (R k) z ∈ K := by
        refine Metric.mem_closedBall.2 (dist_le_of_coord _ _ hr0.le (fun i => ?_) hd)
        simpa [scaled] using hcoord z hz i
      have h3 := hk _ hzK
      rw [(InterpProps_holds d _ _ hR1).2.1 z, Real.dist_eq] at h3
      have h4 := (le_abs_self _).trans_lt h3
      have h5 := hKU _ hzK
      exact min_le_min le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
    have hcard : (nbox (0 : Site d) (R k)).card = (2 * R k + 1) ^ d := by
      have : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - (R k : ℤ)) ((0 : Site d) i + R k)).card
          = 2 * R k + 1 := by
        intro i
        rw [Int.card_Icc, Pi.zero_apply]
        omega
      rw [nbox, Fintype.card_piFinset, Finset.prod_congr rfl (fun i _ => this i),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hN0 : ((nbox (0 : Site d) (R k)).card : ℝ≥0∞) ≠ 0 := by
      rw [hcard]
      exact_mod_cast (pow_ne_zero d (by omega : 2 * R k + 1 ≠ 0))
    rw [ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl (ENNReal.natCast_ne_top _))]
    have hcount : ENNReal.ofReal ((ρ / 3) ^ d) * ((nbox (0 : Site d) (R k)).card : ℝ≥0∞)
        ≤ (Z.card : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast Z.card,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (card_cell x0 ρ (R k) hρR))
      rw [hcard, Nat.cast_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have h3 : (1 : ℝ) ≤ R k := by exact_mod_cast hR1
      push_cast
      nlinarith
    calc q * ((nbox (0 : Site d) (R k)).card : ℝ≥0∞)
        = min 1 (ENNReal.ofReal (η / 2))
            * (ENNReal.ofReal ((ρ / 3) ^ d) * ((nbox (0 : Site d) (R k)).card : ℝ≥0∞)) := by
          rw [hq, mul_assoc]
      _ ≤ min 1 (ENNReal.ofReal (η / 2)) * (Z.card : ℝ≥0∞) := mul_le_mul_right hcount _
      _ = ∑ _z ∈ Z, min 1 (ENNReal.ofReal (η / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ Z, min 1 (ENNReal.ofReal ((u k z : ℝ) / (R k : ℝ) ^ 2)) :=
          Finset.sum_le_sum hval
      _ ≤ ∑ x ∈ nbox (0 : Site d) (R k),
            min 1 (ENNReal.ofReal ((u k x : ℝ) / (R k : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset hZsub
  exact absurd (ge_of_tendsto havg h2) (not_le.2 hq0)

/-- A tuple with no seed, with two particles on `B` counted in the field, is a tuple with the
seed `B`. -/
private lemma seeded [NeZero d] (N R : ℕ) (M : ℝ) (ν0 : Site d → ℕ) (B : Finset (Site d))
    (hB : IsCube B) (a : Site d → ℕ → Fin d × Bool) (V : Set (Site d)) (u : Site d → ℕ)
    (η : Site d → Bool)
    (h : Stabilizes (ssmModel d) N M R (input ν0 B) a ⟨V, ∅, u, η⟩) :
    Stabilizes (ssmModel d) N M R ν0 a ⟨V, B, u, η⟩ := by
  have e : ArwPoint.input (ArwPoint.input ν0 B) (∅ : Finset (Site d))
      = ArwPoint.input ν0 B := by
    funext x
    simp [ArwPoint.input]
  obtain ⟨hdom, -, hvan, hcap, hbal, hstab⟩ := h
  rw [e] at hbal hstab
  exact ⟨hdom, Or.inr hB, hvan, hcap, hbal, hstab⟩

theorem SuperLimit_holds : SuperLimit := by
  intro hbasic hssm hdir hpois hcomp d _ hd p k hav ⟨M, hM, hmax⟩ c hc δ hδ hev
  have F := hbasic d
  have hd1 : 1 ≤ d := by omega
  have hA : IsProbabilityMeasure (arrowMeasure d) := arrows_prob
  set ν : Measure (Site d → ℕ) := Measure.infinitePi fun _ : Site d => poissonMeasure p with hν
  have hP : sLaw d p = ν.prod (arrowMeasure d) := rfl
  have : IsProbabilityMeasure (sLaw d p) := by
    rw [hP]
    infer_instance
  set B : Finset (Site d) := nbox 0 k with hBdef
  have hBcube : IsCube B := ArwPoint.KilledEqAux.nbox_isCube k
  set h : (Site d → ℕ) → Site d → ℕ := fun ν0 => input ν0 B with hh
  have hhm : Measurable fun ω : SStacks d => ((h ω.1, ω.2) : SStacks d) := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) measurable_snd
    exact ((measurable_pi_apply x).comp measurable_fst).add_const _
  have hu : ∀ (n : ℕ) (x : Site d), Measurable fun ω : SStacks d => addedOdo d k n ω x := by
    intro n x
    exact (measurable_from_top (f := ENat.toNat)).comp ((F.meas (nbox 0 n) x).comp hhm)
  have huR : ∀ (n : ℕ) (x : Site d), Measurable fun ω : SStacks d => (addedOdo d k n ω x : ℝ) :=
    fun n x => (measurable_from_top (f := fun m : ℕ => (m : ℝ))).comp (hu n x)
  set An : ℕ → SStacks d → ℝ≥0∞ := fun n ω =>
    (∑ x ∈ nbox 0 n, min 1 (ENNReal.ofReal ((addedOdo d k n ω x : ℝ) / (n:ℝ)^2)))
      / (nbox (0 : Site d) n).card with hAn
  have hAm : ∀ n, Measurable (An n) := by
    intro n
    refine Measurable.div_const (Finset.measurable_sum _ fun x _ => ?_) _
    exact measurable_const.min ((huR n x).div_const _).ennreal_ofReal
  set G : ℕ → Set (SStacks d) := fun n => {ω | ∃ x ∈ nbox 0 n, M * (n:ℝ)^2 < addedOdo d k n ω x}
    with hG
  set Ev : ℕ → Set (SStacks d) := fun n =>
    {ω | ∃ y ∈ nbox 0 n, c * (n:ℝ)^2 ≤ addedOdo d k n ω y} with hEv
  have hEvm : ∀ n, MeasurableSet (Ev n) := by
    intro n
    have : Ev n = ⋃ y ∈ nbox (0 : Site d) n, {ω | c * (n:ℝ)^2 ≤ addedOdo d k n ω y} := by
      ext ω
      simp [hEv]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun y _ => measurableSet_le measurable_const (huR n y)
  -- a fast subsequence
  have hfast : ∀ j : ℕ, ∀ᶠ n in atTop, (∫⁻ ω, An n ω ∂sLaw d p) ≤ (2⁻¹ : ℝ≥0∞) ^ j ∧
      sLaw d p (G n) ≤ (2⁻¹ : ℝ≥0∞) ^ j ∧ δ ≤ sLaw d p (Ev n) ∧ j + 1 ≤ n := by
    intro j
    have h0 : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ j :=
      ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) j
    exact (hav.eventually_le_const h0).and ((hmax.eventually_le_const h0).and
      (hev.and (eventually_ge_atTop _)))
  obtain ⟨n, hnmono, hn⟩ := extraction_forall_of_eventually hfast
  have hgeom : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j ≠ ∞ := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  have hae_avg : ∀ᵐ ω ∂sLaw d p, Tendsto (fun j => An (n j) ω) atTop (𝓝 0) := by
    have h1 : ∫⁻ ω, ∑' j, An (n j) ω ∂sLaw d p ≠ ∞ := by
      rw [lintegral_tsum fun j => (hAm _).aemeasurable]
      exact ne_top_of_le_ne_top hgeom (ENNReal.tsum_le_tsum fun j => (hn j).1)
    filter_upwards [ae_lt_top (Measurable.tsum fun j => hAm (n j)) h1] with ω hω
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hae_max : ∀ᵐ ω ∂sLaw d p, ∀ᶠ j in atTop, ω ∉ G (n j) :=
    ae_eventually_notMem (ne_top_of_le_ne_top hgeom (ENNReal.tsum_le_tsum fun j => (hn j).2.1))
  have hae_fin : ∀ᵐ ω ∂sLaw d p, ∀ m x, sOdoV d (nbox 0 m) (h ω.1, ω.2) x ≠ ⊤ := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun x => ?_
    have hs : MeasurableSet {ω : SStacks d | sOdoV d (nbox 0 m) (h ω.1, ω.2) x ≠ ⊤} :=
      (((F.meas (nbox 0 m) x).comp hhm) (MeasurableSet.singleton (⊤ : ℕ∞))).compl
    rw [hP]
    refine (Measure.ae_prod_iff_ae_ae hs).2 (Eventually.of_forall fun ν0 => ?_)
    filter_upwards [F.finite (nbox 0 m) (h ν0)] with a ha
    exact ha x
  -- (T1)
  obtain ⟨c1, hc1, C, C1, hT1⟩ := hdir d (by omega) 2 M two_pos hM
  have hae_T1 : ∀ᵐ ω ∂sLaw d p, ∀ᶠ m : ℕ in atTop,
      T1 ω.2 ⌈(2:ℝ) * (m:ℝ)⌉₊ M m C1 := by
    have h1 := ae_of_expSmall (μ := arrowMeasure d)
      (S := fun R : ℕ => {a | ¬ T1 a ⌈(2:ℝ) * (R:ℝ)⌉₊ M R C1}) hc1 hT1
    have h2 := (measurePreserving_snd (μ := ν) (ν := arrowMeasure d)).quasiMeasurePreserving.ae h1
    rw [hP]
    filter_upwards [h2] with ω hω
    exact hω.mono fun m hm => not_not.1 hm
  -- (T2)
  have hae_T2 : ∀ᵐ ω ∂sLaw d p, ∀ j : ℕ, ∀ᶠ m : ℕ in atTop,
      T2 ⌈(2:ℝ) * (m:ℝ)⌉₊ m (p : ℝ) (1 / ((j:ℝ) + 1)) ω.1 := by
    refine ae_all_iff.2 fun j => ?_
    obtain ⟨c2, hc2, C2, hb⟩ :=
      hpois d (by omega) 1 one_pos 2 two_pos p (1 / ((j:ℝ) + 1)) (by positivity)
    have : IsProbabilityMeasure (instrLaw d 1) :=
      ArwDensity.isProbabilityMeasure_instrLaw d 1 (by omega) one_pos
    have : IsProbabilityMeasure (arwModel d 1).μ := by
      change IsProbabilityMeasure
        (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d 1)
      infer_instance
    set S : ℕ → Set (Site d → ℕ) := fun R =>
      {ν0 | ¬ T2 ⌈(2:ℝ) * (R:ℝ)⌉₊ R (p : ℝ) (1 / ((j:ℝ) + 1)) ν0} with hS
    have h1 := ae_of_expSmall (μ := ν) (S := S) (C := C2) hc2 (fun R hR => by
      have e : ν (S R) = (poissonInput (arwModel d 1) p)
          {ω | ¬ T2 ⌈(2:ℝ) * (R:ℝ)⌉₊ R (p : ℝ) (1 / ((j:ℝ) + 1)) ω.1} := by
        have e2 : {ω : (Site d → ℕ) × (Site d → (arwModel d 1).α) |
            ¬ T2 ⌈(2:ℝ) * (R:ℝ)⌉₊ R (p : ℝ) (1 / ((j:ℝ) + 1)) ω.1} = S R ×ˢ Set.univ := by
          ext ω
          simp [hS]
        rw [e2]
        unfold poissonInput
        rw [Measure.prod_prod, measure_univ, mul_one]
      rw [e]
      exact hb R hR)
    have h2 := (measurePreserving_fst (μ := ν) (ν := arrowMeasure d)).quasiMeasurePreserving.ae h1
    rw [hP]
    filter_upwards [h2] with ω hω
    exact hω.mono fun m hm => not_not.1 hm
  -- one sample
  obtain ⟨ω, ⟨⟨⟨⟨havg, hGω⟩, hfin⟩, h1ω⟩, h2ω⟩, hfreq⟩ :=
    exists_frequently (μ := sLaw d p) (E := fun j => Ev (n j)) (fun j => hEvm _) hδ
      (fun j => (hn j).2.2.1)
      ((((hae_avg.and hae_max).and hae_fin).and hae_T1).and hae_T2)
  obtain ⟨s, hsmono, hs⟩ := extraction_of_frequently_atTop (hfreq.and_eventually hGω)
  set R : ℕ → ℕ := fun i => n (s i) with hRdef
  have hRmono : StrictMono R := hnmono.comp hsmono
  have hR : Tendsto R atTop atTop := hRmono.tendsto_atTop
  have hR1 : ∀ i, 1 ≤ R i := fun i => le_trans (Nat.le_add_left 1 (s i)) (hn (s i)).2.2.2
  set u : ℕ → Site d → ℕ := fun i x => addedOdo d k (R i) ω x with hudef
  let sq : Seq (ssmModel d) :=
    { R := R
      ν0 := fun _ => ω.1
      ω := fun _ => ω.2
      t := fun i => ⟨↑(nbox (0 : Site d) (R i)), B, u i,
        fun x => (ssmModel d).occ (nbox 0 (R i)) (h ω.1) ω.2 x⟩ }
  have hbasicSeq : sq.Basic 2 M p := by
    refine ⟨hR, hR1, fun i => ?_, ⟨C1, hR.eventually h1ω⟩, fun ε hε => ?_⟩
    · refine seeded _ _ _ _ _ hBcube _ _ _ _ ?_
      refine hssm d (by omega) (nbox 0 (R i)) (ArwPoint.KilledEqAux.nbox_isCube (R i)) (h ω.1) ω.2
        (fun x => hfin (R i) x) _ (R i) M (fun x _ => ?_)
      by_cases hx : x ∈ nbox (0 : Site d) (R i)
      · have h3 : ¬ ∃ x ∈ nbox (0 : Site d) (R i),
            M * (R i : ℝ)^2 < addedOdo d k (R i) ω x := (hs i).2
        push Not at h3
        exact h3 x hx
      · rw [F.outside _ _ x hx, ENat.toNat_zero, Nat.cast_zero]
        have : (0 : ℝ) ≤ M := le_trans zero_le_one hM
        positivity
    · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      refine (hR.eventually (h2ω j)).mono fun i hi => fun x => (hi x).trans ?_
      exact mul_le_mul_of_nonneg_right hj.le (by positivity)
  obtain ⟨ψ, hψ, U, hconv, hcont, -, -⟩ :=
    hcomp d (by omega) (ssmModel d) 2 M p two_pos hM p.2 sq hbasicSeq id strictMono_id
  have hconv' : TendstoLocallyUniformlyOn
      (fun i x => interp (fun z => ((u (ψ i) z : ℝ))) (R (ψ i)) x / (R (ψ i) : ℝ) ^ 2)
      U atTop (openCube d 2) := hconv
  have hRψ : Tendsto (fun i => R (ψ i)) atTop atTop := hR.comp hψ.tendsto_atTop
  have havg' : Tendsto (fun i => (∑ x ∈ nbox (0 : Site d) (R (ψ i)),
      min 1 (ENNReal.ofReal ((u (ψ i) x : ℝ) / (R (ψ i) : ℝ) ^ 2)))
        / (nbox (0 : Site d) (R (ψ i))).card) atTop (𝓝 0) :=
    havg.comp (hsmono.comp hψ).tendsto_atTop
  -- the large values
  have hy : ∀ i, ∃ y ∈ nbox (0 : Site d) (R i), c * (R i : ℝ)^2 ≤ u i y := fun i => (hs i).1
  choose y hymem hyc using hy
  set z : ℕ → E d := fun i => scaled (R (ψ i)) (y (ψ i)) with hz
  have hz1 : ∀ i l, |z i l| ≤ 1 := by
    intro i l
    have hpos : (0 : ℝ) < R (ψ i) := by exact_mod_cast hR1 (ψ i)
    have h3 : ∀ j, -((R (ψ i) : ℕ) : ℤ) ≤ y (ψ i) j ∧ y (ψ i) j ≤ (R (ψ i) : ℕ) := by
      simpa [nbox, Fintype.mem_piFinset] using hymem (ψ i)
    have h4 : |((y (ψ i) l : ℤ) : ℝ)| ≤ (R (ψ i) : ℝ) := by
      rw [abs_le]
      exact ⟨by exact_mod_cast (h3 l).1, by exact_mod_cast (h3 l).2⟩
    have h5 : z i l = (y (ψ i) l : ℝ) / R (ψ i) := by simp [hz, scaled]
    rw [h5, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact h4
  have hzball : ∀ i, z i ∈ Metric.closedBall (0 : E d) d := by
    intro i
    have hd' : (d : ℝ) ≠ 0 := by positivity
    refine Metric.mem_closedBall.2 (dist_le_of_coord _ _ (Nat.cast_nonneg d) (fun l => ?_) hd1)
    rw [div_self hd']
    simpa using hz1 i l
  obtain ⟨w, -, χ, hχ, hw⟩ := (isCompact_closedBall (0 : E d) (d : ℝ)).tendsto_subseq hzball
  have hw1 : ∀ l, |w l| ≤ 1 := by
    intro l
    have h3 : Tendsto (fun i => |z (χ i) l|) atTop (𝓝 |w l|) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.tendsto w).comp hw).abs
    exact le_of_tendsto' h3 fun i => hz1 _ _
  have hwmem : w ∈ openCube d 2 := fun l => lt_of_le_of_lt (hw1 l) (by norm_num)
  have hat : ContinuousAt U w := hcont.continuousAt ((isOpen_openCube 2).mem_nhds hwmem)
  have hUw : c ≤ U w := by
    have h3 : TendstoLocallyUniformlyOn
        (fun i x => interp (fun z => ((u (ψ (χ i)) z : ℝ))) (R (ψ (χ i))) x
          / (R (ψ (χ i)) : ℝ) ^ 2) U atTop (openCube d 2) := by
      intro V hV x hx
      obtain ⟨t, ht, h4⟩ := hconv' V hV x hx
      exact ⟨t, ht, hχ.tendsto_atTop.eventually h4⟩
    have h5 : Tendsto (fun i => z (χ i)) atTop (𝓝[openCube d 2] w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hw, Eventually.of_forall fun i l => ?_⟩
      exact lt_of_le_of_lt (hz1 _ _) (by norm_num)
    have h6 := h3.tendsto_comp hat.continuousWithinAt hwmem h5
    refine ge_of_tendsto' h6 fun i => ?_
    have hpos : (0 : ℝ) < R (ψ (χ i)) := by exact_mod_cast hR1 (ψ (χ i))
    rw [hz, (InterpProps_holds d _ _ (hR1 (ψ (χ i)))).2.1, le_div_iff₀ (by positivity)]
    exact hyc (ψ (χ i))
  -- a point inside the unit cube where the limit is positive
  have hnear : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < U (t • w) := by
    have h3 : Tendsto (fun t : ℝ => t • w) (𝓝 1) (𝓝 w) := by
      have := (tendsto_id (α := ℝ) (x := 𝓝 1)).smul_const w
      rwa [one_smul] at this
    exact ((hat.tendsto.comp h3).eventually_const_lt (lt_of_lt_of_le hc hUw)).filter_mono
      nhdsWithin_le_nhds
  have hrange : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
  obtain ⟨t, htpos, ht⟩ := (hnear.and hrange).exists
  refine not_pos_of_averages hd1 (fun i => R (ψ i)) hRψ (fun i => u (ψ i)) U hconv' hcont havg'
    (t • w) (fun l => ?_) htpos
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_right ht.1.le (hw1 l)) ht.2

end ArwHighDim
