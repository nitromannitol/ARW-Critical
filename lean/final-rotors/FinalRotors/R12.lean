/-
Symmetry in final rotors: the two averaging steps. Five statements and the two
compositions, which end in `AverageCentres` and `BadAreaOfGood` of R0.lean.

  `r1_average`  each site is in the squares of a set of centres of area `S₀²/r²`
  `r1_rim`      the sites near the rim and outside
  `r2_rim`      the inner disk and the rim
  `r2_period`   good periods depend on `λ` modulo the Gaussian integers
  `r2_density`  the distribution of `λ` modulo the Gaussian integers has bounded density

The outer shape bound is `AlignedRotor.alignedCircularity_holds`.
-/
import FinalRotors.R0
import AlignedRotor.Statements

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor MeasureTheory Filter Complex
open scoped ENNReal Topology

/-! ### The statements -/

/-- A site with `|y| + S ≤ r` lies in the square of side
`S` about `r z` for a set of centres `z` of the unit disk of area `(S/r)²`. -/
def r1_average : Prop :=
  ∀ r S : ℝ, 0 < r → 0 ≤ S → ∀ Y : Finset (Fin 2 → ℤ), (∀ y ∈ Y, zdNorm y + S ≤ r) →
    (Y.card : ℝ≥0∞) * ENNReal.ofReal ((S / r) ^ 2)
      ≤ ∫⁻ z in {z : ℂ | ‖z‖ < 1}, ((((Y : Set (Fin 2 → ℤ)) ∩ boxAt (r * z) S).ncard : ℕ) : ℝ≥0∞)

/-- The lattice points of an annulus of width `S₀ + C` are `o(r²)`. -/
def r1_rim : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r →
    {y : Fin 2 → ℤ | r - S0 r ≤ zdNorm y ∧ zdNorm y < r + C}.Finite ∧
      ({y : Fin 2 → ℤ | r - S0 r ≤ zdNorm y ∧ zdNorm y < r + C}.ncard : ℝ) ≤ ε * r ^ 2

/-- The inner disk and the rim of the unit disk. -/
def r2_rim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, volume {z : ℂ | ‖z‖ < 1 ∧ ¬ Ann r z} ≤ ENNReal.ofReal ε

/-- With `λ + g` for `λ`, the numerators `m + g q̄` serve. -/
def r2_period : Prop :=
  ∀ (σ K0 c0 Cs r : ℝ) (lam : ℂ) (g : AlignedRotor.Z2),
    (∃ q₁ m₁ q₂ m₂, GoodPair σ K0 c0 Cs r lam q₁ m₁ q₂ m₂) →
    ∃ q₁ m₁ q₂ m₂, GoodPair σ K0 c0 Cs r (lam + toC g) q₁ m₁ q₂ m₂

/-- The square of `GoodPeriods`. -/
def unitSq : Set ℂ := {lam | 0 ≤ lam.re ∧ lam.re < 1 ∧ 0 ≤ lam.im ∧ lam.im < 1}

/-- The map `z ↦ λ` has two preimages and area factor
`|z|⁻⁶ = |2λ+1|³`, and the sum of `|2λ+2g+1|⁻³` over the `g` with `|2λ+2g+1| > 1` is bounded on the square. -/
def r2_density : Prop :=
  ∃ M : ℝ, ∀ E : Set ℂ, E ⊆ unitSq →
    volume {z : ℂ | ‖z‖ < 1 ∧ z ≠ 0 ∧ ∃ g : AlignedRotor.Z2, lamOf z - toC g ∈ E}
      ≤ ENNReal.ofReal M * volume E

/-! ### The average over centres -/

namespace R1

theorem S0_range {r : ℝ} (hr : 1 ≤ r) : 1 ≤ S0 r ∧ S0 r ≤ r ^ ((1 : ℝ) / 20) := by
  have hy : 0 < r ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos (by linarith) _
  have h1 : (1 : ℝ) ≤ r ^ ((1 : ℝ) / 20) := Real.one_le_rpow hr (by norm_num)
  refine ⟨one_le_zpow₀ one_le_two (Int.floor_nonneg.2 (Real.logb_nonneg one_lt_two h1)), ?_⟩
  have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
    (Int.floor_le (Real.logb 2 (r ^ ((1 : ℝ) / 20))))
  rwa [Real.rpow_intCast, Real.rpow_logb two_pos (by norm_num) hy] at this

/-- A half-open square of side `S` has at most `(S + 1)²` lattice points. -/
theorem ncard_boxAt_le (c : ℂ) {S : ℝ} (hS : 0 ≤ S) : ((boxAt c S).ncard : ℝ) ≤ (S + 1) ^ 2 := by
  set P : Fin 2 → ℤ := ![⌈c.re - S / 2⌉, ⌈c.im - S / 2⌉] with hP
  set Q : Fin 2 → ℤ := ![⌈c.re + S / 2⌉ - 1, ⌈c.im + S / 2⌉ - 1] with hQ
  have hsub : boxAt c S ⊆ (Finset.Icc P Q : Set (Fin 2 → ℤ)) := by
    rintro x ⟨h1, h2, h3, h4⟩
    rw [Finset.coe_Icc]
    constructor <;> intro i <;> fin_cases i
    · exact Int.ceil_le.2 h1
    · exact Int.ceil_le.2 h3
    · exact Int.le_sub_one_of_lt (Int.lt_ceil.2 h2)
    · exact Int.le_sub_one_of_lt (Int.lt_ceil.2 h4)
  have hside : ∀ a : ℝ, (((⌈a + S / 2⌉ - 1 + 1 - ⌈a - S / 2⌉).toNat : ℕ) : ℝ) ≤ S + 1 := by
    intro a
    have h1 := Int.ceil_lt_add_one (a + S / 2)
    have h2 := Int.le_ceil (a - S / 2)
    have hm : ⌈a - S / 2⌉ ≤ ⌈a + S / 2⌉ := Int.ceil_mono (by linarith)
    rw [sub_add_cancel]
    have e : (((⌈a + S / 2⌉ - ⌈a - S / 2⌉).toNat : ℕ) : ℝ) = (⌈a + S / 2⌉ : ℝ) - ⌈a - S / 2⌉ := by
      have := Int.toNat_of_nonneg (sub_nonneg.2 hm)
      exact_mod_cast this
    rw [e]
    linarith
  have hcard : (boxAt c S).ncard ≤ (Finset.Icc P Q).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have e : (Finset.Icc P Q).card = (⌈c.re + S / 2⌉ - 1 + 1 - ⌈c.re - S / 2⌉).toNat
      * (⌈c.im + S / 2⌉ - 1 + 1 - ⌈c.im - S / 2⌉).toNat := by
    rw [Pi.card_Icc, Fin.prod_univ_two, Int.card_Icc, Int.card_Icc]
    rfl
  refine (Nat.cast_le.2 hcard).trans ?_
  rw [e, Nat.cast_mul, sq]
  exact mul_le_mul (hside _) (hside _) (Nat.cast_nonneg _) (by linarith)

/-- The integral of a function that is at most `a` outside a set of measure at most `δ`, and at most `a + b`
everywhere. No measurability is used. -/
theorem lintegral_le_of_bad (D B : Set ℂ) (f : ℂ → ℝ≥0∞) (a b δ : ℝ≥0∞)
    (hgood : ∀ z ∈ D, z ∉ B → f z ≤ a) (hall : ∀ z, f z ≤ b) (hB : volume B ≤ δ) (hD : MeasurableSet D) :
    ∫⁻ z in D, f z ≤ a * volume D + b * δ := by
  have h : ∀ z ∈ D, f z ≤ a + (toMeasurable volume B).indicator (fun _ => b) z := by
    intro z hz
    by_cases hzB : z ∈ toMeasurable volume B
    · rw [Set.indicator_of_mem hzB]
      exact (hall z).trans le_add_self
    · rw [Set.indicator_of_notMem hzB, add_zero]
      exact hgood z hz fun h => hzB (subset_toMeasurable _ _ h)
  refine (setLIntegral_mono' hD h).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_indicator_const (measurableSet_toMeasurable _ _)]
  refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
  exact (Measure.restrict_apply_le _ _).trans (by rwa [measure_toMeasurable])

end R1

open R1

theorem averageCentres_of (havg : r1_average) (hrim : r1_rim) (hrel : alignedRelease)
    (hcirc : alignedCircularity) : AverageCentres := by
  intro hloc
  have hex : ∀ n : ℕ, ∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
      IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v := fun n => by
    obtain ⟨A, _, h⟩ := hrel.2 n
    exact ⟨A, _, h⟩
  refine ⟨hex, fun A v hA => ?_⟩
  obtain ⟨C, hC⟩ := hcirc
  have hball : ∀ n : ℕ, 1 ≤ n → A n ⊆ zdBall 2 (Real.sqrt (n / Real.pi) + C) := fun n hn =>
    (((hC n hn _ rfl).2 _ _ (hA n))).2.2
  have hsubA : ∀ n, exceptionalSet (A n) (v n) ⊆ A n := fun n x hx => hx.1
  have hfinball : ∀ R : ℝ, (zdBall 2 R).Finite := by
    intro R
    apply (Set.finite_Icc (fun _ : Fin 2 => -⌈R⌉) (fun _ => ⌈R⌉)).subset
    intro x hx
    have h : ∀ i, |((x i : ℤ) : ℝ)| ≤ R := by
      intro i
      refine le_trans ?_ (le_of_lt hx)
      unfold zdNorm
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ((x j : ℤ) : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    constructor <;> intro i <;> have := abs_le.1 ((h i).trans (Int.le_ceil R))
    · exact_mod_cast this.1
    · exact_mod_cast this.2
  have hfin : ∀ n, (exceptionalSet (A n) (v n)).Finite := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨A0, h0, hagg⟩ := hrel.2 0
      have hA0 : A0 = ∅ := by
        ext x
        have := congrFun h0 x
        simp only [released, StackState.init, Pi.zero_apply] at this
        by_cases hx : x ∈ A0
        · rw [Set.indicator_of_mem hx] at this
          exact absurd this (by simp)
        · simp [hx]
      have h := (IsStackAggregate.unique (hA 0) hagg).1
      exact (Set.finite_empty.subset (h.trans hA0).le).subset (hsubA 0)
    · exact ((hfinball _).subset (hball n hn)).subset (hsubA n)
  refine ⟨hfin, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / 4 := by linarith
  obtain ⟨r₁, H1⟩ := hloc (ε / 4) hε'
  obtain ⟨r₂, H2⟩ := hrim C (ε / 4) hε'
  have hr : Tendsto (fun n : ℕ => Real.sqrt (n / Real.pi)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const Real.pi_pos)
  obtain ⟨N, HN⟩ := eventually_atTop.1 ((hr.eventually_ge_atTop (max (max r₁ r₂) 1)).and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hbig, hn1⟩ := HN n hn
  set r := Real.sqrt (n / Real.pi) with hrdef
  have hr1 : (1 : ℝ) ≤ r := (le_max_right _ _).trans hbig
  have hr0 : 0 < r := by linarith
  have hrr : r ^ 2 = n / Real.pi := Real.sq_sqrt (div_nonneg n.cast_nonneg Real.pi_pos.le)
  obtain ⟨hS1, _⟩ := S0_range hr1
  have hS0 : 0 < S0 r := by linarith
  set X := exceptionalSet (A n) (v n) with hX
  obtain ⟨hFfin, hF⟩ := H2 r ((le_max_right _ _).trans ((le_max_left _ _).trans hbig))
  set Y := ((hfin n).subset (show {x | x ∈ X ∧ zdNorm x + S0 r ≤ r} ⊆ X from fun x h => h.1)).toFinset with hY
  have hYX : ∀ y, y ∈ Y ↔ y ∈ X ∧ zdNorm y + S0 r ≤ r := fun y => by
    rw [hY, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  -- the sites near the rim
  have hsplit : (X.ncard : ℝ) ≤ Y.card + ε / 4 * r ^ 2 := by
    have hsub : X ⊆ (Y : Set (Fin 2 → ℤ)) ∪ {y | r - S0 r ≤ zdNorm y ∧ zdNorm y < r + C} := by
      intro x hx
      by_cases h : zdNorm x + S0 r ≤ r
      · exact Or.inl ((hYX x).2 ⟨hx, h⟩)
      · refine Or.inr ⟨by linarith [not_le.1 h], ?_⟩
        exact hball n hn1 (hsubA n hx)
    have h1 := (Set.ncard_le_ncard hsub (Y.finite_toSet.union hFfin)).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : (X.ncard : ℝ) ≤ Y.card + (({y : Fin 2 → ℤ | r - S0 r ≤ zdNorm y ∧ zdNorm y < r + C}.ncard : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  -- the average over the centres
  have hint := havg r (S0 r) hr0 hS0.le Y (fun y hy => ((hYX y).1 hy).2)
  have hbad := H1 n _ _ (hA n) r rfl ((le_max_left _ _).trans ((le_max_left _ _).trans hbig))
  have hdisk : volume {z : ℂ | ‖z‖ < 1} = ENNReal.ofReal Real.pi := by
    have e : {z : ℂ | ‖z‖ < 1} = Metric.ball (0 : ℂ) 1 := by
      ext z
      simp
    rw [e, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  have hcount : ∀ z : ℂ, ((((Y : Set (Fin 2 → ℤ)) ∩ boxAt (r * z) (S0 r)).ncard : ℕ) : ℝ)
      ≤ ((X ∩ boxAt (r * z) (S0 r)).ncard : ℝ) := fun z => by
    refine Nat.cast_le.2 (Set.ncard_le_ncard (Set.inter_subset_inter_left _ fun y hy => ?_)
      ((hfin n).subset Set.inter_subset_left))
    exact ((hYX y).1 hy).1
  have hup : ∫⁻ z in {z : ℂ | ‖z‖ < 1}, ((((Y : Set (Fin 2 → ℤ)) ∩ boxAt (r * z) (S0 r)).ncard : ℕ) : ℝ≥0∞)
      ≤ ENNReal.ofReal (ε / 4 * S0 r ^ 2) * ENNReal.ofReal Real.pi
        + ENNReal.ofReal ((S0 r + 1) ^ 2) * ENNReal.ofReal (ε / 4) := by
    rw [← hdisk]
    refine lintegral_le_of_bad _ _ _ _ _ _ (fun z hz hgood => ?_) (fun z => ?_) hbad
      (measurableSet_lt measurable_norm measurable_const)
    · have h : ((X ∩ boxAt (r * z) (S0 r)).ncard : ℝ) ≤ ε / 4 * S0 r ^ 2 := by
        by_contra h
        exact hgood ⟨hz, h⟩
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal ((hcount z).trans h)
    · rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal (le_trans (Nat.cast_le.2 ?_) (ncard_boxAt_le (r * z) hS0.le))
      exact Set.ncard_le_ncard Set.inter_subset_right (boxAt_finite _ _)
  have hYb : (Y.card : ℝ) * (S0 r / r) ^ 2
      ≤ ε / 4 * S0 r ^ 2 * Real.pi + (S0 r + 1) ^ 2 * (ε / 4) := by
    have h := hint.trans hup
    have h1 : (0 : ℝ) ≤ ε / 4 * S0 r ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ (S0 r + 1) ^ 2 := by positivity
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add (mul_nonneg h1 Real.pi_pos.le) (mul_nonneg h2 hε'.le)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg h1 Real.pi_pos.le) (mul_nonneg h2 hε'.le))).1 h
  have hY2 : (Y.card : ℝ) ≤ ε / 4 * (Real.pi + 4) * r ^ 2 := by
    have h4 : (S0 r + 1) ^ 2 ≤ 4 * S0 r ^ 2 := by nlinarith
    have h5 : (Y.card : ℝ) * (S0 r / r) ^ 2 ≤ ε / 4 * (Real.pi + 4) * S0 r ^ 2 := by
      refine hYb.trans ?_
      have := mul_le_mul_of_nonneg_right h4 hε'.le
      linarith
    have e : (Y.card : ℝ) = (Y.card : ℝ) * (S0 r / r) ^ 2 * (r ^ 2 / S0 r ^ 2) := by
      field_simp
    have e' : ε / 4 * (Real.pi + 4) * r ^ 2 = ε / 4 * (Real.pi + 4) * S0 r ^ 2 * (r ^ 2 / S0 r ^ 2) := by
      field_simp
    rw [e, e']
    exact mul_le_mul_of_nonneg_right h5 (by positivity)
  have hfinal : (X.ncard : ℝ) < ε * n := by
    have h1 : (X.ncard : ℝ) ≤ ε / 4 * (Real.pi + 5) * r ^ 2 := by linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have e : ε / 4 * (Real.pi + 5) * r ^ 2 = ε * n * ((Real.pi + 5) / (4 * Real.pi)) := by
      rw [hrr]
      field_simp
    have h2 : (Real.pi + 5) / (4 * Real.pi) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Real.pi_gt_three]
    calc (X.ncard : ℝ) ≤ ε * n * ((Real.pi + 5) / (4 * Real.pi)) := by rwa [e] at h1
      _ < ε * n * 1 := mul_lt_mul_of_pos_left h2 (mul_pos hε hn')
      _ = ε * n := mul_one _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn'.le), div_lt_iff₀ hn']
  exact hfinal

/-! ### The bad area -/

theorem badAreaOfGood_of (hrim : r2_rim) (hper : r2_period) (hden : r2_density) (c0 Cs : ℝ) :
    BadAreaOfGood c0 Cs := by
  rintro ⟨_, σ₀, hσ₀, H⟩
  obtain ⟨M, hM⟩ := hden
  refine ⟨σ₀, hσ₀, fun σ hσ hσσ K0 hK0 ε hε => ?_⟩
  obtain ⟨γ, C, hγ, hev⟩ := H σ hσ hσσ K0 hK0
  have ht : Tendsto (fun r : ℝ => max M 0 * (C * r ^ (-γ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hγ).const_mul C).const_mul (max M 0)
  filter_upwards [hev, hrim (ε / 2) (half_pos hε), ht.eventually_le_const (half_pos hε),
    eventually_gt_atTop (0 : ℝ)] with r h1 h2 h3 hr
  set E : Set ℂ := {lam : ℂ | 0 ≤ lam.re ∧ lam.re < 1 ∧ 0 ≤ lam.im ∧ lam.im < 1 ∧
    ¬ ∃ q₁ m₁ q₂ m₂, GoodPair σ K0 c0 Cs r lam q₁ m₁ q₂ m₂} with hE
  have hsub : {z : ℂ | ‖z‖ < 1 ∧ ¬ (Ann r z ∧ ∃ q₁ m₁ q₂ m₂, GoodPair σ K0 c0 Cs r (lamOf z) q₁ m₁ q₂ m₂)}
      ⊆ {z : ℂ | ‖z‖ < 1 ∧ ¬ Ann r z}
        ∪ {z : ℂ | ‖z‖ < 1 ∧ z ≠ 0 ∧ ∃ g : AlignedRotor.Z2, lamOf z - toC g ∈ E} := by
    rintro z ⟨hz, hbad⟩
    by_cases ha : Ann r z
    swap
    · exact Or.inl ⟨hz, ha⟩
    have h0 : z ≠ 0 := by
      rintro rfl
      have h := ha.1
      rw [norm_zero] at h
      exact absurd h (not_le.2 (Real.rpow_pos_of_pos hr _))
    refine Or.inr ⟨hz, h0, ![⌊(lamOf z).re⌋, ⌊(lamOf z).im⌋], ?_⟩
    set g : AlignedRotor.Z2 := ![⌊(lamOf z).re⌋, ⌊(lamOf z).im⌋] with hg
    have hre : (lamOf z - toC g).re = Int.fract (lamOf z).re := by
      rw [← Int.self_sub_floor]
      simp [hg, toC]
    have him : (lamOf z - toC g).im = Int.fract (lamOf z).im := by
      rw [← Int.self_sub_floor]
      simp [hg, toC]
    refine ⟨by rw [hre]; exact Int.fract_nonneg _, by rw [hre]; exact Int.fract_lt_one _,
      by rw [him]; exact Int.fract_nonneg _, by rw [him]; exact Int.fract_lt_one _, fun h => ?_⟩
    have := hper σ K0 c0 Cs r _ g h
    rw [sub_add_cancel] at this
    exact hbad ⟨ha, this⟩
  have hEsq : E ⊆ unitSq := fun lam h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add h2 ((hM E hEsq).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left M 0)) h1))).trans ?_
  rw [← ENNReal.ofReal_mul (le_max_right _ _)]
  refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h3)).trans ?_
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end FinalRotors
