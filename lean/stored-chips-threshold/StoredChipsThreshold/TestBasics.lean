import StoredChipsThreshold.KilledWalkGreenBounds

/-!
Facts used by all claims about tests on `Q_L(x)`: the law of a test is a probability; how negligible
failure probabilities are joined; the potential of a cube as a positive linear map; the terminal
heights lie between `0` and `B`.
-/

open MeasureTheory
open scoped NNReal ENNReal
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-- Independent inputs with any common law `ν`, directions, and heights: a probability. -/
theorem testLaw_prob (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure
      ((Measure.infinitePi fun _ : Site d => ν).prod (stackLaw R d fun _ => 0)) := by
  have h2 : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have h3 : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by unfold chainLaw; infer_instance
  have h4 : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by unfold heightLaw; infer_instance
  have h5 : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by unfold stackLaw; infer_instance
  infer_instance

/-! ### Negligible probabilities -/

section negligible

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma negligible_union {S A B : Set Ω} {a b : ℝ} {L N : ℕ}
    (hA : μ A ≤ ENNReal.ofReal (a / (L : ℝ) ^ N)) (hB : μ B ≤ ENNReal.ofReal (b / (L : ℝ) ^ N))
    (hS : S ⊆ A ∪ B) : μ S ≤ ENNReal.ofReal ((|a| + |b|) / (L : ℝ) ^ N) := by
  have hle : ∀ c : ℝ, ENNReal.ofReal (c / (L : ℝ) ^ N) ≤ ENNReal.ofReal (|c| / (L : ℝ) ^ N) :=
    fun c => ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono hS).trans ((measure_union_le A B).trans
    (add_le_add (hA.trans (hle a)) (hB.trans (hle b))))

/-- Sizes below `L₀` go into the constant. -/
lemma negligible_of_large [IsProbabilityMeasure μ] {S : Set Ω} {c : ℝ} {L N : ℕ} (hL : 1 ≤ L)
    (L₀ : ℕ) (h : L₀ ≤ L → μ S ≤ ENNReal.ofReal (c / (L : ℝ) ^ N)) :
    μ S ≤ ENNReal.ofReal ((|c| + (L₀ : ℝ) ^ N) / (L : ℝ) ^ N) := by
  have hL0 : (0 : ℝ) < (L : ℝ) ^ N := pow_pos (by exact_mod_cast hL) N
  have h0 : (0 : ℝ) ≤ (L₀ : ℝ) ^ N := by positivity
  rcases le_or_gt L₀ L with hle | hlt
  · refine (h hle).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hL0.le))
    linarith [le_abs_self c]
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hL0).2 ?_)
    have : (L : ℝ) ^ N ≤ (L₀ : ℝ) ^ N := by gcongr
    linarith [abs_nonneg c]

end negligible

/-! ### The potential of a cube -/

/-- `KilledWalkGreenBounds` for the cubes `Q_L(x)`. -/
lemma gpot_one_le (killedWalkGreenBounds : KilledWalkGreenBounds) (d : ℕ) [NeZero d] : ∃ G : ℝ,
    0 < G ∧ ∀ (x : Site d) (L : ℕ), 1 ≤ L →
    (∀ y, 0 ≤ gpot (centred x L) 1 y ∧ gpot (centred x L) 1 y ≤ G * (L : ℝ) ^ 2) ∧
      ∀ y z, 0 ≤ greenAt d (centred x L) y z := by
  obtain ⟨⟨C, hC, h⟩, -, -⟩ := killedWalkGreenBounds d
  refine ⟨4 * C, by positivity, fun x L hL => ?_⟩
  have hQ := h (2 * L - 1) (by omega) _ (centred x L) (centred_eq_shift x hL).le
  have h2 : ((2 * L - 1 : ℕ) : ℝ) ≤ 2 * L := by exact_mod_cast Nat.sub_le (2 * L) 1
  refine ⟨fun y => ⟨(hQ.1 y).1, (hQ.1 y).2.trans ?_⟩, fun y z => (hQ.2 y z).1⟩
  calc C * ((2 * L - 1 : ℕ) : ℝ) ^ 2 ≤ C * (2 * L) ^ 2 := by gcongr
    _ = 4 * C * (L : ℝ) ^ 2 := by ring

lemma gpot_mono {V : Finset (Site d)} (hG : ∀ y z, 0 ≤ greenAt d V y z) {f g : Site d → ℝ}
    (h : ∀ y ∈ V, f y ≤ g y) {x : Site d} (hx : x ∈ V) : gpot V f x ≤ gpot V g x := by
  rw [gpot_eq_sum V f hx, gpot_eq_sum V g hx]
  exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h y hy) (hG x y)

lemma gpot_sub (V : Finset (Site d)) (f g : Site d → ℝ) {x : Site d} (hx : x ∈ V) :
    gpot V (fun y => f y - g y) x = gpot V f x - gpot V g x := by
  rw [gpot_eq_sum V _ hx, gpot_eq_sum V f hx, gpot_eq_sum V g hx, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => mul_sub _ _ _

lemma gpot_const (V : Finset (Site d)) (c : ℝ) {x : Site d} (hx : x ∈ V) :
    gpot V (fun _ => c) x = c * gpot V 1 x := by
  rw [gpot_eq_sum V _ hx, gpot_eq_sum V 1 hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [Pi.one_apply, mul_one, mul_comm]

/-! ### Heights and deliveries of a test -/

lemma testEta_nonneg {R : Rule} (Q : Finset (Site d)) (bd : Site d → ℕ)
    (ω : (Site d → ℕ) × DirSt d × HtSt R d) (x : Site d) : 0 ≤ testEta Q bd ω x :=
  Nat.cast_nonneg _

lemma testEta_le {R : Rule} (Q : Finset (Site d)) (bd : Site d → ℕ)
    (ω : (Site d → ℕ) × DirSt d × HtSt R d) (x : Site d) : testEta Q bd ω x ≤ R.B :=
  Nat.cast_le.2 (Fin.is_le _)

lemma gpot_testEta {R : Rule} {Q : Finset (Site d)} (hG : ∀ y z, 0 ≤ greenAt d Q y z)
    (bd : Site d → ℕ) (ω : (Site d → ℕ) × DirSt d × HtSt R d) {x : Site d} (hx : x ∈ Q) :
    0 ≤ gpot Q (testEta Q bd ω) x ∧ gpot Q (testEta Q bd ω) x ≤ R.B * gpot Q 1 x := by
  constructor
  · rw [gpot_eq_sum Q _ hx]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hG x y) (testEta_nonneg Q bd ω y)
  · rw [← gpot_const Q _ hx]
    exact gpot_mono hG (fun y _ => testEta_le Q bd ω y) hx

lemma deliver_le (V : Finset (Site d)) (e : DirSt d) (u : Site d → ℕ) (x : Site d) :
    deliver V e u x ≤ ∑ y ∈ V, u y :=
  Finset.sum_le_sum fun _ _ => (Finset.card_filter_le _ _).trans (Finset.card_range _).le

lemma card_shift_cube (z : Site d) (n : ℕ) : (ArwDensity.shift d z (cube d n)).card = n ^ d := by
  simp only [ArwDensity.shift, Finset.card_map, cube, Fintype.card_piFinset, Int.card_Ico, sub_zero,
    Int.toNat_natCast, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end HeightStacks.Threshold
