-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The evolution with the pinned field as default (l.1389-1411): the default values are cut
at a level `B`, the evolution limit is applied, the error of the cut is controlled on the
lattice side by the growth of the pinned field, and the continuum side by stability.
-/
import D4.Proofs.Shared.SvalRec
import D4.Pieces.Removal
import D4.Pieces.Heat
import D4.Pieces.Scales
import D4.Proofs.Shared.HeatSemigroup
import Sandpile.Support.SceneryBridge
import Sandpile.External.BPSHProved

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

namespace R05

/-! ### The optimal stopping value and its recursion -/

lemma walkOp_mono {u v : Z4 → ℝ} (h : ∀ y, u y ≤ v y) (x : Z4) :
    LatticeProb.walkOp u x ≤ LatticeProb.walkOp v x := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => add_le_add (h _) (h _))
    (by positivity)

lemma walkOp_add (u v : Z4 → ℝ) (x : Z4) :
    LatticeProb.walkOp (fun y => u y + v y) x
      = LatticeProb.walkOp u x + LatticeProb.walkOp v x := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  rw [← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

lemma sval_zero (H : Z4 → ℝ) (x : Z4) : Sval H 0 x = H x := by
  rw [shared_sval_odometer]
  simp [Sandpile.odometerOf]

lemma sval_succ (H : Z4 → ℝ) (j : ℕ) (x : Z4) :
    Sval H (j + 1) x = max (H x) (LatticeProb.walkOp (Sval H j) x) := by
  set ζ : Z4 → ℝ := fun z => LatticeProb.walkOp H z - H z with hζ
  have h1 : Sval H j = fun y => H y + Sandpile.odometerOf ζ j y := funext (shared_sval_odometer H j)
  have h2 : Sandpile.odometerOf ζ (j + 1) x
      = max 0 (ζ x + LatticeProb.walkOp (Sandpile.odometerOf ζ j) x) := rfl
  rw [shared_sval_odometer H (j + 1) x, ← hζ, h2, h1, walkOp_add, ← max_add_add_left, add_zero]
  congr 1
  simp only [hζ]
  ring

lemma self_le_sval (H : Z4 → ℝ) (j : ℕ) (x : Z4) : H x ≤ Sval H j x := by
  cases j with
  | zero => rw [sval_zero]
  | succ n => rw [sval_succ]; exact le_max_left _ _

/-- Two payoffs that differ by at most `g` have values that differ by at most the value
of `g`. -/
lemma sval_lip {H H' g : Z4 → ℝ} (h : ∀ y, |H y - H' y| ≤ g y) (j : ℕ) :
    ∀ x, |Sval H j x - Sval H' j x| ≤ Sval g j x := by
  induction j with
  | zero => intro x; simpa only [sval_zero] using h x
  | succ n ih =>
      intro x
      rw [sval_succ, sval_succ, sval_succ]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max (h x) ?_)
      have h1 : ∀ y, Sval H n y ≤ Sval H' n y + Sval g n y := fun y => by
        have := (abs_le.1 (ih y)).2
        linarith
      have h2 : ∀ y, Sval H' n y ≤ Sval H n y + Sval g n y := fun y => by
        have := (abs_le.1 (ih y)).1
        linarith
      have h3 := walkOp_mono h1 x
      have h4 := walkOp_mono h2 x
      rw [walkOp_add] at h3 h4
      exact abs_le.2 ⟨by linarith, by linarith⟩

lemma norm_sq_toE (x : Z4) : ‖toE x‖ ^ 2 = ∑ k : Fin 4, (x k : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ => by simp [toE]

lemma norm_sq_step (x : Z4) (i : Fin 4) :
    ‖toE (x + LatticeProb.unit i)‖ ^ 2 + ‖toE (x - LatticeProb.unit i)‖ ^ 2
      = 2 * ‖toE x‖ ^ 2 + 2 := by
  rw [norm_sq_toE, norm_sq_toE, norm_sq_toE, ← Finset.sum_add_distrib]
  have h : ∀ k : Fin 4,
      (((x + LatticeProb.unit i) k : ℤ) : ℝ) ^ 2 + (((x - LatticeProb.unit i) k : ℤ) : ℝ) ^ 2
        = 2 * (x k : ℝ) ^ 2 + if k = i then 2 else 0 := by
    intro k
    simp only [LatticeProb.unit, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

lemma walkOp_quad (a c : ℝ) (x : Z4) :
    LatticeProb.walkOp (fun y => a + c * ‖toE y‖ ^ 2) x = a + c * (‖toE x‖ ^ 2 + 1) := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  have h : ∀ i : Fin 4,
      (a + c * ‖toE (x + LatticeProb.unit i)‖ ^ 2) + (a + c * ‖toE (x - LatticeProb.unit i)‖ ^ 2)
        = 2 * a + 2 * c * (‖toE x‖ ^ 2 + 1) := by
    intro i
    linear_combination c * norm_sq_step x i
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- A payoff of quadratic growth has a value of the same growth: the square of the norm
grows by one at each step of the walk. -/
lemma sval_le_quad {g : Z4 → ℝ} {c N : ℝ} (_hN : 0 < N) (hc : 0 ≤ c)
    (hg : ∀ y, g y ≤ c * (3 + ‖toE y‖ ^ 2 / N ^ 2)) (j : ℕ) :
    ∀ x, Sval g j x ≤ c * (3 + (‖toE x‖ ^ 2 + j) / N ^ 2) := by
  induction j with
  | zero => intro x; simpa only [sval_zero, Nat.cast_zero, add_zero] using hg x
  | succ n ih =>
      intro x
      rw [sval_succ]
      refine max_le ((hg x).trans ?_) ?_
      · have h1 : ‖toE x‖ ^ 2 ≤ ‖toE x‖ ^ 2 + ((n + 1 : ℕ) : ℝ) :=
          le_add_of_nonneg_right (Nat.cast_nonneg _)
        have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg N)
        exact mul_le_mul_of_nonneg_left (by linarith) hc
      · have h1 : ∀ y, Sval g n y
            ≤ c * (3 + (n : ℝ) / N ^ 2) + c / N ^ 2 * ‖toE y‖ ^ 2 := fun y =>
          (ih y).trans_eq (by ring)
        refine (walkOp_mono h1 x).trans_eq ?_
        rw [walkOp_quad]
        push_cast
        ring

lemma sval_measurable {H : Ω → Z4 → ℝ} (hm : ∀ x, Measurable fun ω => H ω x) (j : ℕ) :
    ∀ x, Measurable fun ω => Sval (H ω) j x := by
  induction j with
  | zero => intro x; simpa only [sval_zero] using hm x
  | succ n ih =>
      intro x
      simp only [sval_succ]
      unfold LatticeProb.walkOp LatticeProb.nbrSum
      exact (hm x).max ((Finset.measurable_sum _ fun i _ => (ih _).add (ih _)).div_const _)

/-! ### The payoff and the cut -/

lemma mlat_eq_slope (n : ℝ) : mlat n = slope n * n := by
  rcases eq_or_ne n 0 with h | h
  · subst h
    simp [mlat, slope]
  · unfold slope
    rw [div_mul_cancel₀ _ h]

omit [MeasurableSpace Ω] in
lemma payoff_nonneg (n b d : ℝ) (g : ℝ → Z4 → Ω → ℝ) (ω : Ω) (y : Z4) :
    0 ≤ payoff n b d g ω y := by
  unfold payoff
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

omit [MeasurableSpace Ω] in
lemma payoff_le {n b : ℝ} (hn : 0 ≤ n) (hb : 0 ≤ b) (d : ℝ) (g : ℝ → Z4 → Ω → ℝ) (ω : Ω)
    (y : Z4) : payoff n b d g ω y ≤ b + |d| := by
  have h0 : 0 ≤ b + |d| := by positivity
  unfold payoff
  split_ifs with h
  · have h1 := h n ⟨hn, le_rfl⟩
    have h2 := le_abs_self d
    have h3 := mlat_eq_slope n
    exact max_le (by linarith) h0
  · exact h0

omit [MeasurableSpace Ω] in
lemma payoff_lip (n b d d' : ℝ) (g : ℝ → Z4 → Ω → ℝ) (ω : Ω) (y : Z4) :
    |payoff n b d g ω y - payoff n b d' g ω y| ≤ |d - d'| := by
  unfold payoff
  split_ifs
  · refine (abs_max_sub_max_le_abs _ _ _).trans_eq (congrArg abs ?_)
    ring
  · simp

lemma measurableSet_below (n b : ℝ) (g : ℝ → Z4 → Ω → ℝ) (y : Z4)
    (hm : ∀ s, Measurable (g s y)) (hc : ∀ ω, Continuous fun s => g s y ω) :
    MeasurableSet {ω | Below n b g ω y} := by
  rcases lt_or_ge n 0 with hn | hn
  · have h0 : {ω | Below n b g ω y} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω s hs => ?_
      rw [Set.Icc_eq_empty (not_le.2 hn)] at hs
      exact absurd hs (Set.notMem_empty s)
    rw [h0]
    exact MeasurableSet.univ
  have : Nonempty (Set.Icc (0 : ℝ) n) := ⟨⟨0, le_rfl, hn⟩⟩
  set u := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) n) with hu
  have h1 : {ω | Below n b g ω y} =
      ⋂ k : ℕ, {ω | g (u k) y ω - slope n * (u k : ℝ) ≤ b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h k => h (u k) (u k).2, fun h s hs => ?_⟩
    have hcl : IsClosed {t : Set.Icc (0 : ℝ) n | g t y ω - slope n * (t : ℝ) ≤ b} :=
      isClosed_le (((hc ω).comp continuous_subtype_val).sub
        (continuous_const.mul continuous_subtype_val)) continuous_const
    have h2 : Set.range u ⊆ {t | g t y ω - slope n * (t : ℝ) ≤ b} := by
      rintro _ ⟨k, rfl⟩
      exact h k
    have h3 := hcl.closure_subset_iff.2 h2
    rw [(TopologicalSpace.denseRange_denseSeq _).closure_range] at h3
    exact h3 (Set.mem_univ ⟨s, hs⟩)
  rw [h1]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le ((hm _).sub measurable_const) measurable_const

lemma measurable_payoff (n b : ℝ) {d : Ω → ℝ} (hd : Measurable d) (g : ℝ → Z4 → Ω → ℝ)
    (y : Z4) (hm : ∀ s, Measurable (g s y)) (hc : ∀ ω, Continuous fun s => g s y ω) :
    Measurable fun ω => payoff n b (d ω) g ω y := by
  unfold payoff
  exact Measurable.ite (measurableSet_below n b g y hm hc)
    ((((hm n).sub measurable_const).add hd).max measurable_const) measurable_const

noncomputable def clip (B u : ℝ) : ℝ := max (-B) (min B u)

lemma continuous_clip (B : ℝ) : Continuous (clip B) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma abs_clip_le {B : ℝ} (hB : 0 ≤ B) (u : ℝ) : |clip B u| ≤ B :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_eq {B u : ℝ} (h : |u| ≤ B) : clip B u = u := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold clip
  rw [min_eq_right h2, max_eq_right h1]

lemma abs_clip_le_abs {B : ℝ} (hB : 0 ≤ B) (u : ℝ) : |clip B u| ≤ |u| := by
  rcases le_total |u| B with h | h
  · rw [clip_eq h]
  · exact (abs_clip_le hB u).trans h

lemma abs_clip_sub (B u v : ℝ) : |clip B u - clip B v| ≤ |u - v| := by
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

/-- The error of the cut is at most the square over the level. -/
lemma abs_sub_clip {B : ℝ} (hB : 0 < B) (u : ℝ) : |u - clip B u| ≤ u ^ 2 / B := by
  rcases le_total |u| B with h | h
  · rw [clip_eq h, sub_self, abs_zero]
    positivity
  have h1 : |u| ≤ u ^ 2 / B := by
    rw [le_div_iff₀ hB, ← sq_abs u, sq]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg u)
  refine le_trans ?_ h1
  unfold clip
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at h ⊢
    rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos hu] at h ⊢
    rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-! ### The pairing with a test function -/

/-- The weight that dominates a field of quadratic growth at the point `z`. -/
noncomputable def weight (T : ℝ) (z : E4) : ℝ := 3 + (‖z‖ + 2) ^ 2 + T

lemma continuous_weight (T : ℝ) : Continuous (weight T) := by
  unfold weight
  fun_prop

lemma measurable_cell (N : ℝ) : Measurable (cell N) := by
  unfold cell
  refine Measurable.of_eval fun i => ?_
  have h : Measurable fun z : E4 => z i := (PiLp.continuous_apply 2 _ i).measurable
  exact (h.const_mul N).floor

lemma norm_cell_le {N : ℝ} (hN : 1 ≤ N) (z : E4) : ‖toE (cell N z)‖ ≤ N * (‖z‖ + 2) := by
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have h1 : ‖toE (cell N z) - N • z‖ ≤ 2 := by
    have h2 : ‖toE (cell N z) - N • z‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h3 : ∀ i : Fin 4, ‖(toE (cell N z) - N • z) i‖ ^ 2 ≤ 1 := by
        intro i
        have e : (toE (cell N z) - N • z) i = (⌊N * z i⌋ : ℝ) - N * z i := by
          simp [toE, cell]
        have a := Int.floor_le (N * z i)
        have c := Int.lt_floor_add_one (N * z i)
        rw [e, Real.norm_eq_abs, sq_abs]
        nlinarith
      refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
      norm_num
    exact (abs_le_of_sq_le_sq' h2 zero_le_two).2
  have h4 := norm_le_norm_add_norm_sub' (toE (cell N z)) (N • z)
  rw [norm_smul, Real.norm_of_nonneg hN0.le] at h4
  nlinarith

lemma quad_cell_le {N : ℝ} (hN : 1 ≤ N) {T : ℝ} {j : ℕ} (hj : (j : ℝ) ≤ T * N ^ 2) (z : E4) :
    3 + (‖toE (cell N z)‖ ^ 2 + j) / N ^ 2 ≤ weight T z := by
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_cell_le hN z) 2
  have h2 : (‖toE (cell N z)‖ ^ 2 + j) / N ^ 2 ≤ (‖z‖ + 2) ^ 2 + T := by
    rw [div_le_iff₀ (by positivity)]
    calc ‖toE (cell N z)‖ ^ 2 + j ≤ (N * (‖z‖ + 2)) ^ 2 + T * N ^ 2 := add_le_add h1 hj
      _ = ((‖z‖ + 2) ^ 2 + T) * N ^ 2 := by ring
  unfold weight
  linarith

lemma integrable_weight (T : ℝ) {φ : E4 → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable fun z => weight T z * |φ z| :=
  ((continuous_weight T).mul hφ.abs).integrable_of_hasCompactSupport (hs.abs.mul_left)

/-- A lattice field dominated by the weight has an integrable pairing, with the obvious
bound. -/
lemma pair_bound {N T c : ℝ} (f : Z4 → ℝ) (hf : ∀ z, |f (cell N z)| ≤ c * weight T z)
    {φ : E4 → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun z => embed N f z * φ z) ∧
      |latticePairing N f φ| ≤ c * ∫ z, weight T z * |φ z| := by
  have hm : Measurable fun z => embed N f z :=
    (measurable_of_countable f).comp (measurable_cell N)
  have hb : ∀ z, ‖embed N f z * φ z‖ ≤ c * (weight T z * |φ z|) := fun z => by
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf z) (abs_nonneg _)
  have hi := (integrable_weight T hφ hs).const_mul c
  refine ⟨hi.mono' (hm.mul hφ.measurable).aestronglyMeasurable (ae_of_all _ hb), ?_⟩
  unfold latticePairing
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hi (ae_of_all _ hb)

lemma pair_measurable (N : ℝ) {S : Ω → Z4 → ℝ} (hS : ∀ x, Measurable fun ω => S ω x)
    {φ : E4 → ℝ} (hφ : Measurable φ) :
    Measurable fun ω => latticePairing N (S ω) φ := by
  have h1 : Measurable fun q : Ω × Z4 => S q.1 q.2 := measurable_from_prod_countable_left hS
  have h2 : Measurable fun p : Ω × E4 => embed N (S p.1) p.2 * φ p.2 :=
    (h1.comp (measurable_fst.prodMk ((measurable_cell N).comp measurable_snd))).mul
      (hφ.comp measurable_snd)
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-! ### Potentials integrate over bounded sets -/

lemma kernel_mass {s : ℝ} (hs : 0 < s) (y : E4) :
    ∫⁻ x : E4, ENNReal.ofReal (heatKernelBM 4 s x y) = 1 := by
  have hπ := Real.pi_pos
  have h1 : ∀ x : E4, ENNReal.ofReal (heatKernelBM 4 s x y)
      = ENNReal.ofReal (4 / Real.pi ^ 2 * (s ^ 2)⁻¹)
        * ENNReal.ofReal (Real.exp (-(2 / s) * ‖x - y‖ ^ 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity), HeatPot_kernel_eq hs]
    congr 2
    congr 1
    ring
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heatSemi_gauss (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  field_simp
  ring

lemma kernel_far {s : ℝ} (hs : 0 < s) {x y x0 : E4} {R : ℝ} (hx : ‖x - x0‖ ≤ R)
    (hy : 2 * R ≤ ‖y - x0‖) :
    heatKernelBM 4 s x y ≤ 16 * heatKernelBM 4 (4 * s) x0 y := by
  have h4 : (0 : ℝ) < 4 * s := by positivity
  have hπ := Real.pi_pos
  rw [HeatPot_kernel_eq hs, HeatPot_kernel_eq h4]
  have e : 16 * (4 / Real.pi ^ 2 * ((4 * s) ^ 2)⁻¹ * Real.exp (-(2 * ‖x0 - y‖ ^ 2 / (4 * s))))
      = 4 / Real.pi ^ 2 * (s ^ 2)⁻¹ * Real.exp (-(2 * ‖x0 - y‖ ^ 2 / (4 * s))) := by
    field_simp
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
  have h1 : ‖x0 - y‖ ≤ 2 * ‖x - y‖ := by
    have h2 := norm_sub_le_norm_sub_add_norm_sub x0 x y
    rw [norm_sub_rev x0 x] at h2
    rw [norm_sub_rev y x0] at hy
    linarith
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [div_le_div_iff₀ h4 hs]
  nlinarith [mul_le_mul_of_nonneg_left h3 hs.le]

/-- The time integral at the four-fold times is finite at a point of finite potentials. -/
lemma time_four {μ : Measure E4} [SFinite μ] {x0 : E4} (hx : FinitePot μ x0) {T : ℝ}
    (hT : 0 < T) (k : ℕ) :
    ∫⁻ r in Set.Ioo 0 T, ∫⁻ y,
      ENNReal.ofReal (heatKernelBM 4 (4 * (T - r)) x0 y * (1 + ‖y‖ ^ 2) ^ k) ∂μ < ∞ := by
  set F : ℝ → ℝ≥0∞ := fun s => ∫⁻ y,
    ENNReal.ofReal (heatKernelBM 4 s x0 y * (1 + ‖y‖ ^ 2) ^ k) ∂μ with hF
  set G : ℝ → ℝ≥0∞ := (Set.Ioo 0 (4 * T)).indicator F with hG
  have h1 : ∫⁻ r in Set.Ioo 0 T, F (4 * (T - r)) = ∫⁻ r, G (4 * (T - r)) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    have e : r ∈ Set.Ioo 0 T ↔ 4 * (T - r) ∈ Set.Ioo 0 (4 * T) := by
      simp only [Set.mem_Ioo]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    by_cases h : r ∈ Set.Ioo 0 T
    · rw [Set.indicator_of_mem h, hG, Set.indicator_of_mem (e.1 h)]
    · rw [Set.indicator_of_notMem h, hG, Set.indicator_of_notMem (mt e.2 h)]
  have h2 : ∫⁻ r, G (4 * (T - r)) = ∫⁻ r, G (4 * r) :=
    lintegral_sub_left_eq_self (fun r => G (4 * r)) T
  have h3 : ∫⁻ r, G (4 * r) = ENNReal.ofReal |(4 : ℝ)⁻¹| * ∫⁻ s, G s := by
    have h4 := (Homeomorph.mulLeft₀ (4 : ℝ) four_ne_zero).measurableEmbedding.lintegral_map
      (μ := volume) G
    have h5 : Measure.map (Homeomorph.mulLeft₀ (4 : ℝ) four_ne_zero) volume
        = ENNReal.ofReal |(4 : ℝ)⁻¹| • volume :=
      Real.map_volume_mul_left four_ne_zero
    rw [h5, lintegral_smul_measure] at h4
    exact h4.symm
  change ∫⁻ r in Set.Ioo 0 T, F (4 * (T - r)) < ∞
  rw [h1, h2, h3, hG, lintegral_indicator measurableSet_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hx (4 * T) (by positivity) k)

/-- The potential of a source of polynomial growth. -/
noncomputable def pot (μ : Measure E4) (T Cg : ℝ) (k : ℕ) (x : E4) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioo 0 T, ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 (T - r) x y)
    * ENNReal.ofReal (Cg * (1 + ‖y‖) ^ k) ∂μ

lemma pot_integrand_measurable {α : Type*} [MeasurableSpace α] (Cg : ℝ) (k : ℕ)
    {t : α → ℝ} {x y : α → E4} (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => ENNReal.ofReal (heatKernelBM 4 (t a) (x a) (y a))
      * ENNReal.ofReal (Cg * (1 + ‖y a‖) ^ k) := by
  refine Measurable.mul (ENNReal.measurable_ofReal.comp ?_) (by fun_prop)
  exact heatSemi_kernel_meas.comp (ht.prodMk (hx.prodMk hy))

lemma pot_measurable (μ : Measure E4) [SFinite μ] (T Cg : ℝ) (k : ℕ) :
    Measurable (pot μ T Cg k) := by
  unfold pot
  have h1 : Measurable fun p : (E4 × ℝ) × E4 =>
      ENNReal.ofReal (heatKernelBM 4 (T - p.1.2) p.1.1 p.2)
        * ENNReal.ofReal (Cg * (1 + ‖p.2‖) ^ k) :=
    pot_integrand_measurable Cg k (measurable_const.sub measurable_fst.snd)
      measurable_fst.fst measurable_snd
  exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ioo 0 T))
    (Measurable.lintegral_prod_right' (ν := μ) h1)

lemma pot_locInt {μ : Measure E4} [IsLocallyFiniteMeasure μ] {x0 : E4} (hx : FinitePot μ x0)
    {T Cg R : ℝ} (hT : 0 < T) (hCg : 0 ≤ Cg) (_hR : 0 ≤ R) (k : ℕ) :
    ∫⁻ x in Metric.closedBall x0 R, pot μ T Cg k x < ∞ := by
  set K := Metric.closedBall x0 R with hK
  set K2 := Metric.closedBall x0 (2 * R) with hK2
  set V : ℝ≥0∞ := volume K with hV
  have hVt : V ≠ ∞ := measure_closedBall_lt_top.ne
  set G : E4 → ℝ≥0∞ := fun y => ENNReal.ofReal (Cg * (1 + ‖y‖) ^ k) with hG
  have hGm : Measurable G := by rw [hG]; fun_prop
  have hswap : ∫⁻ x in K, pot μ T Cg k x = ∫⁻ r in Set.Ioo 0 T, ∫⁻ y,
      (∫⁻ x in K, ENNReal.ofReal (heatKernelBM 4 (T - r) x y)) * G y ∂μ := by
    unfold pot
    have h1 : Measurable fun p : (E4 × ℝ) × E4 =>
        ENNReal.ofReal (heatKernelBM 4 (T - p.1.2) p.1.1 p.2) * G p.2 :=
      pot_integrand_measurable Cg k (measurable_const.sub measurable_fst.snd)
        measurable_fst.fst measurable_snd
    rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' (ν := μ) h1).aemeasurable]
    refine lintegral_congr fun r => ?_
    have h2 : Measurable fun p : E4 × E4 =>
        ENNReal.ofReal (heatKernelBM 4 (T - r) p.1 p.2) * G p.2 :=
      pot_integrand_measurable Cg k measurable_const measurable_fst measurable_snd
    rw [lintegral_lintegral_swap h2.aemeasurable]
    refine lintegral_congr fun y => ?_
    exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  set Gmax : ℝ≥0∞ := ENNReal.ofReal (Cg * (1 + (‖x0‖ + 2 * R)) ^ k) with hGmax
  have hpt : ∀ r ∈ Set.Ioo 0 T, ∀ y,
      (∫⁻ x in K, ENNReal.ofReal (heatKernelBM 4 (T - r) x y)) * G y
        ≤ K2.indicator (fun _ => Gmax) y + V * 16 * ENNReal.ofReal (Cg * 2 ^ k)
          * ENNReal.ofReal (heatKernelBM 4 (4 * (T - r)) x0 y * (1 + ‖y‖ ^ 2) ^ k) := by
    intro r hr y
    have hs : 0 < T - r := sub_pos.2 hr.2
    by_cases hy : y ∈ K2
    · refine le_add_right ?_
      rw [Set.indicator_of_mem hy]
      have h1 : ∫⁻ x in K, ENNReal.ofReal (heatKernelBM 4 (T - r) x y) ≤ 1 :=
        (setLIntegral_le_lintegral _ _).trans_eq (kernel_mass hs y)
      have h2 : G y ≤ Gmax := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ?_ k) hCg)
        rw [hK2, Metric.mem_closedBall, dist_eq_norm] at hy
        have := norm_le_norm_add_norm_sub' y x0
        linarith
      exact (mul_le_mul' h1 h2).trans_eq (one_mul _)
    · refine le_add_left ?_
      have hy' : 2 * R ≤ ‖y - x0‖ := by
        rw [hK2, Metric.mem_closedBall, dist_eq_norm] at hy
        exact (not_le.1 hy).le
      have h1 : ∫⁻ x in K, ENNReal.ofReal (heatKernelBM 4 (T - r) x y)
          ≤ ENNReal.ofReal (16 * heatKernelBM 4 (4 * (T - r)) x0 y) * V := by
        refine (setLIntegral_mono measurable_const fun x hx => ?_).trans_eq
          (setLIntegral_const _ _)
        rw [hK, Metric.mem_closedBall, dist_eq_norm] at hx
        exact ENNReal.ofReal_le_ofReal (kernel_far hs hx hy')
      have h2 : G y ≤ ENNReal.ofReal (Cg * 2 ^ k) * ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ k) := by
        have h3 : (1 + ‖y‖) ^ k ≤ 2 ^ k * (1 + ‖y‖ ^ 2) ^ k := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (‖y‖ - 1)]) k
        rw [← ENNReal.ofReal_mul (by positivity), hG, mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h3 hCg)
      refine (mul_le_mul' h1 h2).trans_eq ?_
      have hp : 0 ≤ heatKernelBM 4 (4 * (T - r)) x0 y :=
        HeatPot_kernel_nonneg (by positivity) _ _
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_mul hp,
        ENNReal.ofReal_ofNat]
      ring
  have hc : V * 16 * ENNReal.ofReal (Cg * 2 ^ k) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hVt (by simp)) ENNReal.ofReal_ne_top
  have hball : ∫⁻ y, K2.indicator (fun _ => Gmax) y ∂μ < ∞ := by
    rw [lintegral_indicator_const measurableSet_closedBall]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  rw [hswap]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun r =>
    (∫⁻ y, K2.indicator (fun _ => Gmax) y ∂μ) + V * 16 * ENNReal.ofReal (Cg * 2 ^ k)
      * ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 (4 * (T - r)) x0 y * (1 + ‖y‖ ^ 2) ^ k) ∂μ) ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun r hr => ?_)
    refine (lintegral_mono (hpt r hr)).trans_eq ?_
    rw [lintegral_add_left (measurable_const.indicator measurableSet_closedBall),
      lintegral_const_mul' _ _ hc]
  · rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ hc, setLIntegral_const]
    refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top hc.lt_top (time_four hx hT k)⟩
    exact ENNReal.mul_lt_top hball measure_Ioo_lt_top

/-! ### The sources with the pinned field -/

lemma isSource_cut {J : ℝ → ℝ} (hJc : Continuous J) (hJm : Monotone J) (hJ0 : ∀ z, 0 ≤ J z)
    {Jinf : ℝ} (hJb : ∀ z, J z ≤ Jinf) (b A : ℝ) {f : E4 → ℝ} (hf : Continuous f) {Cg : ℝ}
    {k : ℕ} (hg : ∀ y, Real.exp (2 * (A + f y)) * Jinf ≤ Cg * (1 + ‖y‖) ^ k) :
    IsSource (cutSource J b A f) ∧ ∀ y v, 0 ≤ v → cutSource J b A f y v ≤ Cg * (1 + ‖y‖) ^ k := by
  have hb : ∀ y v, 0 ≤ v → cutSource J b A f y v ≤ Cg * (1 + ‖y‖) ^ k := by
    intro y v hv
    refine le_trans ?_ (hg y)
    unfold cutSource
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hJb _) (hJ0 _) (Real.exp_nonneg _)
  have hc : Continuous (Function.uncurry (cutSource J b A f)) := by
    unfold cutSource Function.uncurry
    exact (Real.continuous_exp.comp (by fun_prop)).mul (hJc.comp (by fun_prop))
  refine ⟨⟨hc.measurable, fun y => ?_, fun y => ?_, fun y v _ => ?_, ⟨Cg, k, hb⟩⟩, hb⟩
  · exact (hc.comp (Continuous.prodMk_right y)).continuousOn
  · intro u _ v _ huv
    unfold cutSource
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hJm (by linarith)) (hJ0 _)
      (Real.exp_nonneg _)
  · exact mul_nonneg (Real.exp_nonneg _) (hJ0 _)

lemma log_growth {A C Jinf : ℝ} (_hC : 0 ≤ C) (hJ : 0 ≤ Jinf) {a : ℝ} {y : E4}
    (ha : a ≤ C * Real.log (2 + ‖y‖)) :
    Real.exp (2 * (A + a)) * Jinf
      ≤ Real.exp (2 * A) * 2 ^ ⌈2 * C⌉₊ * Jinf * (1 + ‖y‖) ^ ⌈2 * C⌉₊ := by
  set k := ⌈2 * C⌉₊ with hk
  have h2 : (0 : ℝ) < 2 + ‖y‖ := by positivity
  have hl : 0 ≤ Real.log (2 + ‖y‖) := Real.log_nonneg (by linarith [norm_nonneg y])
  have h3 : Real.exp (2 * a) ≤ (2 * (1 + ‖y‖)) ^ k := by
    have h4 : 2 * a ≤ (k : ℝ) * Real.log (2 + ‖y‖) := by
      have h5 := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * C)) hl
      rw [← hk] at h5
      nlinarith
    refine (Real.exp_le_exp.2 h4).trans ?_
    rw [Real.exp_nat_mul, Real.exp_log h2]
    exact pow_le_pow_left₀ h2.le (by linarith [norm_nonneg y]) k
  have h6 : Real.exp (2 * (A + a)) = Real.exp (2 * A) * Real.exp (2 * a) := by
    rw [← Real.exp_add, mul_add]
  rw [h6]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)) hJ).trans_eq
    ?_
  rw [mul_pow]
  ring

end R05

open R05

theorem R05_pinned_holds (h1 : S12_pinnedGrowthLattice) (h2 : S13_pinnedGrowth)
    (h3 : H01_finitePoints) (h4 : H06_stable) : R05_pinned := by
  intro χ hχ J Jlim hJ hEv ⟨Jinf, hJinf⟩ Ω _ P _ Nk h Fl X F Xlim D hC A v hv T hT b hb φ hφ
  have hφc : Continuous φ := hφ.1.continuous
  have hφs : HasCompactSupport φ := hφ.2.1
  have hc := hC.coupling
  have hN1 : ∀ k, 1 ≤ Nk k := hc.one_le
  have hN0 : ∀ k, 0 < Nk k := fun k => lt_of_lt_of_le one_pos (hN1 k)
  have hA : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  have hF := hc.input.pinned
  -- the limiting coefficient
  have hJl : ∀ z, Tendsto (fun k => J (2 ^ k) z) atTop (𝓝 (Jlim z)) := fun z =>
    (hJ.lim_uniform |z|).tendsto_at ⟨neg_abs_le z, le_abs_self z⟩
  have hJ0 : ∀ z, 0 ≤ Jlim z := fun z =>
    ge_of_tendsto' (hJl z) fun k => hJ.nonneg _ Nat.one_le_two_pow z
  have hJb : ∀ z, Jlim z ≤ Jinf := fun z => hJ.lim_monotone.ge_of_tendsto hJinf z
  have hJi : 0 ≤ Jinf := (hJ0 0).trans (hJb 0)
  -- the variance clock
  have hV : ∀ k, 0 ≤ Vsc χ (Nk k) := by
    intro k
    have hm : ∀ j, 0 ≤ moment χ j := fun j =>
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (pow_nonneg (le_of_lt ht) _) (hχ.nonneg t)
    refine setIntegral_nonneg measurableSet_Ioc fun q hq => div_nonneg ?_ hq.1.le
    have h0 : toE 0 = 0 := by
      ext i
      simp [toE]
    refine mul_nonneg (by positivity) (integral_nonneg fun ξ => ?_)
    have hK : 0 ≤ Khat χ q ξ := by
      have := hm 4
      have := hm 2
      have hq0 : 0 ≤ q := hq.1.le
      exact mul_nonneg (by positivity) (tsum_nonneg fun j => hχ.nonneg _)
    simpa [h0] using hK
  -- notation
  set j : ℕ → ℕ := fun k => ⌊T * Nk k ^ 2⌋₊ with hjdef
  have hj : ∀ k, (j k : ℝ) ≤ T * Nk k ^ 2 := fun k => Nat.floor_le (by positivity)
  set H : ℕ → Ω → Z4 → ℝ := fun k ω y =>
    payoff (Vsc χ (Nk k)) b (A + Fl k y ω) (h k) ω y with hH
  set f : ℕ → Ω → E4 → ℝ := fun n ω z => clip ((n : ℝ) + 1) (F z ω) with hfdef
  set fN : ℕ → ℕ → Ω → Z4 → ℝ := fun n k ω y => clip ((n : ℝ) + 1) (Fl k y ω) with hfN
  set p : ℕ → Ω → ℝ := fun k ω => latticePairing (Nk k) (fun x => Sval (H k ω) (j k) x) φ with hp
  set q : ℕ → ℕ → Ω → ℝ := fun n k ω => latticePairing (Nk k)
    (fun x => Sval (evPay χ Nk h b A (fN n) k ω) (j k) x) φ with hq
  set Cφ : ℝ := ∫ z, weight T z * |φ z| with hCφ
  have hCφ0 : 0 ≤ Cφ := integral_nonneg fun z => mul_nonneg (by unfold weight; positivity)
    (abs_nonneg _)
  -- the growth of the lattice field
  obtain ⟨Cp, hCp⟩ := h1 χ hχ
  have h5 := fun k => hCp (Nk k) (hN1 k) Ω P (h k) (Fl k) (hc.lattice k)
  choose CN hCN hCNm using h5
  -- measurability of the values
  have hHm : ∀ k x, Measurable fun ω => H k ω x := fun k x =>
    measurable_payoff _ _ (measurable_const.add ((hc.lattice k).measurable_F x)) (h k) x
      (fun s => (hc.lattice k).measurable_h s x) (fun ω => (hc.lattice k).continuous x ω)
  have hpm : ∀ k, Measurable (p k) := fun k =>
    pair_measurable (Nk k) (fun x => sval_measurable (hHm k) (j k) x) hφc.measurable
  -- domination of the values
  have hSb : ∀ (k : ℕ) (G : Z4 → ℝ) (c : ℝ), 0 ≤ c → (∀ y, 0 ≤ G y) →
      (∀ y, G y ≤ c * (3 + ‖toE y‖ ^ 2 / Nk k ^ 2)) →
      ∀ z, |Sval G (j k) (cell (Nk k) z)| ≤ c * weight T z := by
    intro k G c hc0 hG0 hG z
    rw [abs_of_nonneg ((hG0 _).trans (self_le_sval G (j k) _))]
    exact (sval_le_quad (hN0 k) hc0 hG (j k) _).trans
      (mul_le_mul_of_nonneg_left (quad_cell_le (hN1 k) (hj k) z) hc0)
  -- the growth of the field in quadratic form
  have hlog : ∀ (k : ℕ), ∀ᵐ ω ∂P, ∀ y,
      |Fl k y ω| ≤ |CN k ω| * (3 + ‖toE y‖ ^ 2 / Nk k ^ 2)
        ∧ Fl k y ω ^ 2 ≤ 4 * CN k ω ^ 2 * (3 + ‖toE y‖ ^ 2 / Nk k ^ 2) := by
    intro k
    filter_upwards [hCN k] with ω hω y
    set u : ℝ := ‖toE y‖ / Nk k with hu
    have hu0 : 0 ≤ u := div_nonneg (norm_nonneg _) (hN0 k).le
    have hu2 : ‖toE y‖ ^ 2 / Nk k ^ 2 = u ^ 2 := by rw [hu, div_pow]
    have hl0 : 0 ≤ Real.log (2 + u) := Real.log_nonneg (by linarith)
    have hl1 : Real.log (2 + u) ≤ 2 + u := by
      have := Real.log_le_sub_one_of_pos (show 0 < 2 + u by linarith)
      linarith
    have hl2 : Real.log (2 + u) ^ 2 ≤ 4 * (2 + u) := by
      have h6 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show 0 < 2 + u by linarith))
      rw [Real.log_sqrt (by linarith)] at h6
      have h7 : Real.log (2 + u) ≤ 2 * Real.sqrt (2 + u) := by linarith
      have h8 := pow_le_pow_left₀ hl0 h7 2
      rw [mul_pow, Real.sq_sqrt (by linarith)] at h8
      linarith
    have h9 : 2 + u ≤ 3 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    have h10 : |Fl k y ω| ≤ |CN k ω| * Real.log (2 + u) :=
      (hω y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hl0)
    rw [hu2]
    refine ⟨h10.trans (mul_le_mul_of_nonneg_left (hl1.trans h9) (abs_nonneg _)), ?_⟩
    have h11 := pow_le_pow_left₀ (abs_nonneg _) h10 2
    rw [sq_abs, mul_pow, sq_abs] at h11
    refine h11.trans ?_
    have h12 : Real.log (2 + u) ^ 2 ≤ 4 * (3 + u ^ 2) := hl2.trans (by linarith)
    exact (mul_le_mul_of_nonneg_left h12 (sq_nonneg _)).trans_eq (by ring)
  have hevH : ∀ n k ω y, 0 ≤ evPay χ Nk h b A (fN n) k ω y := fun n k ω y =>
    payoff_nonneg _ _ _ _ _ _
  -- the bound on the pairings
  have hpb : ∀ k, ∀ᵐ ω ∂P, ∀ x, |Sval (H k ω) (j k) (cell (Nk k) x)|
      ≤ ((b : ℝ) + A + |CN k ω|) * weight T x := by
    intro k
    filter_upwards [hlog k] with ω hω z
    refine hSb k (H k ω) _ (by positivity) (fun y => payoff_nonneg _ _ _ _ _ _) (fun y => ?_) z
    have h6 := payoff_le (hV k) hb0 (A + Fl k y ω) (h k) ω y
    have h7 := (hω y).1
    have h8 : |(A : ℝ) + Fl k y ω| ≤ A + |Fl k y ω| :=
      (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hA])
    have h9 : (1 : ℝ) ≤ 3 + ‖toE y‖ ^ 2 / Nk k ^ 2 := by
      have : 0 ≤ ‖toE y‖ ^ 2 / Nk k ^ 2 := by positivity
      linarith
    have h10 := mul_le_mul_of_nonneg_left h9 (show (0 : ℝ) ≤ b + A by positivity)
    have h11 : H k ω y ≤ b + |(A : ℝ) + Fl k y ω| := h6
    nlinarith
  have hpi : ∀ k, Integrable (p k) P := by
    intro k
    have hCi : Integrable (CN k) P := ((hCNm k 1 le_rfl).1).integrable (by simp)
    refine Integrable.mono' (g := fun ω => ((b : ℝ) + A + |CN k ω|) * Cφ)
      (((integrable_const _).add hCi.abs).mul_const _) (hpm k).aestronglyMeasurable ?_
    filter_upwards [hpb k] with ω hω
    exact (pair_bound _ hω hφc hφs).2
  have hqm : ∀ n k, Measurable (q n k) := fun n k => by
    refine pair_measurable (Nk k) (fun x => sval_measurable (fun y => ?_) (j k) x)
      hφc.measurable
    exact measurable_payoff _ _ (measurable_const.add
        ((continuous_clip _).measurable.comp ((hc.lattice k).measurable_F y))) (h k) y
      (fun s => (hc.lattice k).measurable_h s y) (fun ω => (hc.lattice k).continuous y ω)
  -- the error of the cut on the lattice side
  set C0 : ℝ := 4 * Cp 2 * Cφ with hC0
  set e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (C0 / ((n : ℝ) + 1)) with he
  have hcut : ∀ n k, eLpNorm (fun ω => p k ω - q n k ω) 1 P ≤ e n := by
    intro n k
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hC2 := hCNm k 2 one_le_two
    have hsq : Integrable (fun ω => CN k ω ^ 2) P := hC2.1.integrable_sq
    have hbd : ∀ᵐ ω ∂P, ‖p k ω - q n k ω‖ ≤ 4 * CN k ω ^ 2 / ((n : ℝ) + 1) * Cφ := by
      filter_upwards [hlog k, hpb k] with ω hω hω'
      have hc0 : 0 ≤ 4 * CN k ω ^ 2 / ((n : ℝ) + 1) := by positivity
      set G : Z4 → ℝ := fun y => Fl k y ω ^ 2 / ((n : ℝ) + 1) with hG
      have hG0 : ∀ y, 0 ≤ G y := fun y => by positivity
      have hGle : ∀ y, G y ≤ 4 * CN k ω ^ 2 / ((n : ℝ) + 1) * (3 + ‖toE y‖ ^ 2 / Nk k ^ 2) := by
        intro y
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (hω y).2 hn.le
      have hdiff : ∀ y, |H k ω y - evPay χ Nk h b A (fN n) k ω y| ≤ G y := by
        intro y
        refine (payoff_lip _ _ _ _ _ _ _).trans ?_
        rw [add_sub_add_left_eq_sub]
        exact abs_sub_clip hn _
      have hqb : ∀ x, |Sval (evPay χ Nk h b A (fN n) k ω) (j k) (cell (Nk k) x)|
          ≤ ((b : ℝ) + A + ((n : ℝ) + 1)) * weight T x := by
        intro z
        refine hSb k _ _ (by positivity) (hevH n k ω) (fun y => ?_) z
        have h6 := payoff_le (hV k) hb0 (A + fN n k ω y) (h k) ω y
        have h7 : |fN n k ω y| ≤ (n : ℝ) + 1 := abs_clip_le hn.le _
        have h8 : |(A : ℝ) + fN n k ω y| ≤ A + |fN n k ω y| :=
          (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hA])
        have h9 : (1 : ℝ) ≤ 3 + ‖toE y‖ ^ 2 / Nk k ^ 2 := by
          have : 0 ≤ ‖toE y‖ ^ 2 / Nk k ^ 2 := by positivity
          linarith
        have h10 := mul_le_mul_of_nonneg_left h9
          (show (0 : ℝ) ≤ b + A + ((n : ℝ) + 1) by positivity)
        have h11 : evPay χ Nk h b A (fN n) k ω y ≤ b + |(A : ℝ) + fN n k ω y| := h6
        linarith
      have i1 := (pair_bound _ hω' hφc hφs).1
      have i2 := (pair_bound _ hqb hφc hφs).1
      have h13 : p k ω - q n k ω = latticePairing (Nk k) (fun x =>
          Sval (H k ω) (j k) x - Sval (evPay χ Nk h b A (fN n) k ω) (j k) x) φ := by
        simp only [hp, hq, latticePairing]
        rw [← integral_sub i1 i2]
        exact integral_congr_ae (ae_of_all _ fun z => by simp only [embed, sub_mul])
      rw [h13, Real.norm_eq_abs]
      refine (pair_bound _ (fun z => ?_) hφc hφs).2
      refine (sval_lip hdiff (j k) _).trans ?_
      exact (le_abs_self _).trans (hSb k G _ hc0 hG0 hGle z)
    have hbi : Integrable (fun ω => 4 * CN k ω ^ 2 / ((n : ℝ) + 1) * Cφ) P :=
      ((hsq.const_mul 4).div_const _).mul_const _
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine (lintegral_mono_ae (g := fun ω => ENNReal.ofReal
      (4 * CN k ω ^ 2 / ((n : ℝ) + 1) * Cφ)) ?_).trans ?_
    · filter_upwards [hbd] with ω hω
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hω
    rw [← ofReal_integral_eq_lintegral_ofReal hbi (ae_of_all _ fun ω => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h14 : ∫ ω, CN k ω ^ 2 ∂P ≤ Cp 2 := by
      have := hC2.2
      simpa only [sq_abs] using this
    rw [integral_mul_const, integral_div, integral_const_mul, hC0, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hCφ0) hn.le
    exact ((hpm k).sub (hqm n k)).aestronglyMeasurable
  -- the evolution limit for the cut default values
  have hfm : ∀ n, Measurable (Function.uncurry (f n)) := by
    intro n
    have h6 : Measurable (Function.uncurry fun (z : E4) (ω : Ω) => F z ω) :=
      (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hF.continuous
        fun z => (hF.measurable z).stronglyMeasurable).measurable
    exact (continuous_clip _).measurable.comp (h6.comp measurable_swap)
  have hED : ∀ n : ℕ, EvData χ Nk P h Fl X F Xlim b (D b) ((n : ℝ) + 1) (fN n) (f n) := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    refine ⟨hc, hb, hC.barrier b hb, hC.good.mono fun ω hω => hω b hb,
      fun k x => (continuous_clip _).measurable.comp ((hc.lattice k).measurable_F x), hfm n,
      fun ω => (continuous_clip _).comp (hF.continuous ω), fun k ω x => abs_clip_le hn _,
      fun ω y => abs_clip_le hn _, ?_⟩
    filter_upwards [hc.pinned] with ω hω K hK ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hω R) ε hε] with k hk x hx
    have h6 : cell (Nk k) ((Nk k)⁻¹ • toE x) = x := by
      funext i
      have h7 : Nk k * ((Nk k)⁻¹ • toE x) i = (x i : ℝ) := by
        simp [toE, (hN0 k).ne']
      unfold cell
      rw [h7, Int.floor_intCast]
    have h8 := hk _ (hR hx)
    rw [h6, Real.dist_eq, abs_sub_comm] at h8
    exact (abs_clip_sub _ _ _).trans h8.le
  have h6 := fun n => hEv Ω P Nk h Fl X F Xlim b (D b) _ (fN n) (f n) (hED n) A T hA hT
  choose w hwm hws hwt using h6
  have hq1 := fun n => hwt n φ hφ
  set I : ℕ → Ω → ℝ := fun n ω => ∫ x, (w n ω T x).toReal * φ x with hI
  set I0 : Ω → ℝ := fun ω => ∫ x, (v b ω T x).toReal * φ x with hI0
  have hI0m : Measurable I0 := by
    have h7 : Measurable fun r : Ω × E4 => (v b r.1 T r.2).toReal * φ r.2 :=
      ((hv b hb).1.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))).ennreal_toReal.mul
        (hφc.measurable.comp measurable_snd)
    exact (h7.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  -- the continuum side: the cut solutions converge to the solution
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => I n ω) atTop (𝓝 (I0 ω)) := by
    filter_upwards [hC.good, h2 χ hχ Ω P X F hc.input, (hv b hb).2,
      ae_all_iff.2 hws] with ω hgood hlogF hsol hsols
    set μ := D b ω with hμ
    have hμg : GoodMeasure μ := hgood b hb
    have : IsLocallyFiniteMeasure μ := hμg.1
    obtain ⟨C, hC'⟩ := hlogF
    set C1 := max C 0 with hC1
    have hC10 : 0 ≤ C1 := le_max_right _ _
    have hFb : ∀ y : E4, |F y ω| ≤ C1 * Real.log (2 + ‖y‖) := fun y =>
      (hC' y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.log_nonneg (by linarith [norm_nonneg y])))
    set k := ⌈2 * C1⌉₊ with hk
    set Cg : ℝ := Real.exp (2 * A) * 2 ^ k * Jinf with hCg
    have hCg0 : 0 ≤ Cg := mul_nonneg (by positivity) hJi
    set g : ℕ → E4 → ℝ → ℝ := fun n => cutSource Jlim b A (f n ω) with hg
    set gl : E4 → ℝ → ℝ := cutSource Jlim b A fun x => F x ω with hgl
    have hsg : ∀ n, IsSource (g n) ∧ ∀ y u, 0 ≤ u → g n y u ≤ Cg * (1 + ‖y‖) ^ k := by
      intro n
      refine isSource_cut hJ.lim_continuous hJ.lim_monotone hJ0 hJb _ _
        ((continuous_clip _).comp (hF.continuous ω)) fun y => ?_
      refine log_growth hC10 hJi ?_
      have h7 := abs_clip_le_abs (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (F y ω)
      exact (le_abs_self _).trans (h7.trans (hFb y))
    have hsgl : IsSource gl :=
      (isSource_cut hJ.lim_continuous hJ.lim_monotone hJ0 hJb _ _ (hF.continuous ω)
        fun y => log_growth hC10 hJi ((le_abs_self _).trans (hFb y))).1
    have hunif : ∀ᵐ y ∂μ, ∀ V : ℝ,
        TendstoUniformlyOn (fun n u => g n y u) (gl y) atTop (Set.Icc 0 V) := by
      refine ae_of_all _ fun y V => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [eventually_ge_atTop ⌈|F y ω|⌉₊] with n hn u _
      have h7 : f n ω y = F y ω := by
        refine clip_eq ((Nat.le_ceil _).trans ?_)
        have : (⌈|F y ω|⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h8 : g n y u = gl y u := by simp only [hg, hgl, cutSource, h7]
      rw [h8, dist_self]
      exact hε
    have hst := h4 μ hμg g gl (fun n => (hsg n).1) hsgl ⟨Cg, k, fun n y u hu => (hsg n).2 y u hu⟩
      hunif (fun n => w n ω) (v b ω) hsols hsol
    have hfin := (h3 μ hμg).1
    obtain ⟨x0, hx0⟩ := hfin.exists
    obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall x0
    set R' := max R 0 with hR'
    have hKsub : tsupport φ ⊆ Metric.closedBall x0 R' :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    set U : E4 → ℝ≥0∞ := pot μ T Cg k with hU
    have hUm : Measurable U := pot_measurable μ T Cg k
    have hUi := pot_locInt hx0 hT hCg0 (le_max_right R 0) k
    obtain ⟨M, hM⟩ := hφc.bounded_above_of_compact_support hφs
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x0)
    have hdom : Integrable fun x =>
        (Metric.closedBall x0 R').indicator (fun x => (U x).toReal) x * M := by
      refine Integrable.mul_const ((integrable_indicator_iff measurableSet_closedBall).2 ?_) _
      exact integrable_toReal_of_lintegral_ne_top hUm.aemeasurable hUi.ne
    have hwU : ∀ n x, w n ω T x ≤ U x := by
      intro n x
      rw [(hsols n).2 T x]
      refine lintegral_mono fun r => lintegral_mono fun y => ?_
      refine mul_le_mul' le_rfl ?_
      unfold srcVal
      split_ifs
      · exact zero_le
      · exact ENNReal.ofReal_le_ofReal ((hsg n).2 y _ ENNReal.toReal_nonneg)
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hdom (fun n => ?_) ?_
    · exact (((hsols n).1.comp (measurable_const.prodMk measurable_id)).ennreal_toReal.mul
        hφc.measurable).aestronglyMeasurable
    · have hUfin : ∀ᵐ x : E4, x ∈ Metric.closedBall x0 R' → U x < ∞ :=
        (ae_restrict_iff' measurableSet_closedBall).1 (ae_lt_top hUm hUi.ne)
      filter_upwards [hUfin] with x hx
      by_cases hsupp : x ∈ tsupport φ
      · rw [Set.indicator_of_mem (hKsub hsupp), norm_mul,
          Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul (ENNReal.toReal_mono (hx (hKsub hsupp)).ne (hwU n x)) (hM x)
          (norm_nonneg _) ENNReal.toReal_nonneg
      · rw [image_eq_zero_of_notMem_tsupport hsupp, mul_zero, norm_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _) hM0
    · filter_upwards [hfin] with x hx
      exact (hst T x hx).mul_const _
  -- convergence in L¹ of the continuum side
  have hIi : ∀ n, Integrable (I n) P := fun n => (hq1 n).2.1
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h7 : Tendsto (fun n : ℕ => C0 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C0
      simpa only [mul_one_div, mul_zero] using this
    have h8 := ENNReal.tendsto_ofReal h7
    rwa [ENNReal.ofReal_zero] at h8
  have hcauchy : ∀ n m, eLpNorm (fun ω => I n ω - I m ω) 1 P ≤ e n + e m := by
    intro n m
    have hstep : ∀ k, eLpNorm (fun ω => I n ω - I m ω) 1 P
        ≤ eLpNorm (fun ω => q n k ω - I n ω) 1 P + e n + e m
          + eLpNorm (fun ω => q m k ω - I m ω) 1 P := by
      intro k
      have hs : (fun ω => I n ω - I m ω) =
          (((fun ω => -(q n k ω - I n ω)) + fun ω => -(p k ω - q n k ω))
            + fun ω => p k ω - q m k ω) + fun ω => q m k ω - I m ω := by
        funext ω
        simp only [Pi.add_apply]
        ring
      rw [hs]
      refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ le_rfl)
      refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ (hcut m k))
      refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
      · exact (eLpNorm_neg (fun ω => q n k ω - I n ω) 1 P).le
      · exact (eLpNorm_neg (fun ω => p k ω - q n k ω) 1 P).trans_le (hcut n k)
    have h7 := (((hq1 n).2.2.add_const (e n)).add_const (e m)).add (hq1 m).2.2
    rw [zero_add, add_zero] at h7
    exact ge_of_tendsto' h7 hstep
  have hfar : ∀ n, eLpNorm (fun ω => I n ω - I0 ω) 1 P ≤ e n := by
    intro n
    have h7 := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := P) (p := 1)
      (f := fun m ω => I n ω - I m ω)
      (fun m => (hIi n).aestronglyMeasurable.sub (hIi m).aestronglyMeasurable)
      (fun ω => I n ω - I0 ω)
      ((hIi n).aestronglyMeasurable.sub hI0m.aestronglyMeasurable)
      (hlim.mono fun ω hω => hω.const_sub _)
    refine h7.trans ?_
    have h8 : Tendsto (fun m => e n + e m) atTop (𝓝 (e n)) := by
      have := he0.const_add (e n)
      rwa [add_zero] at this
    exact (liminf_le_liminf (Eventually.of_forall fun m => hcauchy n m)).trans_eq h8.liminf_eq
  have hI0i : Integrable I0 P := by
    have h7 : MemLp (fun ω => I 0 ω - I0 ω) 1 P := (hfar 0).trans_lt ENNReal.ofReal_lt_top
    have h8 := (hIi 0).sub (memLp_one_iff_integrable.1 h7)
    exact h8.congr (ae_of_all _ fun ω => by simp only [Pi.sub_apply]; ring)
  -- conclusion
  refine ⟨hpi, hI0i, ?_⟩
  show Tendsto (fun k => eLpNorm (fun ω => p k ω - I0 ω) 1 P) atTop (𝓝 0)
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨n, hn⟩ := (he0.eventually_le_const hε4).exists
  have h9 := (hq1 n).2.2.eventually_le_const (ENNReal.half_pos hε.ne')
  obtain ⟨K, hK⟩ := eventually_atTop.1 h9
  refine ⟨K, fun k hk => ?_⟩
  have hs : (fun ω => p k ω - I0 ω) =
      ((fun ω => p k ω - q n k ω) + fun ω => q n k ω - I n ω) + fun ω => I n ω - I0 ω := by
    funext ω
    simp only [Pi.add_apply]
    ring
  rw [hs]
  refine (eLpNorm_add_le le_rfl).trans ?_
  refine (add_le_add (eLpNorm_add_le le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add ((hcut n k).trans hn) (hK k hk)) ((hfar n).trans hn)).trans_eq ?_
  have h4 : ε / 4 + ε / 4 = ε / 2 := by
    rw [ENNReal.div_add_div_same, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]
  rw [add_right_comm, h4, ENNReal.add_halves]


end D4
