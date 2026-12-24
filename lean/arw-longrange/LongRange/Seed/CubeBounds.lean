/-
The nested cubes (lines 169-175): independence of the failures of disjoint cubes, a bound for a
disjoint union, and the two halves given by fair coins.
-/
import LongRange.Seed.CubeProb
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Cube

variable {d : ℕ}

/-- A disjoint union of pieces, on each of which the second event has probability at most `q`. -/
lemma real_iUnion_inter_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D N : ι → Set Ω) {q : ℝ} (hq : 0 ≤ q)
    (hD : ∀ c, MeasurableSet (D c)) (hdis : Pairwise (Function.onFun Disjoint D))
    (h : ∀ c, (D c).Nonempty → μ.real (D c ∩ N c) ≤ q * μ.real (D c)) :
    μ.real (⋃ c, D c ∩ N c) ≤ q := by
  have h' : ∀ c, μ (D c ∩ N c) ≤ ENNReal.ofReal q * μ (D c) := by
    intro c
    rcases (D c).eq_empty_or_nonempty with he | hne
    · simp [he]
    rw [← ofReal_measureReal (μ := μ) (s := D c), ← ENNReal.ofReal_mul hq,
      ← ofReal_measureReal (μ := μ) (s := D c ∩ N c)]
    exact ENNReal.ofReal_le_ofReal (h c hne)
  have key : μ (⋃ c, D c ∩ N c) ≤ ENNReal.ofReal q :=
    calc μ (⋃ c, D c ∩ N c) ≤ ∑' c, μ (D c ∩ N c) := measure_iUnion_le _
      _ ≤ ∑' c, ENNReal.ofReal q * μ (D c) := ENNReal.tsum_le_tsum h'
      _ = ENNReal.ofReal q * μ (⋃ c, D c) := by rw [ENNReal.tsum_mul_left, measure_iUnion hdis hD]
      _ ≤ ENNReal.ofReal q := mul_le_of_le_one_right' prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal hq key

/-- Fewer than a third of fair coins come up `c` with small probability. -/
lemma coin_third [IsProbabilityMeasure (coin (1 / 2))] (W : Finset (Site d)) (c : Bool) :
    (Measure.infinitePi fun _ : Site d => coin (1 / 2)).real
        {β | 3 * (half β W c).card < W.card}
      ≤ Real.exp (-((W.card : ℝ) / 18)) := by
  set μ := Measure.infinitePi fun _ : Site d => coin (1 / 2) with hμ
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [half]
  set f : Bool → ℝ := fun s => 1 / 2 - if s = c then 1 else 0 with hf
  have hfm : Measurable f := measurable_of_countable f
  have hind : iIndepFun (fun (v : Site d) (β : Site d → Bool) => f (β v)) μ :=
    iIndepFun_infinitePi fun _ => hfm
  have hmean : ∫ s, f s ∂(coin (1 / 2)) = 0 := by
    have h2 : ∀ s : Bool, Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac s) := fun s =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    unfold coin
    rw [h3, integral_add_measure (h2 _) (h2 _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num)]
    cases c <;> norm_num [hf]
  have hsub : ∀ v ∈ W, HasSubgaussianMGF (fun β : Site d → Bool => f (β v))
      ((‖(1 / 2 : ℝ) - (-(1 / 2))‖₊ / 2) ^ 2) μ := by
    intro v _
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hfm.comp (measurable_pi_apply v)).aemeasurable (ae_of_all _ fun β => ?_) ?_
    · simp only [hf]
      split <;> constructor <;> norm_num
    · rw [← hmean, ← Measure.infinitePi_map_eval (fun _ : Site d => coin (1 / 2)) v,
        integral_map (measurable_pi_apply v).aemeasurable hfm.aestronglyMeasurable]
  have hε : (0 : ℝ) ≤ W.card / 6 := by positivity
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hε
  have hexp : -((W.card : ℝ) / 6) ^ 2
      / (2 * ((∑ _v ∈ W, (‖(1 / 2 : ℝ) - (-(1 / 2))‖₊ / 2) ^ 2 : NNReal) : ℝ))
      = -((W.card : ℝ) / 18) := by
    have h1 : ‖(1 / 2 : ℝ) - (-(1 / 2))‖₊ = 1 := by norm_num
    have h0 : (W.card : ℝ) ≠ 0 := by exact_mod_cast hW.card_pos.ne'
    rw [h1, Finset.sum_const]
    push_cast
    field_simp
    ring
  rw [hexp] at h
  refine le_trans (measureReal_mono (fun β hβ => ?_)) h
  have hs : ∑ v ∈ W, f (β v) = (W.card : ℝ) / 2 - (half β W c).card := by
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_boole, half]
    rw [nsmul_eq_mul]
    ring
  have h3 : 3 * ((half β W c).card : ℝ) ≤ W.card := by exact_mod_cast le_of_lt hβ
  change (W.card : ℝ) / 6 ≤ ∑ v ∈ W, f (β v)
  rw [hs]
  linarith

/-! ## Disjoint cubes -/

section Law

variable {α a : ℝ} [IsProbabilityMeasure (coin a)] [IsProbabilityMeasure (stepLaw d α)]
  [IsProbabilityMeasure (coin (1 / 2))]

/-- The cube at `z` fails at level `n`. -/
def Fails (m T : ℕ) (A : ℝ) (n : ℕ) (z : Site d) : Set (Om d) :=
  {x | cubeData m T A x.1 x.2 n z = none}

lemma real_fails_eq (m T : ℕ) (A : ℝ) (hC : ConnectPiece) (hd : 1 ≤ d) (hA : 0 ≤ A) (n : ℕ)
    (z : Site d) :
    (law d α a).real (Fails m T A n z) = (law d α a).real (Fails m T A n 0) := by
  have e : shift z ⁻¹' Fails m T A n 0 = Fails m T A n z := by
    ext x
    change cubeData m T A (shift z x).1 (shift z x).2 n 0 = none ↔ _
    rw [cubeData_shift, zero_add, move, Option.map_eq_none_iff]
    rfl
  rw [← e]
  exact congrArg ENNReal.toReal ((measurePreserving_shift z).measure_preimage
    (measurableSet_cubeData hC hd m T hA n 0 none).nullMeasurableSet)

lemma real_fails_two (m T : ℕ) (A : ℝ) (hC : ConnectPiece) (hd : 1 ≤ d) (hA : 0 ≤ A) (n : ℕ)
    (z z' : Site d) (h : ∀ v ∈ cube z (8 ^ n * m), v ∉ cube z' (8 ^ n * m)) :
    (law d α a).real (Fails m T A n z ∩ Fails m T A n z')
      = (law d α a).real (Fails m T A n 0) * (law d α a).real (Fails m T A n 0) := by
  classical
  set p : Site d → Prop := fun v => v ∈ cube z' (8 ^ n * m) with hp
  unfold Fails
  rw [show (law d α a).real {x | cubeData m T A x.1 x.2 n 0 = none}
      = (law d α a).real (Fails m T A n 0) from rfl]
  rw [real_inter p (fun v _ => p v) (fun _ v => p v)
    (measurableSet_cubeData hC hd m T hA n z none)
    (measurableSet_cubeData hC hd m T hA n z' none),
    show (law d α a).real {x | cubeData m T A x.1 x.2 n z = none} = _ from
      real_fails_eq m T A hC hd hA n z,
    show (law d α a).real {x | cubeData m T A x.1 x.2 n z' = none} = _ from
      real_fails_eq m T A hC hd hA n z']
  · intro x y
    have e : cubeData m T A (splice p (fun v _ => p v) (fun _ v => p v) x y).1
        (splice p (fun v _ => p v) (fun _ v => p v) x y).2 n z
        = cubeData m T A x.1 x.2 n z := by
      refine cubeData_congr hC hd m T hA _ _ _ _ n z (fun v hv => ite_eq_right (h v hv))
        (fun v hv j _ _ => ite_eq_right (h v hv)) (fun l _ v hv => ite_eq_right (h v hv))
    exact Iff.of_eq (congrArg (· = none) e)
  · intro x y
    have e : cubeData m T A (splice p (fun v _ => p v) (fun _ v => p v) x y).1
        (splice p (fun v _ => p v) (fun _ v => p v) x y).2 n z'
        = cubeData m T A y.1 y.2 n z' := by
      refine cubeData_congr hC hd m T hA _ _ _ _ n z' (fun v hv => ite_eq_left hv)
        (fun v hv j _ _ => ite_eq_left hv) (fun l _ v hv => ite_eq_left hv)
    exact Iff.of_eq (congrArg (· = none) e)

end Law

end Cube
end StageB
end ArwLongrange
