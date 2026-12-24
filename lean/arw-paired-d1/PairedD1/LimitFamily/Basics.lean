/-
Basic facts for the limit family: the law of the left portion is a probability measure, the dyadic
approximation from below, and the measurability of the maps of a representation.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

instance (lam : Model) : IsProbabilityMeasure (lawLeft lam) := by
  unfold lawLeft; infer_instance

theorem tendsto_dyadBelow (a : ℝ) :
    Tendsto (fun n => ((dyadBelow n a : ℚ) : ℝ)) atTop (𝓝[<] a) := by
  have h2 : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have hc : ∀ n : ℕ, ((dyadBelow n a : ℚ) : ℝ) = ((⌈a * 2 ^ n⌉ : ℝ) - 1) / 2 ^ n := by
    intro n; simp [dyadBelow]
  have hlt : ∀ n : ℕ, ((dyadBelow n a : ℚ) : ℝ) < a := by
    intro n
    rw [hc, div_lt_iff₀ (h2 n)]
    linarith [Int.ceil_lt_add_one (a * 2 ^ n)]
  have hge : ∀ n : ℕ, a - (1 / 2) ^ n ≤ ((dyadBelow n a : ℚ) : ℝ) := by
    intro n
    rw [hc, le_div_iff₀ (h2 n), sub_mul, one_div, inv_pow, inv_mul_cancel₀ (h2 n).ne']
    linarith [Int.le_ceil (a * 2 ^ n)]
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hlt⟩
  have h0 : Tendsto (fun n : ℕ => a - (1 / 2 : ℝ) ^ n) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hge fun n => (hlt n).le

theorem measurable_dyadBelow (n : ℕ) : Measurable (dyadBelow n) := by
  have h : Measurable fun a : ℝ => ⌈a * 2 ^ n⌉ := (measurable_id.mul_const _).ceil
  exact (measurable_of_countable fun k : ℤ => (((k - 1 : ℤ) : ℚ)) / 2 ^ n).comp h

section Meas

variable {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ)

theorem measurable_coordY (i : Coord) : Measurable fun ω => r.Y ω i :=
  (measurable_pi_apply i).comp r.meas

theorem measurable_extY (i : ℚ → ℚ → Coord) :
    Measurable fun z : (ℝ × ℝ) × r.Ω => ext2 (fun a c => r.Y z.2 (i a c)) z.1.1 z.1.2 := by
  refine Measurable.limsup fun n => ?_
  have hg : Measurable fun w : (ℚ × ℚ) × r.Ω => r.Y w.2 (i w.1.1 w.1.2) :=
    measurable_from_prod_countable_right fun p => measurable_coordY r (i p.1 p.2)
  have hp : Measurable fun z : (ℝ × ℝ) × r.Ω =>
      ((dyadBelow n z.1.1, dyadBelow n z.1.2), z.2) :=
    (((measurable_dyadBelow n).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_dyadBelow n).comp (measurable_snd.comp measurable_fst))).prodMk
      measurable_snd
  exact hg.comp hp

theorem measurable_limF (x y : ℚ) :
    Measurable fun z : (ℝ × ℝ) × r.Ω => limF r x y z.1.1 z.1.2 z.2 :=
  measurable_extY r fun a c => vc x y a c false

theorem measurable_limG (x y : ℚ) :
    Measurable fun z : (ℝ × ℝ) × r.Ω => limG r x y z.1.1 z.1.2 z.2 :=
  measurable_extY r fun a c => vc x y a c true

theorem measurable_limR (x w y : ℚ) (a c : ℝ) : Measurable (limR r x w y a c) := by
  refine measurable_ereal_toReal.comp (Measurable.iInf fun s => ?_)
  have hG : Measurable fun ω => limG r x w a s ω :=
    Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r x w z.1.1 z.1.2 z.2)
      (f := fun ω => ((a, (s : ℝ)), ω)) (measurable_limG r x w) measurable_prodMk_left
  have hF : Measurable fun ω => limF r w y s c ω :=
    Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limF r w y z.1.1 z.1.2 z.2)
      (f := fun ω => (((s : ℝ), c), ω)) (measurable_limF r w y) measurable_prodMk_left
  simp only [iInf_eq_if]
  exact Measurable.ite (measurableSet_lt measurable_const (hG.add hF)) measurable_const
    measurable_const

end Meas

end ArwHyper
