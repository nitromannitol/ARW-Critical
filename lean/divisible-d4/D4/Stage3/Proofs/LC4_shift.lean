/-
The mean of `W(T)` is its mean at time one plus `log T`.
-/
import D4.Stage3.Pieces
import D4.Stage2.All2

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The centring at `(1, √T N)` minus the centring at `(T, N)` tends to `log T`. -/
private lemma LC4_shift_centre (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (T : ℝ) (hT : 0 < T) :
    Tendsto (fun N : ℝ => mlat (Vsc χ (Real.sqrt T * N)) - mlat (Vsc χ N)) atTop
      (𝓝 (Real.log T)) := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hS := S08_variance_proved χ hχ
  obtain ⟨C, hC⟩ := hS.2.2.2.2.2.2
  have hlim : Tendsto (fun N : ℝ => Vsc χ N - Real.log N - cstar χ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℝ => C / N ^ 2) ?_
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    exact hC N hN
  have htop : Tendsto (Vsc χ) atTop atTop := hS.2.2.2.1
  have hscale : Tendsto (fun N : ℝ => Real.sqrt T * N) atTop atTop :=
    tendsto_id.const_mul_atTop hs
  have hdiff : Tendsto (fun N : ℝ => Vsc χ (Real.sqrt T * N) - Vsc χ N) atTop
      (𝓝 (Real.log T / 2)) := by
    have h := ((hlim.comp hscale).sub hlim).add_const (Real.log T / 2)
    rw [sub_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    simp only [Function.comp_apply, Real.log_mul hs.ne' hN.ne', Real.log_sqrt hT.le]
    ring
  have hratio : Tendsto (fun N : ℝ => Vsc χ (Real.sqrt T * N) / Vsc χ N) atTop (𝓝 1) := by
    have h := (hdiff.div_atTop htop).add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [htop.eventually_gt_atTop 0] with N hN
    field_simp
    ring
  have hlog := hratio.log one_ne_zero
  rw [Real.log_one] at hlog
  have h := (hdiff.const_mul 2).sub (hlog.const_mul (3 / 4))
  rw [mul_zero, sub_zero, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
  refine h.congr' ?_
  filter_upwards [htop.eventually_gt_atTop 0, (htop.comp hscale).eventually_gt_atTop 0]
    with N hN hN'
  change 0 < Vsc χ (Real.sqrt T * N) at hN'
  rw [Real.log_div hN'.ne' hN.ne']
  unfold mlat
  ring

theorem LC4_shift_holds : LC4_shift := by
  intro h χ hχ Ω _ P _ X F hin Xlim D v W hc
  obtain ⟨J, Jlim, Jinf, -, -, -, hmain⟩ := h χ hχ
  obtain ⟨W1, -, h1⟩ := hmain Ω P X F hin Xlim D v W hc 1 one_pos
  refine ⟨W1, fun T hT => ?_⟩
  obtain ⟨WT, hW, hTl⟩ := hmain Ω P X F hin Xlim D v W hc T hT
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hscale : Tendsto (fun N : ℝ => Real.sqrt T * N) atTop atTop :=
    tendsto_id.const_mul_atTop hs
  have h2 := hTl.sub (h1.comp hscale)
  have h3 : Tendsto (fun N : ℝ => mlat (Vsc χ (Real.sqrt T * N)) - mlat (Vsc χ N)) atTop
      (𝓝 (Real.log Jinf / 2 + WT - (Real.log Jinf / 2 + W1))) := by
    refine h2.congr fun N => ?_
    have htime : 1 * (Real.sqrt T * N) ^ 2 = T * N ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hT.le, one_mul]
    simp only [Function.comp_apply, htime]
    ring
  have h4 := tendsto_nhds_unique h3 (LC4_shift_centre χ hχ T hT)
  have h5 : WT = W1 + Real.log T := by linarith
  rw [← h5]
  exact hW

end D4
