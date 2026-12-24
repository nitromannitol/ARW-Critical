/-
`scale:le:coarse`, lines 449-464, with the empty interval: the walks from the ends are removed
and what is left is at zero input, between `0` and `n`, as is its mean.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.CoarseRoute
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The mean responses at zero input are between `0` and `n`. -/
lemma P1_Coarse_mean (𝓜 : Set Model) (hSol : SolAE 𝓜) (hMeas : OutMeas) (hZero : ZeroSol) (lam : Model)
    (hlam : lam ∈ 𝓜) (n : ℕ) :
    (0 ≤ fmean lam n ∧ fmean lam n ≤ n) ∧ (0 ≤ gmean lam n ∧ gmean lam n ≤ n) := by
  have hm : Measurable fun ω => respS 0 ω 0 n 0 0 := (hMeas 0 0 n 0 0).2.2
  have hz : ∀ᵐ ω ∂lawLeft lam, (0 ≤ (respS 0 ω 0 n 0 0).1 ∧ (respS 0 ω 0 n 0 0).1 ≤ n)
      ∧ (0 ≤ (respS 0 ω 0 n 0 0).2 ∧ (respS 0 ω 0 n 0 0).2 ≤ n) := by
    filter_upwards [(hSol lam hlam).1] with ω h
    have z := hZero ω h 0 n
    exact ⟨⟨z.1, by linarith [z.2.1, z.2.2.1]⟩, ⟨z.2.1, by linarith [z.1, z.2.2.1]⟩⟩
  have key : ∀ f : LineEnv → ℝ, Measurable f → (∀ᵐ ω ∂lawLeft lam, 0 ≤ f ω ∧ f ω ≤ n) →
      0 ≤ ∫ ω, f ω ∂lawLeft lam ∧ ∫ ω, f ω ∂lawLeft lam ≤ n := by
    intro f hf h
    have hi : Integrable f (lawLeft lam) := by
      refine Integrable.of_bound hf.aestronglyMeasurable n (h.mono fun ω h => ?_)
      rw [Real.norm_of_nonneg h.1]; exact h.2
    refine ⟨integral_nonneg_of_ae (h.mono fun ω h => h.1), ?_⟩
    refine (integral_mono_ae hi (integrable_const (n : ℝ)) (h.mono fun ω h => h.2)).trans ?_
    simp
  exact ⟨key _ hm.fst (hz.mono fun ω h => h.1), key _ hm.snd (hz.mono fun ω h => h.2)⟩

theorem P1_Coarse_holds (𝓜 : Set Model) : P1_Coarse 𝓜 := by
  intro hSol hMeas hZero hP hA hChg hB hT lam hlam
  obtain ⟨C, hC, hE⟩ := CoarseRoute_ends 𝓜 hP hA hB
  refine ⟨C + 8, by positivity, fun n a c t ht => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have z : ∀ ω : LineEnv, errS lam ω 0 0 a c = 0 := by
      intro ω
      have r0 : ∀ ω : LineEnv, respS 0 ω 0 0 0 0 = 0 := fun ω => by
        simp [respS, outS, Prod.zero_eq_mk]
      have f0 : fmean lam 0 = 0 := by simp [fmean, r0]
      have g0 : gmean lam 0 = 0 := by simp [gmean, r0]
      have e : residS 0 ω 0 0 a c = 0 := by
        simp [residS, respS, outS, Prod.zero_eq_mk]
      simp [errS, e, f0, g0, bigger]
    have empty : {ω : LineEnv | ((0 : ℕ) : ℝ)
        + (C + 8) * (Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (((0 : ℕ) : ℝ) + 1)) + t)
          < errS lam ω 0 0 a c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω (h : (_ : ℝ) < _) => ?_
      rw [z, Nat.cast_zero, zero_add, zero_add] at h
      have ht0 : 0 ≤ t := by linarith
      exact absurd h (not_lt.2 (by positivity))
    rw [empty, measure_empty]
    exact bot_le
  set μ := lawTree lam n with hμ
  have pres := fun v => (hP lam hlam n v).1
  set θ := walkR n (endSrc n a c) with hθ
  have c1 : ∀ᵐ ω ∂μ, respS 0 ω 0 n a c
      = respS 0 (θ ω) 0 n 0 0 + ((a : ℝ), (c : ℝ))
        - (((exitsW n (endSrc n a c) ω).1 : ℝ), ((exitsW n (endSrc n a c) ω).2 : ℝ)) := by
    filter_upwards [hChg lam hlam n hn] with ω H
    have := H 0 0 (endSrc n a c) a c 0 0 (fun i => by
      simp only [srcAt, endSrc, Pi.zero_apply]
      have := i.2
      split_ifs <;> omega)
    simpa using this
  have c3 : ∀ᵐ ω ∂μ, SolEnv (θ ω) := (pres _).quasiMeasurePreserving.ae ((hSol lam hlam).2 n)
  obtain ⟨mf, mg⟩ := P1_Coarse_mean 𝓜 hSol hMeas hZero lam hlam n
  have E := hE lam hlam n hn a c t ht
  rw [← hμ] at E
  have tree : μ {ω | (n : ℝ)
        + (C + 8) * (Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t)
          < errS lam ω 0 n a c} ≤ ENNReal.ofReal (8 * Real.exp (-t)) := by
    refine le_trans (measure_mono_ae ?_) E
    filter_upwards [c1, c3] with ω h1 h3
    intro (hbig : (n : ℝ) + (C + 8) * (Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t)
      < errS lam ω 0 n a c)
    by_contra hc
    replace hc := not_lt.1 (show ¬ (_ < _) from hc)
    have z := hZero _ h3 0 n
    set R := Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t with hR
    have hRt : t ≤ R := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    unfold bigger at hc
    obtain ⟨e1, e2⟩ := max_le_iff.1 hc
    have key1 : (residS 0 ω 0 n a c).1 - fmean lam n
        = ((respS 0 (θ ω) 0 n 0 0).1 - fmean lam n)
          - (((exitsW n (endSrc n a c) ω).1 : ℝ) - ((a : ℝ) * n + c) / (n + 1)) := by
      unfold residS
      rw [h1]
      simp only [Prod.fst_add, Prod.fst_sub]
      field_simp
      ring
    have key2 : (residS 0 ω 0 n a c).2 - gmean lam n
        = ((respS 0 (θ ω) 0 n 0 0).2 - gmean lam n)
          - (((exitsW n (endSrc n a c) ω).2 : ℝ) - ((a : ℝ) + c * n) / (n + 1)) := by
      unfold residS
      rw [h1]
      simp only [Prod.snd_add, Prod.snd_sub]
      field_simp
      ring
    unfold errS bigger at hbig
    simp only [Prod.fst_sub, Prod.snd_sub] at hbig
    rw [key1, key2] at hbig
    have hCR : (C + 8) * R = C * R + 8 * R := by ring
    have b1 := abs_le.1 e1
    have b2 := abs_le.1 e2
    refine absurd hbig (not_lt.2 (max_le ?_ ?_))
    · rw [abs_le]
      exact ⟨by linarith [z.1, z.2.1, z.2.2.1, mf.1, mf.2],
        by linarith [z.1, z.2.1, z.2.2.1, mf.1, mf.2]⟩
    · rw [abs_le]
      exact ⟨by linarith [z.1, z.2.1, z.2.2.1, mg.1, mg.2],
        by linarith [z.1, z.2.1, z.2.2.1, mg.1, mg.2]⟩
  refine ((hT lam hlam n).2 _).trans ((mul_le_mul_right tree _).trans ?_)
  have e : ((n : ℝ≥0∞) + 1) = ENNReal.ofReal ((n : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  rw [e, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mul_nonneg (mul_nonneg hC.le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))
    (Real.exp_pos (-t)).le
  nlinarith

end ArwHyper
