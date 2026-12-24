/-
`scale:le:coarse` under the tree law, lines 449-464, with a source with values `0`, `1`.
The walks from the ends are removed first, then those from the source; what is left is at
zero input.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.CoarseRoute

open Filter MeasureTheory ProbabilityTheory ArwStacks
open scoped Topology ENNReal NNReal

namespace ArwHyper

lemma P1_CoarseTree_sum (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih]
    push_cast; ring

/-- A source with values in `[0, 1]` sends at most half of the sites to either side on average. -/
lemma P1_CoarseTree_mean (n : ℕ) (h : ℤ → ℤ) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) :
    (∑ i ∈ Finset.Icc 1 n, (h i : ℝ)) ≤ n ∧
    (∑ i ∈ Finset.Icc 1 n, (h i : ℝ) * (1 - (i : ℝ) / (n + 1))) ≤ n / 2 ∧
    (∑ i ∈ Finset.Icc 1 n, (h i : ℝ) * ((i : ℝ) / (n + 1))) ≤ n / 2 := by
  have h1 : ∀ i : ℤ, (h i : ℝ) ≤ 1 := fun i => by exact_mod_cast (hh i).2
  have card : (∑ _i ∈ Finset.Icc 1 n, (1 : ℝ)) = n := by simp
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have frac : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) / (n + 1) = n / 2 := by
    rw [← Finset.sum_div, P1_CoarseTree_sum]
    field_simp
  have mem : ∀ i ∈ Finset.Icc 1 n, 0 ≤ (i : ℝ) / (n + 1) ∧ (i : ℝ) / (n + 1) ≤ 1 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have b : (i : ℝ) ≤ n := by exact_mod_cast hi.2
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_one hn).2 (by linarith)⟩
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ card.le
    exact Finset.sum_le_sum fun i _ => h1 _
  · have : ∑ i ∈ Finset.Icc 1 n, (1 - (i : ℝ) / (n + 1)) = n / 2 := by
      rw [Finset.sum_sub_distrib, card, frac]; ring
    refine le_trans ?_ this.le
    exact Finset.sum_le_sum fun i hi =>
      mul_le_of_le_one_left (by linarith [(mem i hi).2]) (h1 _)
  · refine le_trans ?_ frac.le
    exact Finset.sum_le_sum fun i hi => mul_le_of_le_one_left (mem i hi).1 (h1 _)

theorem P1_CoarseTree_holds (𝓜 : Set Model) : P1_CoarseTree 𝓜 := by
  intro hSol _ hZero hP hA hChg hH hB
  obtain ⟨C, hC, hE⟩ := CoarseRoute_ends 𝓜 hP hA hB
  refine ⟨C + 12, by positivity, fun lam hlam n hn h hh a c t ht => ?_⟩
  set μ := lawTree lam n with hμ
  have pres := fun v => (hP lam hlam n v).1
  have meas := fun v => (hP lam hlam n v).2.2
  set θ := walkR n (endSrc n a c) with hθ
  have hθq : Measure.QuasiMeasurePreserving θ μ μ := (pres _).quasiMeasurePreserving
  have c1 : ∀ᵐ ω ∂μ, respS h ω 0 n a c
      = respS h (θ ω) 0 n 0 0 + ((a : ℝ), (c : ℝ))
        - (((exitsW n (endSrc n a c) ω).1 : ℝ), ((exitsW n (endSrc n a c) ω).2 : ℝ)) := by
    filter_upwards [hChg lam hlam n hn] with ω H
    have := H h h (endSrc n a c) a c 0 0 (fun i => by
      simp only [srcAt, endSrc]
      have := i.2
      split_ifs <;> omega)
    simpa using this
  have c2 : ∀ᵐ ω ∂μ, respS h (θ ω) 0 n 0 0
      = respS 0 (walkR n h (θ ω)) 0 n 0 0
        - (((exitsW n h (θ ω)).1 : ℝ), ((exitsW n h (θ ω)).2 : ℝ)) := by
    filter_upwards [hθq.ae (hChg lam hlam n hn)] with ω H
    have := H h 0 h 0 0 0 0 (fun i => by simp [srcAt, add_comm])
    simpa [Prod.mk_zero_zero] using this
  have c3 : ∀ᵐ ω ∂μ, SolEnv (walkR n h (θ ω)) :=
    hθq.ae ((pres h).quasiMeasurePreserving.ae ((hSol lam hlam).2 n))
  have c4 : ∀ᵐ ω ∂μ, 0 ≤ (exitsW n h (θ ω)).1 ∧ 0 ≤ (exitsW n h (θ ω)).2 := by
    filter_upwards [hθq.ae (hA lam hlam n hn)] with ω H
    exact (H h 0).2.2 fun x => (hh x).1
  obtain ⟨m0, m1, m2⟩ := P1_CoarseTree_mean n h hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := Real.sqrt (t * n) with hs
  have Hf := hH lam hlam n hn h (fun x => (hh x).1) n m0 s (Real.sqrt_nonneg _)
  have es : 2 * s ^ 2 / (n : ℝ) = 2 * t := by
    rw [hs, Real.sq_sqrt (by positivity)]; field_simp
  rw [es, ← hμ] at Hf
  have pull : ∀ S : Set (ℤ × ℤ), μ {ω | exitsW n h (θ ω) ∈ S} = μ {ω | exitsW n h ω ∈ S} :=
    fun S => (pres _).measure_preimage (meas h S.to_countable.measurableSet).nullMeasurableSet
  have H1 : μ {ω | s < |((exitsW n h (θ ω)).1 : ℝ)
        - ∑ i ∈ Finset.Icc 1 n, (h i : ℝ) * (1 - (i : ℝ) / (n + 1))|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * t))) :=
    le_trans (le_of_eq (pull {p | s < |(p.1 : ℝ)
      - ∑ i ∈ Finset.Icc 1 n, (h i : ℝ) * (1 - (i : ℝ) / (n + 1))|})) Hf.1
  have H2 : μ {ω | s < |((exitsW n h (θ ω)).2 : ℝ)
        - ∑ i ∈ Finset.Icc 1 n, (h i : ℝ) * ((i : ℝ) / (n + 1))|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * t))) :=
    le_trans (le_of_eq (pull {p | s < |(p.2 : ℝ)
      - ∑ i ∈ Finset.Icc 1 n, (h i : ℝ) * ((i : ℝ) / (n + 1))|})) Hf.2
  have E := hE lam hlam n hn a c t ht
  rw [← hμ] at E
  have hsum : 8 * Real.exp (-t) + 2 * Real.exp (-(2 * t)) + 2 * Real.exp (-(2 * t))
      ≤ (C + 12) * Real.exp (-t) := by
    have h1 : Real.exp (-(2 * t)) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    have h2 := mul_nonneg hC.le (Real.exp_pos (-t)).le
    nlinarith
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hsum)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono_ae ?_) (le_trans (measure_union_le _ _)
    (add_le_add (le_trans (measure_union_le _ _) (add_le_add E H1)) H2))
  filter_upwards [c1, c2, c3, c4] with ω h1 h2 h3 h4
  intro (hbig : (n : ℝ) + (C + 12) * (Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t)
    < bigger (residS h ω 0 n a c))
  by_contra hc
  simp only [Set.mem_union, not_or] at hc
  obtain ⟨⟨hcE, hc1⟩, hc2⟩ := hc
  change ¬ (_ : ℝ) < _ at hcE
  rw [not_lt] at hcE
  change ¬ (_ : ℝ) < _ at hc1
  rw [not_lt] at hc1
  change ¬ (_ : ℝ) < _ at hc2
  rw [not_lt] at hc2
  have z := hZero _ h3 0 n
  set R := Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t with hR
  have hRt : t ≤ R := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hsle : s ≤ ((n : ℝ) + t) / 2 := by
    rw [hs, Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg (t - n)]⟩
  have x0 : (0 : ℝ) ≤ (exitsW n h (θ ω)).1 := by exact_mod_cast h4.1
  have y0 : (0 : ℝ) ≤ (exitsW n h (θ ω)).2 := by exact_mod_cast h4.2
  have x1 := (abs_le.1 hc1).2
  have y1 := (abs_le.1 hc2).2
  unfold bigger at hcE hbig
  obtain ⟨e1, e2⟩ := max_le_iff.1 hcE
  have key1 : (residS h ω 0 n a c).1
      = ((respS 0 (walkR n h (θ ω)) 0 n 0 0).1 - ((exitsW n h (θ ω)).1 : ℝ))
        - (((exitsW n (endSrc n a c) ω).1 : ℝ) - ((a : ℝ) * n + c) / (n + 1)) := by
    unfold residS
    rw [h1, h2]
    simp only [Prod.fst_add, Prod.fst_sub]
    field_simp
    ring
  have key2 : (residS h ω 0 n a c).2
      = ((respS 0 (walkR n h (θ ω)) 0 n 0 0).2 - ((exitsW n h (θ ω)).2 : ℝ))
        - (((exitsW n (endSrc n a c) ω).2 : ℝ) - ((a : ℝ) + c * n) / (n + 1)) := by
    unfold residS
    rw [h1, h2]
    simp only [Prod.snd_add, Prod.snd_sub]
    field_simp
    ring
  dsimp only at e1 e2
  rw [key1, key2] at hbig
  have hCR : (C + 12) * R = C * R + 12 * R := by ring
  have b1 := abs_le.1 e1
  have b2 := abs_le.1 e2
  refine absurd hbig (not_lt.2 (max_le ?_ ?_))
  · rw [abs_le]
    exact ⟨by linarith [z.1, z.2.1, z.2.2.1], by linarith [z.1, z.2.1, z.2.2.1]⟩
  · rw [abs_le]
    exact ⟨by linarith [z.1, z.2.1, z.2.2.1], by linarith [z.1, z.2.1, z.2.2.1]⟩

end ArwHyper
