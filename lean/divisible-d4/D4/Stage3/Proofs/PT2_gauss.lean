/-
The odometer at one site, centred and divided by `√(log j)`, converges in law to
`N(0, 4ν²/π²)`, and the variances converge.
-/
import D4.Stage3.Pieces
import D4.Stage2.All2

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

lemma PT2_gauss_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (c v : ℝ) (h : P.map X = gaussianReal 0 v.toNNReal) :
    P.map (fun ω => c * X ω) = gaussianReal 0 (c ^ 2 * v).toNNReal := by
  have h1 : P.map (fun ω => c * X ω) = (P.map X).map (c * ·) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const_mul c).aemeasurable hX).symm
  rw [h1, h, gaussianReal_map_const_mul, mul_zero, Real.toNNReal_mul (sq_nonneg c)]
  congr 2
  exact (Real.toNNReal_of_nonneg (sq_nonneg c)).symm

theorem PT2_gauss_holds : PT2_gauss := by
  intro h0 h1 ν hν
  obtain ⟨χ, hχ⟩ := S01_admissible_proved
  obtain ⟨hvar, hex, C, hC0, hC⟩ := h1 χ hχ
  have hstar : 0 < nuStar := by unfold nuStar; positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hC.and (eventually_ge_atTop 1))
  have hsp : ∀ j : ℕ, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ),
      1 ≤ j → IsLatticeInput χ (Real.sqrt j) P h Fl := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨Ω, m, P, hP, h, Fl, hl⟩ := hex j hj
      exact ⟨Ω, m, P, hP, h, Fl, fun _ => hl⟩
    · obtain ⟨Ω, m, P, hP, h, Fl, -⟩ := hex 1 le_rfl
      exact ⟨Ω, m, P, hP, h, Fl, fun h => absurd h hj⟩
  choose Ω mΩ P hP h Fl hin using hsp
  set c : ℝ := ν / nuStar with hc
  set n : ℕ → ℝ := fun j => Vsc χ (Real.sqrt j) with hn
  set m : ℕ → ℝ := fun j => Sandpile.meanOdometer (massesLaw ν) j with hm
  set Z : ∀ j, Ω j → ℝ := fun j ω =>
    c * (Sval (YN χ (Real.sqrt j) (h j) (Fl j) ω) j 0 -
      YN χ (Real.sqrt j) (h j) (Fl j) ω 0) with hZdef
  set U : ∀ j, Ω j → ℝ := fun j ω => if J ≤ j then Z j ω - m j else 0 with hU
  set G : ∀ j, Ω j → ℝ := fun j ω => if J ≤ j then -c * h j (n j) 0 ω else 0 with hG
  have h1j : ∀ j, J ≤ j → 1 ≤ j := fun j hj => (hJ j hj).2
  have hmain : ∀ j, J ≤ j →
      (P j).map (h j (n j) 0) = gaussianReal 0 (n j).toNNReal ∧
      IdentDistrib (fun σ => Sandpile.odometer σ j 0) (Z j) (massesLaw ν) (P j) ∧
      MemLp (fun ω => Z j ω - m j + c * h j (n j) 0 ω) 2 (P j) ∧
      ∫ ω, (Z j ω - m j + c * h j (n j) 0 ω) ^ 2 ∂P j ≤ (C * ν) ^ 2 := by
    intro j hj
    have h2 := (hJ j hj).1 (Ω j) (P j) (h j) (Fl j) (hin j (h1j j hj))
    exact ⟨h2.1, h2.2 ν hν⟩
  have hUm : ∀ j, AEMeasurable (U j) (P j) := by
    intro j
    by_cases hj : J ≤ j
    · simp only [hU, ite_eq_left hj]
      exact (hmain j hj).2.1.aemeasurable_snd.sub_const _
    · simp only [hU, ite_eq_right hj]
      exact aemeasurable_const
  have hGm : ∀ j, AEMeasurable (G j) (P j) := by
    intro j
    by_cases hj : J ≤ j
    · simp only [hG, ite_eq_left hj]
      exact ((hin j (h1j j hj)).measurable_h _ _).aemeasurable.const_mul _
    · simp only [hG, ite_eq_right hj]
      exact aemeasurable_const
  have hn0 : ∀ j, 0 ≤ n j := by
    intro j
    have h2 := S08_variance_proved χ hχ
    have h3 := h2.2.1.monotoneOn (Set.self_mem_Ici) (Set.mem_Ici.2 (Real.sqrt_nonneg j))
      (Real.sqrt_nonneg j)
    rwa [h2.2.2.1] at h3
  have hlog : Tendsto (fun j : ℕ => Real.log j) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hV : c ^ 2 * (1 / 2) = 4 * ν ^ 2 / Real.pi ^ 2 := by
    have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have h9 : Real.sqrt 8 ≠ 0 := by positivity
    rw [hc, nuStar, div_pow, div_pow, h8]
    field_simp
    ring
  have hsa : Tendsto (fun j => c ^ 2 * n j / Real.log j) atTop
      (𝓝 (4 * ν ^ 2 / Real.pi ^ 2)) := by
    have h2 := ((hvar.div_atTop hlog).add_const (1 / 2)).const_mul (c ^ 2)
    rw [zero_add, hV] at h2
    refine h2.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with j hj
    simp only [hn]
    field_simp
    ring
  have hGB := h0 Ω P U G (fun j => c ^ 2 * n j) (fun j => Real.log j)
    (4 * ν ^ 2 / Real.pi ^ 2) ((C * ν) ^ 2) hUm hGm (by
      filter_upwards [eventually_ge_atTop J] with j hj
      refine ⟨mul_nonneg (sq_nonneg _) (hn0 j), ?_⟩
      have h2 := PT2_gauss_law (P := P j) (X := h j (n j) 0)
        ((hin j (h1j j hj)).measurable_h _ _).aemeasurable (-c) (n j) (hmain j hj).1
      rw [neg_sq] at h2
      simpa only [hG, ite_eq_left hj] using h2) (by
      filter_upwards [eventually_ge_atTop J] with j hj
      have h2 : (fun ω => U j ω - G j ω) = fun ω => Z j ω - m j + c * h j (n j) 0 ω := by
        funext ω
        simp only [hU, hG, ite_eq_left hj]
        ring
      have h3 : ∀ ω, U j ω - G j ω = Z j ω - m j + c * h j (n j) 0 ω := congrFun h2
      simp only [h3]
      exact ⟨(hmain j hj).2.2.1, (hmain j hj).2.2.2⟩)
    hlog (by positivity) hsa
  have hodo : ∀ j : ℕ, AEMeasurable (fun σ => (Sandpile.odometer σ j 0 - m j) /
      Real.sqrt (Real.log j)) (massesLaw ν) := fun j =>
    (((Sandpile.measurable_odometer j 0).sub_const _).div_const _).aemeasurable
  have hlaw : ∀ j, J ≤ j →
      (P j).map (fun ω => U j ω / Real.sqrt (Real.log j)) =
        (massesLaw ν).map (fun σ => (Sandpile.odometer σ j 0 - m j) /
          Real.sqrt (Real.log j)) := by
    intro j hj
    have h2 := (hmain j hj).2.1.comp (u := fun x : ℝ => (x - m j) / Real.sqrt (Real.log j))
      ((measurable_id.sub_const _).div_const _)
    have h3 : (fun ω => U j ω / Real.sqrt (Real.log j)) =
        (fun x : ℝ => (x - m j) / Real.sqrt (Real.log j)) ∘ Z j := by
      funext ω
      simp only [hU, ite_eq_left hj, Function.comp_apply]
    rw [h3]
    exact h2.map_eq.symm
  refine ⟨⟨hodo, hGB.1.aemeasurable_limit, ?_⟩, ?_⟩
  · refine hGB.1.tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop J] with j hj
    exact Subtype.ext (hlaw j hj)
  · refine hGB.2.congr' ?_
    filter_upwards [eventually_ge_atTop J] with j hj
    have h2 := (hmain j hj).2.1
    have h3 : U j = fun ω => Z j ω - m j := by
      funext ω
      simp only [hU, ite_eq_left hj]
    rw [h3, variance_sub_const h2.aemeasurable_snd.aestronglyMeasurable, h2.variance_eq]

end D4
