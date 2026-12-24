/-
The eigenvalue of the matrix of mean offspring near `1`, from the four ingredients: the sign and
block structure, the solution of the eigenvalue equation, its uniqueness and the rank-one power at
the base point.
-/
import HighDimSeeded.Proofs.PerronZero

set_option autoImplicit false

open Filter Matrix MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped Topology

namespace ArwHighDim.Seeded

lemma contDiff_ev_first_third (P : MvPolynomial (Fin 3) ℝ) (p : ℝ) :
    ContDiff ℝ 1 fun x : ℝ × ℝ => ev P x.1 p x.2 := by
  unfold ev
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hP.mul ?_
    fin_cases i
    exacts [contDiff_fst, contDiff_const, contDiff_snd]

lemma tendsto_tauOf : Tendsto tauOf atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (1 / 2 : ℝ) / d) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine h.congr fun d => ?_
  unfold tauOf
  rw [div_div]

theorem PerronAsmStmt_holds : PerronAsmStmt := by
  intro hZ hS hU hR lam hlam h hh
  set s := sOf lam with hs
  have hs0 : 0 < s := by rw [hs]; unfold sOf; positivity
  have hs1 : s < 1 := by
    rw [hs]
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  have hus : (1 : ℝ) * (uOf lam + s) = 1 := by
    unfold uOf
    rw [← hs]
    ring
  obtain ⟨hpow, hmv, hdot, -, -⟩ := hR lam hlam h (by omega) s 1
  rw [hus, one_smul] at hmv
  rw [hus, one_pow] at hdot
  have hw0 : ∀ t : State h, 0 ≤ stateWidth t := stateWidth_nonneg
  have hwne : ∃ t : State h, stateWidth t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [show (stateWidth : State h → ℝ) = 0 from funext hcon, dotProduct_zero] at hdot
    exact one_ne_zero hdot.symm
  obtain ⟨hnn, hzero⟩ := hZ lam hlam h hh
  obtain ⟨γ, V, hγc, hVc, hγ1, hV1, hev⟩ :=
    hS (State h) h (by omega) (fun r τ => matAt lam h r 1 τ) s stateWidth
      (initAt lam h false s 1 0) (fun t t' => contDiff_ev_first_third (stateMat lam h t t') 1)
      hpow hmv hdot hw0 hzero
  -- the properties of the solution near the base point
  have hVt : ∀ t : State h, ContinuousAt (fun x : ℝ × ℝ => V x.1 x.2 t) (s, 0) := fun t =>
    (continuous_apply t).continuousAt.comp (f := fun x : ℝ × ℝ => V x.1 x.2) hVc
  have hbounds : ∀ᶠ x in 𝓝 ((s, 0) : ℝ × ℝ), ∀ t : State h, stateWidth t ≠ 0 →
      stateWidth t / 2 < V x.1 x.2 t ∧ V x.1 x.2 t < 2 * stateWidth t := by
    refine eventually_all.2 fun t => ?_
    by_cases ht : stateWidth t = 0
    · exact Eventually.of_forall fun x h0 => absurd ht h0
    have hpos : 0 < stateWidth t := lt_of_le_of_ne (hw0 t) (Ne.symm ht)
    have h1 : V s 0 t = stateWidth t := congrFun hV1 t
    have h2 := (hVt t).eventually_const_lt (u := stateWidth t / 2) (by
      show stateWidth t / 2 < V s 0 t
      rw [h1]; linarith)
    have h3 := (hVt t).eventually_lt_const (u := 2 * stateWidth t) (by
      show V s 0 t < 2 * stateWidth t
      rw [h1]; linarith)
    filter_upwards [h2, h3] with x ha hb _
    exact ⟨ha, hb⟩
  have hpowers : ∀ᶠ x in 𝓝 ((s, 0) : ℝ × ℝ), ∀ i ∈ Finset.range (2 * h + 1),
      1 / 2 < γ x.1 x.2 ^ i ∧ γ x.1 x.2 ^ i < 2 := by
    refine (eventually_all_finset _).2 fun i _ => ?_
    have h1 : γ s 0 ^ i = 1 := by rw [hγ1, one_pow]
    have h2 := (hγc.pow i).eventually_const_lt (u := 1 / 2) (by
      show 1 / 2 < γ s 0 ^ i
      rw [h1]; norm_num)
    have h3 := (hγc.pow i).eventually_lt_const (u := 2) (by
      show γ s 0 ^ i < 2
      rw [h1]; norm_num)
    exact h2.and h3
  have hγpos : ∀ᶠ x in 𝓝 ((s, 0) : ℝ × ℝ), 0 < γ x.1 x.2 :=
    hγc.eventually_const_lt (u := 0) (by
      show 0 < γ s 0
      rw [hγ1]; norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hev.and (hbounds.and (hpowers.and hγpos)))
  set ρ : ℝ := min (ε / 2) (min s (1 - s)) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (lt_min hs0 (by linarith))
  have hsmall : ∀ᶠ d in atTop, tauOf d < ε ∧ 2 ^ (h + 1) ≤ d := by
    refine (tendsto_tauOf.eventually_lt_const hε).and (eventually_ge_atTop _)
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hsmall
  have hdata : ∀ d, d₀ ≤ d → ∀ r, |r - s| ≤ ρ →
      PerronData lam h d r (γ r (tauOf d)) (V r (tauOf d)) := by
    intro d hd r hr
    have hτ0 : 0 ≤ tauOf d := by unfold tauOf; positivity
    have hdist : dist ((r, tauOf d) : ℝ × ℝ) (s, 0) < ε := by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq]
        exact lt_of_le_of_lt (hr.trans (min_le_left _ _)) (by linarith)
      · show dist (tauOf d) 0 < ε
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ0]
        exact (hd₀ d hd).1
    obtain ⟨⟨heig, hz⟩, hb, hp, hg⟩ := hball hdist
    refine ⟨hg, heig, fun t => ?_, fun i hi => ?_⟩
    · by_cases ht : stateWidth t = 0
      · rw [hz t ht, ht]
        norm_num
      · exact ⟨(hb t ht).1.le, (hb t ht).2.le⟩
    · have := hp i (Finset.mem_range.2 (by omega))
      exact ⟨this.1.le, this.2.le⟩
  refine ⟨ρ, d₀, hρ0, fun d r => γ r (tauOf d), fun d r => V r (tauOf d), hdata, ?_, ?_⟩
  · intro d hd r hr γ' V' hD
    have hrI : r ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 := abs_le.1 (hr.trans (min_le_right _ _))
      have h2 := min_le_left s (1 - s)
      have h3 := min_le_right s (1 - s)
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hD0 := hdata d hd r hr
    exact hU (State h) (matAt lam h r 1 (tauOf d)) stateWidth (V r (tauOf d)) V'
      (γ r (tauOf d)) γ' (hnn d (hd₀ d hd).2 r hrI) hw0 hwne hD0.2.2.1 hD.2.2.1 hD0.1 hD.1
      hD0.2.1 hD.2.1
  · intro r hr
    have hlim : Tendsto (fun d => ((r d, tauOf d) : ℝ × ℝ)) atTop (𝓝 (s, 0)) :=
      hr.prodMk_nhds tendsto_tauOf
    constructor
    · have h1 := hγc.tendsto.comp hlim
      rw [show γ (s, (0 : ℝ)).1 (s, (0 : ℝ)).2 = 1 from hγ1] at h1
      exact h1
    · intro t
      have h1 := (hVt t).tendsto.comp hlim
      rw [show V (s, (0 : ℝ)).1 (s, (0 : ℝ)).2 t = stateWidth t from congrFun hV1 t] at h1
      exact h1

end ArwHighDim.Seeded
