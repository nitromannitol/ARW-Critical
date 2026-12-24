/-
No bounded quadratic odometer: the bad events are exponentially unlikely. Otherwise there is a
sequence of bad tuples which satisfies the hypotheses of the limit equation, and its limit
contradicts the comparison argument.
-/
import ArwPoint.PiecesB
import ArwDensity.StackProb
import ArwPoint.LimitData

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

/-- A sequence of cubes is not the sequence of empty sets. -/
private lemma not_facesTo_empty {d : ℕ} (W : ℕ → Set (Site d)) (hW : ∀ k, W k = ∅)
    (R : ℕ → ℕ) (lo hi : Fin d → EReal) : ¬ FacesTo W R lo hi := by
  rintro (⟨h, _⟩ | ⟨z, n, h, _⟩)
  · have h0 : (0 : Site d) ∈ W 0 := by rw [h 0]; exact Set.mem_univ _
    rw [hW 0] at h0
    exact h0
  · have hz : z 0 ∈ W 0 := by
      rw [(h 0).2, Finset.mem_coe, ArwDensity.shift, Finset.mem_map]
      refine ⟨0, ?_, by simp⟩
      simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico, Pi.zero_apply]
      intro _
      have := (h 0).1
      omega
    rw [hW 0] at hz
    exact hz

/-- Conditions (i)-(iii) pass to a subsequence. -/
private lemma basic_comp {d : ℕ} {m : Model d} (s : Seq m) {A M p : ℝ} (h : s.Basic A M p)
    {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    (Seq.mk (m := m) (fun k => s.R (χ k)) (fun k => s.ν0 (χ k)) (fun k => s.ω (χ k))
      (fun k => s.t (χ k))).Basic A M p := by
  obtain ⟨h1, h2, h3, ⟨C1, h4⟩, h5⟩ := h
  exact ⟨h1.comp hχ.tendsto_atTop, fun k => h2 _, fun k => h3 _,
    ⟨C1, hχ.tendsto_atTop.eventually h4⟩, fun δ hδ => hχ.tendsto_atTop.eventually (h5 δ hδ)⟩

theorem GrowAsm_holds : GrowAsm := by
  intro hinterp hmeas hdiag hcond hcompact hpde hlimit hcover hmax d _ hd lam hlam ρ hρ hconc p hp
    M hM
  have hpρ : 0 < |(p : ℝ) - ρ| := abs_pos.2 (sub_ne_zero.2 hp)
  obtain ⟨A, hA2, hAM⟩ : ∃ A : ℕ, 2 ≤ A ∧ M < |(p : ℝ) - ρ| * (A : ℝ) ^ 2 / 4 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * M / |(p : ℝ) - ρ|)
    refine ⟨max 2 n, le_max_left _ _, ?_⟩
    have h2 : (2 : ℝ) ≤ ((max 2 n : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 n
    have hn' : (n : ℝ) ≤ ((max 2 n : ℕ) : ℝ) := by exact_mod_cast le_max_right 2 n
    rw [div_lt_iff₀ hpρ] at hn
    have hsq : (n : ℝ) ≤ ((max 2 n : ℕ) : ℝ) ^ 2 := hn'.trans (le_self_pow₀ (by linarith) two_ne_zero)
    have := mul_le_mul_of_nonneg_left hsq hpρ.le
    linarith [mul_comm (n : ℝ) |(p : ℝ) - ρ|]
  refine ⟨A, hA2, ?_⟩
  set Bad : ℕ → Set ((Site d → ℕ) × (Site d → (arwModel d lam).α)) :=
    fun R => growEvent d lam M A R p ρ with hBad
  have hA : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have : IsProbabilityMeasure (instrLaw d lam) :=
    isProbabilityMeasure_instrLaw d lam (by omega) hlam
  have : IsProbabilityMeasure (arwModel d lam).μ := by
    change IsProbabilityMeasure
      (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
    infer_instance
  have : IsProbabilityMeasure (poissonInput (arwModel d lam) p) := by
    unfold poissonInput
    infer_instance
  have hsmall : ExpSmall (poissonInput (arwModel d lam) p) Bad := by
    by_contra hbig
    obtain ⟨D, hDc, hDt, _, hD⟩ :=
      hpde d (by omega) (arwModel d lam) (A : ℝ) M p ρ hA hM p.2
    obtain ⟨C6, T, hT, hc⟩ :=
      hcond d hd lam hlam (A : ℝ) M hA hM p ρ hρ hconc D hDc hDt
    obtain ⟨R, hRm, hR1, ω, hωE, hωT⟩ := hdiag _ (poissonInput (arwModel d lam) p) Bad T hT hbig
    have hmem : ∀ k, ∃ t : Tuple d,
        Stabilizes (arwModel d lam) (A * R k) M (R k) (ω k).1 (ω k).2 t ∧
        (R k : ℝ) ^ 2 ≤ t.u 0 ∧
        (((p : ℝ) < ρ ∧ t.S = ∅) ∨ (ρ < p ∧ ↑(nbox (0 : Site d) (A * R k)) ⊆ t.V)) :=
      fun k => hωE k
    choose t hst h0 hbad using hmem
    set s : Seq (arwModel d lam) := ⟨R, fun k => (ω k).1, fun k => (ω k).2, t⟩ with hs
    have hRt : Tendsto R atTop atTop := hRm.tendsto_atTop
    have hstab : ∀ k, Stabilizes (arwModel d lam) ⌈(A : ℝ) * s.R k⌉₊ M (s.R k) (s.ν0 k) (s.ω k)
        (s.t k) := by
      intro k
      rw [show ⌈(A : ℝ) * s.R k⌉₊ = A * R k by rw [← Nat.cast_mul, Nat.ceil_natCast]]
      exact hst k
    obtain ⟨hbasic, h3, h4, h5⟩ := hc s hRt hR1 hstab hωT
    obtain ⟨ψ1, hψ1, ⟨lo, hi, hV⟩, ⟨qs, hq⟩, ηb, hηm, hη01, hocc⟩ :=
      hlimit d (arwModel d lam) (A : ℝ) M hA s hRt hR1 hstab
    obtain ⟨ψ2, hψ2, U, hU, hUc, hU0M, hUz⟩ :=
      hcompact d (by omega) (arwModel d lam) (A : ℝ) M p hA hM p.2 s hbasic ψ1 hψ1
    set χ : ℕ → ℕ := fun k => ψ1 (ψ2 k) with hχdef
    have hχ : StrictMono χ := hψ1.comp hψ2
    set s' : Seq (arwModel d lam) := ⟨fun k => s.R (χ k), fun k => s.ν0 (χ k),
      fun k => s.ω (χ k), fun k => s.t (χ k)⟩ with hs'
    have hV' : FacesTo (fun k => (s'.t k).V) s'.R lo hi := facesTo_comp hV hψ2
    have hq' : ((∀ k, (s'.t k).S = ∅) ∧ qs = 0) ∨
        ∃ lo' hi' : Fin d → EReal, FacesTo (fun k => ↑(s'.t k).S) s'.R lo' hi' ∧
          qs = (limitBox lo' hi').indicator fun _ => 2 := by
      rcases hq with ⟨he, h⟩ | ⟨lo', hi', hf, h⟩
      · exact Or.inl ⟨fun k => he (ψ2 k), h⟩
      · exact Or.inr ⟨lo', hi', facesTo_comp hf hψ2, h⟩
    have hocc' : ∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ →
        tsupport φ ⊆ openCube d A → Tendsto (fun k =>
          (∑ y ∈ nbox (0 : Site d) ⌈(A : ℝ) * s'.R k⌉₊,
            (if (s'.t k).η y then (1 : ℝ) else 0) * φ (scaled (s'.R k) y)) / (s'.R k : ℝ) ^ d)
          atTop (𝓝 (∫ x, ηb x * φ x)) :=
      fun φ h1 h2 h3 => (hocc φ h1 h2 h3).comp hψ2.tendsto_atTop
    obtain ⟨hzero, _, _, heq⟩ := hD C6 s' (basic_comp s hbasic hχ)
      (fun n hn lev hlev φ hφ δ hδ => hχ.tendsto_atTop.eventually (h3 n hn lev hlev φ hφ δ hδ))
      (fun n hn lev hlev h hh => hχ.tendsto_atTop.eventually (h4 n hn lev hlev h hh))
      (fun b γ hb hγ => (h5 b γ hb hγ).mono fun _ hj => hχ.tendsto_atTop.eventually hj)
      U hU hUc lo hi hV' qs hq' ηb hηm hη01 hocc'
    have hbox : IsOpen (limitBox (d := d) lo hi) ∧ ∀ lo' hi' : Fin d → EReal,
        MeasurableSet (limitBox (d := d) lo' hi') := by
      have ho : ∀ lo' hi' : Fin d → EReal, IsOpen (limitBox (d := d) lo' hi') := by
        intro lo' hi'
        have e : limitBox (d := d) lo' hi' = ⋂ i, (fun x : E d => ((x i : ℝ) : EReal)) ⁻¹'
            Set.Ioo (lo' i) (hi' i) := by
          ext x
          simp [limitBox]
        rw [e]
        refine isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ?_
        exact continuous_coe_real_ereal.comp (by fun_prop)
      exact ⟨ho lo hi, fun lo' hi' => (ho lo' hi').measurableSet⟩
    have hcube : IsOpen (openCube d A) := by
      have e : openCube d (A : ℝ) = ⋂ i, (fun x : E d => |x i|) ⁻¹' Set.Iio (A : ℝ) := by
        ext x
        simp [openCube]
      rw [e]
      exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (by fun_prop)
    have hqs : Measurable qs ∧ ∀ x, qs x ∈ Set.Icc (0 : ℝ) 2 := by
      rcases hq with ⟨_, rfl⟩ | ⟨lo', hi', _, rfl⟩
      · exact ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_two⟩⟩
      · refine ⟨measurable_const.indicator (hbox.2 lo' hi'), fun x => ?_⟩
        by_cases hx : x ∈ limitBox lo' hi' <;> simp [hx]
    have h00 : (0 : E d) ∈ openCube d A := fun i => by simpa using hA
    have hU0 : 0 < U 0 := by
      have h1 : (1 : ℝ) ≤ U 0 := by
        refine ge_of_tendsto' (hU.tendsto_at h00) fun k => ?_
        have hk : 1 ≤ s.R (χ k) := hR1 _
        have hz : scaled (s.R (χ k)) (0 : Site d) = 0 := by
          ext i
          simp [scaled]
        have hi0 := (hinterp d (fun z => ((s.t (χ k)).u z : ℝ)) (s.R (χ k)) hk).2.1 0
        rw [hz] at hi0
        show (1 : ℝ) ≤ interp (fun z => ((s.t (χ k)).u z : ℝ)) (s.R (χ k)) 0
          / (s.R (χ k) : ℝ) ^ 2
        have hpos : (0 : ℝ) < (s.R (χ k) : ℝ) ^ 2 := by
          have : (0 : ℝ) < s.R (χ k) := by exact_mod_cast hk
          positivity
        rw [hi0, le_div_iff₀ hpos, one_mul]
        exact h0 (χ k)
      linarith
    have hfin := hmax d (by omega) (A : ℝ) M p ρ hA hAM (openCube d A ∩ limitBox lo hi)
      (hcube.inter hbox.1) Set.inter_subset_left U hUc hU0M hzero qs hqs.1 hqs.2 heq hU0
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · refine hfin.1 hlt ?_
      have hS : ∀ k, (s.t k).S = ∅ := fun k =>
        (hbad k).elim (fun h => h.2) fun h => absurd h.1 (not_lt.2 hlt.le)
      rcases hq with ⟨_, h⟩ | ⟨lo', hi', hf, _⟩
      · exact h
      · exact absurd hf (not_facesTo_empty _ (fun k => by show ((s.t (ψ1 k)).S : Set (Site d)) = ∅; rw [hS (ψ1 k), Finset.coe_empty]) _ _ _)
    · refine hfin.2 hgt (Set.inter_eq_left.2 ?_)
      refine hcover d A (fun k => (s'.t k).V) s'.R lo hi (hRt.comp hχ.tendsto_atTop) hV' fun k => ?_
      exact (hbad (χ k)).elim (fun h => absurd h.1 (not_lt.2 hgt.le)) fun h => h.2
  obtain ⟨c, hc, C, hC⟩ := hsmall
  refine ⟨c, hc, C, fun R hR => ?_⟩
  obtain ⟨hm, hl⟩ := hmeas d (by omega) lam hlam M hM A R hA2 hR p ρ
  refine ⟨growEvent d lam M A R p ρ, hm, hl, hC R hR, fun w hw t hst h0 => ⟨?_, ?_⟩⟩
  · intro hlt hS
    exact hw ⟨t, hst, h0, Or.inl ⟨hlt, hS⟩⟩
  · intro hgt hV
    exact hw ⟨t, hst, h0, Or.inr ⟨hgt, hV⟩⟩

end ArwPoint
