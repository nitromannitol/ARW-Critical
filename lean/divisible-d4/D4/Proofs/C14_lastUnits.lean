-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
C14 (l.1012-1016): the last `L` units of variance have the law of `Ψ^L` and are
independent of the earlier fields.  Both families are Gaussian, so only the
covariances are compared.
-/
import D4.Proofs.C11_replacedVariance

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Two real Gaussian processes with mean zero and the same second moments have the same law. -/
private theorem C14_lastUnits_law {T Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : T → Ω → ℝ) (Y : T → Ω' → ℝ) (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (mX : ∀ t, Measurable (X t)) (mY : ∀ t, Measurable (Y t))
    (cX : ∀ t, ∫ ω, X t ω ∂P = 0) (cY : ∀ t, ∫ ω, Y t ω ∂P' = 0)
    (cov : ∀ s t, ∫ ω, X s ω * X t ω ∂P = ∫ ω, Y s ω * Y t ω ∂P') :
    IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P P' := by
  classical
  have hmX : Measurable fun ω t => X t ω := measurable_pi_iff.2 mX
  have hmY : Measurable fun ω t => Y t ω := measurable_pi_iff.2 mY
  refine ⟨hmX.aemeasurable, hmY.aemeasurable, ?_⟩
  have hfd : ∀ I : Finset T, P.map (fun ω => I.restrict (X · ω)) =
      P'.map (fun ω => I.restrict (Y · ω)) := by
    intro I
    have gX := hX.hasGaussianLaw I
    have gY := hY.hasGaussianLaw I
    have := gX.isGaussian_map
    have := gY.isGaussian_map
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
    set c : I → ℝ := fun i => L (Pi.single i 1) with hc
    have hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : Pi.single i (v i) = v i • (Pi.single i 1 : I → ℝ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    have key : ∀ {W : Type} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q]
        (Z : T → W → ℝ), IsGaussianProcess Z Q → (∀ t, Measurable (Z t)) →
        (∀ t, ∫ ω, Z t ω ∂Q = 0) →
        (Q.map fun ω => I.restrict (Z · ω))[L] = 0 ∧
        Var[L; Q.map fun ω => I.restrict (Z · ω)] =
          ∑ i : I, ∑ j : I, c i * c j * ∫ ω, Z i ω * Z j ω ∂Q := by
      intro W _ Q _ Z hZ mZ cZ
      have hm : Measurable fun ω => I.restrict (Z · ω) :=
        measurable_pi_iff.2 fun i => mZ i
      have h2 : ∀ i : I, MemLp (fun ω => c i * Z i ω) 2 Q := fun i =>
        (hZ.hasGaussianLaw_eval i.1).memLp_two.const_mul _
      have hLZ : (fun ω => L (I.restrict (Z · ω))) = fun ω => ∑ i : I, c i * Z i ω := by
        funext ω
        rw [hL]
        rfl
      constructor
      · rw [integral_map hm.aemeasurable L.continuous.aestronglyMeasurable, hLZ,
          integral_finsetSum _ fun i _ => (h2 i).integrable one_le_two]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_const_mul, cZ, mul_zero]
      · rw [variance_map L.continuous.aemeasurable hm.aemeasurable]
        change Var[fun ω => L (I.restrict (Z · ω)); Q] = _
        rw [hLZ, variance_fun_sum' fun i _ => h2 i]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [covariance_const_mul_left, covariance_const_mul_right, covariance_eq_sub
          (hZ.hasGaussianLaw_eval i.1).memLp_two (hZ.hasGaussianLaw_eval j.1).memLp_two,
          cZ, zero_mul, sub_zero, mul_assoc]
        rfl
    obtain ⟨m1, v1⟩ := key P X hX mX cX
    obtain ⟨m2, v2⟩ := key P' Y hY mY cY
    have e : Var[L; P.map fun ω => I.restrict (X · ω)] =
        Var[L; P'.map fun ω => I.restrict (Y · ω)] := by
      rw [v1, v2]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [cov]
    rw [e]
    simp only [integral_complex_ofReal, m1, m2]
  have hX' := isProjectiveLimit_map (X := X) (P := P) hmX.aemeasurable
  have hY' := isProjectiveLimit_map (X := Y) (P := P') hmY.aemeasurable
  rw [show (fun I : Finset T => P.map (fun ω => I.restrict (X · ω))) =
    fun I : Finset T => P'.map (fun ω => I.restrict (Y · ω)) from funext hfd] at hX'
  exact hX'.unique hY'

theorem C14_lastUnits_holds (h8 : S08_variance) : C14_lastUnits := by
  intro χ hχ N L hN hL hLn Ω _ P _ h Fl hI Ω' _ P' _ Ψ Fl' hI' n last
  obtain ⟨_, hmono, hV0, _, _, htau, _⟩ := h8 χ hχ
  obtain ⟨hT0, hVT⟩ := htau L hL.le
  have hn : n = Vsc χ N := rfl
  have hn0 : 0 ≤ n - L := by rw [hn]; linarith
  have hTN : tau χ L ≤ N := csInf_le ⟨0, fun t ht => ht.1⟩ ⟨hN.le, hLn⟩
  have hmem : ∀ s x, MemLp (h s x) 2 P := fun s x =>
    (hI.gaussian.hasGaussianLaw_eval (Sum.inl (s, x))).memLp_two
  have hprod : ∀ s s' x y, Integrable (fun ω => h s x ω * h s' y ω) P := fun s s' x y =>
    (hmem s x).integrable_mul (hmem s' y)
  have hin : ∀ p : Set.Icc (0 : ℝ) L, n - L + p.1 ∈ Set.Icc 0 (Vsc χ N) := fun p =>
    ⟨add_nonneg hn0 p.2.1, by rw [← hn]; linarith [p.2.2]⟩
  have hbase : n - L ∈ Set.Icc 0 (Vsc χ N) := ⟨hn0, by rw [← hn]; linarith⟩
  set X : Set.Icc (0 : ℝ) L × Z4 → Ω → ℝ := fun p ω =>
    h (n - L + p.1) p.2 ω - h (n - L) p.2 ω with hXdef
  set Y : Set.Icc (0 : ℝ) (n - L) × Z4 → Ω → ℝ := fun q ω => h q.1 q.2 ω with hYdef
  have mX : ∀ p, Measurable (X p) := fun p => (hI.measurable_h _ _).sub (hI.measurable_h _ _)
  have cX : ∀ p, ∫ ω, X p ω ∂P = 0 := by
    intro p
    rw [hXdef]
    dsimp only
    rw [integral_sub ((hmem _ _).integrable one_le_two) ((hmem _ _).integrable one_le_two),
      hI.centred_h, hI.centred_h, sub_zero]
  have hXY : IsGaussianProcess (Sum.elim X Y) P := by
    classical
    refine hI.gaussian.of_isGaussianProcess fun s => ?_
    rcases s with p | q
    · refine ⟨{Sum.inl (n - L + p.1, p.2), Sum.inl (n - L, p.2)},
        (ContinuousLinearMap.proj ⟨Sum.inl (n - L + p.1, p.2), by simp⟩) -
          (ContinuousLinearMap.proj ⟨Sum.inl (n - L, p.2), by simp⟩), fun ω => rfl⟩
    · exact ⟨{Sum.inl (q.1.1, q.2)},
        ContinuousLinearMap.proj ⟨Sum.inl (q.1.1, q.2), by simp⟩, fun ω => rfl⟩
  have hX : IsGaussianProcess X P := hXY.comp_right Sum.inl
  have hΨ : IsGaussianProcess (fun (p : Set.Icc (0 : ℝ) L × Z4) ω => Ψ p.1 p.2 ω) P' :=
    hI'.gaussian.comp_right fun p : Set.Icc (0 : ℝ) L × Z4 => Sum.inl (p.1.1, p.2)
  -- the four second moments
  have hsplit : ∀ (s s' r r' : ℝ) (x y : Z4),
      ∫ ω, (h s x ω - h r x ω) * (h s' y ω - h r' y ω) ∂P =
      ((∫ ω, h s x ω * h s' y ω ∂P) - ∫ ω, h s x ω * h r' y ω ∂P) -
        ((∫ ω, h r x ω * h s' y ω ∂P) - ∫ ω, h r x ω * h r' y ω ∂P) := by
    intro s s' r r' x y
    have e : (fun ω => (h s x ω - h r x ω) * (h s' y ω - h r' y ω)) = fun ω =>
        (h s x ω * h s' y ω - h s x ω * h r' y ω) -
          (h r x ω * h s' y ω - h r x ω * h r' y ω) := by
      funext ω
      ring
    rw [e, integral_sub, integral_sub (hprod _ _ _ _) (hprod _ _ _ _),
      integral_sub (hprod _ _ _ _) (hprod _ _ _ _)]
    · exact (hprod _ _ _ _).sub (hprod _ _ _ _)
    · exact (hprod _ _ _ _).sub (hprod _ _ _ _)
  refine ⟨?_, ?_⟩
  · refine C14_lastUnits_law P P' X (fun p ω => Ψ p.1 p.2 ω) hX hΨ mX
      (fun p => hI'.measurable_h _ _) cX (fun p => hI'.centred_h _ _) fun p p' => ?_
    obtain ⟨⟨s, hs⟩, x⟩ := p
    obtain ⟨⟨s', hs'⟩, y⟩ := p'
    have hm0 : 0 ≤ min s s' := le_min hs.1 hs'.1
    have hmL : min s s' ≤ L := (min_le_left _ _).trans hs.2
    have hsV : s ∈ Set.Icc 0 (Vsc χ (tau χ L)) := by rw [hVT]; exact hs
    have hsV' : s' ∈ Set.Icc 0 (Vsc χ (tau χ L)) := by rw [hVT]; exact hs'
    change ∫ ω, (h (n - L + s) x ω - h (n - L) x ω) * (h (n - L + s') y ω - h (n - L) y ω) ∂P =
      ∫ ω, Ψ s x ω * Ψ s' y ω ∂P'
    rw [hI'.cov_h s hsV s' hsV' x y]
    have h1 : n - L + s ∈ Set.Icc 0 (Vsc χ N) := hin ⟨s, hs⟩
    have h2 : n - L + s' ∈ Set.Icc 0 (Vsc χ N) := hin ⟨s', hs'⟩
    rw [hsplit, hI.cov_h _ h1 _ h2, hI.cov_h _ h1 _ hbase, hI.cov_h _ hbase _ h2,
      hI.cov_h _ hbase _ hbase]
    have m1 : min (n - L + s) (n - L) = n - L := min_eq_right (by linarith [hs.1])
    have m2 : min (n - L) (n - L + s') = n - L := min_eq_left (by linarith [hs'.1])
    have m3 : min (n - L + s) (n - L + s') = n - L + min s s' := min_add_add_left _ _ _
    have e1 : Vsc χ N - (n - L + min s s') = L - min s s' := by rw [← hn]; ring
    have e2 : Vsc χ N - (n - L) = L := by rw [← hn]; ring
    have e3 : L - min (s) (s') = Vsc χ (tau χ L) - min s s' := by rw [hVT]
    simp only [covH, m1, m2, m3, min_self, e1, e2]
    rw [← e3, sub_self, sub_zero]
    set a : ℝ := tau χ (L - min s s') with ha
    have hmn : L - min s s' ≤ L := by linarith
    obtain ⟨ha0, _⟩ := htau (L - min s s') (by linarith)
    have haT : a ≤ tau χ L :=
      csInf_le_csInf ⟨0, fun t ht => ht.1⟩ ⟨N, hN.le, hLn⟩
        fun t ht => ⟨ht.1, hmn.trans ht.2⟩
    have hu : ∫ t in Set.Ioc a N, Klat χ t (x - y) / t =
        (∫ t in Set.Ioc a (tau χ L), Klat χ t (x - y) / t) +
          ∫ t in Set.Ioc (tau χ L) N, Klat χ t (x - y) / t := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc haT hTN]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (C11_replacedVariance_integrable χ hχ h8 (x - y) a (tau χ L) ha0)
        (C11_replacedVariance_integrable χ hχ h8 (x - y) (tau χ L) N hT0)
    rw [hu]
    ring
  · refine hXY.indepFun_of_covariance_eq_zero (fun p => (mX p).aemeasurable)
      (fun q => (hI.measurable_h _ _).aemeasurable) fun p q => ?_
    obtain ⟨⟨s, hs⟩, x⟩ := p
    obtain ⟨⟨r, hr⟩, y⟩ := q
    have h1 : n - L + s ∈ Set.Icc 0 (Vsc χ N) := hin ⟨s, hs⟩
    have h2 : r ∈ Set.Icc 0 (Vsc χ N) := ⟨hr.1, hr.2.trans hbase.2⟩
    rw [covariance_eq_sub (hX.hasGaussianLaw_eval ⟨⟨s, hs⟩, x⟩).memLp_two (hmem r y),
      cX, zero_mul, sub_zero]
    change ∫ ω, (h (n - L + s) x ω - h (n - L) x ω) * h r y ω ∂P = 0
    have e : (fun ω => (h (n - L + s) x ω - h (n - L) x ω) * h r y ω) = fun ω =>
        h (n - L + s) x ω * h r y ω - h (n - L) x ω * h r y ω := by
      funext ω
      ring
    rw [e, integral_sub (hprod _ _ _ _) (hprod _ _ _ _), hI.cov_h _ h1 _ h2,
      hI.cov_h _ hbase _ h2]
    have m1 : min (n - L + s) r = r := min_eq_right (by linarith [hs.1, hr.2])
    have m2 : min (n - L) r = r := min_eq_right hr.2
    simp only [covH, m1, m2, sub_self]

end D4
