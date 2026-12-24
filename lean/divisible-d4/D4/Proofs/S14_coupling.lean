/-
S14: couplings of the lattice fields with the two continuum fields exist along a
subsequence.  Grid data of the lattice fields are tight together with their
oscillations; an almost surely convergent representation is taken; the limit has
the law of the grid data of the continuum fields; and the fields are rebuilt from
the grid data on the new probability space.  On tests, the lattice field at the
final time is compared with the field at a fixed time `T`.
-/
import D4.Pieces.Scales
import D4.Proofs.Shared.S14_coupling_Fields
import D4.Proofs.Shared.S14_coupling_Fine

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma S14_coupling_eLp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    {c : ℝ} (hf : MemLp f 2 P) (hc : ∫ ω, f ω ^ 2 ∂P ≤ c) :
    eLpNorm f 2 P ≤ ENNReal.ofReal (√c) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Real.sqrt_eq_rpow, one_div]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hc (by norm_num)

private lemma S14_coupling_tendsto_pair {N : ℕ → ℝ} {f : ℕ → Z4 → ℝ} {g φ : E4 → ℝ} {ρ : ℝ}
    (hg : Continuous g) (hφ : Integrable φ) (hsupp : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ)
    (u : TendstoUniformlyOn (fun k z => f k (cell (N k) z)) g atTop (Metric.closedBall 0 ρ)) :
    Tendsto (fun k => latticePairing (N k) (f k) φ) atTop (𝓝 (∫ z, g z * φ z)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E4) ρ).exists_bound_of_continuousOn hg.continuousOn
  change Tendsto (fun k => ∫ z, f k (cell (N k) z) * φ z) atTop (𝓝 (∫ z, g z * φ z))
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (M + 1) * |φ z|)
    (Eventually.of_forall fun k => ?_) ?_ (hφ.abs.const_mul _) (ae_of_all _ fun z => ?_)
  · have mc : Measurable fun z : E4 => cell (N k) z :=
      Measurable.of_eval fun i => (measurable_const.mul
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin 4 → ℝ)))).floor
    exact ((measurable_of_countable (f k)).comp mc).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 u 1 one_pos] with k hk
    refine ae_of_all _ fun z => ?_
    rw [norm_mul, Real.norm_eq_abs (φ z)]
    rcases eq_or_ne (φ z) 0 with h0 | h0
    · simp [h0]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have zm : z ∈ Metric.closedBall (0 : E4) ρ := mem_closedBall_zero_iff.2 (hsupp z h0)
    have a := hk z zm
    rw [dist_comm, dist_eq_norm] at a
    have b := hM z zm
    have c := norm_le_norm_add_norm_sub' (f k (cell (N k) z)) (g z)
    linarith
  · rcases eq_or_ne (φ z) 0 with h0 | h0
    · simp [h0]
    exact (u.tendsto_at (mem_closedBall_zero_iff.2 (hsupp z h0))).mul_const _

private lemma S14_coupling_measurable_latt (χ : ℝ → ℝ) (N : ℝ) :
    Measurable fun y : S14_coupling_I → ℝ =>
      ((fun p : ℝ × Z4 => S14_coupling_h χ N y p.1 p.2), fun x => S14_coupling_Fl N y x) := by
  have a : Measurable fun y : S14_coupling_I → ℝ =>
      fun p : ℝ × Z4 => S14_coupling_h χ N y p.1 p.2 :=
    Measurable.of_eval fun p : ℝ × Z4 => S14_coupling_measurable_h χ N p.1 p.2
  have b : Measurable fun y : S14_coupling_I → ℝ => fun x : Z4 => S14_coupling_Fl N y x :=
    Measurable.of_eval fun x : Z4 => S14_coupling_measurable_Fl N x
  exact a.prodMk b

private lemma S14_coupling_measurable_cont :
    Measurable fun y : S14_coupling_I → ℝ =>
      ((fun p : ℝ≥0 × E4 => S14_coupling_X y p.1 p.2), fun x => S14_coupling_F y x) := by
  have a : Measurable fun y : S14_coupling_I → ℝ =>
      fun p : ℝ≥0 × E4 => S14_coupling_X y p.1 p.2 :=
    Measurable.of_eval fun p : ℝ≥0 × E4 => S14_coupling_measurable_X p.1 p.2
  have b : Measurable fun y : S14_coupling_I → ℝ => fun x : E4 => S14_coupling_F y x :=
    Measurable.of_eval fun x : E4 => S14_coupling_measurable_F x
  exact a.prodMk b

private lemma S14_coupling_cont_space (y : S14_coupling_I → ℝ) (l : ℝ≥0) :
    Continuous fun x : E4 => S14_coupling_X y l x := by
  have c : Continuous ((fun p : ℝ≥0 × E4 => S14_coupling_X y p.1 p.2) ∘ Prod.mk l) :=
    (S14_coupling_cont_X y).comp (Continuous.prodMk_right l)
  exact c

theorem S14_coupling_holds (h1 : S02_range) (h2 : S03_origin) (h3 : S06_scalebounds)
    (h4 : S07_kappa) (h5 : S08_variance) (h6 : S09_latticeInput) (h7 : S10_input)
    (h8 : S11_scaleLimit) : S14_coupling := by
  intro χ hχ Nk hN one
  obtain ⟨B, C, K⟩ := S14_coupling_facts h2 h3 h4 h5 χ hχ
  have Dne : ∀ k, Nonempty (S14_coupling_D χ (Nk k)) := by
    intro k
    obtain ⟨Ω, m, P, prob, h, Fl, H⟩ := h6 χ hχ (Nk k) (one k)
    exact ⟨⟨Ω, m, P, prob, h, Fl, H⟩⟩
  let D : ∀ k, S14_coupling_D χ (Nk k) := fun k => Classical.choice (Dne k)
  obtain ⟨s, smono, μ, hμ, Ω, mΩ, P, hP, Y, Y0, Ym, Y0m, Ylaw, Y0law, Yae⟩ :=
    S14_coupling_extract K one D
  obtain ⟨Ω', mΩ', P', hP', X', F', H'⟩ := h7 χ hχ
  set N : ℕ → ℝ := fun k => Nk (s k) with hNdef
  have N1 : ∀ k, 1 ≤ N k := fun k => one _
  have Npos : ∀ k, 0 < N k := fun k => one_pos.trans_le (N1 k)
  have Ninf : Tendsto N atTop atTop := hN.comp smono.tendsto_atTop
  have law := S14_coupling_law_eq K (Nk := N) N1 Ninf (fun k => D (s k)) Ym Y0m Ylaw Yae H'
  set h : ℕ → ℝ → Z4 → Ω → ℝ := fun k s x ω => S14_coupling_h χ (N k) (Y k ω).1 s x with hh
  set Fl : ℕ → Z4 → Ω → ℝ := fun k x ω => S14_coupling_Fl (N k) (Y k ω).1 x with hFl
  set X : ℝ≥0 → E4 → Ω → ℝ := fun l x ω => S14_coupling_X (Y0 ω).1 l x with hX
  set F : E4 → Ω → ℝ := fun x ω => S14_coupling_F (Y0 ω).1 x with hF
  have Y1m : ∀ k, Measurable fun ω => (Y k ω).1 := fun k => measurable_fst.comp (Ym k)
  have Y01m : Measurable fun ω => (Y0 ω).1 := measurable_fst.comp Y0m
  -- the laws of the grid data
  have Y1law : ∀ k, P.map (fun ω => (Y k ω).1)
      = (D (s k)).P.map (S14_coupling_Z (N k) (D (s k)).h (D (s k)).Fl) := by
    intro k
    have a := congrArg (Measure.map Prod.fst) (Ylaw k)
    rw [Measure.map_map measurable_fst (Ym k)] at a
    refine a.trans ?_
    change ((D (s k)).P.map (S14_coupling_Phi (N k) (D (s k)).h (D (s k)).Fl)).map Prod.fst = _
    rw [Measure.map_map measurable_fst (S14_coupling_measurable_Phi (D (s k)).H)]
    rfl
  have reb : ∀ k (ω' : (D (s k)).Ω), _ := fun k ω' =>
    S14_coupling_lrebuild (χ := χ) (Npos k) (h := (D (s k)).h) (Fl := (D (s k)).Fl) ω'
      (fun x => (D (s k)).H.continuous x ω') (fun s' x => (D (s k)).H.clamp s' x ω')
      ((D (s k)).H.F_zero ω')
  have lattice : ∀ k, IsLatticeInput χ (N k) P (h k) (Fl k) := by
    intro k
    obtain ⟨Ψ, Ψm, Ψdef⟩ : ∃ Ψ : (S14_coupling_I → ℝ) → (ℝ × Z4 → ℝ) × (Z4 → ℝ),
        Measurable Ψ ∧ ∀ y, Ψ y = ((fun p : ℝ × Z4 => S14_coupling_h χ (N k) y p.1 p.2),
          fun x => S14_coupling_Fl (N k) y x) :=
      ⟨_, S14_coupling_measurable_latt χ (N k), fun _ => rfl⟩
    have Zm := S14_coupling_measurable_Z (D (s k)).H
    have e : (fun ω' => ((fun p : ℝ × Z4 => (D (s k)).h p.1 p.2 ω'),
        fun x => (D (s k)).Fl x ω'))
        = Ψ ∘ S14_coupling_Z (N k) (D (s k)).h (D (s k)).Fl := by
      funext ω'
      rw [Function.comp_apply, Ψdef]
      exact Prod.ext (funext fun p => ((reb k ω').2.1 p.1 p.2).symm)
        (funext fun x => ((reb k ω').2.2 x).symm)
    have e' : (fun ω => ((fun p : ℝ × Z4 => h k p.1 p.2 ω), fun x => Fl k x ω))
        = Ψ ∘ fun ω => (Y k ω).1 := funext fun ω => (Ψdef _).symm
    have id : IdentDistrib (fun ω => ((fun p : ℝ × Z4 => h k p.1 p.2 ω), fun x => Fl k x ω))
        (fun ω' => ((fun p : ℝ × Z4 => (D (s k)).h p.1 p.2 ω'), fun x => (D (s k)).Fl x ω'))
        P (D (s k)).P := by
      rw [e', e]
      refine ⟨(Ψm.comp (Y1m k)).aemeasurable, (Ψm.comp Zm).aemeasurable, ?_⟩
      rw [← Measure.map_map Ψm (Y1m k), ← Measure.map_map Ψm Zm, Y1law k]
    refine S14_coupling_transfer_lattice (D (s k)).H id
      (fun s' x => (S14_coupling_measurable_h χ (N k) s' x).comp (Y1m k))
      (fun x => (S14_coupling_measurable_Fl (N k) x).comp (Y1m k))
      (fun x ω => S14_coupling_cont_h χ (N k) _ x)
      (fun s' x ω => S14_coupling_clamp_h χ (N k) _ s' x)
      (fun ω => S14_coupling_Fl_zero (N k) _)
  have Zcm := S14_coupling_measurable_Zc H'
  have reb' : ∀ ω' : Ω', _ := fun ω' =>
    S14_coupling_rebuild (X := X') (F := F') ω' (H'.scale.continuous ω')
      (H'.pinned.continuous ω') (H'.pinned.at_zero ω')
  have input : IsInput χ P X F := by
    obtain ⟨Ψ, Ψm, Ψdef⟩ : ∃ Ψ : (S14_coupling_I → ℝ) → (ℝ≥0 × E4 → ℝ) × (E4 → ℝ),
        Measurable Ψ ∧ ∀ y, Ψ y = ((fun p : ℝ≥0 × E4 => S14_coupling_X y p.1 p.2),
          fun x => S14_coupling_F y x) :=
      ⟨_, S14_coupling_measurable_cont, fun _ => rfl⟩
    have e : (fun ω' => ((fun p : ℝ≥0 × E4 => X' p.1 p.2 ω'), fun x => F' x ω'))
        = Ψ ∘ S14_coupling_Zc X' F' := by
      funext ω'
      rw [Function.comp_apply, Ψdef]
      exact Prod.ext (funext fun p => ((reb' ω').2.1 p.1 p.2).symm)
        (funext fun x => ((reb' ω').2.2 x).symm)
    have e' : (fun ω => ((fun p : ℝ≥0 × E4 => X p.1 p.2 ω), fun x => F x ω))
        = Ψ ∘ fun ω => (Y0 ω).1 := funext fun ω => (Ψdef _).symm
    have id : IdentDistrib (fun ω => ((fun p : ℝ≥0 × E4 => X p.1 p.2 ω), fun x => F x ω))
        (fun ω' => ((fun p : ℝ≥0 × E4 => X' p.1 p.2 ω'), fun x => F' x ω')) P P' := by
      rw [e', e]
      refine ⟨(Ψm.comp Y01m).aemeasurable, (Ψm.comp Zcm).aemeasurable, ?_⟩
      rw [← Measure.map_map Ψm Y01m, ← Measure.map_map Ψm Zcm, law]
    refine S14_coupling_transfer_input H' id
      (fun l x => (S14_coupling_measurable_X l x).comp Y01m)
      (fun x => (S14_coupling_measurable_F x).comp Y01m)
      (fun ω => S14_coupling_cont_X _) (fun ω => S14_coupling_cont_F _)
      (fun ω => S14_coupling_F_zero _)
  -- almost sure facts
  have aosc : ∀ᵐ ω ∂P, ∀ n, (Y n ω).2 = S14_coupling_oscs (Y n ω).1 := by
    refine ae_all_iff.2 fun n => ?_
    have mS : MeasurableSet {y : S14_coupling_St | y.2 = S14_coupling_oscs y.1} := by
      have e : {y : S14_coupling_St | y.2 = S14_coupling_oscs y.1}
          = ⋂ a, {y : S14_coupling_St | y.2 a = S14_coupling_oscs y.1 a} := by
        ext y
        simp [funext_iff]
      rw [e]
      exact MeasurableSet.iInter fun a => measurableSet_eq_fun
        ((measurable_pi_apply a).comp measurable_snd)
        ((measurable_pi_apply a).comp (S14_coupling_measurable_oscs.comp measurable_fst))
    refine ae_of_ae_map (p := fun y : S14_coupling_St => y.2 = S14_coupling_oscs y.1)
      (Ym n).aemeasurable ?_
    rw [Ylaw n]
    change ∀ᵐ y ∂((D (s n)).P.map (S14_coupling_Phi (N n) (D (s n)).h (D (s n)).Fl)), _
    exact (ae_map_iff (S14_coupling_measurable_Phi (D (s n)).H).aemeasurable mS).2
      (ae_of_all _ fun _ => rfl)
  have agrid : ∀ᵐ ω ∂P, ∀ n (d : Fin 5 → ℚ),
      (Y n ω).1 (false, d) = h n (d 0) (cell (N n) (S14_coupling_ptR (Fin.tail d))) ω ∧
      (Y n ω).1 (true, d) = Fl n (cell (N n) (S14_coupling_ptR (Fin.tail d))) ω := by
    refine ae_all_iff.2 fun n => ?_
    set G : Set (S14_coupling_I → ℝ) := {y | ∀ d : Fin 5 → ℚ,
      y (false, d) = S14_coupling_h χ (N n) y (d 0)
        (cell (N n) (S14_coupling_ptR (Fin.tail d))) ∧
      y (true, d) = S14_coupling_Fl (N n) y (cell (N n) (S14_coupling_ptR (Fin.tail d)))} with hG
    have mG : MeasurableSet G := by
      simp only [hG, Set.ofPred_forall, Set.ofPred_and]
      exact MeasurableSet.iInter fun d =>
        (measurableSet_eq_fun (measurable_pi_apply _) (S14_coupling_measurable_h _ _ _ _)).inter
          (measurableSet_eq_fun (measurable_pi_apply _) (S14_coupling_measurable_Fl _ _))
    have : ∀ᵐ ω ∂P, (Y n ω).1 ∈ G := by
      refine ae_of_ae_map (p := fun y => y ∈ G) (Y1m n).aemeasurable ?_
      rw [Y1law n]
      refine (ae_map_iff (S14_coupling_measurable_Z (D (s n)).H).aemeasurable mG).2
        (ae_of_all _ fun ω' d => ⟨?_, ?_⟩)
      · rw [(reb n ω').2.1]
        rfl
      · rw [(reb n ω').2.2]
        rfl
    exact this.mono fun ω hω d => hω d
  have alim : ∀ᵐ ω ∂P, ∀ d : Fin 5 → ℚ,
      X (Real.toNNReal (d 0)) (S14_coupling_ptR (Fin.tail d)) ω = (Y0 ω).1 (false, d) ∧
      F (S14_coupling_ptR (Fin.tail d)) ω = (Y0 ω).1 (true, d) := by
    set G : Set (S14_coupling_I → ℝ) := {y | ∀ d : Fin 5 → ℚ,
      S14_coupling_X y (Real.toNNReal (d 0)) (S14_coupling_ptR (Fin.tail d)) = y (false, d) ∧
      S14_coupling_F y (S14_coupling_ptR (Fin.tail d)) = y (true, d)} with hG
    have mG : MeasurableSet G := by
      simp only [hG, Set.ofPred_forall, Set.ofPred_and]
      exact MeasurableSet.iInter fun d =>
        (measurableSet_eq_fun (S14_coupling_measurable_X _ _) (measurable_pi_apply _)).inter
          (measurableSet_eq_fun (S14_coupling_measurable_F _) (measurable_pi_apply _))
    have : ∀ᵐ ω ∂P, (Y0 ω).1 ∈ G := by
      refine ae_of_ae_map (p := fun y => y ∈ G) Y01m.aemeasurable ?_
      rw [law]
      refine (ae_map_iff Zcm.aemeasurable mG).2 (ae_of_all _ fun ω' d => ⟨?_, ?_⟩)
      · rw [(reb' ω').2.1]
        rfl
      · rw [(reb' ω').2.2]
        rfl
    exact this.mono fun ω hω d => hω d
  have amod : ∀ᵐ ω ∂P, ∀ (b : Bool) (R n : ℕ), ∃ j,
      (Y0 ω).2 (b, R, j) ≤ ENNReal.ofReal (1 / (n + 1)) := by
    refine ae_of_ae_map (p := fun y : S14_coupling_St => ∀ (b : Bool) (R n : ℕ), ∃ j,
      y.2 (b, R, j) ≤ ENNReal.ofReal (1 / (n + 1))) Y0m.aemeasurable ?_
    rw [Y0law]
    exact S14_coupling_limit_osc K one hN D smono hμ
  -- locally uniform convergence
  have unif : ∀ᵐ ω ∂P,
      (∀ S R : ℝ, TendstoUniformlyOn
        (fun k (p : ℝ × E4) => h k p.1 (cell (N k) p.2) ω) (fun p => X p.1.toNNReal p.2 ω)
        atTop (Set.Icc 0 S ×ˢ Metric.closedBall 0 R)) ∧
      ∀ R : ℝ, TendstoUniformlyOn (fun k x => Fl k (cell (N k) x) ω)
        (fun x => F x ω) atTop (Metric.closedBall 0 R) := by
    filter_upwards [Yae, aosc, agrid, alim, amod] with ω ye ho hg hl hm
    have y1 : Tendsto (fun n => (Y n ω).1) atTop (𝓝 (Y0 ω).1) :=
      (continuous_fst.tendsto (Y0 ω)).comp ye
    have y2 : Tendsto (fun n => (Y n ω).2) atTop (𝓝 (Y0 ω).2) :=
      (continuous_snd.tendsto (Y0 ω)).comp ye
    have U : ∀ b : Bool, ∀ (R : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ d : Fin 5 → ℚ,
        (∀ i, |(d i : ℝ)| ≤ R) → |(Y n ω).1 (b, d) - (Y0 ω).1 (b, d)| ≤ ε := by
      intro b
      refine (S14_coupling_unif (f := fun n d => (Y n ω).1 (b, d))
        (g := fun d => (Y0 ω).1 (b, d)) (w := fun R j => (Y0 ω).2 (b, R, j))
        (fun d => tendsto_pi_nhds.1 y1 (b, d)) (fun R j => ?_) (hm b)).2
      refine (tendsto_pi_nhds.1 y2 (b, R, j)).congr fun n => ?_
      rw [ho n]
      rfl
    refine S14_coupling_det (N := N) Npos (h := fun k s x => h k s x ω)
      (fun n x => S14_coupling_cont_h χ (N n) _ x) (Fl := fun k x => Fl k x ω)
      (X := fun l x => X l x ω) (S14_coupling_cont_X _) (F := fun x => F x ω)
      (S14_coupling_cont_F _) (fun R ε hε => ?_) (fun R ε hε => ?_)
    · filter_upwards [U false R ε hε] with n hn d hd
      rw [← (hg n d).1, (hl d).1]
      exact hn d hd
    · filter_upwards [U true R ε hε] with n hn d hd
      rw [← (hg n d).2, (hl d).2]
      exact hn d hd
  obtain ⟨Xlim, SL⟩ := h8 χ hχ Ω P X F input
  refine ⟨s, smono, Ω, mΩ, P, hP, h, Fl, X, F, Xlim, ?_⟩
  refine
    { large := Ninf
      one_le := N1
      lattice := lattice
      input := input
      scaleLimit := SL
      coarse := unif.mono fun _ u => u.1
      pinned := unif.mono fun _ u => u.2
      fine := fun φ hφ => ?_ }
  -- tests
  have φc : Continuous φ := hφ.1.continuous
  have φi : Integrable φ := φc.integrable_of_hasCompactSupport hφ.2.1
  obtain ⟨ρ, hρ⟩ := hφ.2.1.isBounded.subset_closedBall (0 : E4)
  have supp : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ := fun z hz =>
    mem_closedBall_zero_iff.1 (hρ (subset_tsupport φ hz))
  obtain ⟨M, hM⟩ := φc.bounded_above_of_compact_support hφ.2.1
  have hMa : ∀ z, |φ z| ≤ M := fun z => by simpa [Real.norm_eq_abs] using hM z
  obtain ⟨a, b, a0, b0, tail⟩ := S14_coupling_tailpair K h1 h2 hχ φi supp hMa
  set V : ℕ → ℝ := fun k => Vsc χ (N k) with hV
  have Vinf : Tendsto V atTop atTop := by
    have low : ∀ k, Real.log (N k) + (cstar χ - C) ≤ V k := by
      intro k
      have c := (abs_le.1 (K.Vlog (N k) (N1 k))).1
      have d : C / N k ^ 2 ≤ C := by
        rw [div_le_iff₀ (pow_pos (Npos k) 2)]
        exact le_mul_of_one_le_right K.C0 (one_le_pow₀ (N1 k))
      linarith
    exact tendsto_atTop_mono low
      (tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp Ninf))
  set pair : ℕ → ℝ → Ω → ℝ := fun k T ω => latticePairing (N k) (fun x => h k T x ω) φ with hpair
  set IT : ℝ → Ω → ℝ := fun T ω => ∫ x, X T.toNNReal x ω * φ x with hIT
  have pm : ∀ k T, AEStronglyMeasurable (pair k T) P := by
    intro k T
    have e : pair k T = fun ω => ∑ x ∈ S14_coupling_sites (N k) ρ,
        S14_coupling_w (N k) φ x * h k T x ω :=
      funext fun ω => S14_coupling_pair_sum (Npos k) φi supp _
    rw [e]
    exact (Finset.measurable_sum _ fun x _ =>
      ((lattice k).measurable_h T x).const_mul _).aestronglyMeasurable
  have lim : ∀ T : ℝ, 0 ≤ T → ∀ᵐ ω ∂P, Tendsto (fun k => pair k T ω) atTop (𝓝 (IT T ω)) := by
    intro T T0
    filter_upwards [unif] with ω u
    have uT : TendstoUniformlyOn (fun k z => h k T (cell (N k) z) ω)
        (fun z => X T.toNNReal z ω) atTop (Metric.closedBall 0 ρ) := by
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (u.1 T ρ) ε hε] with k hk z hz
      exact hk (T, z) ⟨⟨T0, le_rfl⟩, hz⟩
    have gc : Continuous fun z => X T.toNNReal z ω :=
      S14_coupling_cont_space (Y0 ω).1 T.toNNReal
    exact S14_coupling_tendsto_pair (N := N) (f := fun k x => h k T x ω)
      (g := fun z => X T.toNNReal z ω) (φ := φ) (ρ := ρ) gc φi supp uT
  have mid : ∀ T : ℝ, 0 ≤ T →
      Tendsto (fun k => eLpNorm (fun ω => pair k T ω - IT T ω) 2 P) atTop (𝓝 0) := by
    intro T T0
    refine S14_coupling_L2 (M := (T * (∫ z, |φ z|) ^ 2) ^ 6 * S14_coupling_m12)
      (fun k => pm k T) ?_ (lim T T0)
    filter_upwards [Vinf.eventually_ge_atTop T] with k hk
    exact S14_coupling_pairmom K φi supp (N1 k) T0 hk (lattice k)
  change Tendsto (fun k => eLpNorm (fun ω => pair k (V k) ω - Xlim φ ω) 2 P) atTop (𝓝 0)
  refine ENNReal.tendsto_nhds_zero.2 fun ε εpos => ?_
  obtain ⟨e, -, epos, eε⟩ := ENNReal.lt_iff_exists_real_btwn.1 εpos
  have e0 : 0 < e := ENNReal.ofReal_pos.1 epos
  set δ : ℝ := e / 3 with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨xm, xl⟩ := SL φ hφ
  have far : ∀ᶠ T : ℝ in atTop, b * Real.exp (-(4 * T)) < δ ^ 2 / 2 ∧
      eLpNorm (fun ω => IT T ω - Xlim φ ω) 2 P < ENNReal.ofReal δ ∧ 0 ≤ T := by
    have t1 : Tendsto (fun T : ℝ => b * Real.exp (-(4 * T))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (show (0 : ℝ) < 4 by norm_num))).const_mul b
      rw [mul_zero] at this
      exact this
    have t2 := (xl.comp tendsto_real_toNNReal_atTop).eventually
      (eventually_lt_nhds (ENNReal.ofReal_pos.2 δ0))
    exact (t1.eventually (eventually_lt_nhds (by positivity))).and
      (t2.and (eventually_ge_atTop 0))
  obtain ⟨T, Tb, TI, T0⟩ := far.exists
  have near : ∀ᶠ k in atTop, a / N k ^ 4 < δ ^ 2 / 2 := by
    have : Tendsto (fun k => a / N k ^ 4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp Ninf)
    exact this.eventually (eventually_lt_nhds (by positivity))
  filter_upwards [near, Vinf.eventually_ge_atTop T,
    (mid T T0).eventually (eventually_lt_nhds (ENNReal.ofReal_pos.2 δ0))] with k ka kV km
  have tk := tail (N k) (N1 k) T T0 kV Ω P (h k) (Fl k) (lattice k)
  have first : eLpNorm (fun ω => pair k (V k) ω - pair k T ω) 2 P ≤ ENNReal.ofReal δ := by
    refine (S14_coupling_eLp_le tk.1 tk.2).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (Real.sqrt_le_left δ0.le).2 ?_
    linarith
  have ITm : AEStronglyMeasurable (IT T) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => pm k T) (lim T T0)
  have split : (fun ω => pair k (V k) ω - Xlim φ ω)
      = (((fun ω => pair k (V k) ω - pair k T ω) + fun ω => pair k T ω - IT T ω)
        + fun ω => IT T ω - Xlim φ ω) := by
    funext ω
    simp only [Pi.add_apply]
    ring
  rw [split]
  refine (eLpNorm_add_le one_le_two).trans ?_
  refine (add_le_add_left (eLpNorm_add_le one_le_two) _).trans ?_
  refine (add_le_add (add_le_add first km.le) TI.le).trans ?_
  rw [← ENNReal.ofReal_add δ0.le δ0.le, ← ENNReal.ofReal_add (by positivity) δ0.le,
    show δ + δ + δ = e by rw [hδ]; ring]
  exact eε.le

end D4
