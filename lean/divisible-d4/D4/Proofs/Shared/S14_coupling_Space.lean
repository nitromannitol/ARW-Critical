import D4.Proofs.Shared.S14_coupling_Lim
import D4.Proofs.Shared.S14_coupling_Mod
import D4.Proofs.Shared.S14_coupling_Rec
import LatticeProb.Prob.WeakConvergenceAndTightness.SkorokhodRepresentation
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Tightness, the almost sure representation and the law of the limit
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {χ : 𝓢(ℝ, ℝ)} {B C : ℝ}

/-- The indices of the grid data: `false` for `h`, `true` for `F`. -/
abbrev S14_coupling_I : Type := Bool × (Fin 5 → ℚ)

/-- Grid values and their oscillations. -/
abbrev S14_coupling_St : Type := (S14_coupling_I → ℝ) × (Bool × ℕ × ℕ → ℝ≥0∞)

/-- The two lattice fields as fields in space-time. -/
def S14_coupling_field {Ω : Type} (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (b : Bool) :
    ℝ → Z4 → Ω → ℝ :=
  fun s x ω => bif b then Fl x ω else h s x ω

/-- The oscillations of grid data. -/
noncomputable def S14_coupling_oscs (y : S14_coupling_I → ℝ) : Bool × ℕ × ℕ → ℝ≥0∞ :=
  fun a => S14_coupling_osc a.2.1 a.2.2 fun d => y (a.1, d)

/-- The grid data of the lattice fields. -/
noncomputable def S14_coupling_Z {Ω : Type} (N : ℝ) (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ)
    (ω : Ω) : S14_coupling_I → ℝ :=
  fun i => S14_coupling_grid N (S14_coupling_field h Fl i.1) ω i.2

noncomputable def S14_coupling_Phi {Ω : Type} (N : ℝ) (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ)
    (ω : Ω) : S14_coupling_St :=
  (S14_coupling_Z N h Fl ω, S14_coupling_oscs (S14_coupling_Z N h Fl ω))

lemma S14_coupling_measurable_oscs : Measurable S14_coupling_oscs :=
  Measurable.of_eval fun a => (S14_coupling_measurable_osc a.2.1 a.2.2).comp
    (Measurable.of_eval fun d => measurable_pi_apply (a.1, d))

section lattice

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ} {h : ℝ → Z4 → Ω → ℝ}
  {Fl : Z4 → Ω → ℝ}

lemma S14_coupling_measurable_Z (H : IsLatticeInput χ N P h Fl) :
    Measurable (S14_coupling_Z N h Fl) := by
  refine Measurable.of_eval fun i => ?_
  obtain ⟨b, d⟩ := i
  cases b
  · exact H.measurable_h _ _
  · exact H.measurable_F _

lemma S14_coupling_measurable_Phi (H : IsLatticeInput χ N P h Fl) :
    Measurable (S14_coupling_Phi N h Fl) :=
  (S14_coupling_measurable_Z H).prodMk
    (S14_coupling_measurable_oscs.comp (S14_coupling_measurable_Z H))

/-- The second moments of the grid data are bounded uniformly in the mesh. -/
lemma S14_coupling_Zsq (K : S14_coupling_K χ B C) (i : S14_coupling_I) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ (N : ℝ), 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      MemLp (fun ω => S14_coupling_Z N h Fl ω i) 2 P ∧
        ∫ ω, S14_coupling_Z N h Fl ω i ^ 2 ∂P ≤ β := by
  have C0 := K.C0
  obtain ⟨b, d⟩ := i
  set a := S14_coupling_ptR (Fin.tail d) with ha
  cases b
  · refine ⟨|(d 0 : ℝ)|, abs_nonneg _, fun N hN Ω _ P h Fl H => ?_⟩
    have Npos : 0 < N := one_pos.trans_le hN
    refine ⟨(S14_coupling_gh H _ _).memLp_two, ?_⟩
    change ∫ ω, h (d 0) (cell N a) ω ^ 2 ∂P ≤ _
    rw [S14_coupling_sq_h K H Npos]
    exact max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))
  · refine ⟨C * (‖a‖ + 2) ^ 2, by positivity, fun N hN Ω _ P h Fl H => ?_⟩
    have Npos : 0 < N := one_pos.trans_le hN
    refine ⟨(S14_coupling_gF H _).memLp_two, ?_⟩
    change ∫ ω, Fl (cell N a) ω ^ 2 ∂P ≤ _
    rw [S14_coupling_sq_F K H hN]
    refine (S14_coupling_T_le K hN _).trans ?_
    have n1 : ‖toE (cell N a)‖ ≤ (‖a‖ + 2) * N := by
      have h1 := S14_coupling_cellnorm N a
      have h2 := norm_le_norm_add_norm_sub' (toE (cell N a)) (N • a)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos Npos] at h2
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (norm_nonneg _) n1 2
    refine (mul_le_mul_of_nonneg_left this C0).trans_eq ?_
    ring

end lattice

/-- A lattice input at the mesh `N`, with its probability space. -/
structure S14_coupling_D (χ : 𝓢(ℝ, ℝ)) (N : ℝ) where
  Ω : Type
  m : MeasurableSpace Ω
  P : @Measure Ω m
  prob : @IsProbabilityMeasure Ω m P
  h : ℝ → Z4 → Ω → ℝ
  Fl : Z4 → Ω → ℝ
  H : @IsLatticeInput Ω m χ N P h Fl

attribute [instance] S14_coupling_D.m S14_coupling_D.prob

variable {Nk : ℕ → ℝ}

/-- The law of the grid data and oscillations. -/
noncomputable def S14_coupling_nu (D : ∀ k, S14_coupling_D χ (Nk k)) (k : ℕ) :
    ProbabilityMeasure S14_coupling_St :=
  ⟨(D k).P.map (S14_coupling_Phi (Nk k) (D k).h (D k).Fl),
    inferInstance⟩

lemma S14_coupling_tight (K : S14_coupling_K χ B C) (h1 : ∀ k, 1 ≤ Nk k)
    (D : ∀ k, S14_coupling_D χ (Nk k)) :
    IsTightMeasureSet {((μ : ProbabilityMeasure S14_coupling_St) : Measure S14_coupling_St) |
      μ ∈ Set.range (S14_coupling_nu D)} := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  obtain ⟨ε', ε'pos, ε'sum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' S14_coupling_I
  choose β β0 hβ using fun i => S14_coupling_Zsq (χ := χ) K i
  set M : S14_coupling_I → ℝ := fun i => √((β i + 1) / ε' i) with hM
  have Mpos : ∀ i, 0 < M i := fun i =>
    Real.sqrt_pos.2 (div_pos (by linarith [β0 i]) (NNReal.coe_pos.2 (ε'pos i)))
  refine ⟨(Set.univ.pi fun i => Set.Icc (-M i) (M i)) ×ˢ Set.univ,
    (isCompact_univ_pi fun i => isCompact_Icc).prod isCompact_univ, ?_⟩
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  change (D k).P.map (S14_coupling_Phi (Nk k) (D k).h (D k).Fl) _ ≤ ε
  have mK : MeasurableSet (((Set.univ.pi fun i => Set.Icc (-M i) (M i)) ×ˢ Set.univ
      : Set S14_coupling_St)ᶜ) :=
    ((MeasurableSet.univ_pi fun i => measurableSet_Icc).prod MeasurableSet.univ).compl
  rw [Measure.map_apply (S14_coupling_measurable_Phi (D k).H) mK]
  have sub : (S14_coupling_Phi (Nk k) (D k).h (D k).Fl) ⁻¹'
      (((Set.univ.pi fun i => Set.Icc (-M i) (M i)) ×ˢ Set.univ : Set S14_coupling_St)ᶜ)
      ⊆ ⋃ i, {ω | M i ^ 2 ≤ S14_coupling_Z (Nk k) (D k).h (D k).Fl ω i ^ 2} := by
    intro ω hω
    by_contra hc
    refine hω ⟨fun i _ => ?_, Set.mem_univ _⟩
    have : ¬ M i ^ 2 ≤ S14_coupling_Z (Nk k) (D k).h (D k).Fl ω i ^ 2 := fun hh =>
      hc (Set.mem_iUnion.2 ⟨i, hh⟩)
    exact abs_le.1 (abs_le_of_sq_le_sq (le_of_lt (not_le.1 this)) (Mpos i).le)
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans (le_trans ?_ ε'sum.le))
  refine ENNReal.tsum_le_tsum fun i => ?_
  obtain ⟨mem, bnd⟩ := hβ i (Nk k) (h1 k) _ (D k).P _ _ (D k).H
  have cheb := mul_meas_ge_le_integral_of_nonneg (μ := (D k).P)
    (ae_of_all _ fun ω => sq_nonneg (S14_coupling_Z (Nk k) (D k).h (D k).Fl ω i))
    mem.integrable_sq (M i ^ 2)
  have M2 : M i ^ 2 = (β i + 1) / ε' i :=
    Real.sq_sqrt (div_nonneg (by linarith [β0 i]) (NNReal.coe_nonneg _))
  have e' : (0 : ℝ) < ε' i := NNReal.coe_pos.2 (ε'pos i)
  set p := (D k).P.real {ω | M i ^ 2 ≤ S14_coupling_Z (Nk k) (D k).h (D k).Fl ω i ^ 2} with hp
  have ple : p ≤ ε' i := by
    have h2 := cheb.trans bnd
    rw [M2, div_mul_eq_mul_div, div_le_iff₀ e'] at h2
    have b0 := β0 i
    by_contra hc
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) (show 0 < β i + 1 by linarith),
      mul_pos (show 0 < (ε' i : ℝ) by exact e') (show (0 : ℝ) < 1 by norm_num)]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (D k).P _), ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ple

/-- A subsequence with an almost surely convergent representation. -/
lemma S14_coupling_extract (K : S14_coupling_K χ B C) (h1 : ∀ k, 1 ≤ Nk k)
    (D : ∀ k, S14_coupling_D χ (Nk k)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ μ : ProbabilityMeasure S14_coupling_St,
      Tendsto (fun n => S14_coupling_nu D (s n)) atTop (𝓝 μ) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y : ℕ → Ω → S14_coupling_St) (Y₀ : Ω → S14_coupling_St),
        (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
        (∀ n, P.map (Y n) = (S14_coupling_nu D (s n) : Measure S14_coupling_St)) ∧
        P.map Y₀ = (μ : Measure S14_coupling_St) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y₀ ω)) := by
  have comp := isCompact_closure_of_isTightMeasureSet (S14_coupling_tight K h1 D)
  obtain ⟨μ, -, s, smono, hs⟩ := comp.tendsto_subseq (x := S14_coupling_nu D)
    fun k => subset_closure (Set.mem_range_self k)
  refine ⟨s, smono, μ, hs, ?_⟩
  let : MetricSpace S14_coupling_St := TopologicalSpace.metrizableSpaceMetric _
  exact LatticeProb.Skorokhod.exists_skorokhod_representation (S := S14_coupling_St)
    (μ := μ) (μs := fun n => S14_coupling_nu D (s n)) hs

/-- The limit law charges only data whose oscillations tend to zero. -/
lemma S14_coupling_limit_osc (K : S14_coupling_K χ B C) (h1 : ∀ k, 1 ≤ Nk k)
    (hN : Tendsto Nk atTop atTop) (D : ∀ k, S14_coupling_D χ (Nk k)) {s : ℕ → ℕ}
    (hs : StrictMono s) {μ : ProbabilityMeasure S14_coupling_St}
    (hμ : Tendsto (fun n => S14_coupling_nu D (s n)) atTop (𝓝 μ)) :
    ∀ᵐ y ∂(μ : Measure S14_coupling_St), ∀ (b : Bool) (R n : ℕ), ∃ j,
      y.2 (b, R, j) ≤ ENNReal.ofReal (1 / (n + 1)) := by
  have C0 := K.C0
  refine ae_all_iff.2 fun b => ae_all_iff.2 fun R => ae_all_iff.2 fun n => ?_
  set η : ℝ := 1 / (n + 1) with hη
  have ηpos : 0 < η := by positivity
  rw [ae_iff]
  have key : ∀ ε : ℝ, 0 < ε → (μ : Measure S14_coupling_St)
      {y | ¬ ∃ j, y.2 (b, R, j) ≤ ENNReal.ofReal η} ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨c, N1, cpos, N11, hbig⟩ := S14_coupling_taubig K (R + 1) (by positivity)
    set A := C / c ^ 2 + C with hA
    have A0 : 0 ≤ A := by positivity
    obtain ⟨j, N0, hj⟩ := S14_coupling_moduli R A0 hε ηpos
    set G : Set S14_coupling_St := {y | ENNReal.ofReal η < y.2 (b, R, j)} with hG
    have mG : Measurable fun y : S14_coupling_St => y.2 (b, R, j) :=
      (measurable_pi_apply _).comp measurable_snd
    have Gopen : IsOpen G :=
      isOpen_Ioi.preimage ((continuous_apply (b, R, j)).comp continuous_snd)
    have sub : {y : S14_coupling_St | ¬ ∃ j, y.2 (b, R, j) ≤ ENNReal.ofReal η} ⊆ G :=
      fun y hy => not_le.1 fun hh => hy ⟨j, hh⟩
    refine (measure_mono sub).trans ?_
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ Gopen).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    have hev : ∀ᶠ m in atTop, max N0 N1 ≤ Nk (s m) :=
      (hN.comp hs.tendsto_atTop).eventually_ge_atTop _
    filter_upwards [hev] with m hm
    change (D (s m)).P.map (S14_coupling_Phi (Nk (s m)) (D (s m)).h (D (s m)).Fl) G ≤ _
    rw [Measure.map_apply (S14_coupling_measurable_Phi (D (s m)).H)
      (measurableSet_lt measurable_const mG)]
    set N := Nk (s m) with hNd
    have N1' : N1 ≤ N := (le_max_right _ _).trans hm
    have N1'' : 1 ≤ N := h1 (s m)
    have Npos : 0 < N := one_pos.trans_le N1''
    have H := (D (s m)).H
    set g := S14_coupling_field (D (s m)).h (D (s m)).Fl b with hg
    refine hj N ((le_max_left _ _).trans hm) _ (D (s m)).P g ?_ ?_ ?_ ?_ ?_
    · rw [hg]
      cases b
      · exact H.gaussian.comp_right (fun p : ℝ × Z4 => (Sum.inl p : (ℝ × Z4) ⊕ Z4))
      · exact H.gaussian.comp_right (fun p : ℝ × Z4 => (Sum.inr p.2 : (ℝ × Z4) ⊕ Z4))
    · intro t x
      rw [hg]
      cases b
      · exact H.centred_h t x
      · exact H.centred_F x
    · intro t x
      rw [hg]
      cases b
      · exact H.measurable_h t x
      · exact H.measurable_F x
    · intro x ω
      rw [hg]
      cases b
      · exact H.continuous x ω
      · exact continuous_const
    · intro t r ht hr x y
      have e2 : ‖toE x - toE y‖ = ‖toE (x - y)‖ := by rw [S14_coupling_toE_sub]
      rw [hg, e2]
      cases b
      · change ∫ ω, ((D (s m)).h t x ω - (D (s m)).h r y ω) ^ 2 ∂(D (s m)).P ≤ _
        rw [S14_coupling_incr_h K H Npos]
        set a1 := S14_coupling_cl χ N t with ha1
        set a2 := S14_coupling_cl χ N r with ha2
        have cabs : |a1 - a2| ≤ |t - r| := by
          rw [ha1, ha2]
          unfold S14_coupling_cl
          have m : |max (min t (Vsc χ N)) 0 - max (min r (Vsc χ N)) 0|
              ≤ |min t (Vsc χ N) - min r (Vsc χ N)| := abs_max_sub_max_le_abs _ _ _
          rw [max_comm (min t _), max_comm (min r _)] at m
          exact m.trans ((abs_min_sub_min_le_max t _ r _).trans (by simp))
        have a10 : 0 ≤ a1 := le_max_left _ _
        have a20 : 0 ≤ a2 := le_max_left _ _
        have a1S : a1 ≤ R + 1 := max_le (by positivity)
          ((min_le_left _ _).trans ((le_abs_self _).trans ht))
        have μ0 : 0 ≤ min a1 a2 := le_min a10 a20
        have μS : min a1 a2 ≤ R + 1 := (min_le_left _ _).trans a1S
        obtain ⟨-, b1, b2, b3⟩ := hbig N N1' _ μ0 μS
        set a := tau χ (Vsc χ N - min a1 a2) with ha
        have apos : 0 < a := one_pos.trans_le b1
        have tl := S14_coupling_tail K (x - y) b1
        have mono : ∫ t in Set.Ioc a N, (Klat χ t 0 - Klat χ t (x - y)) / t
            ≤ ∫ t in Set.Ioi a, (Klat χ t 0 - Klat χ t (x - y)) / t := by
          refine setIntegral_mono_set tl.1 ?_ Set.Ioc_subset_Ioi_self.eventuallyLE
          refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : a < t) => ?_)
          exact div_nonneg (K.diff t (b1.trans ht.le) _).1 (apos.trans ht).le
        have tb : 2 * ∫ t in Set.Ioc a N, (Klat χ t 0 - Klat χ t (x - y)) / t
            ≤ A * ‖toE (x - y)‖ ^ 2 / N ^ 2 := by
          have h3 := mono.trans tl.2.2
          have e3 : 2 * (C * ‖toE (x - y)‖ ^ 2 / (2 * a ^ 2))
              = C * ‖toE (x - y)‖ ^ 2 / a ^ 2 := by ring
          have h4 : C * ‖toE (x - y)‖ ^ 2 / a ^ 2
              ≤ C * ‖toE (x - y)‖ ^ 2 / (c * N) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (mul_pos cpos Npos).le b2 2)
          have e4 : C * ‖toE (x - y)‖ ^ 2 / (c * N) ^ 2
              = (C / c ^ 2) * ‖toE (x - y)‖ ^ 2 / N ^ 2 := by
            rw [mul_pow]; ring
          have h5 : (C / c ^ 2) * ‖toE (x - y)‖ ^ 2 / N ^ 2
              ≤ A * ‖toE (x - y)‖ ^ 2 / N ^ 2 := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
            rw [hA]; linarith
          linarith
        exact add_le_add cabs tb
      · change ∫ ω, ((D (s m)).Fl x ω - (D (s m)).Fl y ω) ^ 2 ∂(D (s m)).P ≤ _
        rw [S14_coupling_incr_F K H N1'']
        have h3 := S14_coupling_T_le K N1'' (x - y)
        have h4 : C * ‖toE (x - y)‖ ^ 2 / N ^ 2 ≤ A * ‖toE (x - y)‖ ^ 2 / N ^ 2 := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
          rw [hA]; have : 0 ≤ C / c ^ 2 := by positivity
          linarith
        linarith [abs_nonneg (t - r)]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun e he => ?_) zero_le
  obtain ⟨q, q0, qe⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
  have qpos : (0 : ℝ) < q := NNReal.coe_pos.2 (ENNReal.coe_pos.1 q0)
  refine (key q qpos).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]
  exact qe.le

end D4
