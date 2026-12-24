/-
The upper half of the seeded theorem follows from the pieces of `UpperPieces`. Every piece is a
hypothesis here; nothing else is assumed.

Compiled as the module `HighDimSeeded.UpperRoot`.
-/
import HighDimSeeded.TailRoot
import HighDimSeeded.UpperPieces
import HighDimSeeded.UpperPerc
import HighDimSeeded.UpperReturns
import HighDimSeeded.UpperTrialsRoot
import HighDimSeeded.Cuts.TiltMix
import HighDimSeeded.Cuts.ManyToOne
import HighDimSeeded.Cuts.ThreeProb
import ArwDensity.StackProb

set_option autoImplicit false

namespace ArwHighDim.Seeded

/-! ## Statements which are assembled from smaller pieces -/

section Assemblies

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

def FullHistoryStmt : Prop :=
  PointBoundStmt → SubcritStmt → FullHistoryStatement

/-- Two counts which are at most `2 N`, and equal unless `F ≠ 0`, have close finite means. -/
private lemma fullHistory_close {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y N F : Ω → ℝ≥0∞} {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : Measurable fun ω => 2 * (N ω * F ω))
    (hX : ∀ ω, X ω ≤ 2 * N ω) (hY : ∀ ω, Y ω ≤ 2 * N ω) (hXY : ∀ ω, F ω = 0 → X ω = Y ω)
    (h1F : ∀ ω, F ω ≠ 0 → 1 ≤ F ω)
    (hN : ∫⁻ ω, N ω ∂μ ≤ ENNReal.ofReal A) (hNF : ∫⁻ ω, N ω * F ω ∂μ ≤ ENNReal.ofReal B)
    (hNm : Measurable N) :
    ∫⁻ ω, X ω ∂μ < ⊤ ∧ ∫⁻ ω, Y ω ∂μ < ⊤ ∧
      |(∫⁻ ω, X ω ∂μ).toReal - (∫⁻ ω, Y ω ∂μ).toReal| ≤ 2 * B := by
  have fin : ∀ Z : Ω → ℝ≥0∞, (∀ ω, Z ω ≤ 2 * N ω) → ∫⁻ ω, Z ω ∂μ < ⊤ := by
    intro Z hZ
    refine lt_of_le_of_lt (lintegral_mono hZ) ?_
    rw [lintegral_const_mul _ hNm]
    exact ENNReal.mul_lt_top (by norm_num) (lt_of_le_of_lt hN ENNReal.ofReal_lt_top)
  have one : ∀ U V : Ω → ℝ≥0∞, (∀ ω, U ω ≤ 2 * N ω) → (∀ ω, F ω = 0 → U ω = V ω) →
      ∫⁻ ω, U ω ∂μ ≤ ∫⁻ ω, V ω ∂μ + ENNReal.ofReal (2 * B) := by
    intro U V hU hUV
    have hp : ∀ ω, U ω ≤ V ω + 2 * (N ω * F ω) := by
      intro ω
      by_cases h : F ω = 0
      · rw [hUV ω h]; exact le_self_add
      · refine (hU ω).trans (le_add_left ?_)
        gcongr
        exact le_mul_of_one_le_right zero_le (h1F ω h)
    refine (lintegral_mono hp).trans ?_
    rw [lintegral_add_right _ hm, lintegral_const_mul' _ _ (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
  have hx := fin X hX
  have hy := fin Y hY
  refine ⟨hx, hy, ?_⟩
  have key : ∀ a b : ℝ≥0∞, b ≠ ⊤ → a ≤ b + ENNReal.ofReal (2 * B) →
      a.toReal ≤ b.toReal + 2 * B := by
    intro a b hb h
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) h
    rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h'
  have h1 := key _ _ hy.ne (one X Y hX hXY)
  have h2 := key _ _ hx.ne (one Y X hY fun ω h => (hXY ω h).symm)
  rw [abs_le]
  constructor <;> linarith

theorem fullHistoryStmt_of_cut (couple : FullHistoryCoupleStmt) (pair : FullHistoryPairStmt) :
    FullHistoryStmt := by
  intro point sub lam hlam q h _ hqh p hp0 hp8
  obtain ⟨C₁, h₁⟩ := sub lam hlam p hp0 hp8 1
  obtain ⟨C₃, h₃⟩ := sub lam hlam p hp0 hp8 3
  obtain ⟨Cp, hCp, hpair⟩ := pair point q h hqh
  have hs : sOf lam = lam / (1 + lam) := rfl
  have hs0 : 0 < sOf lam := by rw [hs]; positivity
  have hs1 : sOf lam < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
  set δ := min (sOf lam) (1 - sOf lam) with hδ
  have hδ0 : 0 < δ := lt_min hs0 (by linarith)
  refine ⟨2 * (Cp * max C₃ 0), δ, hδ0, 1, fun d hd r hr => ?_⟩
  have hd1 : 0 < d := hd
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have hl : δ ≤ sOf lam := min_le_left _ _
    have hu : δ ≤ 1 - sOf lam := min_le_right _ _
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hτ : 0 ≤ tauOf d ^ (q + 1) := by
    have : 0 ≤ tauOf d := by unfold tauOf; positivity
    positivity
  obtain ⟨hNm, hFm, hω⟩ := couple d h
  have h1F : ∀ ω : Marks d, farN h ω ≠ 0 → 1 ≤ farN h ω := by
    intro ω h0
    unfold farN at h0 ⊢
    obtain ⟨z, hz⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 h0)
    refine le_trans ?_ (ENNReal.le_tsum z)
    split_ifs at hz ⊢
    · exact le_rfl
    · exact absurd rfl hz
  have hN : ∫⁻ ω, retN ω ∂marksLaw d lam r p ≤ ENNReal.ofReal (max C₁ 0) := by
    have h := (h₁ d r ⊤ hd1 hr01).2
    simp only [pow_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hNF : ∫⁻ ω, retN ω * farN h ω ∂marksLaw d lam r p
      ≤ ENNReal.ofReal (Cp * max C₃ 0 * tauOf d ^ (q + 1)) := by
    refine (hpair d lam r p hd1).trans ?_
    have h3 : ∫⁻ ω, retN ω ^ 3 ∂marksLaw d lam r p ≤ ENNReal.ofReal (max C₃ 0) :=
      (h₃ d r ⊤ hd1 hr01).2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    refine (mul_le_mul_right h3 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hCp hτ)]
    congr 1
    ring
  have hB : 0 ≤ Cp * max C₃ 0 * tauOf d ^ (q + 1) :=
    mul_nonneg (mul_nonneg hCp (le_max_right _ _)) hτ
  have e : 2 * (Cp * max C₃ 0 * tauOf d ^ (q + 1))
      = 2 * (Cp * max C₃ 0) * tauOf d ^ (q + 1) := by ring
  have hm : Measurable fun ω : Marks d => 2 * (retN ω * farN h ω) := (hNm.mul hFm).const_mul 2
  have h2 : ∀ x : ℝ≥0∞, x ≤ 2 * x := fun x => by
    rw [two_mul]; exact le_self_add
  rw [← e]
  constructor
  · exact fullHistory_close (le_max_right C₁ 0) hB hm
      (fun ω => ((hω ω).1 ⊤).1.trans (h2 _)) (fun ω => ((hω ω).1 h).1.trans (h2 _))
      (fun ω h0 => ((hω ω).2 h0).1) h1F hN hNF hNm
  · exact fullHistory_close (le_max_right C₁ 0) hB hm
      (fun ω => ((hω ω).1 ⊤).2) (fun ω => ((hω ω).1 h).2)
      (fun ω h0 => ((hω ω).2 h0).2) h1F hN hNF hNm

def ReleaseStmt : Prop :=
  ConservGoal → WalkReadingStmt → SubcritStmt → LeastWStmt → MeasWStmt → ReleaseGoal

theorem releaseStmt_of_cut (fin : ReleaseFinStmt) (det : ReleaseDetStmt)
    (law : ReleaseLawStmt) : ReleaseStmt := by
  intro conserv walk sub leastW _ lam hlam p hp0 hp8
  obtain ⟨C, ρ, d₀, hρ, H⟩ := conserv lam hlam p hp0 hp8
  have hs : sOf lam = lam / (1 + lam) := rfl
  have hs0 : 0 < sOf lam := by rw [hs]; positivity
  have hs1 : sOf lam < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
  refine ⟨C, min ρ (min (sOf lam) (1 - sOf lam)), max d₀ 1,
    lt_min hρ (lt_min hs0 (by linarith)), fun d hd r hr => ?_⟩
  have hd0 : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 0 < d := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hd)
  have hrρ : |r - sOf lam| ≤ ρ := hr.trans (min_le_left _ _)
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  obtain ⟨hsum, -, -, -⟩ := H d hd0 r hrρ
  have hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ :=
    fin walk sub d lam r p hd1 hlam hr01 ⟨hp0, hp8⟩
  have D := det leastW
  have L := law D d lam r p hd1 hlam
  have : IsProbabilityMeasure (lawK d lam r p) := by
    have := isProbabilityMeasure_instrLaw d lam hd1 hlam
    have hc : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr01.2, max_eq_right hr01.1]
    have : IsProbabilityMeasure (coin r) := by rw [hc]; infer_instance
    unfold lawK lawKV
    infer_instance
  have hP : ∀ (v : Site d) (j : ℕ),
      pRel d lam r p v j = (lawK d lam r p).real {κ | RelHeld v j κ} := by
    intro v j
    refine measureReal_congr ?_
    filter_upwards [hfin] with κ hκ
    exact propext ((D d κ hκ v).1 j)
  -- one site
  have key : ∀ v : Site d, HasSum (fun j => sOf lam * pRel d lam r p v j)
      ((lawK d lam r p).real {κ | v ∈ VisitedK nbr (δ₀ d) κ ∧
        occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 v = true}) := by
    intro v
    have hU : (lawK d lam r p) {κ | v ∈ VisitedK nbr (δ₀ d) κ ∧
          occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 v = true}
        = ∑' j, (lawK d lam r p) {κ | RelSleep v j κ} := by
      rw [← measure_iUnion₀ ?_ fun j => (L v j).2.1.nullMeasurableSet]
      · refine measure_congr ?_
        filter_upwards [hfin] with κ hκ
        refine propext ?_
        refine ((D d κ hκ v).2.2.2.2).trans ?_
        exact (Set.mem_iUnion (s := fun j => {κ : KEnv d | RelSleep v j κ})).symm
      · intro i j hij
        have h0 : (lawK d lam r p) {κ | ¬WalkBounded κ} = 0 := ae_iff.1 hfin
        refine measure_mono_null ?_ h0
        intro κ hκ hb
        obtain ⟨hi, hj⟩ := hκ
        rcases lt_or_gt_of_ne hij with h | h
        · obtain ⟨q, hq, ha, -⟩ := hj
          exact (D d κ hb v).2.2.1 i j h hi ⟨q, hq, ha⟩
        · obtain ⟨q, hq, ha, -⟩ := hi
          exact (D d κ hb v).2.2.1 j i h hj ⟨q, hq, ha⟩
    have hne : (∑' j, (lawK d lam r p) {κ | RelSleep v j κ}) ≠ ∞ := by
      rw [← hU]; exact measure_ne_top _ _
    have h := (ENNReal.summable_toReal hne).hasSum
    rw [← ENNReal.tsum_toReal_eq (fun j => measure_ne_top _ _), ← hU] at h
    refine h.congr_fun fun j => ?_
    rw [hP]
    exact ((L v j).2.2 hfin).symm
  have h0 : ∀ v : Site d, (lawK d lam r p).real {κ | v ∈ VisitedK nbr (δ₀ d) κ}
      = pRel d lam r p v 0 := by
    intro v
    rw [hP]
    refine measureReal_congr ?_
    filter_upwards [hfin] with κ hκ
    exact propext (D d κ hκ v).2.2.2.1
  have hQ : ∀ v : Site d, (lawK d lam r p).real {κ | v ∈ VisitedK nbr (δ₀ d) κ ∧
      occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 v = true} ≤ pRel d lam r p v 0 := by
    intro v
    rw [← h0]
    exact measureReal_mono fun κ hκ => hκ.1
  -- the releases from the first on
  have hrel : ∀ v : Site d, HasSum (fun j => pRel d lam r p v (j + 1))
      (((lawK d lam r p).real {κ | v ∈ VisitedK nbr (δ₀ d) κ ∧
        occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 v = true} - sOf lam * pRel d lam r p v 0)
        / sOf lam) := by
    intro v
    have h := (hasSum_nat_add_iff' 1).2 (key v)
    simp only [Finset.sum_range_one] at h
    refine (h.div_const (sOf lam)).congr_fun fun j => ?_
    field_simp
  have hnn : ∀ (v : Site d) (j : ℕ), 0 ≤ pRel d lam r p v j := fun v j => measureReal_nonneg
  have hz : Summable (fun z : Site d × ℕ => pRel d lam r p z.1 (z.2 + 1)) := by
    refine (summable_prod_of_nonneg fun z => hnn _ _).2 ⟨fun v => (hrel v).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun v => tsum_nonneg fun j => hnn _ _) (fun v => ?_)
      (hsum.div_const (sOf lam))
    rw [(hrel v).tsum_eq]
    refine div_le_div_of_nonneg_right ?_ hs0.le
    have := mul_nonneg hs0.le (hnn v 0)
    linarith [hQ v]
  refine ⟨hz, ?_⟩
  rw [hz.tsum_prod, ← tsum_mul_left]
  unfold Xm
  refine tsum_congr fun v => ?_
  rw [(hrel v).tsum_eq, h0]
  field_simp

end Assemblies

section RationalAssembly

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold Matrix
open scoped ENNReal Topology NNReal

def RationalStmt : Prop :=
  TreeChainStmt → StateRankStmt → PerronGoal → RhRootGoal → ModelRationalStatement

private lemma ev_continuous {Y : Type*} [TopologicalSpace Y] (P : MvPolynomial (Fin 3) ℝ)
    {f g k : Y → ℝ} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun y => ev P (f y) (g y) (k y) := by
  unfold ev
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [hf, hg, hk]

private lemma ev_det {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S (MvPolynomial (Fin 3) ℝ)) (r p τ : ℝ) :
    ev (1 - M).det r p τ = (1 - M.map fun P => ev P r p τ).det := by
  unfold ev
  rw [RingHom.map_det, map_sub, map_one]
  rfl

private lemma ev_form {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S (MvPolynomial (Fin 3) ℝ)) (v : S → MvPolynomial (Fin 3) ℝ) (G : S → ℝ)
    (r p τ : ℝ) :
    ev (v ⬝ᵥ (1 - M).adjugate.mulVec fun t => MvPolynomial.C (G t)) r p τ
      = (fun t => ev (v t) r p τ) ⬝ᵥ (1 - M.map fun P => ev P r p τ).adjugate.mulVec G := by
  set φ : MvPolynomial (Fin 3) ℝ →+* ℝ := MvPolynomial.eval ![r, p, τ] with hφ
  have e : (1 - M.map fun P => ev P r p τ) = φ.mapMatrix (1 - M) := by
    rw [map_sub, map_one]
    rfl
  rw [e, ← RingHom.map_adjugate]
  change φ (v ⬝ᵥ (1 - M).adjugate.mulVec fun t => MvPolynomial.C (G t)) = _
  rw [RingHom.map_dotProduct]
  congr 1
  funext t
  simp only [Function.comp_apply, RingHom.map_mulVec, RingHom.mapMatrix_apply]
  congr 1
  funext t'
  simp [hφ]

theorem rationalStmt_of_cut (zero : RationalZeroStmt) (nonneg : RationalNonnegStmt)
    (series : MatrixSeriesStmt) : RationalStmt := by
  intro chain rank perron rhroot lam hlam h h4
  have h1 : 1 ≤ h := le_trans (by norm_num) h4
  have Z := zero rank lam hlam h h1
  have R := rank lam hlam h h1
  set M := stateMat lam h with hM
  set Δ : MvPolynomial (Fin 3) ℝ := (1 - M).det with hΔ
  set NT : MvPolynomial (Fin 3) ℝ := stateInit lam h false ⬝ᵥ
    (1 - M).adjugate.mulVec fun t => MvPolynomial.C (stateFirst t) with hNT
  set NJ : MvPolynomial (Fin 3) ℝ := stateInit lam h false ⬝ᵥ
    (1 - M).adjugate.mulVec fun t => MvPolynomial.C (stateEmit t) with hNJ
  have eΔ : ∀ r p τ : ℝ, ev Δ r p τ = (1 - matAt lam h r p τ).det := fun r p τ =>
    ev_det M r p τ
  have eN : ∀ (G : State h → ℝ) (r p τ : ℝ),
      ev (stateInit lam h false ⬝ᵥ (1 - M).adjugate.mulVec fun t => MvPolynomial.C (G t)) r p τ
        = initAt lam h false r p τ ⬝ᵥ (1 - matAt lam h r p τ).adjugate.mulVec G :=
    fun G r p τ => ev_form M _ G r p τ
  have Z1 : ∀ r p : ℝ, (1 - matAt lam h r p 0).det = 1 - p * (uOf lam + r) ∧
      initAt lam h false r p 0 ᵥ* (1 - matAt lam h r p 0).adjugate
        = initAt lam h false r p 0 := by
    intro r p
    have z := Z r p 1
    simp only [one_smul, one_mul] at z
    exact ⟨z.1, z.2.1⟩
  have hs : sOf lam = lam / (1 + lam) := rfl
  have hs0 : 0 < sOf lam := by rw [hs]; positivity
  have hs1 : sOf lam < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
  have hu : uOf lam = 1 - sOf lam := by
    unfold uOf sOf
    field_simp
    try ring
  refine ⟨Δ, NT, NJ, fun r p => (eΔ r p 0).trans (Z1 r p).1, fun r p => ?_, fun r p => ?_, ?_⟩
  · rw [hNT, eN, dotProduct_mulVec, (Z1 r p).2]
    exact (R r p).2.2.2.2
  · rw [hNJ, eN, dotProduct_mulVec, (Z1 r p).2]
    exact (Z r p 1).2.2
  -- the neighbourhood of `s`
  set δ := min (sOf lam) (1 - sOf lam) / 2 with hδ
  have hm0 : 0 < min (sOf lam) (1 - sOf lam) := lt_min hs0 (by linarith)
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδl : δ ≤ sOf lam := by
    have := min_le_left (sOf lam) (1 - sOf lam)
    rw [hδ]; linarith
  have hδu : δ ≤ 1 - sOf lam := by
    have := min_le_right (sOf lam) (1 - sOf lam)
    rw [hδ]; linarith
  set K : Set (ℝ × ℝ) := Set.Icc (sOf lam - δ) (sOf lam + δ) ×ˢ Set.Icc (0 : ℝ) 1 with hK
  have hK01 : ∀ x ∈ K, x.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨hr, hp⟩ := hx
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hp⟩
  have hser := series (State h) (ℝ × ℝ) K (isCompact_Icc.prod isCompact_Icc)
    (fun x τ => matAt lam h x.1 x.2 τ) (fun x τ => initAt lam h false x.1 x.2 τ) stateFirst
    (fun x => x.2 * (uOf lam + x.1))
    (fun t t' => ev_continuous (M t t') (by fun_prop) (by fun_prop) (by fun_prop))
    (fun t => ev_continuous (stateInit lam h false t) (by fun_prop) (by fun_prop) (by fun_prop))
    (by fun_prop)
    (fun x hx => mul_nonneg (hK01 x hx).2.1 (by rw [hu]; linarith [(hK01 x hx).1.1]))
    (fun x _ z => (Z x.1 x.2 z).1) (fun x _ z => (Z x.1 x.2 z).2.1)
    (fun x _ => (R x.1 x.2).2.2.2.2)
    (fun t => by unfold stateFirst; split <;> norm_num)
  have hτ : Tendsto (fun d : ℕ => tauOf d) atTop (𝓝 0) := by
    unfold tauOf
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  -- the critical density
  obtain ⟨hrh, hγ, -⟩ := rhroot lam hlam h h4
  obtain ⟨ρ, d₁, hρ, γ, V, hP, -, -⟩ := perron lam hlam h h4
  have hnear : ∀ᶠ d in atTop, |rh d lam h - sOf lam| < min δ ρ := by
    have := Metric.tendsto_nhds.1 hrh (min δ ρ) (lt_min hδ0 hρ)
    simpa [Real.dist_eq] using this
  have hW : ∃ t : State h, stateWidth t ≠ 0 := by
    by_contra hc
    have h0 : (stateWidth : State h → ℝ) = 0 := funext fun t => by
      by_contra ht; exact hc ⟨t, ht⟩
    have e := (R 0 1).2.2.1
    rw [h0, dotProduct_zero, one_mul, add_zero] at e
    have : 0 < uOf lam := by rw [hu]; linarith
    exact (pow_pos this h).ne e
  have hzero : ∀ᶠ d in atTop, rh d lam h ∈ Set.Icc (sOf lam - δ) (sOf lam + δ) ∧
      ev Δ (rh d lam h) 1 (tauOf d) = 0 := by
    filter_upwards [hnear, hγ, eventually_ge_atTop d₁] with d hn hg hd
    have hnδ := abs_le.1 (hn.le.trans (min_le_left _ _))
    refine ⟨⟨by linarith [hnδ.1], by linarith [hnδ.2]⟩, ?_⟩
    have D := hP d hd (rh d lam h) (hn.le.trans (min_le_right _ _))
    have g1 := hg _ _ D
    obtain ⟨-, hev, hV, -⟩ := D
    rw [g1, one_smul] at hev
    rw [eΔ]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨V d (rh d lam h), ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hW
      have hw : 0 ≤ stateWidth t := by
        unfold stateWidth
        refine Finset.sum_nonneg fun k _ => ?_
        split
        · cases t.1 k with
          | none => simp
          | some n => exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · exact le_rfl
      intro h0
      have := (hV t).1
      rw [h0, Pi.zero_apply] at this
      exact ht (by linarith)
    · rw [sub_mulVec, one_mulVec, hev, sub_self]
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1
    ((hτ.eventually hser).and (hzero.and (eventually_ge_atTop (2 ^ (h + 1)))))
  refine ⟨δ, hδ0, d₀, fun d hd => ?_⟩
  obtain ⟨hS, hz, hbig⟩ := hd₀ d hd
  refine ⟨hz, fun r hr p hp => ?_⟩
  have hx : ((r, p) : ℝ × ℝ) ∈ K := ⟨hr, hp⟩
  have hr01 := (hK01 _ hx).1
  obtain ⟨hA, hν⟩ := nonneg lam hlam h h1 d hbig r hr01 p hp
  obtain ⟨hiff, hsum⟩ := hS (r, p) hx hA hν
  have hpow : ∀ (n : ℕ) (t t' : State h), 0 ≤ (matAt lam h r p (tauOf d) ^ n) t t' := by
    intro n
    induction n with
    | zero =>
      intro t t'
      rw [pow_zero, one_apply]
      split <;> norm_num
    | succ n ih =>
      intro t t'
      rw [pow_succ, mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih _ _) (hA _ _)
  have hterm : ∀ (G : State h → ℝ), (∀ t, 0 ≤ G t) → ∀ n : ℕ,
      0 ≤ initAt lam h false r p (tauOf d) ⬝ᵥ (matAt lam h r p (tauOf d) ^ n).mulVec G := by
    intro G hG n
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hν t)
      (Finset.sum_nonneg fun t' _ => mul_nonneg (hpow n t t') (hG t'))
  have hF : ∀ t : State h, 0 ≤ stateFirst t := fun t => by
    unfold stateFirst; split <;> norm_num
  have hE : ∀ t : State h, 0 ≤ stateEmit t := fun t => by
    unfold stateEmit
    cases stateRoot t with
    | none => simp
    | some n =>
      have : (n.fresh.toNat : ℝ) ≤ 1 := by exact_mod_cast Bool.toNat_le n.fresh
      have h0 : (0 : ℝ) ≤ n.old.toNat := Nat.cast_nonneg _
      simp only [Option.elim_some]
      linarith
  obtain ⟨cT, cJ⟩ := chain lam hlam h h1 d hbig r hr01 p hp false
  have eT : newMean d lam h r p = ∑' n : ℕ, ENNReal.ofReal
      (initAt lam h false r p (tauOf d) ⬝ᵥ
        (matAt lam h r p (tauOf d) ^ n).mulVec stateFirst) := cT
  have eJ : jumpMean d lam h r p = ∑' n : ℕ, ENNReal.ofReal
      (initAt lam h false r p (tauOf d) ⬝ᵥ
        (matAt lam h r p (tauOf d) ^ n).mulVec stateEmit) := cJ
  have val : 0 < ev Δ r p (tauOf d) → ∀ (G : State h → ℝ), (∀ t, 0 ≤ G t) →
      (∑' n : ℕ, ENNReal.ofReal (initAt lam h false r p (tauOf d) ⬝ᵥ
          (matAt lam h r p (tauOf d) ^ n).mulVec G))
        = ENNReal.ofReal (ev (stateInit lam h false ⬝ᵥ
            (1 - M).adjugate.mulVec fun t => MvPolynomial.C (G t)) r p (tauOf d)
              / ev Δ r p (tauOf d)) := by
    intro hpos G hG
    have H := hsum (by rwa [eΔ] at hpos) G
    rw [eN, eΔ, ← H.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hterm G hG) H.summable]
  refine ⟨?_, fun hpos => ⟨eT.trans (val hpos stateFirst hF), eJ.trans (val hpos stateEmit hE)⟩⟩
  rw [eΔ, ← hiff, eT]
  constructor
  · intro hlt
    refine (ENNReal.summable_toReal hlt.ne).congr fun n => ?_
    exact ENNReal.toReal_ofReal (hterm stateFirst hF n)
  · intro hs'
    exact hs'.tsum_ofReal_lt_top

end RationalAssembly

section PercAssembly

open MeasureTheory
open scoped ENNReal

open LatticeProb.Percolation LatticeProb.Percolation.Peierls in
theorem perc_of (once : PercOnceStmt) (circ : PercCircuitStmt) (animal : PercAnimalStmt) :
    PercStmt := by
  classical
  intro ε hε
  set K : ℕ := xmh6_K 2 with hK
  set m : ℝ := min (1 / 2) (ε / 4) with hm
  have hm0 : 0 < m := lt_min (by norm_num) (by positivity)
  have hmh : m ≤ 1 / 2 := min_le_left _ _
  have hme : m ≤ ε / 4 := min_le_right _ _
  have hden : (0 : ℝ) < 9 * ((K : ℝ) + 1) := by positivity
  set η : ℝ := m / (9 * ((K : ℝ) + 1)) with hη
  have hη0 : 0 < η := div_pos hm0 hden
  have hηm : η * (9 * ((K : ℝ) + 1)) = m := div_mul_cancel₀ m hden.ne'
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hr : 9 * (K : ℝ) * η ≤ m := by nlinarith
  have hηe : η ≤ m := by nlinarith
  refine ⟨η, hη0, fun μ _ hμ => ?_⟩
  -- the origin is closed with probability at most `η`
  have horigin : μ.real {b : ℕ → Bool | b 0 = false} ≤ η := by
    have h := hμ 0 Fin.elim0
    have h1 : {b : ℕ → Bool | ∀ i : Fin 0, b i = Fin.elim0 i} = Set.univ :=
      Set.eq_univ_of_forall fun b i => i.elim0
    have h2 : {b : ℕ → Bool | (∀ i : Fin 0, b i = Fin.elim0 i) ∧ b 0 = true}
        = {b : ℕ → Bool | b 0 = true} := by
      ext b; simp
    rw [h1, h2, probReal_univ, mul_one] at h
    have h3 : {b : ℕ → Bool | b 0 = false} = {b : ℕ → Bool | b 0 = true}ᶜ := by
      ext b; simp
    have hmeas : MeasurableSet {b : ℕ → Bool | b 0 = true} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    rw [h3, probReal_compl_eq_one_sub hmeas]
    linarith
  -- the families of circuits
  choose T hTcard hTmem using xmh6_K_spec 2
  set E : Finset (LatticeProb.Site 2) → Set (ℕ → Bool) :=
    fun F => {b | ∀ x ∈ F, ExClosed b (planeSite x)} with hE
  have hinj : Function.Injective planeSite := by
    intro x y h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hEμ : ∀ F : Finset (LatticeProb.Site 2), μ (E F) ≤ ENNReal.ofReal η ^ F.card := by
    intro F
    have h := animal once η μ inferInstance hη0.le hμ (F.image planeSite)
    have hset : {b : ℕ → Bool | ∀ x ∈ F.image planeSite, ExClosed b x} = E F := by
      ext b; simp [hE]
    rw [hset, Finset.card_image_of_injective _ hinj] at h
    rw [← ENNReal.ofReal_pow hη0.le, ← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal h
  set U : ℕ → Set (ℕ → Bool) := fun j =>
    ⋃ z ∈ xmh4_centFinset 2 (j + 1), ⋃ F ∈ (T z (j + 1)).filter (fun F => F.card = j + 1), E F
    with hU
  have hcover : {b : ℕ → Bool | ¬ ∀ N : ℕ, ∃ n, N ≤ (clRun b n).openCount}
      ⊆ {b : ℕ → Bool | b 0 = false} ∪ ⋃ j, U j := by
    intro b hb
    cases hb0 : b 0
    · exact Or.inl hb0
    refine Or.inr ?_
    obtain ⟨j, z, hz, F, hzF, hF, hconn, hclosed⟩ := circ once b hb0 hb
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    simp only [hU, Set.mem_iUnion, Finset.mem_filter]
    exact ⟨z, hz, F, ⟨hTmem z (j + 1) F hzF hF hconn, hF⟩, hclosed⟩
  set q : ℝ≥0∞ := ENNReal.ofReal (9 * (K : ℝ) * η) with hq
  have hqv : q = 9 * (K : ℝ≥0∞) * ENNReal.ofReal η := by
    rw [hq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have hqhalf : q ≤ 2⁻¹ := by
    have h : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [← h]
    exact ENNReal.ofReal_le_ofReal (hr.trans hmh)
  have hUμ : ∀ j, μ (U j) ≤ q * (2⁻¹ : ℝ≥0∞) ^ j := by
    intro j
    have hfam : ∀ z : LatticeProb.Site 2,
        μ (⋃ F ∈ (T z (j + 1)).filter (fun F => F.card = j + 1), E F)
          ≤ (K : ℝ≥0∞) ^ (j + 1) * ENNReal.ofReal η ^ (j + 1) := by
      intro z
      refine (measure_biUnion_finset_le _ _).trans ?_
      have hle : ∀ F ∈ (T z (j + 1)).filter (fun F => F.card = j + 1),
          μ (E F) ≤ ENNReal.ofReal η ^ (j + 1) := by
        intro F hF
        have h := hEμ F
        rwa [(Finset.mem_filter.1 hF).2] at h
      refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast (Finset.card_filter_le _ _).trans (hTcard z (j + 1))
    have hcent : (xmh4_centFinset 2 (j + 1)).card ≤ 9 ^ (j + 1) := by
      have h3 : ∀ n : ℕ, 2 * n + 1 ≤ 3 ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih => rw [pow_succ]; omega
      rw [xmh4_centFinset_card]
      calc (2 * (j + 1) + 1) ^ 2 ≤ (3 ^ (j + 1)) ^ 2 := Nat.pow_le_pow_left (h3 _) _
        _ = 9 ^ (j + 1) := by
          rw [← pow_mul, Nat.mul_comm (j + 1) 2, pow_mul]
          norm_num
    have h1 : μ (U j) ≤ q ^ (j + 1) := by
      simp only [hU]
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => hfam z).trans ?_
      rw [nsmul_eq_mul, hqv, mul_pow, mul_pow, mul_assoc]
      gcongr
      exact_mod_cast hcent
    refine h1.trans ?_
    rw [pow_succ']
    gcongr
  have hbad : μ {b : ℕ → Bool | ¬ ∀ N : ℕ, ∃ n, N ≤ (clRun b n).openCount}
      ≤ ENNReal.ofReal ε := by
    refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
    have h1 : μ {b : ℕ → Bool | b 0 = false} ≤ ENNReal.ofReal η := by
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal horigin
    have h2 : μ (⋃ j, U j) ≤ q * 2 := by
      refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hUμ).trans ?_)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    refine (add_le_add h1 h2).trans ?_
    have h3 : q * 2 = ENNReal.ofReal (9 * (K : ℝ) * η * 2) := by
      rw [hq, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 9 * (K : ℝ) * η),
        ENNReal.ofReal_ofNat]
    rw [h3, ← ENNReal.ofReal_add hη0.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hbadr : μ.real {b : ℕ → Bool | ¬ ∀ N : ℕ, ∃ n, N ≤ (clRun b n).openCount} ≤ ε := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    rwa [ENNReal.toReal_ofReal hε.le] at h
  have hsum : (1 : ℝ) ≤ μ.real {b : ℕ → Bool | ¬ ∀ N : ℕ, ∃ n, N ≤ (clRun b n).openCount}
      + μ.real {b : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ (clRun b n).openCount} := by
    refine le_trans ?_ (measureReal_union_le _ _)
    have h : {b : ℕ → Bool | ¬ ∀ N : ℕ, ∃ n, N ≤ (clRun b n).openCount}
        ∪ {b : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ (clRun b n).openCount} = Set.univ :=
      Set.eq_univ_of_forall fun b => (em _).symm
    rw [h, probReal_univ]
  linarith

end PercAssembly

section StopFrontierAssembly

open MeasureTheory Filter
open scoped Topology

variable {d : ℕ}

theorem unitSteps_ae (lam r : ℝ) (hd : 0 < d) :
    (marksLaw d lam r 1).real {ω | ¬ UnitSteps ω} = 0 := by
  have hstep : stepLaw d {x | ¬ dist1 x 0 ≤ 1} = 0 := by
    have h : ∀ e : Fin d × Bool, ArwMonotonicity.nbr (0 : ArwMonotonicity.Site d) e
        ∉ {x : ArwMonotonicity.Site d | ¬ dist1 x 0 ≤ 1} := by
      rintro ⟨i, b⟩
      simp only [Set.mem_ofPred_eq, not_not, dist1]
      rw [Finset.sum_eq_single i]
      · cases b <;> simp [ArwMonotonicity.nbr]
      · intro j _ hj
        cases b <;> simp [ArwMonotonicity.nbr, hj]
      · simp
    simp only [stepLaw, ite_eq_left hd, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_zero (fun e _ => by
      rw [Measure.dirac_apply, Set.indicator_of_notMem (h e)]), smul_zero]
  have hv : ∀ v : ℕ, marksLaw d lam r 1 {ω | ¬ dist1 (ω v).1 0 ≤ 1} = 0 := by
    intro v
    have hmap : (marksLaw d lam r 1).map (fun ω => ω v) = markLaw d lam r 1 := by
      unfold marksLaw
      exact Measure.infinitePi_map_eval _ v
    have h := Measure.map_apply (μ := marksLaw d lam r 1) (measurable_pi_apply v)
      (s := {x : ArwMonotonicity.Site d | ¬ dist1 x 0 ≤ 1} ×ˢ Set.univ)
      ((Set.to_countable _).measurableSet.prod MeasurableSet.univ)
    rw [hmap] at h
    have h0 : markLaw d lam r 1
        ({x : ArwMonotonicity.Site d | ¬ dist1 x 0 ≤ 1} ×ˢ Set.univ) = 0 := by
      unfold markLaw
      rw [Measure.prod_prod, hstep, zero_mul]
    rw [h0] at h
    have hset : (fun ω : Marks d => ω v) ⁻¹'
        ({x : ArwMonotonicity.Site d | ¬ dist1 x 0 ≤ 1} ×ˢ Set.univ)
        = {ω | ¬ dist1 (ω v).1 0 ≤ 1} := by
      ext ω
      simp
    rw [hset] at h
    exact h.symm
  have h : marksLaw d lam r 1 {ω | ¬ UnitSteps ω} = 0 := by
    have hset : {ω : Marks d | ¬ UnitSteps ω} = ⋃ v, {ω | ¬ dist1 (ω v).1 0 ≤ 1} := by
      ext ω
      simp [UnitSteps]
    rw [hset]
    exact measure_iUnion_null hv
  simp [Measure.real, h]

theorem stopFrontier_of (far : FarStmt) (near : NearStmt) (select : SelectStmt) :
    StopFrontierStmt := by
  intro point _ exit _ lam hlam k h hk h4 hh ε hε hεk
  obtain ⟨c, hc, hsel⟩ := select k h hk h4 hh
  obtain ⟨C, d₀, hfar⟩ := far point k h hk h4 hh
  refine ⟨c, hc, ?_⟩
  have hs : 0 < ArwThreshold.sOf lam := by unfold ArwThreshold.sOf; positivity
  have hex := (exit lam hlam k h hk h4 hh ε hε hεk).1
  have hhalf : 1 / (2 * ArwThreshold.sOf lam) < 1 / ArwThreshold.sOf lam := by
    apply one_div_lt_one_div_of_lt hs
    linarith
  have htau : Tendsto (fun d : ℕ => tauOf d) atTop (𝓝 0) := by
    have h2 : Tendsto (fun d : ℕ => ((2 * d : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun d => by simp only [id_eq]; omega) tendsto_id)
    refine (tendsto_inv_atTop_zero.comp h2).congr fun d => ?_
    simp [tauOf, one_div]
  have hlim : Tendsto (fun d => max C 0 * (2 * ArwThreshold.sOf lam) * tauOf d + (Qh h : ℝ) * tauOf d)
      atTop (𝓝 0) := by
    have h := (htau.const_mul (max C 0 * (2 * ArwThreshold.sOf lam))).add (htau.const_mul (Qh h : ℝ))
    simpa using h
  refine squeeze_zero' (Eventually.of_forall fun d =>
    div_nonneg measureReal_nonneg measureReal_nonneg) ?_ hlim
  filter_upwards [hsel, hex.eventually (lt_mem_nhds hhalf), hεk, eventually_ge_atTop d₀,
    eventually_ge_atTop 1] with d hseld hPd hεd hd0 hd1
  set r := rh d lam h + ε d with hr
  have hprob : IsProbabilityMeasure (marksLaw d lam r 1) := by
    unfold marksLaw; infer_instance
  set μ := marksLaw d lam r 1 with hμ
  have hτ : 0 < tauOf d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    unfold tauOf; positivity
  have hτk : 0 < tauOf d ^ k := pow_pos hτ k
  have hε0 : 0 < ε d := lt_of_lt_of_le hτk hεd
  have hP : ε d / (2 * ArwThreshold.sOf lam) < μ.real {ω | Up k h ω} := by
    have h1 := (lt_div_iff₀ hε0).1 hPd
    calc ε d / (2 * ArwThreshold.sOf lam) = 1 / (2 * ArwThreshold.sOf lam) * ε d := by ring
      _ < _ := h1
  have hPpos : 0 < μ.real {ω | Up k h ω} := lt_trans (by positivity) hP
  have hsplit : μ.real {ω | Up k h ω ∧ ¬ GoodFrontier k h c ω}
      ≤ μ.real {ω | FarMeet k h ω}
        + μ.real {ω | Up k h ω ∧ Ng ω (stopT k h ω + h) < 2 * nearCount h (stopT k h ω + h) ω} := by
    have hsub : {ω : Marks d | Up k h ω ∧ ¬ GoodFrontier k h c ω}
        ⊆ {ω | ¬ UnitSteps ω} ∪ ({ω | FarMeet k h ω}
          ∪ {ω | Up k h ω ∧ Ng ω (stopT k h ω + h) < 2 * nearCount h (stopT k h ω + h) ω}) := by
      rintro ω ⟨hup, hbad⟩
      by_cases hu : UnitSteps ω
      swap
      · exact Or.inl hu
      refine Or.inr ?_
      by_cases hf : FarMeet k h ω
      · exact Or.inl hf
      refine Or.inr ⟨hup, ?_⟩
      by_contra hn
      exact hbad (hseld ω hu hup hf (not_lt.1 hn))
    have h0 : μ.real {ω | ¬ UnitSteps ω} = 0 := unitSteps_ae lam r hd1
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans ?_)
    rw [h0, zero_add]
    exact measureReal_union_le _ _
  have h1 : μ.real {ω | FarMeet k h ω}
      ≤ max C 0 * (2 * ArwThreshold.sOf lam) * tauOf d * μ.real {ω | Up k h ω} := by
    have hfard := hfar d hd0 lam r
    have h2 : tauOf d ^ k ≤ 2 * ArwThreshold.sOf lam * μ.real {ω | Up k h ω} := by
      have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ArwThreshold.sOf lam)).1 hP
      linarith
    calc μ.real {ω | FarMeet k h ω} ≤ C * tauOf d ^ (k + 1) := hfard
      _ ≤ max C 0 * tauOf d ^ (k + 1) := by
          gcongr
          exact le_max_left _ _
      _ = max C 0 * tauOf d * tauOf d ^ k := by rw [pow_succ]; ring
      _ ≤ max C 0 * tauOf d * (2 * ArwThreshold.sOf lam * μ.real {ω | Up k h ω}) := by
          gcongr
      _ = _ := by ring
  have h2 := near d lam r k h hd1
  have hQ : (Qh h : ℝ) / (2 * d) = (Qh h : ℝ) * tauOf d := by
    unfold tauOf; ring
  rw [hQ, ← hμ] at h2
  rw [div_le_iff₀ hPpos, add_mul]
  linarith

end StopFrontierAssembly

section StopExitAssembly

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

private lemma up_iff {d : ℕ} (k h : ℕ) (ω : Marks d) :
    Up k h ω ↔ UpAt ⊤ ω h ((2 * d) ^ m₀ k) ((2 * d) ^ a₀ k) := by
  classical
  have hN : ∀ g, Ng ω g = Ntr ⊤ ω g := fun g => by
    unfold Ng Ntr
    congr
  unfold Up UpAt stopT
  simp only [hN]
  constructor
  · intro H
    refine ⟨_, Nat.find_min' _ (Or.inr (Or.inr rfl)), H, fun j hj => ?_⟩
    have h1 := Nat.find_min _ hj
    simp only [not_or, not_le] at h1
    exact ⟨Nat.pos_of_ne_zero h1.1, h1.2.1⟩
  · rintro ⟨T, hT, hM, hj⟩
    have hfind : Nat.find (p := fun T => Ntr ⊤ ω (T + h) = 0 ∨
        (2 * d) ^ m₀ k ≤ Ntr ⊤ ω (T + h) ∨ T = (2 * d) ^ a₀ k)
        ⟨(2 * d) ^ a₀ k, Or.inr (Or.inr rfl)⟩ = T := by
      rw [Nat.find_eq_iff]
      refine ⟨Or.inr (Or.inl hM), fun n hn => ?_⟩
      have h1 := hj n hn
      simp only [not_or, not_le]
      exact ⟨by omega, h1.2, by omega⟩
    rw [hfind]
    exact hM

private lemma upAt_or_noExit {d : ℕ} {h : ℕ∞} {ω : Marks d} (hs : Surv h ω) (g M A : ℕ) :
    UpAt h ω g M A ∨ NoExit h ω g M A := by
  classical
  by_cases hn : NoExit h ω g M A
  · exact Or.inr hn
  have hex : ∃ j, j ≤ A ∧ ¬ (0 < Ntr h ω (j + g) ∧ Ntr h ω (j + g) < M) := by
    by_contra hc
    exact hn fun j hj => by
      by_contra hj'
      exact hc ⟨j, hj, hj'⟩
  obtain ⟨hA, hbad⟩ := Nat.find_spec hex
  refine Or.inl ⟨Nat.find hex, hA, ?_, fun j hj => ?_⟩
  · have h0 := hs (Nat.find hex + g)
    by_contra hlt
    exact hbad ⟨h0, by omega⟩
  · have h1 := Nat.find_min hex hj
    by_contra hc
    exact h1 ⟨by omega, hc⟩

theorem stopExit_of (meas : MeasTreeStmt) (measR : MeasRStmt) (jump : JumpInfStmt) (count : CountStmt)
    (width : WidthStepStmt) (extinct : ExtinctStmt) (noExit : NoExitStmt)
    (survive : SurviveExitStmt) (agree : CoupleExitStmt) : StopExitStmt := by
  intro drift branch couple walk stateTree perron root lam hlam k h hk h4 hh ε hε hεk
  have h4h : 4 ≤ h := by omega
  have hs : 0 < sOf lam := by unfold ArwThreshold.sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold ArwThreshold.sOf
    rw [div_lt_one (by positivity)]
    linarith
  have hd : ∀ᶠ d : ℕ in atTop, 0 < d := eventually_gt_atTop 0
  have htau0 : ∀ d : ℕ, 0 < d → 0 < tauOf d := fun d hd => by
    unfold tauOf
    positivity
  have htau : Tendsto (fun d : ℕ => tauOf d) atTop (𝓝 0) := by
    have h2 : Tendsto (fun d : ℕ => ((2 * d : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun d => by simp only [id_eq]; omega) tendsto_id)
    refine (tendsto_inv_atTop_zero.comp h2).congr fun d => ?_
    simp [tauOf, one_div]
  have hpos : ∀ᶠ d in atTop, 0 < ε d := by
    filter_upwards [hεk, hd] with d h1 h2
    exact lt_of_lt_of_le (pow_pos (htau0 d h2) k) h1
  have hr : Tendsto (fun d => rh d lam h + ε d) atTop (𝓝 (sOf lam)) := by
    simpa using (root lam hlam h h4h).1.add hε
  have hIcc : ∀ᶠ d in atTop, rh d lam h + ε d ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hr.eventually (Ioo_mem_nhds hs hs1)] with d hd'
    exact ⟨hd'.1.le, hd'.2.le⟩
  obtain ⟨ρ, hρ, hag⟩ := agree couple lam hlam k h hk h4 hh
  have hclose : ∀ᶠ d in atTop, |rh d lam h + ε d - sOf lam| ≤ ρ := by
    filter_upwards [(Metric.tendsto_nhds.1 hr) ρ hρ] with d hd'
    rw [Real.dist_eq] at hd'
    exact hd'.le
  have hNE := noExit drift stateTree perron root count width lam hlam k h hk h4 hh ε hε hεk
  have hSE := survive branch stateTree root count extinct lam hlam k h hk h4 hh ε hε hεk
  have hBS := (branch lam hlam h h4h ε hε hpos).1
  -- the coupling error divided by `ε`
  have hEr : Tendsto (fun d => tauOf d ^ (2 * k + 1) / ε d) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d => tauOf d ^ (k + 1)) atTop (𝓝 0) := by
      simpa using htau.pow (k + 1)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hpos, hd] with d h2 h3
      exact div_nonneg (pow_nonneg (htau0 d h3).le _) h2.le
    · filter_upwards [hpos, hd, hεk] with d h2 h3 h4
      rw [div_le_iff₀ h2]
      have h5 : tauOf d ^ (2 * k + 1) = tauOf d ^ (k + 1) * tauOf d ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [h5]
      exact mul_le_mul_of_nonneg_left h4 (pow_nonneg (htau0 d h3).le _)
  set μ : ℕ → ℝ := fun d => (marksLaw d lam (rh d lam h + ε d) 1).real {ω | Up k h ω} with hμ
  set ν : ℕ → ℝ := fun d => (marksLaw d lam (rh d lam h + ε d) 1).real
    {ω | jumpTotal true (h : ℕ∞) ω = ⊤} with hν
  set a : ℕ → ℝ := fun d => (marksLaw d lam (rh d lam h + ε d) 1).real
    {ω | NoExit h ω h ((2 * d) ^ m₀ k) ((2 * d) ^ a₀ k)} with ha
  set b : ℕ → ℝ := fun d => (marksLaw d lam (rh d lam h + ε d) 1).real
    {ω | UpAt h ω h ((2 * d) ^ m₀ k) ((2 * d) ^ a₀ k) ∧ ¬ Surv h ω} with hb
  have hmain : ∀ᶠ d in atTop, |μ d - ν d| ≤ tauOf d ^ (2 * k + 1) + a d + b d ∧
      theta d lam (rh d lam h + ε d) ≤ μ d + a d + tauOf d ^ (2 * k + 1) := by
    filter_upwards [hag, hclose, hIcc, hd] with d hagd hcl hic hd0
    have hE := hagd _ hcl
    have : IsProbabilityMeasure (marksLaw d lam (rh d lam h + ε d) 1) := by
      unfold marksLaw markLaw
      infer_instance
    set P := marksLaw d lam (rh d lam h + ε d) 1 with hP
    set M := (2 * d) ^ m₀ k with hM
    set A := (2 * d) ^ a₀ k with hA
    set E : Set (Marks d) := {ω | ¬ ((UpAt ⊤ ω h M A ↔ UpAt h ω h M A) ∧
      (NoExit ⊤ ω h M A ↔ NoExit h ω h M A))} with hEdef
    have hUp : {ω : Marks d | Up k h ω} = {ω | UpAt ⊤ ω h M A} := by
      ext ω
      exact up_iff k h ω
    have hSurv : {ω : Marks d | jumpTotal true (h : ℕ∞) ω = ⊤} = {ω | Surv h ω} := by
      ext ω
      exact (jump d h ω).1
    have hsub : ∀ s t u : Set (Marks d), s ⊆ t ∪ u → P.real s ≤ P.real t + P.real u :=
      fun s t u hstu => (measureReal_mono hstu).trans (measureReal_union_le _ _)
    have h1 : μ d ≤ P.real {ω | UpAt h ω h M A} + P.real E := by
      simp only [hμ, ← hP, hUp]
      refine hsub _ _ _ fun ω hω => ?_
      by_cases hc : ω ∈ E
      · exact Or.inr hc
      · simp only [hEdef, Set.mem_ofPred_eq, not_not] at hc
        exact Or.inl (hc.1.1 hω)
    have h2 : P.real {ω | UpAt h ω h M A} ≤ μ d + P.real E := by
      simp only [hμ, ← hP, hUp]
      refine hsub _ _ _ fun ω hω => ?_
      by_cases hc : ω ∈ E
      · exact Or.inr hc
      · simp only [hEdef, Set.mem_ofPred_eq, not_not] at hc
        exact Or.inl (hc.1.2 hω)
    have h3 : P.real {ω | UpAt h ω h M A} ≤ ν d + b d := by
      simp only [hν, hb, ← hP, ← hM, ← hA, hSurv]
      refine hsub _ _ _ fun ω hω => ?_
      by_cases hc : Surv h ω
      · exact Or.inl hc
      · exact Or.inr ⟨hω, hc⟩
    have h4' : ν d ≤ P.real {ω | UpAt h ω h M A} + a d := by
      simp only [hν, ha, ← hP, ← hM, ← hA, hSurv]
      exact hsub _ _ _ fun ω hω => upAt_or_noExit hω _ _ _
    refine ⟨?_, ?_⟩
    · have ha0 : 0 ≤ a d := measureReal_nonneg
      have hb0 : 0 ≤ b d := measureReal_nonneg
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · -- the walk is the tree with full history
      have htheta : theta d lam (rh d lam h + ε d) = P.real {ω | newCount true ⊤ ω = ⊤} := by
        have hg : Measurable fun ω : Marks d => (newCount true ⊤ ω, jumpTotal true ⊤ ω) :=
          (meas d true ⊤).1.prodMk (meas d true ⊤).2
        have heq := walk d lam _ hd0 hlam hic
        rw [← hP] at heq
        have hf : Measurable fun ω : Env d => ((R ω : ℝ≥0∞), (J ω : ℝ≥0∞)) :=
          ((measurable_of_countable ((↑) : ℕ∞ → ℝ≥0∞)).comp (measR d).1).prodMk
            ((measurable_of_countable ((↑) : ℕ∞ → ℝ≥0∞)).comp (measR d).2)
        have hS : MeasurableSet {x : ℝ≥0∞ × ℝ≥0∞ | x.1 = ⊤} :=
          measurable_fst (measurableSet_singleton ⊤)
        have h5 : (law d lam (rh d lam h + ε d)).map
              (fun ω => ((R ω : ℝ≥0∞), (J ω : ℝ≥0∞))) {x : ℝ≥0∞ × ℝ≥0∞ | x.1 = ⊤}
            = (P.map fun ω : Marks d => (newCount true ⊤ ω, jumpTotal true ⊤ ω)) {x | x.1 = ⊤} := by
          rw [heq]
        rw [Measure.map_apply hf hS, Measure.map_apply hg hS] at h5
        have h6 : (fun ω => ((R ω : ℝ≥0∞), (J ω : ℝ≥0∞))) ⁻¹' {x : ℝ≥0∞ × ℝ≥0∞ | x.1 = ⊤}
            = {ω : Env d | R ω = ⊤} := by
          ext ω
          simp
        rw [h6] at h5
        unfold theta Measure.real
        rw [h5]
        rfl
      rw [htheta]
      have h7 : P.real {ω | newCount true ⊤ ω = ⊤}
          ≤ μ d + P.real {ω | NoExit ⊤ ω h M A} := by
        simp only [hμ, ← hP, hUp]
        refine hsub _ _ _ fun ω hω => ?_
        exact upAt_or_noExit ((jump d ⊤ ω).2 hω) _ _ _
      have h8 : P.real {ω | NoExit ⊤ ω h M A} ≤ a d + P.real E := by
        simp only [ha, ← hP, ← hM, ← hA]
        refine hsub _ _ _ fun ω hω => ?_
        by_cases hc : ω ∈ E
        · exact Or.inr hc
        · simp only [hEdef, Set.mem_ofPred_eq, not_not] at hc
          exact Or.inl (hc.2.1 hω)
      linarith
  have herr : Tendsto (fun d => tauOf d ^ (2 * k + 1) / ε d + a d / ε d + b d / ε d)
      atTop (𝓝 0) := by
    simpa using (hEr.add hNE).add hSE
  have hdiff : Tendsto (fun d => μ d / ε d - ν d / ε d) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hmain, hpos] with d h1 h2
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos h2, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right h1.1 h2.le
  have hμlim : Tendsto (fun d => μ d / ε d) atTop (𝓝 (1 / sOf lam)) := by
    have h1 := hdiff.add hBS
    rw [zero_add] at h1
    exact h1.congr fun d => by simp only [hν, sub_add_cancel]
  refine ⟨hμlim, fun δ hδ => ?_⟩
  have htot : Tendsto (fun d => μ d / ε d + a d / ε d + tauOf d ^ (2 * k + 1) / ε d)
      atTop (𝓝 (1 / sOf lam)) := by
    simpa using (hμlim.add hNE).add hEr
  have hlt : 1 / sOf lam < (1 + δ) / sOf lam :=
    div_lt_div_of_pos_right (by linarith) hs
  filter_upwards [hmain, hpos, htot.eventually (gt_mem_nhds hlt)] with d h1 h2 h3
  rw [← add_div, ← add_div, div_lt_iff₀ h2] at h3
  calc theta d lam (rh d lam h + ε d) ≤ μ d + a d + tauOf d ^ (2 * k + 1) := h1.2
    _ ≤ (1 + δ) / sOf lam * ε d := h3.le
    _ = (1 + δ) * ε d / sOf lam := by ring

end StopExitAssembly

section ReturnsAssembly

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

private lemma retained_of_alive {d : ℕ} (ω : Marks d) :
    ∀ k, Alive false ⊤ ω k → Retained ω k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h m hm
    by_cases hk : k = 0
    · subst hk
      exact absurd (Function.iterate_fixed (show parent 0 = 0 by unfold parent; rfl) m) hm
    · unfold Alive at h
      rw [data] at h
      simp only [hk, dite_false, Bool.and_eq_true] at h
      cases m with
      | zero => exact h.1.2
      | succ m =>
        rw [Function.iterate_succ_apply] at hm ⊢
        exact ih (parent k) (by unfold parent; omega) h.1.1 m hm

private lemma pos_unskel_skel {d : ℕ} (ω : Marks d) : ∀ k, pos (unskel (skel ω)) k = pos ω k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp only [pos]
    | succ k =>
      rw [pos, pos, ih (parent (k + 1)) (by unfold parent; omega)]
      rfl

theorem returnFacts_of_cut (seen : ReturnSeenStmt) (via : ReturnViaStmt) (law : ReturnLawStmt)
    (hit : TreeHitStmt) (least : LeastWStmt) (point : PointBoundStmt) : ReturnFacts := by
  refine ⟨seen least, via, law, fun p hp0 hp8 n => ?_⟩
  obtain ⟨C, hC⟩ := hit point p hp0 hp8 n
  refine ⟨C, fun d lam hd hlam v η => ?_⟩
  obtain ⟨hm, he⟩ := law d lam p hd hlam ⟨hp0.le, by linarith⟩ v η
  refine le_trans (measure_mono ?_) (le_trans (Measure.le_map_apply hm _) (he ▸ hC d lam hd))
  rintro z ⟨k, hk, ha, h0⟩
  have hR : Retained (walkMarks false (envFrom η v z.1) z.2) k := retained_of_alive _ k ha
  exact ⟨k, hk, hR, (pos_unskel_skel _ k).trans h0⟩

theorem neighbourStmt_of_cut (fin : WalkFiniteStmt) (rep : AxisRepStmt) (twalk : TreeWalkStmt)
    (tw : TreeWeakStmt) (mean : NbTreeMeanStmt) (unv : UnvisitedStmt) (join : NbJoinStmt) :
    NeighbourStmt :=
  fun conserv subcrit _ least meas wml wj wr =>
    join conserv (fin subcrit wml wj wr) (rep subcrit) (tw least (twalk least))
      (mean subcrit (rep subcrit)) (unv least meas) wml wr meas least

theorem threeRet_of_cut (a : ThreeProbGoal) (b : ThreeMeanGoal) : ThreeRetGoal := by
  intro lam hlam p hp0 hp8
  obtain ⟨C₁, ρ₁, d₁, hρ₁, h₁⟩ := a lam hlam p hp0 hp8
  obtain ⟨C₂, ρ₂, d₂, hρ₂, h₂⟩ := b lam hlam p hp0 hp8
  refine ⟨C₁ + C₂, min ρ₁ ρ₂, max d₁ d₂, lt_min hρ₁ hρ₂, fun d hd r hr => ?_⟩
  have A := h₁ d (le_trans (le_max_left _ _) hd) r (le_trans hr (min_le_left _ _))
  have B := h₂ d (le_trans (le_max_right _ _) hd) r (le_trans hr (min_le_right _ _))
  exact (abs_sub_le _ _ _).trans ((add_le_add A B).trans_eq (add_mul _ _ _).symm)

theorem firstReturnStmt_of_cut (fin : WalkFiniteStmt) (fresh : FreshStmt) (unv : UnvisitedStmt)
    (seen : ReturnSeenStmt) (via : ReturnViaStmt) (law : ReturnLawStmt) (hit : TreeHitStmt)
    (rmeas : RetMeasStmt) (two : TwoRetStmt) (same : SameRetStmt) (prob : ThreeProbStmt)
    (mean : ThreeMeanStmt) (long : LongRetStmt) (join : FirstJoinStmt) : FirstReturnStmt :=
  fun nb conserv subcrit point least meas wml wj wr =>
    have F := fin subcrit wml wj wr
    have Fr := fresh least meas
    have U := unv least meas
    have T := returnFacts_of_cut seen via law hit least point
    join conserv nb F least meas (rmeas least meas Fr) (two least meas Fr)
      (same conserv subcrit point F least meas Fr U T)
      (threeRet_of_cut (prob conserv subcrit point F least meas Fr T)
        (mean conserv subcrit F least meas U))
      (long conserv subcrit point F least meas Fr T)

theorem laterReturnStmt_of_cut (fin : WalkFiniteStmt) (fresh : FreshStmt) (unv : UnvisitedStmt)
    (seen : ReturnSeenStmt) (via : ReturnViaStmt) (law : ReturnLawStmt) (hit : TreeHitStmt)
    (rmeas : RetMeasStmt) (one : OneReturnStmt) (non : NonTwoStmt) (square : SquareStmt)
    (join : LaterJoinStmt) : LaterReturnStmt :=
  fun _ conserv subcrit point least meas wml wj wr =>
    have F := fin subcrit wml wj wr
    have Fr := fresh least meas
    have T := returnFacts_of_cut seen via law hit least point
    join conserv F least meas (rmeas least meas Fr) (one subcrit F least meas Fr T)
      (non subcrit F least meas Fr T)
      (square conserv subcrit F least meas Fr (unv least meas) T)

end ReturnsAssembly

/-- The pieces, one field each. -/
structure UpperOpen : Prop extends TailOpen where
  anyOrder : AnyOrderStmt
  -- two depths, rational form
  subcrit : SubcritStmt
  fullHistoryCouple : FullHistoryCoupleStmt
  fullHistoryPair : FullHistoryPairStmt
  rationalZero : RationalZeroStmt
  rationalNonneg : RationalNonnegStmt
  matrixSeries : MatrixSeriesStmt
  -- expansion
  conserv : ConservStmt
  releaseFin : ReleaseFinStmt
  releaseDet : ReleaseDetStmt
  releaseLaw : ReleaseLawStmt
  walkFinite : WalkFiniteStmt
  fresh : FreshStmt
  unvisited : UnvisitedStmt
  axisRep : AxisRepStmt
  treeWalk : TreeWalkStmt
  treeWeak : TreeWeakStmt
  returnSeen : ReturnSeenStmt
  returnVia : ReturnViaStmt
  returnLaw : ReturnLawStmt
  treeHit : TreeHitStmt
  nbTreeMean : NbTreeMeanStmt
  nbJoin : NbJoinStmt
  retMeas : RetMeasStmt
  twoRet : TwoRetStmt
  sameRet : SameRetStmt
  squareUpper : SquareUpperStmt
  squareLower : SquareLowerStmt
  otherRet : OtherRetStmt
  threeMean : ThreeMeanStmt
  longRet : LongRetStmt
  firstJoin : FirstJoinStmt
  oneReturn : OneReturnStmt
  nonTwo : NonTwoStmt
  square : SquareStmt
  laterJoin : LaterJoinStmt
  d4Means : D4MeansStmt
  d4Solve : D4SolveStmt
  compat : CompatStmt
  -- survival at the critical point
  branchSurvival : BranchSurvivalStmt
  -- stopping
  drift : DriftStmt
  measR : MeasRStmt
  jumpInf : JumpInfStmt
  count : CountStmt
  widthStep : WidthStepStmt
  extinct : ExtinctStmt
  noExit : NoExitStmt
  surviveExit : SurviveExitStmt
  coupleExit : CoupleExitStmt
  stopFar : FarStmt
  stopNear : NearStmt
  stopSelect : SelectStmt
  bfs : BfsStmt
  -- projected displacement
  moment : MomentStmt
  block : BlockStmt
  steer : SteerStmt
  oLump : OLumpStmt
  oCollide : OCollideStmt
  oFree : OFreeStmt
  tiltVar : TiltVarStmt
  oClass : OClassStmt
  oRead : OReadStmt
  oLaw : OLawStmt
  lemmaP : LemmaPStmt
  secondMoment : SecondMomentStmt
  -- trials
  lossCap : LossCapStmt
  freshStep : FreshStepStmt
  descBound : DescBoundStmt
  hitFar : HitFarStmt
  crossFar : CrossFarStmt
  sameFar : SameFarStmt
  nearHit : NearHitStmt
  nearEdge : NearEdgeStmt
  closeCount : CloseCountStmt
  nearEnd : NearEndStmt
  treeRead : TreeReadStmt
  kept : KeptStmt
  machine : MachineStmt
  trial : TrialStmt
  percOnce : PercOnceStmt
  percCircuit : PercCircuitStmt
  percAnimal : PercAnimalStmt
  thin : ThinStmt
  fromFrontier : FromFrontierStmt
  concat : ConcatStmt
  survivalAsm : SurvivalAsmStmt
  upperBoundAsm : UpperBoundAsmStmt

theorem upper_of_pieces (o : UpperOpen) : UpperStatement := by
  obtain ⟨walkReading, walkTree, stateTree, treeChain, perron, rhRoot, couple, projected,
    _, _, tail⟩ := tail_chain o.toTailOpen
  have rational : ModelRationalStatement := rationalStmt_of_cut o.rationalZero o.rationalNonneg o.matrixSeries
    treeChain o.stateRank perron rhRoot
  have fullHistory : FullHistoryStatement := fullHistoryStmt_of_cut o.fullHistoryCouple o.fullHistoryPair
    o.pointBound o.subcrit
  have conserv : ConservGoal := o.conserv walkReading o.subcrit o.leastW o.measW
  have release : ReleaseGoal := releaseStmt_of_cut o.releaseFin o.releaseDet o.releaseLaw
    conserv walkReading o.subcrit o.leastW o.measW
  have walkMark : WalkMarkLawGoal := o.walkMarkLaw o.adaptiveRead o.gapLaw
  have odoTree : OdoTreeGoal := o.odoTree o.walkMatch
  have odoStack : OdoStackGoal := o.odoStack o.leastW
  have walkJump : WalkJumpStmt := fun d seed κ ω' _ hinf =>
    (odoTree d seed κ ω').1.trans (odoStack d seed κ hinf).1.symm
  have walkRange : WalkRangeGoal := o.walkRange odoTree odoStack
  have neighbour : NeighbourGoal := (neighbourStmt_of_cut o.walkFinite o.axisRep o.treeWalk o.treeWeak o.nbTreeMean o.unvisited o.nbJoin) conserv o.subcrit o.pointBound o.leastW o.measW walkMark
    walkJump walkRange
  have first : FirstReturnGoal := (firstReturnStmt_of_cut o.walkFinite o.fresh o.unvisited o.returnSeen o.returnVia o.returnLaw o.treeHit o.retMeas o.twoRet o.sameRet
    (threeProbStmt_of_cut o.squareUpper o.squareLower o.otherRet) o.threeMean o.longRet o.firstJoin) neighbour conserv o.subcrit o.pointBound o.leastW
    o.measW walkMark walkJump walkRange
  have later : LaterReturnGoal := (laterReturnStmt_of_cut o.walkFinite o.fresh o.unvisited o.returnSeen o.returnVia o.returnLaw o.treeHit o.retMeas o.oneReturn o.nonTwo o.square o.laterJoin) neighbour conserv o.subcrit o.pointBound o.leastW
    o.measW walkMark walkJump walkRange
  have d4Means : D4MeansGoal := o.d4Means conserv release first later fullHistory
  have d4 : D4ExpansionGoal := o.d4Solve d4Means walkReading fullHistory rational rhRoot
  have expansion : RhExpansionStatement := o.compat fullHistory rational rhRoot d4
  have branchSurvival : BranchSurvivalGoal :=
    o.branchSurvival projected perron rhRoot stateTree o.stateRank
  have stopExit : StopExitGoal :=
    stopExit_of o.measTree o.measR o.jumpInf o.count o.widthStep o.extinct o.noExit
      o.surviveExit o.coupleExit o.drift branchSurvival couple walkTree stateTree perron rhRoot
  have stopFrontier : StopFrontierGoal := stopFrontier_of o.stopFar o.stopNear o.stopSelect
    o.pointBound couple stopExit rhRoot
  have tiltMix : TiltMixGoal := tiltMix_of_cut o.oLump o.oCollide o.oFree perron o.stateRank
  have tiltVar : TiltVarGoal := o.tiltVar tiltMix perron
  have lemmaP : LemmaPGoal :=
    o.lemmaP (o.steer (o.block o.moment)) tiltMix tiltVar (manyToOne_of_cut o.vstep o.oLump o.oClass o.oRead o.oLaw stateTree) perron
  have second : SecondMomentGoal := o.secondMoment stateTree perron o.vstep
  have trial : TrialGoal :=
    o.trial lemmaP second rhRoot perron (o.lossCap second rhRoot perron)
      ((lossInterior_of_pieces o.freshStep o.descBound o.hitFar o.crossFar o.sameFar o.nearHit o.nearEdge o.vstep o.vlaw) o.pointBound stateTree rhRoot perron second)
      ((lossEnd_of_pieces o.closeCount o.freshStep o.descBound o.hitFar o.crossFar o.sameFar o.nearEnd o.vstep o.vlaw) o.pointBound stateTree second rhRoot perron) (trialCouple_of_pieces o.treeRead o.kept o.machine o.adaptiveRead o.closeCount)
  have fromFrontier : FromFrontierGoal := o.fromFrontier o.thin trial (perc_of o.percOnce o.percCircuit o.percAnimal)
    rhRoot
  have survival : SurvivalStatement :=
    o.survivalAsm (o.concat o.anyOrder) fromFrontier o.bfs stopExit stopFrontier rhRoot
  exact ⟨expansion, survival, tail, o.upperBoundAsm survival expansion⟩

#print axioms upper_of_pieces

end ArwHighDim.Seeded
