/-
`ThetaMonoPiece` (lines 311 and 313): the survival probability does not decrease with the density
of sleepers.

For fixed instructions more sleepers means more particles, so `MonotonePiece` and `BridgePiece` give
more visited sites. The two laws of the sleepers are coupled site by site.
-/
import LongRange.StageBLimitPieces
import LongRange.MarkLaws
import LongRange.StepLaw

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- Two coins, the second showing `true` whenever the first does. -/
private noncomputable def coinPair (p q : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal p • Measure.dirac (true, true)
    + ENNReal.ofReal (q - p) • Measure.dirac (false, true)
    + ENNReal.ofReal (1 - q) • Measure.dirac (false, false)

private lemma coinPair_fst {p q : ℝ} (h1 : p ≤ q) (h2 : q ≤ 1) :
    (coinPair p q).map Prod.fst = coin p := by
  refine Measure.ext_of_singleton fun c => ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton _)]
  have e : ENNReal.ofReal (q - p) + ENNReal.ofReal (1 - q) = ENNReal.ofReal (1 - p) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.2 h1) (sub_nonneg.2 h2),
      show q - p + (1 - q) = 1 - p by ring]
  cases c <;> simp [coinPair, coin, e]

private lemma coinPair_snd {p q : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ q) :
    (coinPair p q).map Prod.snd = coin q := by
  refine Measure.ext_of_singleton fun c => ?_
  rw [Measure.map_apply measurable_snd (measurableSet_singleton _)]
  have e : ENNReal.ofReal p + ENNReal.ofReal (q - p) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1), add_sub_cancel]
  cases c <;> simp [coinPair, coin, e]

private lemma coinPair_prob {p q : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ q) (h2 : q ≤ 1) :
    IsProbabilityMeasure (coinPair p q) := by
  have := Short.MarkLaws.coin_prob h0 (h1.trans h2)
  constructor
  rw [← measure_univ (μ := coin p), ← coinPair_fst h1 h2,
    Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]

private lemma coinPair_ae (p q : ℝ) : ∀ᵐ c ∂coinPair p q, c.1 = true → c.2 = true := by
  rw [ae_iff]
  simp [coinPair]

/-- More sleepers are more particles, so the single seed visits more sites. -/
private lemma range_seed_mono (hRun : RunPiece) (hCmp : ComparisonPiece) (hExt : ExtendPiece)
    (hMono : MonotonePiece) (hBr : BridgePiece) (d : ℕ) (a a' : Site d → Bool)
    (ins : Site d → ℕ → Step d) (ha : ∀ x, a x = true → a' x = true) :
    ArwLongrange.range (seedInit a) ins ≤ ArwLongrange.range (seedInit a') ins := by
  rw [(hBr d (seedInit a) ins).2.2.2, (hBr d (seedInit a') ins).2.2.2]
  refine ENat.toENNReal_le.1 (ENat.toENNReal_le.2 (Set.encard_le_encard ?_))
  refine ((hMono hRun hCmp hExt (Site d)).1 (fun _ => 1) (fun _ => 1) (ofSteps ins) (ofSteps ins)
    (seedInit a) (seedInit a') (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => Or.inl rfl) ?_).2
  intro x
  unfold seedInit
  split_ifs with h0 h1 h2 h2
  · exact le_rfl
  · exact le_rfl
  · exact absurd (ha x h1) h2
  · exact Nat.zero_le _
  · exact le_rfl

theorem ThetaMonoPiece_holds : ThetaMonoPiece := by
  rintro ⟨hRun, hCmp, hExt, hMono, hMeas, hBr, hW, -⟩ d lam α r r' hd hlam hα hr hrr hr'
  have hst := (hW d hd).2
  obtain ⟨_, _, _, _, hstep⟩ := hst
  have hst := hstep α hα
  have : IsProbabilityMeasure (stepLaw d α) :=
    Short.StepLawFacts.prob α (fun y => (hst.2.2.1 y).1) hst.2.2.2
  have : IsProbabilityMeasure (instrLawP d lam α) := by
    have hs : Measurable (some : Site d → Step d) := .of_discrete
    have : IsProbabilityMeasure ((stepLaw d α).map some) :=
      (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
    refine ⟨?_⟩
    have h0 := Short.MarkLaws.sOf_nonneg hlam
    have h1 := Short.MarkLaws.sOf_lt_one hlam
    simp only [instrLawP, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
      mul_one]
    rw [← ENNReal.ofReal_add h0 (by unfold uOf; linarith)]
    simp [uOf]
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr (hrr.trans hr')
  have : IsProbabilityMeasure (coin r') := Short.MarkLaws.coin_prob (hr.trans hrr) hr'
  have : IsProbabilityMeasure (coinPair r r') := coinPair_prob hr hrr hr'
  set I := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLawP d lam α
    with hI
  set Q := Measure.infinitePi fun _ : Site d => coinPair r r' with hQ
  -- the law at either density is an image of the law of the coupled sleepers and the instructions
  have key : ∀ (c : Bool × Bool → Bool) (t : ℝ) [IsProbabilityMeasure (coin t)],
      (coinPair r r').map c = coin t →
        theta d lam α t = (Q.prod I).real {p | R (fun x => c (p.1 x), p.2) = ⊤} := by
    intro c t _ hc
    have hcm : Measurable c := .of_discrete
    have hF : Measurable fun f : Site d → Bool × Bool => fun x => c (f x) := by fun_prop
    have hQc : Q.map (fun f x => c (f x)) = Measure.infinitePi fun _ : Site d => coin t := by
      rw [hQ, Measure.infinitePi_map_pi (μ := fun _ : Site d => coinPair r r') (fun _ => hcm), hc]
    have hlaw : law d lam α t = (Q.prod I).map (Prod.map (fun f x => c (f x)) id) := by
      rw [← Measure.map_prod_map Q I hF measurable_id, hQc, Measure.map_id]
      rfl
    unfold theta
    rw [hlaw, map_measureReal_apply (hF.prodMap measurable_id)
      (s := {ω : Env d | R ω = ⊤}) ((hMeas.2.2 d).2 (measurableSet_singleton ⊤))]
    rfl
  rw [key Prod.fst r (coinPair_fst hrr hr'), key Prod.snd r' (coinPair_snd hr hrr)]
  have hle : ∀ᵐ f ∂Q, ∀ x, (f x).1 = true → (f x).2 = true := by
    refine ae_all_iff.2 fun x => ?_
    have h := coinPair_ae r r'
    rw [← Measure.infinitePi_map_eval (fun _ : Site d => coinPair r r') x, ← hQ] at h
    exact ae_of_ae_map (measurable_pi_apply x).aemeasurable h
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hle' : ∀ᵐ p ∂(Q.prod I), ∀ x, (p.1 x).1 = true → (p.1 x).2 = true :=
    Measure.quasiMeasurePreserving_fst.ae hle
  filter_upwards [hle'] with p hp h
  have h' : R (fun x => (p.1 x).1, p.2) = ⊤ := h
  exact top_le_iff.1 (h' ▸ range_seed_mono hRun hCmp hExt hMono hBr d _ _ p.2 hp)

end StageB
end ArwLongrange
