/- `eq:loc`: the threshold is `r_h` up to any power of `ε`. -/
import LongRange.StageBLimitPieces

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

theorem LocPiece_holds : LocPiece := by
  intro hM _ hSec hUp hDepth hMono hBelow hSus d hd lam hlam q h hq hqh
  obtain ⟨hR, hC, hE, hMon, hMeas, hBr, hMass, _⟩ := hM
  obtain ⟨hsum, c₁, C₁, hc₁, hcC, hw⟩ := hMass d hd
  have hC₁ : 0 < C₁ := hc₁.trans_le hcC
  obtain ⟨C₂, α₂, hC₂, hα₂, hsec⟩ := hSec d hd lam hlam h (hq.trans hqh)
  obtain ⟨Cs, αs, hCs, hαs, hsus⟩ := hSus d hd lam hlam q h hq hqh
  obtain ⟨H, hqH, hH⟩ : ∃ H, q ≤ H ∧ 10 * (seedB d q + q + 1) < H :=
    ⟨max q (10 * (seedB d q + q + 1) + 1), le_max_left _ _, by omega⟩
  obtain ⟨αT, hαT, hT⟩ := hUp d hd lam hlam q H (by omega) hH
  obtain ⟨CD, αD, hCD, hαD, hD⟩ := hDepth d hd lam hlam q h H hq hqh hqH
  obtain ⟨αB, hαB, hB⟩ := hBelow d hd lam hlam
  have hs : 0 < sOf lam := div_pos hlam (by linarith)
  have hu : 0 < uOf lam := by
    have : sOf lam < 1 := (div_lt_one (by linarith)).2 (by linarith)
    unfold uOf; linarith
  have hsu : sOf lam + uOf lam = 1 := by unfold uOf; ring
  obtain ⟨e₀, he₀, h1, h2, h3, h4, h5⟩ : ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1 ∧ e₀ ≤ 1 / (4 * C₂) ∧
      e₀ ≤ 1 / (2 * Cs) ∧ e₀ ≤ sOf lam / 2 ∧ e₀ ≤ uOf lam := by
    refine ⟨min 1 (min (1 / (4 * C₂)) (min (1 / (2 * Cs)) (min (sOf lam / 2) (uOf lam)))),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
        (lt_min (by positivity) hu)))
    all_goals simp [min_le_iff]
  refine ⟨CD + 1 + Cs, min α₂ (min αs (min αT (min αD (min αB (min (1 / 4) (e₀ / C₁)))))),
    by positivity, lt_min hα₂ (lt_min hαs (lt_min hαT (lt_min hαD (lt_min hαB
      (lt_min (by norm_num) (div_pos he₀ hC₁)))))), fun α hα => ?_⟩
  obtain ⟨hα0, hα⟩ := hα
  simp only [le_min_iff] at hα
  obtain ⟨a2, as, aT, aD, aB, a4, ae⟩ := hα
  obtain ⟨hlow, hupe, hP, hP1⟩ := hw α ⟨hα0, a4⟩
  have he : 0 < eps d α := (mul_pos hc₁ hα0).trans_le hlow
  have hee : eps d α ≤ e₀ := by
    refine hupe.trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ hC₁).1 ae
  set e := eps d α with hedef
  have he1 : e ≤ 1 := hee.trans h1
  -- the second order of `r_h`
  have hret : 0 ≤ returnTwo d α ∧ returnTwo d α ≤ e := by
    have hf : ∀ x : Site d, 0 ≤ stepP α x * stepP α (-x) ∧
        stepP α x * stepP α (-x) ≤ stepP α x * e := fun x =>
      ⟨mul_nonneg (hP x).1 (hP (-x)).1,
        mul_le_mul_of_nonneg_left ((hP (-x)).2.1) (hP x).1⟩
    have hsm : Summable fun x : Site d => stepP α x * stepP α (-x) :=
      Summable.of_nonneg_of_le (fun x => (hf x).1) (fun x => (hf x).2) (hP1.summable.mul_right e)
    refine ⟨tsum_nonneg fun x => (hf x).1, ?_⟩
    have := hsm.tsum_le_tsum (fun x => (hf x).2) (hP1.summable.mul_right e)
    rwa [tsum_mul_right, hP1.tsum_eq, one_mul] at this
  have hrs : |rCrit d lam α h - sOf lam| ≤ e / 2 := by
    have h6 := abs_le.1 (hsec α ⟨hα0, a2⟩)
    rw [← hedef] at h6
    have h7 : C₂ * e ≤ 1 / 4 := by
      have := (le_div_iff₀ (by positivity)).1 (hee.trans h2)
      linarith
    have h8 : C₂ * e ^ 3 ≤ e / 4 := by
      have h9 : e ^ 2 ≤ 1 := pow_le_one₀ he.le he1
      nlinarith [mul_le_mul h7 h9 (sq_nonneg e) (by norm_num : (0 : ℝ) ≤ 1 / 4),
        mul_le_mul_of_nonneg_left (mul_le_mul h7 h9 (sq_nonneg e) (by norm_num : (0 : ℝ) ≤ 1 / 4))
          he.le]
    have h10 : sOf lam * uOf lam ≤ 1 / 4 := by
      nlinarith [sq_nonneg (sOf lam - uOf lam)]
    have h11 : sOf lam * uOf lam * returnTwo d α ≤ 1 / 4 * e :=
      mul_le_mul h10 hret.2 hret.1 (by norm_num)
    have h12 : 0 ≤ sOf lam * uOf lam * returnTwo d α :=
      mul_nonneg (mul_nonneg hs.le hu.le) hret.1
    rw [abs_le]
    constructor <;> linarith [h6.1, h6.2]
  have hgap : Cs * e ^ q ≤ e / 2 := by
    have h6 : e ^ q ≤ e ^ 2 := pow_le_pow_of_le_one he.le he1 (by omega)
    have h7 : e * (2 * Cs) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hee.trans h3)
    nlinarith [mul_le_mul_of_nonneg_left h6 hCs.le, mul_le_mul_of_nonneg_left h7 he.le]
  have hq0 : 0 ≤ e ^ q := pow_nonneg he.le q
  have hrs' := abs_le.1 hrs
  have hes : e ≤ sOf lam / 2 := hee.trans h4
  have heu : e ≤ uOf lam := hee.trans h5
  -- no survival below `r_h - C ε ^ q` in the range of the susceptibility
  have hzero : ∀ r : ℝ, |r - sOf lam| ≤ 2 * e → r < rCrit d lam α h - Cs * e ^ q →
      theta d lam α r = 0 := by
    intro r hr hlt
    have hfin := hsus α ⟨hα0, as⟩ (Finsupp.single 0 1) (by simp) r hr hlt
    have hm : Measurable fun ω : Env d => range (addInit (Finsupp.single 0 1) ω.1) ω.2 :=
      (hMeas.2.1 d _).2
    have hm' : Measurable fun ω : Env d =>
        (range (addInit (Finsupp.single 0 1) ω.1) ω.2 : ℝ≥0∞) :=
      (measurable_of_countable (fun n : ℕ∞ => (n : ℝ≥0∞))).comp hm
    have hint : ∫⁻ ω, (range (addInit (Finsupp.single 0 1) ω.1) ω.2 : ℝ≥0∞) ∂law d lam α r
        ≠ ⊤ := by
      intro htop
      rw [← hedef, htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne'] at hfin
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hfin)
    have hae := ae_lt_top hm' hint
    have hsub : ∀ ω : Env d, R ω ≤ range (addInit (Finsupp.single 0 1) ω.1) ω.2 := by
      intro ω
      rw [R, (hBr d _ _).2.2.2, (hBr d _ _).2.2.2]
      refine Set.encard_le_encard ?_
      refine ((hMon hR hC hE (Site d)).1 (fun _ => 1) (fun _ => 1) _ _ _ _ (fun _ => le_rfl)
        (fun _ => le_rfl) (fun _ _ => ?_) fun x => ?_).2
      · exact Or.inl rfl
      · by_cases hx : x = 0
        · subst hx
          cases h0 : ω.1 0 <;> simp [seedInit, addInit, h0, confRank]
        · simp [seedInit, addInit, hx]
    have h0 : law d lam α r {ω | R ω = ⊤} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae)
      have htop : range (addInit (Finsupp.single 0 1) ω.1) ω.2 = ⊤ :=
        top_le_iff.1 (hω ▸ hsub ω)
      simp [htop]
    rw [theta, measureReal_def, h0, ENNReal.toReal_zero]
  have hlower : rCrit d lam α h - Cs * e ^ q ≤ rhoStar d lam α := by
    obtain ⟨_, r₁, hr₁, hθ⟩ := hB α ⟨hα0, aB⟩
    refine le_csInf ⟨r₁, ⟨hr₁.1, hr₁.2.le⟩, hθ⟩ fun r hr => ?_
    by_contra hlt
    rw [not_le] at hlt
    refine hr.2.ne' ?_
    have hq2 : 0 ≤ Cs * e ^ q := mul_nonneg hCs.le hq0
    by_cases hr2 : sOf lam - 2 * e ≤ r
    · refine hzero r (abs_le.2 ⟨by linarith, by linarith⟩) hlt
    · have hz : theta d lam α (sOf lam - 2 * e) = 0 := by
        refine hzero _ (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
      refine le_antisymm (hz ▸ ?_) measureReal_nonneg
      exact hMono d lam α r _ hd hlam ⟨hα0, a4⟩ hr.1.1 (by linarith) (by linarith)
  have hupper : rhoStar d lam α ≤ rCrit d lam α h + (CD + 1) * e ^ q := by
    have h6 := hT α ⟨hα0, aT⟩
    have h7 := (abs_le.1 (hD α ⟨hα0, aD⟩)).2
    rw [← hedef] at h6 h7
    linarith
  have h13 : 0 ≤ Cs * e ^ q := mul_nonneg hCs.le hq0
  have h14 : 0 ≤ (CD + 1) * e ^ q := mul_nonneg (by positivity) hq0
  rw [abs_le]
  constructor <;> linarith

end StageB
end ArwLongrange
