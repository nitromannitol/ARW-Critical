import HighDimSeeded.Proofs.ReleaseDet
import HighDimSeeded.Proofs.Shared.HeldRet
import HighDimSeeded.Proofs.Shared.RunK
import ArwDensity.StackProb

/-!
The first return (`d4:lem:expansion`, l.258-264): the probability of a return is the sum of four
parts (two steps, four steps in two ways, longer), and each part has been estimated.
-/

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

namespace FirstJoin

open HeldRet

variable {d : ℕ} {κ : KEnv d}

private lemma short_of_two {v : Site d} (h : TwoRet v 0 κ) : ShortRet v κ := by
  obtain ⟨h0, e, hr⟩ := h
  refine ⟨h0, {nbr v e}, by simp, ?_, by simpa using hr⟩
  rw [Finset.mem_singleton]
  exact (nbr_ne_self v e).symm

private lemma short_of_same {v : Site d} (h : SameRet v κ) : ShortRet v κ := by
  obtain ⟨h0, e, f, hne, hr⟩ := h
  refine ⟨h0, {nbr v e, nbr (nbr v e) f}, Finset.card_le_two.trans (by norm_num), ?_,
    by simpa using hr⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h)
  · exact nbr_ne_self v e h.symm
  · exact hne h.symm

private lemma mul_le_unit {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 := by
  have := mul_le_mul hx hy hy0 zero_le_one
  linarith

open scoped Classical in
/-- The sum over `v` of the probabilities of a two-step return, by the bits of the neighbours. -/
private lemma two_sum {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) [IsFiniteMeasure (lawK d lam r p)]
    (hB : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (least : LeastWStmt) (meas : MeasWStmt)
    (rm : RetMeasGoal) (two : TwoRetGoal)
    (hsum : Summable fun v : Site d => pRel d lam r p v 0) :
    (∑' v : Site d, (lawK d lam r p).real {κ | TwoRet v 0 κ})
      = uOf lam * p * tauOf d * (p * tauOf d) *
        (uOf lam * (2 * d) * (∑' v : Site d, pRel d lam r p v 0)
          + (1 - uOf lam * p * tauOf d) *
            ∑' v : Site d, ∫ κ, (if v ∈ VisitedK nbr (δ₀ d) κ then
              ∑ e : Fin d × Bool,
                ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ)
              else 0) ∂lawK d lam r p) := by
  set μ := lawK d lam r p with hμ
  set u := uOf lam
  set τ := tauOf d
  set N : Site d → ℝ := fun v => ∫ κ, (if v ∈ VisitedK nbr (δ₀ d) κ then
      ∑ e : Fin d × Bool,
        ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ)
      else 0) ∂μ with hN
  have key : ∀ v : Site d,
      μ.real {κ | TwoRet v 0 κ}
          = u * p * τ * (p * τ) * (u * (2 * d) * pRel d lam r p v 0 + (1 - u * p * τ) * N v)
        ∧ 0 ≤ N v ∧ N v ≤ 2 * d * pRel d lam r p v 0 := by
    intro v
    set G : KEnv d → ℝ := fun κ => ∑ e : Fin d × Bool,
      ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ) with hG
    set I : KEnv d → ℝ := fun κ => if Held v 0 κ then 1 else 0 with hI
    have hH : NullMeasurableSet {κ : KEnv d | Held v 0 κ} μ :=
      (((rm d lam r p hd hlam hr hp hB v).1) 0).1
    have hIm : AEMeasurable I μ := by
      have : I = Set.indicator {κ : KEnv d | Held v 0 κ} (fun _ => (1 : ℝ)) := by
        funext κ
        simp only [hI, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [this]
      exact aemeasurable_const.indicator₀ hH
    have hGm : Measurable G := by
      refine Finset.measurable_sum _ fun e _ => ?_
      have hset := (((meas (Site d) d nbr Set.univ {v} (δ₀ d)).2 (nbr v e)).2.1) (some 0)
      have : (fun κ : KEnv d =>
            ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ))
          = fun κ => if (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e) = some 0 then 0 else 1 := by
        funext κ
        by_cases h : (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e) = some 0 <;> simp [occW, h]
      rw [this]
      exact Measurable.ite hset measurable_const measurable_const
    have hG0 : ∀ κ, 0 ≤ G κ := fun κ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hG1 : ∀ κ, G κ ≤ 2 * d := by
      intro κ
      refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun e _ => ?_).trans (le_of_eq ?_)
      · exact_mod_cast Bool.toNat_le _
      · simp [mul_comm]
    have hI0 : ∀ κ, 0 ≤ I κ ∧ I κ ≤ 1 := fun κ => by
      simp only [hI]
      split <;> norm_num
    have hIi : Integrable I μ :=
      Integrable.of_bound hIm.aestronglyMeasurable 1 (Eventually.of_forall fun κ => by
        rw [Real.norm_of_nonneg (hI0 κ).1]
        exact (hI0 κ).2)
    have hIGi : Integrable (fun κ => I κ * G κ) μ := by
      refine Integrable.of_bound (hIm.mul hGm.aemeasurable).aestronglyMeasurable (2 * d)
        (Eventually.of_forall fun κ => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hI0 κ).1 (hG0 κ))]
      exact (mul_le_of_le_one_left (hG0 κ) (hI0 κ).2).trans (hG1 κ)
    have hIint : ∫ κ, I κ ∂μ = pRel d lam r p v 0 := by
      have : I = Set.indicator {κ : KEnv d | Held v 0 κ} (fun _ => (1 : ℝ)) := by
        funext κ
        simp only [hI, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [this, integral_indicator₀ hH, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    have hNv : N v = ∫ κ, I κ * G κ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hB] with κ hκ
      have det : Held v 0 κ ↔ v ∈ VisitedK nbr (δ₀ d) κ :=
        ((ReleaseDetStmt_holds least d κ hκ v).1 0).trans
          (ReleaseDetStmt_holds least d κ hκ v).2.2.2.1.symm
      by_cases h : v ∈ VisitedK nbr (δ₀ d) κ
      · have h' : Held v 0 κ := det.2 h
        simp only [hI, ite_eq_left h, ite_eq_left h', one_mul, hG]
      · have h' : ¬Held v 0 κ := fun c => h (det.1 c)
        simp only [hI, ite_eq_right h, ite_eq_right h', zero_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [two d lam r p hd hlam hr hp hB v]
      have : ∀ κ : KEnv d, (if Held v 0 κ then
            ∑ e : Fin d × Bool, u * p * τ * (p * τ * (u + (1 - u * p * τ)
              * ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ)))
          else 0)
          = u * p * τ * (p * τ) * (u * (2 * d) * I κ + (1 - u * p * τ) * (I κ * G κ)) := by
        intro κ
        by_cases h : Held v 0 κ
        · simp only [hI, ite_eq_left h, one_mul, hG, mul_one]
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          push_cast
          ring
        · simp only [hI, ite_eq_right h, zero_mul, mul_zero, add_zero]
      refine (integral_congr_ae (Eventually.of_forall this)).trans ?_
      rw [integral_const_mul, integral_add (hIi.const_mul _) (hIGi.const_mul _),
        integral_const_mul, integral_const_mul, hIint, ← hNv]
    · rw [hNv]
      exact integral_nonneg fun κ => mul_nonneg (hI0 κ).1 (hG0 κ)
    · rw [hNv, ← hIint, ← integral_const_mul]
      refine integral_mono hIGi (hIi.const_mul _) fun κ => ?_
      dsimp only
      rw [mul_comm (2 * (d : ℝ))]
      exact mul_le_mul_of_nonneg_left (hG1 κ) (hI0 κ).1
  have hNs : Summable N :=
    Summable.of_nonneg_of_le (fun v => (key v).2.1) (fun v => (key v).2.2)
      (hsum.mul_left (2 * (d : ℝ)))
  rw [tsum_congr fun v => (key v).1, tsum_mul_left,
    (hsum.mul_left _).tsum_add (hNs.mul_left _), tsum_mul_left, tsum_mul_left]

end FirstJoin

open HeldRet FirstJoin in
open scoped Classical in
theorem FirstJoinStmt_holds : FirstJoinStmt := by
  intro hcons hnb hfin least meas rm two hsame hthree hlong lam hlam p hp0 hp8
  obtain ⟨C0, ρ0, d0, hρ0, h0⟩ := hcons lam hlam p hp0 hp8
  obtain ⟨CN, ρN, dN, hρN, hN⟩ := hnb lam hlam p hp0 hp8
  obtain ⟨CS, ρS, dS, hρS, hS⟩ := hsame lam hlam p hp0 hp8
  obtain ⟨CT, ρT, dT, hρT, hT⟩ := hthree lam hlam p hp0 hp8
  obtain ⟨CL, ρL, dL, hρL, hL⟩ := hlong lam hlam p hp0 hp8
  obtain ⟨_, hF⟩ := hfin lam hlam p hp0 hp8 0
  set s := sOf lam with hs
  have hs0 : 0 < s := by rw [hs]; unfold sOf; positivity
  have hs1 : s < 1 := by
    rw [hs]; unfold sOf; rw [div_lt_one (by linarith)]; linarith
  set ρ := min (min s (1 - s)) (min ρ0 (min ρN (min ρS (min ρT ρL)))) with hρ
  set D := max 1 (max d0 (max dN (max dS (max dT dL)))) with hD
  refine ⟨CL + CS + CT + CN + 4, ρ, D, ?_, fun d hd r hr => ?_⟩
  · exact lt_min (lt_min hs0 (by linarith))
      (lt_min hρ0 (lt_min hρN (lt_min hρS (lt_min hρT hρL))))
  have hρ' : ρ ≤ s ∧ ρ ≤ 1 - s ∧ ρ ≤ ρ0 ∧ ρ ≤ ρN ∧ ρ ≤ ρS ∧ ρ ≤ ρT ∧ ρ ≤ ρL := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hρ, min_le_iff]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hρ'
  have hd' : 1 ≤ d ∧ d0 ≤ d ∧ dN ≤ d ∧ dS ≤ d ∧ dT ≤ d ∧ dL ≤ d := by
    simp only [hD, max_le_iff] at hd
    exact hd
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hd'
  have hdpos : 0 < d := e1
  have hrabs := abs_le.1 hr
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hrabs.1], by linarith [hrabs.2]⟩
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  obtain ⟨hsum, hTm, hT1, -⟩ := h0 d e2 r (hr.trans r3)
  have NB := hN d e3 r (hr.trans r4)
  have SB := hS d e4 r (hr.trans r5)
  have TB := hT d e5 r (hr.trans r6)
  have LB := hL d e6 r (hr.trans r7)
  have WB := (hF d r hdpos hr01).1
  have hI : IsProbabilityMeasure (instrLaw d lam) :=
    isProbabilityMeasure_instrLaw d lam hdpos hlam
  have hA : IsProbabilityMeasure (coin r) := RunK.isProb_coin hr01
  have hprob : IsProbabilityMeasure (lawK d lam r p) := RunK.isProb_lawKV hdpos hlam hr01
  have RM := fun v => rm d lam r p hdpos hlam hr01 hp01 WB v
  have split : ∀ v : Site d, pRel d lam r p v 1
      = (lawK d lam r p).real {κ | Held v 1 κ ∧ ¬ShortRet v κ}
        + (lawK d lam r p).real {κ | TwoRet v 0 κ}
        + (lawK d lam r p).real {κ | SameRet v κ ∧ ¬TwoRet v 0 κ}
        + (lawK d lam r p).real {κ | ShortRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ} := by
    intro v
    have h1 := split_real (lawK d lam r p) (fun κ => Held v 1 κ) (fun κ => ShortRet v κ)
      (RM v).2.2
    have h2 := split_real (lawK d lam r p) (fun κ => ShortRet v κ) (fun κ => TwoRet v 0 κ)
      ((RM v).1 0).2
    have h3 := split_real (lawK d lam r p) (fun κ => ShortRet v κ ∧ ¬TwoRet v 0 κ)
      (fun κ => SameRet v κ) (RM v).2.1
    have c1 : (lawK d lam r p).real {κ | Held v 1 κ ∧ ShortRet v κ}
        = (lawK d lam r p).real {κ | ShortRet v κ} := by
      refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [WB] with κ hκ
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      obtain ⟨h0, S, -, -, hR⟩ := h
      exact held_next least hκ h0 hR
    have c2 : {κ : KEnv d | ShortRet v κ ∧ TwoRet v 0 κ} = {κ | TwoRet v 0 κ} := by
      ext κ
      exact ⟨fun h => h.2, fun h => ⟨short_of_two h, h⟩⟩
    have c3 : {κ : KEnv d | (ShortRet v κ ∧ ¬TwoRet v 0 κ) ∧ SameRet v κ}
        = {κ | SameRet v κ ∧ ¬TwoRet v 0 κ} := by
      ext κ
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨short_of_same h.1, h.2⟩, h.1⟩⟩
    have c4 : {κ : KEnv d | (ShortRet v κ ∧ ¬TwoRet v 0 κ) ∧ ¬SameRet v κ}
        = {κ | ShortRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ} := by
      ext κ
      exact and_assoc
    unfold pRel
    rw [c1] at h1
    rw [c2] at h2
    rw [c3, c4] at h3
    rw [h1, h2, h3]
    ring
  have below : ∀ (P : Site d → KEnv d → Prop), (∀ v κ, P v κ → Held v 0 κ) →
      Summable fun v : Site d => (lawK d lam r p).real {κ | P v κ} := by
    intro P hP
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun v => measureReal_mono (fun κ h => hP v κ h)) hsum
  have sL := below (fun v κ => Held v 1 κ ∧ ¬ShortRet v κ) fun _ _ h => held_prev h.1
  have sC := below (fun v κ => TwoRet v 0 κ) fun _ _ h => h.1
  have sS := below (fun v κ => SameRet v κ ∧ ¬TwoRet v 0 κ) fun _ _ h => h.1.1
  have sT := below (fun v κ => ShortRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ) fun _ _ h => h.1.1
  have total : (∑' v : Site d, pRel d lam r p v 1)
      = (∑' v : Site d, (lawK d lam r p).real {κ | Held v 1 κ ∧ ¬ShortRet v κ})
        + (∑' v : Site d, (lawK d lam r p).real {κ | TwoRet v 0 κ})
        + (∑' v : Site d, (lawK d lam r p).real {κ | SameRet v κ ∧ ¬TwoRet v 0 κ})
        + ∑' v : Site d,
            (lawK d lam r p).real {κ | ShortRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ} := by
    rw [tsum_congr split, ((sL.add sC).add sS).tsum_add sT, (sL.add sC).tsum_add sS,
      sL.tsum_add sC]
  have hC := two_sum hdpos hlam hr01 hp01 WB least meas rm two hsum
  rw [← hTm] at hC
  have L0 : 0 ≤ ∑' v : Site d, (lawK d lam r p).real {κ | Held v 1 κ ∧ ¬ShortRet v κ} :=
    tsum_nonneg fun _ => measureReal_nonneg
  set T := Tm d lam r p with hTdef
  set N := ∑' v : Site d, ∫ κ, (if v ∈ VisitedK nbr (δ₀ d) κ then
      ∑ e : Fin d × Bool,
        ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ)
      else 0) ∂lawK d lam r p with hNdef
  set L := ∑' v : Site d, (lawK d lam r p).real {κ | Held v 1 κ ∧ ¬ShortRet v κ} with hLdef
  set S2 := ∑' v : Site d, (lawK d lam r p).real {κ | SameRet v κ ∧ ¬TwoRet v 0 κ} with hS2
  set S3 := ∑' v : Site d,
    (lawK d lam r p).real {κ | ShortRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ} with hS3
  set u := uOf lam with hu
  have hus : u = 1 - s := rfl
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  set τ := tauOf d with hτ
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast e1
  have h2d : 2 * (d : ℝ) * τ = 1 := by
    rw [hτ]; unfold tauOf; field_simp
  have hτ0 : 0 < τ := by rw [hτ]; unfold tauOf; positivity
  have hτ1 : τ ≤ 1 := by
    rw [hτ]; unfold tauOf; rw [div_le_one (by positivity)]; linarith
  dsimp only
  set m := u + r with hm
  set Cr := r * s - r * m + r * (s - r) with hCr
  set E := N - (r * (2 * d) + p * Cr) * T with hE
  have hEb : |E| ≤ CN * τ := NB
  have hC' : (∑' v : Site d, (lawK d lam r p).real {κ | TwoRet v 0 κ})
      = u * p ^ 2 * τ * (u * T + (1 - u * p * τ) * ((r + p * τ * Cr) * T + τ * E)) := by
    have hτN : τ * N = (r + p * τ * Cr) * T + τ * E := by
      rw [hE]; linear_combination (r * T) * h2d
    rw [hC, ← hτN]
    linear_combination (u * p ^ 2 * τ * u * T) * h2d
  have hτ3 : 0 < τ ^ 3 := pow_pos hτ0 3
  have nonneg : ∀ {x C : ℝ}, 0 ≤ x → x ≤ C * τ ^ 3 → 0 ≤ C := fun h1 h2 =>
    nonneg_of_mul_nonneg_left (h1.trans h2) hτ3
  have CL0 : 0 ≤ CL := nonneg L0 LB
  have CS0 : 0 ≤ CS := nonneg (abs_nonneg _) SB
  have CT0 : 0 ≤ CT := nonneg (abs_nonneg _) TB
  have CN0 : 0 ≤ CN := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hEb) hτ0
  have hCr4 : |Cr| ≤ 4 := by
    have a := hr01.1
    have b := hr01.2
    have h1 : r * s ≤ 1 := mul_le_unit b hs0.le hs1.le
    have h2 : r * m ≤ 2 := by
      have : r * m ≤ 1 * 2 := mul_le_mul b (by linarith) (by linarith) zero_le_one
      linarith
    have h3 : |r * (s - r)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg a]
      exact mul_le_unit b (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h4 : 0 ≤ r * s := mul_nonneg a hs0.le
    have h5 : 0 ≤ r * m := mul_nonneg a (by linarith)
    have h6 := abs_le.1 h3
    rw [hCr, abs_le]
    exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have hp1 : p ≤ 1 := hp01.2
  have hupτ : 0 ≤ u * p * τ ∧ u * p * τ ≤ 1 :=
    ⟨by have := hp0.le; positivity, mul_le_unit (mul_le_unit hu1 hp0.le hp1) hτ0.le hτ1⟩
  have err1 : |u ^ 2 * p ^ 4 * Cr * τ ^ 3 * T| ≤ 4 * τ ^ 3 * T := by
    have hT0 : 0 ≤ T := by linarith
    have a : u ^ 2 * p ^ 4 ≤ 1 :=
      mul_le_unit (pow_le_one₀ hu0 hu1) (by positivity) (pow_le_one₀ hp0.le hp1)
    have a0 : 0 ≤ u ^ 2 * p ^ 4 := by positivity
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg a0, abs_of_pos hτ3, abs_of_nonneg hT0]
    have : u ^ 2 * p ^ 4 * |Cr| ≤ 4 := by
      have := mul_le_mul a hCr4 (abs_nonneg _) zero_le_one
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hτ3.le) hT0
  have err2 : |u * p ^ 2 * τ ^ 2 * (1 - u * p * τ) * E| ≤ CN * τ ^ 3 := by
    have a : u * p ^ 2 * (1 - u * p * τ) ≤ 1 :=
      mul_le_unit (mul_le_unit hu1 (by positivity) (pow_le_one₀ hp0.le hp1))
        (by linarith [hupτ.2]) (by linarith [hupτ.1])
    have a0 : 0 ≤ u * p ^ 2 * (1 - u * p * τ) :=
      mul_nonneg (by positivity) (by linarith [hupτ.2])
    have : u * p ^ 2 * τ ^ 2 * (1 - u * p * τ) * E
        = (u * p ^ 2 * (1 - u * p * τ)) * (τ ^ 2 * E) := by ring
    rw [this, abs_mul, abs_of_nonneg a0, abs_mul, abs_of_nonneg (sq_nonneg τ)]
    calc _ ≤ 1 * (τ ^ 2 * (CN * τ)) := by
          exact mul_le_mul a (mul_le_mul_of_nonneg_left hEb (sq_nonneg τ))
            (by positivity) zero_le_one
      _ = CN * τ ^ 3 := by ring
  have hT0 : 0 < T := by linarith
  set M := u * p ^ 2 * m * τ
    + (u * p ^ 3 * (Cr - u * r) + u * p ^ 4 * ((u ^ 2 + r) * m + m ^ 3)) * τ ^ 2 with hM
  have hsplit : (∑' v : Site d, pRel d lam r p v 1) - M * T
      = L + (S2 - u * p ^ 4 * ((u ^ 2 + r) * (u + r)) * τ ^ 2 * T)
        + (S3 - u * p ^ 4 * (u + r) ^ 3 * τ ^ 2 * T)
        - u ^ 2 * p ^ 4 * Cr * τ ^ 3 * T
        + u * p ^ 2 * τ ^ 2 * (1 - u * p * τ) * E := by
    rw [total, hC', hM, hm]
    ring
  have main : |(∑' v : Site d, pRel d lam r p v 1) - M * T|
      ≤ (CL + CS + CT + CN + 4) * τ ^ 3 * T := by
    rw [hsplit]
    have a1 := abs_le.1 (show |S2 - u * p ^ 4 * ((u ^ 2 + r) * (u + r)) * τ ^ 2 * T|
      ≤ CS * τ ^ 3 from SB)
    have a2 := abs_le.1 (show |S3 - u * p ^ 4 * (u + r) ^ 3 * τ ^ 2 * T| ≤ CT * τ ^ 3 from TB)
    have a3 := abs_le.1 err1
    have a4 := abs_le.1 err2
    have big : (CL + CS + CT + CN) * τ ^ 3 ≤ (CL + CS + CT + CN) * τ ^ 3 * T :=
      le_mul_of_one_le_right (mul_nonneg (by linarith) hτ3.le) hT1
    have LB' : L ≤ CL * τ ^ 3 := LB
    rw [abs_le]
    exact ⟨by linarith [a1.1, a2.1, a3.2, a4.1], by linarith [a1.2, a2.2, a3.1, a4.2]⟩
  have : (∑' v : Site d, pRel d lam r p v 1) / T - M
      = ((∑' v : Site d, pRel d lam r p v 1) - M * T) / T := by
    field_simp
  rw [this, abs_div, abs_of_pos hT0, div_le_iff₀ hT0]
  exact main

end ArwHighDim.Seeded
