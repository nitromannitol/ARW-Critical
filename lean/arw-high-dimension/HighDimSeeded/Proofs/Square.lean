import HighDimSeeded.Proofs.SquareExc
import HighDimSeeded.Proofs.Shared.RetReduce
import HighDimSeeded.Proofs.Shared.RetPast

/-!
Two releases in a row which both come back by a two-step path (`SquareStmt`, l.259-266).

* That the first release came back by two steps is read off the past (`RetPast.twoRet_iff_past`).
* `Sq_sq`: given the walk after the weak stabilization, both returns have the square of the
  probability of one, up to the sites whose bits the first release changes.
* `Sq_occ`: the neighbours not visited by the weak run have independent bits.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ}

local instance Sq_msOpt : MeasurableSpace (Option ℕ) := ⊤

local instance Sq_msRead : MeasurableSpace (Option (Instr d × Bool)) := ⊤

/-! ### The first two chosen lists -/

lemma Sq_rel0 (κ : KEnv d) (hκ : WalkBounded κ) (v : Site d) :
    LegalW nbr Set.univ {v} (δ₀ d) κ (relList v κ 0) ∧
      StableW nbr Set.univ {v} (δ₀ d) κ (relList v κ 0) := by
  refine ⟨?_, fun x _ => RetReduce.stable_relList hκ v 0 x⟩
  change LegalW nbr Set.univ {v} (δ₀ d) κ (relExt {v} κ [])
  unfold relExt
  split_ifs with h
  · intro k hk
    exact ⟨Set.mem_univ _, h.choose_spec.1 k (by simpa using hk)⟩
  · exact fun k hk => absurd hk (by simp)

lemma Sq_rel1 (κ : KEnv d) (v : Site d) (hH : Held v 0 κ) :
    ∃ l : List (Site d), relList v κ 1 = relList v κ 0 ++ v :: l ∧
      ∀ (k : ℕ) (hk : k < l.length), keepsW {v} l[k]
        < actives ((runListK nbr (δ₀ d) κ (relList v κ 0 ++ v :: l.take k)).1 l[k]) := by
  have e : relList v κ 1 = relExt {v} κ (relList v κ 0 ++ [v]) := by
    change (if 0 < actives ((runListK nbr (δ₀ d) κ (relList v κ 0)).1 v)
      then relExt {v} κ (relList v κ 0 ++ [v]) else relList v κ 0) = _
    exact ite_eq_left hH
  rw [e]
  unfold relExt
  split_ifs with h
  · refine ⟨h.choose, by rw [List.append_assoc]; rfl, fun k hk => ?_⟩
    have := h.choose_spec.1 k hk
    simpa only [List.append_assoc, List.singleton_append] using this
  · exact ⟨[], rfl, fun k hk => absurd hk (by simp)⟩

/-! ### The past and the unused stacks -/

private lemma Sq_probs {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (lawK d lam r p) ∧ IsProbabilityMeasure (stackLaw d lam p) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hc : coin r = coin01 r := by
    unfold coin01
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have : IsProbabilityMeasure (coin r) := by rw [hc]; infer_instance
  unfold lawK lawKV stackLaw
  exact ⟨inferInstance, inferInstance⟩

/-- The unused stacks are integrated first, with the law of new stacks. -/
private lemma Sq_fresh (F : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (j : ℕ)
    (G : RetPast.Past d × Sq_Xi d → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ κ, G (kPast v κ j, kShift κ (relCount v κ j)) ∂lawK d lam r p
      = ∫⁻ κ, ∫⁻ ξ, G (kPast v κ j, ξ) ∂stackLaw d lam p ∂lawK d lam r p := by
  obtain ⟨hm, hmap⟩ := F d lam r p hd hlam hr hp hfin v j
  obtain ⟨_, _⟩ := Sq_probs (p := p) hd hlam hr
  have hmk : AEMeasurable (fun κ => kPast v κ j) (lawK d lam r p) :=
    measurable_fst.comp_aemeasurable hm
  have hG' : Measurable fun w => ∫⁻ ξ, G (w, ξ) ∂stackLaw d lam p :=
    Measurable.lintegral_prod_right' hG
  rw [← lintegral_map' hG.aemeasurable hm, hmap, lintegral_prod _ hG.aemeasurable,
    lintegral_map' hG'.aemeasurable hmk]

/-! ### The bits of the neighbours -/

/-- The bit of the `f`-th neighbour of `v` after the weak stabilization at `v`. -/
private noncomputable def Sq_bit (v : Site d) (f : Fin d × Bool) (κ : KEnv d) : ℝ :=
  ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v f)).toNat : ℝ)

open scoped Classical in
/-- The `f`-th neighbour of `v` is visited. -/
private noncomputable def Sq_seen (v : Site d) (f : Fin d × Bool) (κ : KEnv d) : ℝ :=
  if nbr v f ∈ VisitedK nbr (δ₀ d) κ then 1 else 0

open scoped Classical in
private noncomputable def Sq_vis (v : Site d) (κ : KEnv d) : ℝ :=
  if v ∈ VisitedK nbr (δ₀ d) κ then 1 else 0

private lemma Sq_bit_01 (v : Site d) (f : Fin d × Bool) (κ : KEnv d) :
    0 ≤ Sq_bit v f κ ∧ Sq_bit v f κ ≤ 1 := by
  unfold Sq_bit
  cases occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v f) <;> simp

private lemma Sq_seen_01 (v : Site d) (f : Fin d × Bool) (κ : KEnv d) :
    0 ≤ Sq_seen v f κ ∧ Sq_seen v f κ ≤ 1 := by
  unfold Sq_seen
  split_ifs <;> simp

private lemma Sq_vis_01 (v : Site d) (κ : KEnv d) : 0 ≤ Sq_vis v κ ∧ Sq_vis v κ ≤ 1 := by
  unfold Sq_vis
  split_ifs <;> simp

private lemma Sq_meas_vis (v : Site d) : Measurable (Sq_vis v) := by
  classical
  exact Measurable.ite (Sq_meas_visited v) measurable_const measurable_const

private lemma Sq_meas_seen (v : Site d) (f : Fin d × Bool) : Measurable (Sq_seen v f) := by
  classical
  exact Measurable.ite (Sq_meas_visited _) measurable_const measurable_const

private lemma Sq_meas_bit (hM : MeasWStmt) (v : Site d) (f : Fin d × Bool) :
    Measurable (Sq_bit v f) := by
  have h1 : Measurable fun κ : KEnv d => (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v f) :=
    measurable_to_countable' fun o =>
      ((hM (Site d) d nbr Set.univ {v} (δ₀ d)).2 (nbr v f)).2.1 o
  exact (measurable_from_top (f := fun o : Option ℕ => ((decide (o ≠ some 0)).toNat : ℝ))).comp h1

private lemma Sq_int {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (g : α → ℝ) (hg : Measurable g) (C : ℝ) (h : ∀ a, |g a| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs]
    exact h a)

private theorem Sq_mul_le_one {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] {a b : R}
    (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

/-- The product of the bits at the sites of `W`: their mean on `v` visited is that of independent
bits, up to the chance that the weak run visits one of them. -/
private lemma Sq_occ (U : UnvisitedGoal) (hM : MeasWStmt) {lam r p : ℝ} (hd : 0 < d)
    (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (f g : Fin d × Bool) :
    |(∫ κ, Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ) ∂lawK d lam r p)
        - r ^ ({nbr v f, nbr v g} : Finset (Site d)).card
          * ∫ κ, Sq_vis v κ ∂lawK d lam r p|
      ≤ (∫ κ, Sq_vis v κ * Sq_seen v f κ ∂lawK d lam r p)
        + ∫ κ, Sq_vis v κ * Sq_seen v g κ ∂lawK d lam r p := by
  classical
  obtain ⟨_, _⟩ := Sq_probs (p := p) hd hlam hr
  set W : Finset (Site d) := {nbr v f, nbr v g} with hW
  set μ := lawK d lam r p with hμ
  set χ : Bool → ℝ := fun b => (b.toNat : ℝ) with hχ
  set G : (W → Bool) → ℝ := fun b => ∏ w : W, χ (b w) with hG
  set V : Set (KEnv d) := {κ | v ∈ VisitedK nbr (δ₀ d) κ} with hV
  set N : Set (KEnv d) := {κ | ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ} with hN
  have hVm : MeasurableSet V := Sq_meas_visited v
  have hNm : MeasurableSet N := by
    have : N = ⋂ w ∈ W, {κ | w ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ}ᶜ := by
      ext κ
      simp [hN]
    rw [this]
    exact MeasurableSet.biInter W.countable_toSet fun w _ =>
      (((hM (Site d) d nbr Set.univ {v} (δ₀ d)).2 w).1).compl
  have hr1 : ∫ b, G b ∂(Measure.pi fun _ : W => coin01 r) = r ^ W.card := by
    have h1 : ∫ c, χ c ∂coin01 r = r := by
      have e : coin01 r = coin r := by
        unfold coin01
        rw [min_eq_left hr.2, max_eq_right hr.1]
      have : IsProbabilityMeasure (coin r) := e ▸ inferInstance
      rw [e, integral_fintype (Integrable.of_finite), Fintype.sum_bool]
      simp [hχ, coin, measureReal_def, hr.1]
    rw [hG, integral_fintype_prod_eq_prod (fun _ : W => χ), Finset.prod_const, h1,
      Finset.card_univ, Fintype.card_coe]
  have hprod : ∀ κ, G (fun w => occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 w)
      = Sq_bit v f κ * Sq_bit v g κ := by
    intro κ
    have h1 : G (fun w => occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 w)
        = ∏ w ∈ W, χ (occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 w) :=
      Finset.prod_coe_sort W fun w => χ (occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 w)
    rw [h1]
    by_cases hfg : nbr v f = nbr v g
    · have hW1 : W = {nbr v f} := by simp [hW, hfg]
      have hb : Sq_bit v g κ = Sq_bit v f κ := by simp [Sq_bit, hfg]
      rw [hW1, Finset.prod_singleton, hb]
      change _ = χ _ * χ _
      cases occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v f) <;> simp [hχ]
    · rw [hW, Finset.prod_pair hfg]
      rfl
  have hA := U d lam r p hd hlam hr hp hfin v W G
  rw [← hμ, hr1] at hA
  set A : ℝ := μ.real (V ∩ N) with hAdef
  rw [show {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ
      ∧ ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ} = V ∩ N from rfl, ← hAdef] at hA
  have hmeas : Measurable fun κ => Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ) :=
    (Sq_meas_vis v).mul ((Sq_meas_bit hM v f).mul (Sq_meas_bit hM v g))
  have hb01 : ∀ κ, 0 ≤ Sq_bit v f κ * Sq_bit v g κ ∧ Sq_bit v f κ * Sq_bit v g κ ≤ 1 :=
    fun κ => ⟨mul_nonneg (Sq_bit_01 v f κ).1 (Sq_bit_01 v g κ).1,
      Sq_mul_le_one (Sq_bit_01 v f κ).2 (Sq_bit_01 v g κ).1 (Sq_bit_01 v g κ).2⟩
  have hint : Integrable (fun κ => Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ)) μ := by
    refine Sq_int μ _ hmeas 1 fun κ => ?_
    rw [abs_of_nonneg (mul_nonneg (Sq_vis_01 v κ).1 (hb01 κ).1)]
    exact Sq_mul_le_one (Sq_vis_01 v κ).2 (hb01 κ).1 (hb01 κ).2
  have hmain : ∫ κ in N, Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ) ∂μ = A * r ^ W.card := by
    rw [← hA, ← integral_indicator hNm]
    refine integral_congr_ae (ae_of_all _ fun κ => ?_)
    by_cases h1 : κ ∈ N
    · rw [Set.indicator_of_mem h1]
      by_cases h2 : v ∈ VisitedK nbr (δ₀ d) κ
      · have h3 : v ∈ VisitedK nbr (δ₀ d) κ ∧ ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ :=
          ⟨h2, h1⟩
        simp only [Sq_vis, ite_eq_left h2, one_mul, ite_eq_left h3, hprod]
      · have h3 : ¬(v ∈ VisitedK nbr (δ₀ d) κ
            ∧ ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ) := fun h => h2 h.1
        simp only [Sq_vis, ite_eq_right h2, zero_mul, ite_eq_right h3]
    · have h3 : ¬(v ∈ VisitedK nbr (δ₀ d) κ
          ∧ ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ) := fun h => h1 h.2
      rw [Set.indicator_of_notMem h1]
      simp only [ite_eq_right h3]
  -- the rest: some site of `W` is visited by the weak run
  have hbad : ∀ κ, κ ∉ N → Sq_vis v κ ≤ Sq_vis v κ * Sq_seen v f κ
      + Sq_vis v κ * Sq_seen v g κ := by
    intro κ hκ
    have h1 : ∃ w ∈ W, w ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ := by
      by_contra h
      exact hκ fun w hw hv => h ⟨w, hw, hv⟩
    obtain ⟨w, hw, -, l, hl, hpos⟩ := h1
    have hwK : w ∈ VisitedK nbr (δ₀ d) κ :=
      ⟨l, fun k hk => lt_of_le_of_lt (Nat.zero_le _) (hl k hk).2, hpos⟩
    have h2 : 1 ≤ Sq_seen v f κ + Sq_seen v g κ := by
      rw [hW, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · have : Sq_seen v f κ = 1 := ite_eq_left hwK
        linarith [(Sq_seen_01 v g κ).1]
      · have : Sq_seen v g κ = 1 := ite_eq_left hwK
        linarith [(Sq_seen_01 v f κ).1]
    rw [← mul_add]
    exact le_mul_of_one_le_right (Sq_vis_01 v κ).1 h2
  have hseen : ∀ h, Integrable (fun κ => Sq_vis v κ * Sq_seen v h κ) μ := by
    intro h
    refine Sq_int μ _ ((Sq_meas_vis v).mul (Sq_meas_seen v h)) 1 fun κ => ?_
    rw [abs_of_nonneg (mul_nonneg (Sq_vis_01 v κ).1 (Sq_seen_01 v h κ).1)]
    exact Sq_mul_le_one (Sq_vis_01 v κ).2 (Sq_seen_01 v h κ).1 (Sq_seen_01 v h κ).2
  have hvi : Integrable (Sq_vis v) μ := by
    refine Sq_int μ _ (Sq_meas_vis v) 1 fun κ => ?_
    rw [abs_of_nonneg (Sq_vis_01 v κ).1]
    exact (Sq_vis_01 v κ).2
  have hout : ∫ κ in Nᶜ, Sq_vis v κ ∂μ
      ≤ (∫ κ, Sq_vis v κ * Sq_seen v f κ ∂μ) + ∫ κ, Sq_vis v κ * Sq_seen v g κ ∂μ := by
    rw [← integral_add (hseen f) (hseen g), ← integral_indicator hNm.compl]
    refine integral_mono (hvi.indicator hNm.compl) ((hseen f).add (hseen g)) fun κ => ?_
    by_cases h : κ ∈ Nᶜ
    · rw [Set.indicator_of_mem h]
      exact hbad κ h
    · rw [Set.indicator_of_notMem h]
      exact add_nonneg (mul_nonneg (Sq_vis_01 v κ).1 (Sq_seen_01 v f κ).1)
        (mul_nonneg (Sq_vis_01 v κ).1 (Sq_seen_01 v g κ).1)
  have hPN : ∫ κ in N, Sq_vis v κ ∂μ = A := by
    have e : Sq_vis v = V.indicator 1 := by
      funext κ
      simp only [Sq_vis, hV, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [e, hAdef, ← integral_indicator hNm, Set.indicator_indicator, Set.inter_comm]
    exact integral_indicator_one (hVm.inter hNm)
  have hP := integral_add_compl hNm hvi
  have hE := integral_add_compl hNm hint
  have hrest0 : 0 ≤ ∫ κ in Nᶜ, Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ) ∂μ :=
    integral_nonneg fun κ => mul_nonneg (Sq_vis_01 v κ).1 (hb01 κ).1
  have hrest1 : ∫ κ in Nᶜ, Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ) ∂μ
      ≤ ∫ κ in Nᶜ, Sq_vis v κ ∂μ :=
    integral_mono hint.integrableOn hvi.integrableOn fun κ =>
      mul_le_of_le_one_right (Sq_vis_01 v κ).1 (hb01 κ).2
  have hout0 : 0 ≤ ∫ κ in Nᶜ, Sq_vis v κ ∂μ := integral_nonneg fun κ => (Sq_vis_01 v κ).1
  have hrc0 : 0 ≤ r ^ W.card := pow_nonneg hr.1 _
  have hrc1 : r ^ W.card ≤ 1 := pow_le_one₀ hr.1 hr.2
  rw [hPN] at hP
  rw [hmain] at hE
  rw [← hE, ← hP]
  set R := ∫ κ in Nᶜ, Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ) ∂μ
  set O := ∫ κ in Nᶜ, Sq_vis v κ ∂μ
  have h1 : A * r ^ W.card + R - r ^ W.card * (A + O) = R - r ^ W.card * O := by ring
  have h2 : r ^ W.card * O ≤ O := mul_le_of_le_one_left hout0 hrc1
  have h3 : 0 ≤ r ^ W.card * O := mul_nonneg hrc0 hout0
  rw [h1]
  refine le_trans ?_ hout
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### The square of the probability of one return -/

/-- The algebra: `Φ = u τ² p² (u D + c Σ b)` with `D = 1 / τ`, and the two moments of `Σ b`. -/
private lemma Sq_alg {u τ p c r D P a E1 E2 : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hτ : 0 < τ)
    (hD : D * τ = 1) (hp0 : 0 ≤ p) (hp8 : p < 1 / 8) (hc : c = 1 - u * p * τ) (hτ1 : τ ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hP : 0 ≤ P) (ha : 0 ≤ a) (h1 : |E1 - D * r * P| ≤ 2 * a)
    (h2 : |E2 - D ^ 2 * r ^ 2 * P| ≤ 2 * D * a + D * P) :
    |(u * τ ^ 2 * p ^ 2) ^ 2 * ((u * D) ^ 2 * P + 2 * (u * D) * c * E1 + c ^ 2 * E2)
        - u ^ 2 * p ^ 4 * (u + r) ^ 2 * τ ^ 2 * P| ≤ τ ^ 3 * (6 * a + 2 * P) := by
  have hD0 : 0 < D := by
    by_contra h
    have : D * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hτ.le
    linarith
  have hp1 : p ≤ 1 := by linarith
  have hupt : u * p * τ ≤ τ * (1 / 8) := by
    have h : u * p ≤ 1 / 8 := by
      calc u * p ≤ 1 * p := mul_le_mul_of_nonneg_right hu1 hp0
        _ ≤ 1 / 8 := by linarith
    calc u * p * τ ≤ 1 / 8 * τ := mul_le_mul_of_nonneg_right h hτ.le
      _ = τ * (1 / 8) := by ring
  have hupt0 : 0 ≤ u * p * τ := mul_nonneg (mul_nonneg hu0 hp0) hτ.le
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hk : (u * τ ^ 2 * p ^ 2) ^ 2 ≤ τ ^ 4 := by
    have h : u * p ^ 2 ≤ 1 := by
      have : p ^ 2 ≤ 1 := pow_le_one₀ hp0 hp1
      exact Sq_mul_le_one hu1 (pow_nonneg hp0 _) this
    have h' : u * τ ^ 2 * p ^ 2 ≤ τ ^ 2 := by
      calc u * τ ^ 2 * p ^ 2 = (u * p ^ 2) * τ ^ 2 := by ring
        _ ≤ 1 * τ ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = τ ^ 2 := one_mul _
    calc (u * τ ^ 2 * p ^ 2) ^ 2 ≤ (τ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
      _ = τ ^ 4 := by ring
  set k := (u * τ ^ 2 * p ^ 2) ^ 2 with hkdef
  -- the error from the two moments
  have herr : |2 * (u * D) * c * (E1 - D * r * P) + c ^ 2 * (E2 - D ^ 2 * r ^ 2 * P)|
      ≤ 6 * D * a + D * P := by
    have huc : u * c ≤ 1 := Sq_mul_le_one hu1 hc0 hc1
    have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
    have e1 : |2 * (u * D) * c * (E1 - D * r * P)| ≤ 4 * D * a := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (u * D) * c)]
      calc 2 * (u * D) * c * |E1 - D * r * P| ≤ 2 * (u * D) * c * (2 * a) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (u * c) * (4 * D * a) := by ring
        _ ≤ 1 * (4 * D * a) := mul_le_mul_of_nonneg_right huc (by positivity)
        _ = 4 * D * a := one_mul _
    have e2 : |c ^ 2 * (E2 - D ^ 2 * r ^ 2 * P)| ≤ 2 * D * a + D * P := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2)]
      calc c ^ 2 * |E2 - D ^ 2 * r ^ 2 * P| ≤ 1 * (2 * D * a + D * P) :=
            mul_le_mul hc2 h2 (abs_nonneg _) zero_le_one
        _ = 2 * D * a + D * P := one_mul _
    refine (abs_add_le _ _).trans ?_
    linarith
  have hkerr : |k * (2 * (u * D) * c * (E1 - D * r * P) + c ^ 2 * (E2 - D ^ 2 * r ^ 2 * P))|
      ≤ τ ^ 3 * (6 * a + P) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ k)]
    calc k * |_| ≤ τ ^ 4 * (6 * D * a + D * P) :=
          mul_le_mul hk herr (abs_nonneg _) (by positivity)
      _ = τ ^ 3 * (D * τ) * (6 * a + P) := by ring
      _ = τ ^ 3 * (6 * a + P) := by rw [hD, mul_one]
  -- the main term
  have hmain : |k * D ^ 2 * (u + c * r) ^ 2 * P - u ^ 2 * p ^ 4 * (u + r) ^ 2 * τ ^ 2 * P|
      ≤ τ ^ 3 * P := by
    have hDτ : D ^ 2 * τ ^ 2 = 1 := by rw [← mul_pow, hD, one_pow]
    have e : k * D ^ 2 * (u + c * r) ^ 2 * P - u ^ 2 * p ^ 4 * (u + r) ^ 2 * τ ^ 2 * P
        = u ^ 2 * p ^ 4 * τ ^ 2 * P * ((u + c * r) ^ 2 - (u + r) ^ 2) := by
      have : k * D ^ 2 = u ^ 2 * p ^ 4 * τ ^ 2 * (D ^ 2 * τ ^ 2) := by
        rw [hkdef]
        ring
      rw [this, hDτ]
      ring
    have hsq : |(u + c * r) ^ 2 - (u + r) ^ 2| ≤ τ := by
      have e' : (u + c * r) ^ 2 - (u + r) ^ 2 = -(u * p * τ * r * (2 * u + r + c * r)) := by
        rw [hc]
        ring
      have hs : 2 * u + r + c * r ≤ 4 := by
        have : c * r ≤ 1 := Sq_mul_le_one hc1 hr0 hr1
        linarith
      have hs0 : 0 ≤ 2 * u + r + c * r := by
        have := mul_nonneg hc0 hr0
        linarith
      rw [e', abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hupt0 hr0) hs0)]
      calc u * p * τ * r * (2 * u + r + c * r) ≤ τ * (1 / 8) * 1 * 4 :=
            mul_le_mul (mul_le_mul hupt hr1 hr0 (by positivity)) hs hs0 (by positivity)
        _ ≤ τ := by linarith
    have hup : u ^ 2 * p ^ 4 ≤ 1 :=
      Sq_mul_le_one (pow_le_one₀ hu0 hu1) (pow_nonneg hp0 _) (pow_le_one₀ hp0 hp1)
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 * p ^ 4 * τ ^ 2 * P)]
    calc u ^ 2 * p ^ 4 * τ ^ 2 * P * |(u + c * r) ^ 2 - (u + r) ^ 2|
        ≤ 1 * τ ^ 2 * P * τ := by
          refine mul_le_mul ?_ hsq (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hup (by positivity)) hP
      _ = τ ^ 3 * P := by ring
  have hsplit : k * ((u * D) ^ 2 * P + 2 * (u * D) * c * E1 + c ^ 2 * E2)
      - u ^ 2 * p ^ 4 * (u + r) ^ 2 * τ ^ 2 * P
      = (k * D ^ 2 * (u + c * r) ^ 2 * P - u ^ 2 * p ^ 4 * (u + r) ^ 2 * τ ^ 2 * P)
        + k * (2 * (u * D) * c * (E1 - D * r * P) + c ^ 2 * (E2 - D ^ 2 * r ^ 2 * P)) := by
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add hmain hkerr).trans_eq ?_)
  ring

/-- The mean of `Φ²` on `v` visited. -/
private lemma Sq_sq (U : UnvisitedGoal) (hM : MeasWStmt) {lam r p : ℝ} (hd : 0 < d)
    (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp8 : p < 1 / 8) (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) :
    |(∫ κ, Sq_vis v κ * (∑ f : Fin d × Bool, uOf lam * p * tauOf d * (p * tauOf d *
          (uOf lam + (1 - uOf lam * p * tauOf d) * Sq_bit v f κ))) ^ 2 ∂lawK d lam r p)
        - uOf lam ^ 2 * p ^ 4 * (uOf lam + r) ^ 2 * tauOf d ^ 2
          * ∫ κ, Sq_vis v κ ∂lawK d lam r p|
      ≤ tauOf d ^ 3 * (6 * (∑ f : Fin d × Bool,
            ∫ κ, Sq_vis v κ * Sq_seen v f κ ∂lawK d lam r p)
          + 2 * ∫ κ, Sq_vis v κ ∂lawK d lam r p) := by
  obtain ⟨_, _⟩ := Sq_probs (p := p) hd hlam hr
  set μ := lawK d lam r p with hμ
  set u := uOf lam with hu
  set τ := tauOf d with hτ
  set c := 1 - u * p * τ with hc
  set D : ℝ := (Fintype.card (Fin d × Bool) : ℝ) with hDdef
  set P := ∫ κ, Sq_vis v κ ∂μ with hPdef
  set β : Fin d × Bool → ℝ := fun f => ∫ κ, Sq_vis v κ * Sq_seen v f κ ∂μ with hβ
  have hτ0 : 0 < τ := Sq_tau_pos d hd
  have hD : D * τ = 1 := by
    have : (d : ℝ) ≠ 0 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    simp only [hDdef, hτ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, tauOf]
    push_cast
    field_simp
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hmb := fun f => Sq_meas_bit hM v f
  have hint : ∀ g : KEnv d → ℝ, Measurable g → (∀ κ, 0 ≤ g κ ∧ g κ ≤ 1) → Integrable g μ :=
    fun g hg h => Sq_int μ g hg 1 fun κ => by
      rw [abs_of_nonneg (h κ).1]
      exact (h κ).2
  have hPi : Integrable (Sq_vis v) μ := hint _ (Sq_meas_vis v) (Sq_vis_01 v)
  have h1i : ∀ f, Integrable (fun κ => Sq_vis v κ * Sq_bit v f κ) μ := fun f =>
    hint _ ((Sq_meas_vis v).mul (hmb f)) fun κ =>
      ⟨mul_nonneg (Sq_vis_01 v κ).1 (Sq_bit_01 v f κ).1,
        Sq_mul_le_one (Sq_vis_01 v κ).2 (Sq_bit_01 v f κ).1 (Sq_bit_01 v f κ).2⟩
  have h2i : ∀ f g, Integrable (fun κ => Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ)) μ := by
    intro f g
    refine hint _ ((Sq_meas_vis v).mul ((hmb f).mul (hmb g))) fun κ => ?_
    have h0 := mul_nonneg (Sq_bit_01 v f κ).1 (Sq_bit_01 v g κ).1
    exact ⟨mul_nonneg (Sq_vis_01 v κ).1 h0, Sq_mul_le_one (Sq_vis_01 v κ).2 h0
      (Sq_mul_le_one (Sq_bit_01 v f κ).2 (Sq_bit_01 v g κ).1 (Sq_bit_01 v g κ).2)⟩
  set E1 : Fin d × Bool → ℝ := fun f => ∫ κ, Sq_vis v κ * Sq_bit v f κ ∂μ with hE1
  set E2 : Fin d × Bool → Fin d × Bool → ℝ :=
    fun f g => ∫ κ, Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ) ∂μ with hE2
  have hcard : ∀ f g : Fin d × Bool,
      ({nbr v f, nbr v g} : Finset (Site d)).card = if f = g then 1 else 2 := by
    intro f g
    split_ifs with h
    · subst h
      simp
    · exact Finset.card_pair fun e => h (Sq_nbr_inj e)
  -- the first moment
  have hone : ∀ f, |E1 f - r * P| ≤ 2 * β f := by
    intro f
    have h := Sq_occ U hM hd hlam hr hp hfin v f f
    have hsq : ∀ κ, Sq_bit v f κ * Sq_bit v f κ = Sq_bit v f κ := by
      intro κ
      unfold Sq_bit
      cases occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v f) <;> simp
    simp only [← hμ, hsq, hcard, ite_true, pow_one] at h
    rw [two_mul]
    exact h
  have htwo : ∀ f g, |E2 f g - r ^ (if f = g then 1 else 2) * P| ≤ β f + β g := by
    intro f g
    have h := Sq_occ U hM hd hlam hr hp hfin v f g
    rwa [← hμ, hcard] at h
  have hsum1 : |(∑ f, E1 f) - D * r * P| ≤ 2 * ∑ f, β f := by
    have e : (∑ f, E1 f) - D * r * P = ∑ f, (E1 f - r * P) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hDdef]
      ring
    rw [e]
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => hone f)
  have hsum2 : |(∑ f, ∑ g, E2 f g) - D ^ 2 * r ^ 2 * P|
      ≤ 2 * D * (∑ f, β f) + D * P := by
    have hmean : ∑ f : Fin d × Bool, ∑ g : Fin d × Bool, r ^ (if f = g then 1 else 2) * P
        = D ^ 2 * r ^ 2 * P + D * ((r - r ^ 2) * P) := by
      have e : ∀ f g : Fin d × Bool, r ^ (if f = g then 1 else 2) * P
          = r ^ 2 * P + if f = g then (r - r ^ 2) * P else 0 := by
        intro f g
        split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hDdef]
      ring
    have hdiff : |(∑ f, ∑ g, E2 f g)
          - ∑ f : Fin d × Bool, ∑ g : Fin d × Bool, r ^ (if f = g then 1 else 2) * P|
        ≤ 2 * D * ∑ f, β f := by
      simp only [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun f _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun g _ => htwo f g)).trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, ← hDdef]
      ring
    have hP0 : 0 ≤ P := integral_nonneg fun κ => (Sq_vis_01 v κ).1
    have hrr : 0 ≤ r - r ^ 2 ∧ r - r ^ 2 ≤ 1 := by
      have h := pow_le_of_le_one hr.1 hr.2 (two_ne_zero)
      have h' := pow_nonneg hr.1 2
      exact ⟨by linarith, by linarith [hr.2]⟩
    have hdiag : |D * ((r - r ^ 2) * P)| ≤ D * P := by
      rw [abs_of_nonneg (mul_nonneg hD0 (mul_nonneg hrr.1 hP0))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hP0 hrr.2) hD0
    have e : (∑ f, ∑ g, E2 f g) - D ^ 2 * r ^ 2 * P
        = ((∑ f, ∑ g, E2 f g)
            - ∑ f : Fin d × Bool, ∑ g : Fin d × Bool, r ^ (if f = g then 1 else 2) * P)
          + D * ((r - r ^ 2) * P) := by
      rw [hmean]
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hdiff hdiag)
  -- expand the square
  have hexp : ∫ κ, Sq_vis v κ * (∑ f : Fin d × Bool, u * p * τ * (p * τ *
        (u + c * Sq_bit v f κ))) ^ 2 ∂μ
      = (u * τ ^ 2 * p ^ 2) ^ 2 * ((u * D) ^ 2 * P + 2 * (u * D) * c * (∑ f, E1 f)
          + c ^ 2 * ∑ f, ∑ g, E2 f g) := by
    have e : ∀ κ, Sq_vis v κ * (∑ f : Fin d × Bool, u * p * τ * (p * τ *
          (u + c * Sq_bit v f κ))) ^ 2
        = (u * τ ^ 2 * p ^ 2) ^ 2 * ((u * D) ^ 2 * Sq_vis v κ
            + 2 * (u * D) * c * (∑ f, Sq_vis v κ * Sq_bit v f κ)
            + c ^ 2 * ∑ f, ∑ g, Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ)) := by
      intro κ
      have h1 : ∑ f : Fin d × Bool, u * p * τ * (p * τ * (u + c * Sq_bit v f κ))
          = (u * τ ^ 2 * p ^ 2) * (u * D + c * ∑ f, Sq_bit v f κ) := by
        have e1 : ∀ f, u * p * τ * (p * τ * (u + c * Sq_bit v f κ))
            = (u * τ ^ 2 * p ^ 2) * u + (u * τ ^ 2 * p ^ 2) * c * Sq_bit v f κ := by
          intro f
          ring
        simp only [e1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, ← hDdef]
        ring
      have h2 : ∑ f, Sq_vis v κ * Sq_bit v f κ = Sq_vis v κ * ∑ f, Sq_bit v f κ :=
        (Finset.mul_sum _ _ _).symm
      have h3 : ∑ f, ∑ g, Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ)
          = Sq_vis v κ * (∑ f, Sq_bit v f κ) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
      rw [h1, h2, h3]
      ring
    simp only [e]
    have hs1 : Integrable (fun κ => ∑ f, Sq_vis v κ * Sq_bit v f κ) μ :=
      integrable_finsetSum _ fun f _ => h1i f
    have hs2 : Integrable (fun κ => ∑ f, ∑ g, Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ)) μ :=
      integrable_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => h2i f g
    have i1 : Integrable (fun κ => (u * D) ^ 2 * Sq_vis v κ) μ := hPi.const_mul _
    have i2 : Integrable (fun κ => 2 * (u * D) * c * ∑ f, Sq_vis v κ * Sq_bit v f κ) μ :=
      hs1.const_mul _
    have i3 : Integrable
        (fun κ => c ^ 2 * ∑ f, ∑ g, Sq_vis v κ * (Sq_bit v f κ * Sq_bit v g κ)) μ :=
      hs2.const_mul _
    have i12 : Integrable (fun κ => (u * D) ^ 2 * Sq_vis v κ
        + 2 * (u * D) * c * ∑ f, Sq_vis v κ * Sq_bit v f κ) μ := i1.add i2
    rw [integral_const_mul, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun f _ => h1i f,
      integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => h2i f g]
    simp only [← hPdef, hE1, hE2]
    congr 3
    exact Finset.sum_congr rfl fun f _ => integral_finsetSum _ fun g _ => h2i f g
  rw [hexp]
  have hu0 : 0 ≤ u := (Sq_uOf_pos lam hlam).le
  have hu1 : u ≤ 1 := by
    have := Sq_sOf_nonneg lam hlam
    rw [hu]
    unfold uOf
    linarith
  have hτ1 : τ ≤ 1 := (Sq_tau_le d hd).trans (by norm_num)
  exact Sq_alg hu0 hu1 hτ0 hD hp.1 hp8 hc hτ1 hr.1 hr.2
    (integral_nonneg fun κ => (Sq_vis_01 v κ).1)
    (Finset.sum_nonneg fun f _ => integral_nonneg fun κ =>
      mul_nonneg (Sq_vis_01 v κ).1 (Sq_seen_01 v f κ).1) hsum1 hsum2

/-! ### The bound at one site -/

private lemma Sq_meas_act (v : Site d) : Measurable fun η : Site d → Option ℕ => actives (η v) :=
  (measurable_from_top (f := actives)).comp (measurable_pi_apply v)

private lemma Sq_meas_occ (x : Site d) :
    Measurable fun η : Site d → Option ℕ => ((occW η x).toNat : ℝ) :=
  (measurable_from_top (f := fun o : Option ℕ => ((decide (o ≠ some 0)).toNat : ℝ))).comp
    (measurable_pi_apply x)

private lemma Sq_meas_phi (lam p : ℝ) (v : Site d) :
    Measurable fun η : Site d → Option ℕ => Sq_phi d lam p η v := by
  unfold Sq_phi
  exact Finset.measurable_sum _ fun e _ =>
    ((((Sq_meas_occ (nbr v e)).const_mul _).const_add _).const_mul _).const_mul _

private lemma Sq_const {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (0 ≤ uOf lam ∧ uOf lam ≤ 1) ∧ (0 < tauOf d ∧ tauOf d ≤ 1) ∧
      (0 ≤ 1 - uOf lam * p * tauOf d ∧ 1 - uOf lam * p * tauOf d ≤ 1) := by
  have hu0 : 0 ≤ uOf lam := (Sq_uOf_pos lam hlam).le
  have hu1 : uOf lam ≤ 1 := by
    have := Sq_sOf_nonneg lam hlam
    unfold uOf
    linarith
  have hτ0 : 0 < tauOf d := Sq_tau_pos d hd
  have hτ1 : tauOf d ≤ 1 := (Sq_tau_le d hd).trans (by norm_num)
  have h1 : uOf lam * p * tauOf d ≤ 1 := Sq_mul_le_one (Sq_mul_le_one hu1 hp0 hp1) hτ0.le hτ1
  have h0 : 0 ≤ uOf lam * p * tauOf d := mul_nonneg (mul_nonneg hu0 hp0) hτ0.le
  exact ⟨⟨hu0, hu1⟩, ⟨hτ0, hτ1⟩, by linarith, by linarith⟩

private lemma Sq_phi_le {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η : Site d → Option ℕ) (v : Site d) :
    0 ≤ Sq_phi d lam p η v ∧ Sq_phi d lam p η v ≤ (Fintype.card (Fin d × Bool) : ℝ) * 2 := by
  obtain ⟨⟨hu0, hu1⟩, ⟨hτ0, hτ1⟩, hc0, hc1⟩ := Sq_const hd hlam hp0 hp1
  have hocc : ∀ x : Site d, 0 ≤ ((occW η x).toNat : ℝ) ∧ ((occW η x).toNat : ℝ) ≤ 1 := by
    intro x
    cases occW η x <;> simp
  have ha0 : 0 ≤ uOf lam * p * tauOf d := mul_nonneg (mul_nonneg hu0 hp0) hτ0.le
  have ha1 : uOf lam * p * tauOf d ≤ 1 := by linarith
  have hb0 : 0 ≤ p * tauOf d := mul_nonneg hp0 hτ0.le
  have hb1 : p * tauOf d ≤ 1 := Sq_mul_le_one hp1 hτ0.le hτ1
  have hw : ∀ x : Site d, 0 ≤ uOf lam + (1 - uOf lam * p * tauOf d) * ((occW η x).toNat : ℝ) ∧
      uOf lam + (1 - uOf lam * p * tauOf d) * ((occW η x).toNat : ℝ) ≤ 2 := by
    intro x
    have h1 := mul_nonneg hc0 (hocc x).1
    have h2 := Sq_mul_le_one hc1 (hocc x).1 (hocc x).2
    exact ⟨by linarith, by linarith⟩
  unfold Sq_phi
  constructor
  · exact Finset.sum_nonneg fun e _ => mul_nonneg ha0 (mul_nonneg hb0 (hw _).1)
  · refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun e _ => ?_).trans_eq ?_
    · have h := mul_le_mul hb1 (hw (nbr v e)).2 (hw _).1 zero_le_one
      have h' := mul_le_mul ha1 h (mul_nonneg hb0 (hw _).1) zero_le_one
      simpa only [one_mul] using h'
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `Φ` moves by at most `τ²` for each neighbour whose bit changes. -/
private lemma Sq_phi_diff {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η η' : Site d → Option ℕ) (v : Site d) :
    |Sq_phi d lam p η' v - Sq_phi d lam p η v| ≤ tauOf d ^ 2 * (Sq_changed v η η' : ℝ) := by
  obtain ⟨⟨hu0, hu1⟩, ⟨hτ0, hτ1⟩, hc0, hc1⟩ := Sq_const hd hlam hp0 hp1
  unfold Sq_phi Sq_changed
  rw [← Finset.sum_sub_distrib, ← Finset.sum_boole, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  split_ifs with h
  · set a := ((occW η' (nbr v f)).toNat : ℝ) with ha
    set b := ((occW η (nbr v f)).toNat : ℝ) with hb
    have hab : |a - b| ≤ 1 := by
      rw [ha, hb]
      cases occW η' (nbr v f) <;> cases occW η (nbr v f) <;> simp
    have e : uOf lam * p * tauOf d * (p * tauOf d *
          (uOf lam + (1 - uOf lam * p * tauOf d) * a))
        - uOf lam * p * tauOf d * (p * tauOf d *
          (uOf lam + (1 - uOf lam * p * tauOf d) * b))
        = (uOf lam * p ^ 2 * (1 - uOf lam * p * tauOf d)) * tauOf d ^ 2 * (a - b) := by ring
    have hk0 : 0 ≤ uOf lam * p ^ 2 * (1 - uOf lam * p * tauOf d) :=
      mul_nonneg (mul_nonneg hu0 (pow_nonneg hp0 _)) hc0
    have hk1 : uOf lam * p ^ 2 * (1 - uOf lam * p * tauOf d) ≤ 1 :=
      Sq_mul_le_one (Sq_mul_le_one hu1 (pow_nonneg hp0 _) (pow_le_one₀ hp0 hp1)) hc0 hc1
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg hk0 (pow_nonneg hτ0.le 2)), mul_one]
    calc _ ≤ 1 * tauOf d ^ 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hk1 (pow_nonneg hτ0.le 2)) hab (abs_nonneg _)
            (mul_nonneg zero_le_one (pow_nonneg hτ0.le 2))
      _ = tauOf d ^ 2 := by ring
  · rw [not_not] at h
    rw [h]
    simp

private lemma Sq_vis_int {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) :
    ∫ κ, Sq_vis v κ ∂lawK d lam r p = pRel d lam r p v 0 := by
  classical
  obtain ⟨_, _⟩ := Sq_probs (p := p) hd hlam hr
  have e : Sq_vis v = {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ}.indicator 1 := by
    funext κ
    simp only [Sq_vis, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [e, integral_indicator_one (Sq_meas_visited v)]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hfin] with κ hκ
  exact (RetReduce.held_zero_iff_visited hκ v).symm

/-- The state after `j` releases, read off the past. -/
private noncomputable def Sq_eta (v : Site d) (j : ℕ) (κ : KEnv d) : Site d → Option ℕ :=
  (kPast v κ j).1.1

/-- The indicator that the first release comes back by two steps, read off the past. -/
private noncomputable def Sq_t (v : Site d) (κ : KEnv d) : ℝ :=
  (RetPast.twoPast v).indicator (fun _ => (1 : ℝ)) (kPast v κ 1)

/-- The square of the probability of a two-step return, on `v` visited. -/
private noncomputable def Sq_g (lam p : ℝ) (v : Site d) (κ : KEnv d) : ℝ :=
  Sq_vis v κ * (∑ f : Fin d × Bool, uOf lam * p * tauOf d *
    (p * tauOf d * (uOf lam + (1 - uOf lam * p * tauOf d) * Sq_bit v f κ))) ^ 2

private lemma Sq_past_meas (hF : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (j : ℕ) :
    AEMeasurable (fun κ => kPast v κ j) (lawK d lam r p) :=
  measurable_fst.comp_aemeasurable (hF d lam r p hd hlam hr hp hfin v j).1

private lemma Sq_eta_meas (hF : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (j : ℕ) :
    AEMeasurable (Sq_eta v j) (lawK d lam r p) :=
  (measurable_fst.comp measurable_fst).comp_aemeasurable
    (Sq_past_meas hF hd hlam hr hp hfin v j)

private lemma Sq_t_meas (hF : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) :
    AEMeasurable (Sq_t v) (lawK d lam r p) :=
  (measurable_const.indicator (RetPast.measurableSet_twoPast v)).comp_aemeasurable
    (Sq_past_meas hF hd hlam hr hp hfin v 1)

private lemma Sq_t_01 (v : Site d) (κ : KEnv d) : 0 ≤ Sq_t v κ ∧ Sq_t v κ ≤ 1 := by
  classical
  unfold Sq_t
  rw [Set.indicator_apply]
  split_ifs <;> simp

private lemma Sq_t_one (v : Site d) (κ : KEnv d) (h : kPast v κ 1 ∈ RetPast.twoPast v) : Sq_t v κ = 1 :=
  Set.indicator_of_mem (s := RetPast.twoPast v) h _

private lemma Sq_t_zero (v : Site d) (κ : KEnv d) (h : ¬kPast v κ 1 ∈ RetPast.twoPast v) : Sq_t v κ = 0 :=
  Set.indicator_of_notMem (s := RetPast.twoPast v) h _

private lemma Sq_T_facts (hL : LeastWStmt) (v : Site d) (κ : KEnv d) (hκ : WalkBounded κ)
    (h : kPast v κ 1 ∈ RetPast.twoPast v) :
    Held v 1 κ ∧ HeldState v (Sq_eta v 0 κ) ∧ HeldState v (Sq_eta v 1 κ) := by
  have h0 := ((RetPast.twoRet_iff_past hκ v le_rfl).symm).1 h
  obtain ⟨e, he⟩ := h0.2
  have h1 : Held v 1 κ := HeldRet.held_next hL hκ h0.1 he
  exact ⟨h1, (RetReduce.held_iff_heldState hκ v 0).1 h0.1,
    (RetReduce.held_iff_heldState hκ v 1).1 h1⟩

private lemma Sq_retSet_meas (η' : Site d → Option ℕ) (v : Site d) :
    MeasurableSet {ξ : Sq_Xi d | ∃ e, RetFrom η' ξ v {nbr v e}} := by
  have e : {ξ : Sq_Xi d | ∃ e, RetFrom η' ξ v {nbr v e}}
      = ⋃ e, Prod.mk η' ⁻¹' {z : (Site d → Option ℕ) × Sq_Xi d |
          RetFrom z.1 z.2 v {nbr v e}} := by
    ext ξ
    simp
  rw [e]
  exact MeasurableSet.iUnion fun e =>
    measurable_prodMk_left (RetReduce.measurableSet_retFrom v {nbr v e})

private lemma Sq_retPast_meas (v : Site d) :
    MeasurableSet {z : RetPast.Past d × Sq_Xi d | ∃ e, RetFrom z.1.1.1 z.2 v {nbr v e}} := by
  have hz : Measurable fun z : RetPast.Past d × Sq_Xi d => (z.1.1.1, z.2) :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have e : {z : RetPast.Past d × Sq_Xi d | ∃ e, RetFrom z.1.1.1 z.2 v {nbr v e}}
      = ⋃ e, (fun z : RetPast.Past d × Sq_Xi d => (z.1.1.1, z.2)) ⁻¹'
          {z : (Site d → Option ℕ) × Sq_Xi d | RetFrom z.1 z.2 v {nbr v e}} := by
    ext z
    simp
  rw [e]
  exact MeasurableSet.iUnion fun e => hz (RetReduce.measurableSet_retFrom v {nbr v e})

private lemma Sq_heldPast_meas (v : Site d) :
    MeasurableSet {z : RetPast.Past d × Sq_Xi d | 0 < actives (z.1.1.1 v)} :=
  (RetPast.measurableSet_heldPast v).preimage measurable_fst

private lemma Sq_g_meas (hM : MeasWStmt) (lam p : ℝ) (v : Site d) :
    Measurable (Sq_g lam p v) :=
  (Sq_meas_vis v).mul ((Finset.measurable_sum _ fun f _ =>
    ((((Sq_meas_bit hM v f).const_mul _).const_add _).const_mul _).const_mul _).pow_const 2)

private lemma Sq_g_nonneg (lam p : ℝ) (v : Site d) (κ : KEnv d) : 0 ≤ Sq_g lam p v κ :=
  mul_nonneg (Sq_vis_01 v κ).1 (sq_nonneg _)

private lemma Sq_meas_changed (v : Site d) :
    Measurable fun z : (Site d → Option ℕ) × (Site d → Option ℕ) =>
      (Sq_changed v z.1 z.2 : ℝ) := by
  have e : (fun z : (Site d → Option ℕ) × (Site d → Option ℕ) => (Sq_changed v z.1 z.2 : ℝ))
      = fun z => ∑ f : Fin d × Bool,
          |((occW z.2 (nbr v f)).toNat : ℝ) - ((occW z.1 (nbr v f)).toNat : ℝ)| := by
    funext z
    unfold Sq_changed
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun f _ => ?_
    cases occW z.2 (nbr v f) <;> cases occW z.1 (nbr v f) <;> simp
  rw [e]
  exact Finset.measurable_sum _ fun f _ => (continuous_abs.measurable).comp
    (((Sq_meas_occ _).comp measurable_snd).sub ((Sq_meas_occ _).comp measurable_fst))

/-- The two returns, the second integrated over the unused stacks. -/
private lemma Sq_siteP (hL : LeastWStmt) (hF : FreshGoal)
    {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) :
    (lawK d lam r p).real {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ}
      = ∫ κ, Sq_t v κ * Sq_phi d lam p (Sq_eta v 1 κ) v ∂lawK d lam r p := by
  classical
  obtain ⟨_, _⟩ := Sq_probs (p := p) hd hlam hr
  have hp0 : 0 ≤ p := hp.1
  have hp1 : p ≤ 1 := hp.2
  set μ := lawK d lam r p with hμ
  have hΦ0 : ∀ η', 0 ≤ Sq_phi d lam p η' v := fun η' => (Sq_phi_le hd hlam hp0 hp1 η' v).1
  have hΦm : Measurable fun η' => Sq_phi d lam p η' v := Sq_meas_phi lam p v
  have hpair := fun j => (hF d lam r p hd hlam hr hp hfin v j).1
  have hηm : ∀ j, AEMeasurable (Sq_eta v j) μ := fun j => Sq_eta_meas hF hd hlam hr hp hfin v j
  have htm : AEMeasurable (Sq_t v) μ := Sq_t_meas hF hd hlam hr hp hfin v
  set R1 : Set (RetPast.Past d × Sq_Xi d) :=
    {z | z.1 ∈ RetPast.twoPast v} ∩ {z | ∃ e, RetFrom z.1.1.1 z.2 v {nbr v e}} with hR1
  have hR1m : MeasurableSet R1 := (measurable_fst (RetPast.measurableSet_twoPast v)).inter (Sq_retPast_meas v)
  have h1 : μ {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ}
      = ∫⁻ κ, R1.indicator 1 (kPast v κ 1, kShift κ (relCount v κ 1)) ∂μ := by
    have h := lintegral_indicator_one₀ (μ := μ) ((hpair 1).nullMeasurableSet_preimage hR1m)
    refine Eq.trans ?_ h.symm
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hfin] with κ hκ
    change (TwoRet v 0 κ ∧ TwoRet v 1 κ) ↔ kPast v κ 1 ∈ RetPast.twoPast v ∧
      ∃ e, RetFrom (relSt κ (relList v κ 1)) (kShift κ (relCount v κ 1)) v {nbr v e}
    rw [(RetPast.twoRet_iff_past hκ v le_rfl).symm]
    constructor
    · rintro ⟨h0, -, e, he⟩
      exact ⟨h0, e, (RetReduce.retAt_iff hκ v 1 _).1 he⟩
    · rintro ⟨h0, e, he⟩
      obtain ⟨e', he'⟩ := h0.2
      exact ⟨h0, HeldRet.held_next hL hκ h0.1 he', e, (RetReduce.retAt_iff hκ v 1 _).2 he⟩
  have h2 : μ {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ}
      = ∫⁻ κ, ENNReal.ofReal (Sq_t v κ * Sq_phi d lam p (Sq_eta v 1 κ) v) ∂μ := by
    rw [h1, Sq_fresh hF hd hlam hr hp hfin v 1 (R1.indicator 1) (measurable_one.indicator hR1m)]
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with κ hκ
    by_cases hT : kPast v κ 1 ∈ RetPast.twoPast v
    · have e : (fun ξ => R1.indicator (1 : RetPast.Past d × Sq_Xi d → ℝ≥0∞) (kPast v κ 1, ξ))
          = {ξ : Sq_Xi d | ∃ e, RetFrom (Sq_eta v 1 κ) ξ v {nbr v e}}.indicator 1 := by
        funext ξ
        simp only [hR1, Sq_eta, Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, hT,
          true_and, Pi.one_apply]
      rw [e, lintegral_indicator_one (Sq_retSet_meas _ v),
        Sq_twoStep lam p hd hlam hp _ v (Sq_T_facts hL v κ hκ hT).2.2, Sq_t_one v κ hT, one_mul]
    · have e : ∀ ξ, R1.indicator (1 : RetPast.Past d × Sq_Xi d → ℝ≥0∞) (kPast v κ 1, ξ) = 0 :=
        fun ξ => Set.indicator_of_notMem (fun h => hT h.1) _
      simp only [e, lintegral_zero, Sq_t_zero v κ hT, zero_mul, ENNReal.ofReal_zero]
  rw [measureReal_def, h2, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun κ => mul_nonneg (Sq_t_01 v κ).1 (hΦ0 _))
    (htm.mul (hΦm.comp_aemeasurable (hηm 1))).aestronglyMeasurable]

/-- The same with the state before the first release gives the square. -/
private lemma Sq_siteQ (hM : MeasWStmt) (hL : LeastWStmt) (hF : FreshGoal)
    {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) :
    ∫ κ, Sq_t v κ * Sq_phi d lam p (Sq_eta v 0 κ) v ∂lawK d lam r p
      = ∫ κ, Sq_g lam p v κ ∂lawK d lam r p := by
  classical
  obtain ⟨_, _⟩ := Sq_probs (p := p) hd hlam hr
  have hp0 : 0 ≤ p := hp.1
  have hp1 : p ≤ 1 := hp.2
  set μ := lawK d lam r p with hμ
  have hΦ0 : ∀ η', 0 ≤ Sq_phi d lam p η' v := fun η' => (Sq_phi_le hd hlam hp0 hp1 η' v).1
  have hΦm : Measurable fun η' => Sq_phi d lam p η' v := Sq_meas_phi lam p v
  have hpair := fun j => (hF d lam r p hd hlam hr hp hfin v j).1
  have hηm : ∀ j, AEMeasurable (Sq_eta v j) μ := fun j => Sq_eta_meas hF hd hlam hr hp hfin v j
  have htm : AEMeasurable (Sq_t v) μ := Sq_t_meas hF hd hlam hr hp hfin v
  set R0 : Set (RetPast.Past d × Sq_Xi d) :=
    {z | 0 < actives (z.1.1.1 v)} ∩ {z | ∃ e, RetFrom z.1.1.1 z.2 v {nbr v e}} with hR0
  have hR0m : MeasurableSet R0 := (Sq_heldPast_meas v).inter (Sq_retPast_meas v)
  set G0 : RetPast.Past d × Sq_Xi d → ℝ≥0∞ := R0.indicator fun z => ENNReal.ofReal (Sq_phi d lam p z.1.1.1 v)
    with hG0
  have hG0m : Measurable G0 := (ENNReal.measurable_ofReal.comp
    (hΦm.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))).indicator hR0m
  have h : ∫⁻ κ, ENNReal.ofReal (Sq_t v κ * Sq_phi d lam p (Sq_eta v 0 κ) v) ∂μ = ∫⁻ κ, ENNReal.ofReal (Sq_g lam p v κ) ∂μ := by
    have h1 : ∫⁻ κ, ENNReal.ofReal (Sq_t v κ * Sq_phi d lam p (Sq_eta v 0 κ) v) ∂μ
        = ∫⁻ κ, G0 (kPast v κ 0, kShift κ (relCount v κ 0)) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfin] with κ hκ
      have hiff : (kPast v κ 0, kShift κ (relCount v κ 0)) ∈ R0 ↔ kPast v κ 1 ∈ RetPast.twoPast v := by
        rw [(RetPast.twoRet_iff_past hκ v le_rfl).symm]
        change (Held v 0 κ ∧ ∃ e, RetFrom (relSt κ (relList v κ 0))
          (kShift κ (relCount v κ 0)) v {nbr v e}) ↔ TwoRet v 0 κ
        exact and_congr_right fun _ =>
          exists_congr fun e => (RetReduce.retAt_iff hκ v 0 _).symm
      by_cases hT : kPast v κ 1 ∈ RetPast.twoPast v
      · rw [hG0, Set.indicator_of_mem (hiff.2 hT), Sq_t_one v κ hT, one_mul]
        rfl
      · rw [hG0, Set.indicator_of_notMem fun h => hT (hiff.1 h), Sq_t_zero v κ hT, zero_mul,
          ENNReal.ofReal_zero]
    rw [h1, Sq_fresh hF hd hlam hr hp hfin v 0 G0 hG0m]
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with κ hκ
    by_cases hH : Held v 0 κ
    · have hH' : 0 < actives (Sq_eta v 0 κ v) := hH
      have e : (fun ξ => G0 (kPast v κ 0, ξ))
          = {ξ : Sq_Xi d | ∃ e, RetFrom (Sq_eta v 0 κ) ξ v {nbr v e}}.indicator
              fun _ => ENNReal.ofReal (Sq_phi d lam p (Sq_eta v 0 κ) v) := by
        funext ξ
        have : (kPast v κ 0, ξ) ∈ R0 ↔ ∃ e, RetFrom (Sq_eta v 0 κ) ξ v {nbr v e} :=
          and_iff_right hH'
        simp only [hG0, Set.indicator_apply, this, Set.mem_ofPred_eq]
        rfl
      have hs : HeldState v (Sq_eta v 0 κ) := (RetReduce.held_iff_heldState hκ v 0).1 hH
      have hv : Sq_vis v κ = 1 :=
        ite_eq_left ((RetReduce.held_zero_iff_visited hκ v).1 hH)
      obtain ⟨q0W, q0S⟩ := Sq_rel0 κ hκ v
      have hh : (holdK nbr Set.univ {v} (δ₀ d) κ).1 = Sq_eta v 0 κ := by
        rw [(hL (Site d) d nbr Set.univ {v} (δ₀ d) κ _ q0W q0S).2.1]
        rfl
      have hge : Sq_g lam p v κ = Sq_phi d lam p (Sq_eta v 0 κ) v * Sq_phi d lam p (Sq_eta v 0 κ) v := by
        simp only [Sq_g, hv, one_mul, Sq_bit, hh, sq, Sq_phi]
      rw [e, lintegral_indicator_const (Sq_retSet_meas _ v), Sq_twoStep lam p hd hlam hp _ v hs, hge,
        ENNReal.ofReal_mul (hΦ0 _)]
    · have e : ∀ ξ, G0 (kPast v κ 0, ξ) = 0 := fun ξ =>
        Set.indicator_of_notMem (fun h => hH h.1) _
      have hv : Sq_vis v κ = 0 :=
        ite_eq_right fun h => hH ((RetReduce.held_zero_iff_visited hκ v).2 h)
      simp only [e, lintegral_zero, Sq_g, hv, zero_mul, ENNReal.ofReal_zero]
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun κ => mul_nonneg (Sq_t_01 v κ).1 (hΦ0 _))
      (htm.mul (hΦm.comp_aemeasurable (hηm 0))).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (Sq_g_nonneg lam p v))
        (Sq_g_meas hM lam p v).aestronglyMeasurable, h]

/-- After the first release has come back, the sites whose bits it changed are few. -/
private lemma Sq_path (hL : LeastWStmt) (v : Site d) (κ : KEnv d) (hκ : WalkBounded κ)
    (hT : kPast v κ 1 ∈ RetPast.twoPast v) :
    (Sq_changed v (Sq_eta v 0 κ) (Sq_eta v 1 κ) : ℝ≥0∞) ≤ Sq_G v (kShift κ (relCount v κ 0)) := by
  classical
  have hηe : ∀ j κ, Sq_eta v j κ = relSt κ (relList v κ j) := fun _ _ => rfl
  have h0 := ((RetPast.twoRet_iff_past hκ v le_rfl).symm).1 hT
  have hH : 0 < actives (Sq_eta v 0 κ v) := h0.1
  have hs := (Sq_T_facts hL v κ hκ hT).2.1
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = kShift κ (relCount v κ 0) := ⟨_, rfl⟩
  rw [← hξ]
  obtain ⟨e, he⟩ := h0.2
  have he' := (RetReduce.retAt_iff hκ v 0 _).1 he
  rw [← hηe, ← hξ, Sq_retFrom_iff (Sq_eta v 0 κ) ξ v e hs] at he'
  obtain ⟨hh0, hret⟩ := he'
  obtain ⟨i, hi, hfew⟩ : ∃ i, Sq_hit ξ (nbr v e) (Sq_back e) i ∧ Sq_few ξ (nbr v e) i := by
    unfold Sq_ret at hret
    split at hret
    · rcases hret with ⟨m, hsl, hh⟩ | ⟨m, hsl, -, -, hh⟩
      · exact ⟨m, hh, fun j hj k _ h1 _ => absurd (hsl j hj) h1⟩
      · refine ⟨m + 1, hh, fun j hj k hk h1 h2 => ?_⟩
        have hj' : j = m := by
          by_contra hne
          exact h1 (hsl j (by omega))
        have hk' : k = m := by
          by_contra hne
          exact h2 (hsl k (by omega))
        rw [hj', hk']
    · exact ⟨0, hret, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨l₁, e1, hw⟩ := Sq_rel1 κ v h0.1
  have hη1 : Sq_eta v 1 κ = (runFrom (Sq_eta v 0 κ) ξ (v :: l₁)).1 := by
    rw [hηe, e1, hξ]
    exact (RetReduce.run_append κ (relList v κ 0) (v :: l₁)).1
  have hweak : Sq_weak (Sq_eta v 0 κ) ξ v l₁ := by
    intro k hk
    have h := hw k hk
    rw [(RetReduce.run_append κ (relList v κ 0) (v :: l₁.take k)).1] at h
    rw [hξ]
    exact h
  have hdom := Sq_exc_dom (Sq_eta v 0 κ) ξ v e i hs hh0 hi l₁ hweak
  rw [← hη1] at hdom
  have hK : (Sq_changed v (Sq_eta v 0 κ) (Sq_eta v 1 κ) : ℝ≥0∞) ≤ Sq_K v e i ξ := by
    have h := ENat.toENNReal_le.2 hdom
    rwa [ENat.toENNReal_coe] at h
  have hKG : Sq_K v e i ξ ≤ Sq_G v ξ := by
    unfold Sq_G
    refine le_trans ?_ (Finset.single_le_sum (f := fun e : Fin d × Bool => ∑' i : ℕ,
      Set.indicator {ξ : Sq_Xi d | Sq_hit ξ v e 0 ∧ Sq_hit ξ (nbr v e) (Sq_back e) i ∧
        Sq_few ξ (nbr v e) i} (Sq_K v e i) ξ) (fun _ _ => zero_le) (Finset.mem_univ e))
    refine le_trans ?_ (ENNReal.le_tsum i)
    rw [Set.indicator_of_mem]
    exact ⟨hh0, hi, hfew⟩
  exact hK.trans hKG

/-- The moment of the changed sites, on the pasts in which `v` is held. -/
private noncomputable def Sq_G2 (v : Site d) (z : RetPast.Past d × Sq_Xi d) : ℝ≥0∞ :=
  {z : RetPast.Past d × Sq_Xi d | 0 < actives (z.1.1.1 v)}.indicator (fun z => Sq_G v z.2) z

private lemma Sq_G2_meas (v : Site d) : Measurable (Sq_G2 v) :=
  ((Sq_meas_G v).comp measurable_snd).indicator (Sq_heldPast_meas v)

private lemma Sq_G2_held (v : Site d) (w : RetPast.Past d) (hw : 0 < actives (w.1.1 v))
    (ξ : Sq_Xi d) : Sq_G2 v (w, ξ) = Sq_G v ξ :=
  Set.indicator_of_mem (s := {z : RetPast.Past d × Sq_Xi d | 0 < actives (z.1.1.1 v)}) hw _

private lemma Sq_G2_not (v : Site d) (w : RetPast.Past d) (hw : ¬0 < actives (w.1.1 v))
    (ξ : Sq_Xi d) : Sq_G2 v (w, ξ) = 0 :=
  Set.indicator_of_notMem (s := {z : RetPast.Past d × Sq_Xi d | 0 < actives (z.1.1.1 v)}) hw _

private lemma Sq_held_past (v : Site d) (κ : KEnv d) :
    Held v 0 κ ↔ 0 < actives ((kPast v κ 0).1.1 v) :=
  Iff.rfl

/-- Pointwise, the changed sites of a two-step return are bounded by the unused stacks. -/
private lemma Sq_siteN1 (hL : LeastWStmt) {lam r p : ℝ}
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) :
    ∫⁻ κ, ENNReal.ofReal (Sq_t v κ * (Sq_changed v (Sq_eta v 0 κ) (Sq_eta v 1 κ) : ℝ))
        ∂lawK d lam r p
      ≤ ∫⁻ κ, Sq_G2 v (kPast v κ 0, kShift κ (relCount v κ 0)) ∂lawK d lam r p := by
  refine lintegral_mono_ae ?_
  filter_upwards [hfin] with κ hκ
  by_cases hT : kPast v κ 1 ∈ RetPast.twoPast v
  · have h0 : Held v 0 κ := ((RetPast.twoRet_iff_past hκ v le_rfl).2 hT).1
    rw [Sq_G2_held v _ ((Sq_held_past v κ).1 h0), Sq_t_one v κ hT, one_mul,
      ENNReal.ofReal_natCast]
    exact Sq_path hL v κ hκ hT
  · rw [Sq_t_zero v κ hT, zero_mul, ENNReal.ofReal_zero]
    exact zero_le

/-- The unused stacks are integrated first. -/
private lemma Sq_siteN2 (hF : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (C : ℝ≥0∞)
    (hC : ∫⁻ ξ, Sq_G v ξ ∂stackLaw d lam p ≤ C) :
    ∫⁻ κ, Sq_G2 v (kPast v κ 0, kShift κ (relCount v κ 0)) ∂lawK d lam r p
      ≤ C * (lawK d lam r p) {κ | Held v 0 κ} := by
  classical
  have hn' : NullMeasurableSet {κ | Held v 0 κ} (lawK d lam r p) :=
    ((Sq_meas_act v).comp_aemeasurable
        (Sq_eta_meas hF hd hlam hr hp hfin v 0)).nullMeasurableSet_preimage
      (MeasurableSet.of_discrete (s := {n : ℕ | 0 < n}))
  rw [Sq_fresh hF hd hlam hr hp hfin v 0 (Sq_G2 v) (Sq_G2_meas v),
    ← lintegral_indicator_const₀ hn']
  refine lintegral_mono fun κ => ?_
  by_cases hH : Held v 0 κ
  · rw [Set.indicator_of_mem (s := {κ | Held v 0 κ}) hH]
    refine le_trans (le_of_eq (lintegral_congr fun ξ => ?_)) hC
    exact Sq_G2_held v _ ((Sq_held_past v κ).1 hH) ξ
  · have e : ∀ ξ, Sq_G2 v (kPast v κ 0, ξ) = 0 := fun ξ =>
      Sq_G2_not v _ (fun h => hH ((Sq_held_past v κ).2 h)) ξ
    simp only [e, lintegral_zero]
    exact zero_le

-- the run of the walk is not to be unfolded when terms are matched
attribute [local irreducible] relList relExt runListK Sq_eta Sq_t Sq_changed in
/-- The sites whose bits the first release changes are few. -/
private lemma Sq_siteN (hL : LeastWStmt) (hF : FreshGoal)
    {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d)
    {CG : ℝ} (hCG0 : 0 ≤ CG)
    (hCG : ∫⁻ ξ, Sq_G v ξ ∂stackLaw d lam p ≤ ENNReal.ofReal (CG * tauOf d)) :
    ∫ κ, Sq_t v κ * (Sq_changed v (Sq_eta v 0 κ) (Sq_eta v 1 κ) : ℝ) ∂lawK d lam r p
      ≤ CG * tauOf d * pRel d lam r p v 0 := by
  obtain ⟨_, _⟩ := Sq_probs (p := p) hd hlam hr
  have hτ0 : 0 < tauOf d := Sq_tau_pos d hd
  have hηm := fun j => Sq_eta_meas hF hd hlam hr hp hfin v j
  have htm := Sq_t_meas hF hd hlam hr hp hfin v
  have hnm : AEMeasurable (fun κ => Sq_t v κ
      * (Sq_changed v (Sq_eta v 0 κ) (Sq_eta v 1 κ) : ℝ)) (lawK d lam r p) :=
    htm.mul ((Sq_meas_changed v).comp_aemeasurable ((hηm 0).prodMk (hηm 1)))
  have hn0 : ∀ κ, 0 ≤ Sq_t v κ * (Sq_changed v (Sq_eta v 0 κ) (Sq_eta v 1 κ) : ℝ) :=
    fun κ => mul_nonneg (Sq_t_01 v κ).1 (Nat.cast_nonneg _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn0) hnm.aestronglyMeasurable]
  have h12 := (Sq_siteN1 hL hfin v).trans (Sq_siteN2 hF hd hlam hr hp hfin v _ hCG)
  have h3 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h12
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hCG0 hτ0.le)] at h3
  unfold pRel
  rw [measureReal_def]
  exact h3

/-- One site: the two returns against the probability that `v` is visited. -/
private lemma Sq_site (hL : LeastWStmt) (hM : MeasWStmt) (hF : FreshGoal) (hU : UnvisitedGoal)
    {lam r p CG : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp0 : 0 ≤ p)
    (hp8 : p < 1 / 8) (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d)
    (hCG0 : 0 ≤ CG)
    (hCG : ∫⁻ ξ, Sq_G v ξ ∂stackLaw d lam p ≤ ENNReal.ofReal (CG * tauOf d)) :
    |(lawK d lam r p).real {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ}
        - uOf lam ^ 2 * p ^ 4 * (uOf lam + r) ^ 2 * tauOf d ^ 2 * pRel d lam r p v 0|
      ≤ tauOf d ^ 3 * ((CG + 2) * pRel d lam r p v 0
          + 6 * ∑ f : Fin d × Bool, ∫ κ, Sq_vis v κ * Sq_seen v f κ ∂lawK d lam r p) := by
  have hp1 : p ≤ 1 := by linarith
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
  obtain ⟨_, _⟩ := Sq_probs (p := p) hd hlam hr
  obtain ⟨-, ⟨hτ0, -⟩, -, -⟩ := Sq_const hd hlam hp0 hp1
  have hQ := Sq_sq hU hM hd hlam hr hp hp8 hfin v
  rw [Sq_vis_int hd hlam hr hfin v] at hQ
  change |(∫ κ, Sq_g lam p v κ ∂lawK d lam r p) - _| ≤ _ at hQ
  have hN := Sq_siteN hL hF hd hlam hr hp hfin v hCG0 hCG
  have htm := Sq_t_meas hF hd hlam hr hp hfin v
  have hηm := fun j => Sq_eta_meas hF hd hlam hr hp hfin v j
  have hΦ0 : ∀ η', 0 ≤ Sq_phi d lam p η' v := fun η' => (Sq_phi_le hd hlam hp0 hp1 η' v).1
  have hΦB : ∀ η', Sq_phi d lam p η' v ≤ (Fintype.card (Fin d × Bool) : ℝ) * 2 :=
    fun η' => (Sq_phi_le hd hlam hp0 hp1 η' v).2
  have hint : ∀ j, Integrable (fun κ => Sq_t v κ * Sq_phi d lam p (Sq_eta v j κ) v)
      (lawK d lam r p) := fun j =>
    Integrable.of_bound (htm.mul ((Sq_meas_phi lam p v).comp_aemeasurable
        (hηm j))).aestronglyMeasurable ((Fintype.card (Fin d × Bool) : ℝ) * 2)
      (ae_of_all _ fun κ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Sq_t_01 v κ).1 (hΦ0 _))]
        exact (mul_le_of_le_one_left (hΦ0 _) (Sq_t_01 v κ).2).trans (hΦB _))
  have hni : Integrable (fun κ => Sq_t v κ
      * (Sq_changed v (Sq_eta v 0 κ) (Sq_eta v 1 κ) : ℝ)) (lawK d lam r p) := by
    refine Integrable.of_bound (htm.mul ((Sq_meas_changed v).comp_aemeasurable
      ((hηm 0).prodMk (hηm 1)))).aestronglyMeasurable
      (Fintype.card (Fin d × Bool) : ℝ) (ae_of_all _ fun κ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Sq_t_01 v κ).1 (Nat.cast_nonneg _))]
    refine (mul_le_of_le_one_left (Nat.cast_nonneg _) (Sq_t_01 v κ).2).trans ?_
    exact_mod_cast Finset.card_le_univ _
  have hPQ : |(lawK d lam r p).real {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ}
        - ∫ κ, Sq_g lam p v κ ∂lawK d lam r p|
      ≤ tauOf d ^ 3 * (CG * pRel d lam r p v 0) := by
    rw [Sq_siteP hL hF hd hlam hr hp hfin v, ← Sq_siteQ hM hL hF hd hlam hr hp hfin v,
      ← integral_sub (hint 1) (hint 0)]
    have h1 : |∫ κ, (Sq_t v κ * Sq_phi d lam p (Sq_eta v 1 κ) v
          - Sq_t v κ * Sq_phi d lam p (Sq_eta v 0 κ) v) ∂lawK d lam r p|
        ≤ ∫ κ, tauOf d ^ 2 * (Sq_t v κ
          * (Sq_changed v (Sq_eta v 0 κ) (Sq_eta v 1 κ) : ℝ)) ∂lawK d lam r p := by
      refine abs_integral_le_integral_abs.trans
        (integral_mono ((hint 1).sub (hint 0)).abs (hni.const_mul _) fun κ => ?_)
      change |Sq_t v κ * Sq_phi d lam p (Sq_eta v 1 κ) v
          - Sq_t v κ * Sq_phi d lam p (Sq_eta v 0 κ) v|
        ≤ tauOf d ^ 2 * (Sq_t v κ * (Sq_changed v (Sq_eta v 0 κ) (Sq_eta v 1 κ) : ℝ))
      rw [← mul_sub, abs_mul, abs_of_nonneg (Sq_t_01 v κ).1]
      refine (mul_le_mul_of_nonneg_left (Sq_phi_diff hd hlam hp0 hp1 (Sq_eta v 0 κ)
        (Sq_eta v 1 κ) v) (Sq_t_01 v κ).1).trans_eq ?_
      ring
    rw [integral_const_mul] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hN (pow_nonneg hτ0.le 2)).trans_eq ?_)
    ring
  have htri := abs_sub_le ((lawK d lam r p).real {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ})
    (∫ κ, Sq_g lam p v κ ∂lawK d lam r p)
    (uOf lam ^ 2 * p ^ 4 * (uOf lam + r) ^ 2 * tauOf d ^ 2 * pRel d lam r p v 0)
  refine htri.trans ((add_le_add hPQ hQ).trans_eq ?_)
  ring

/-! ### `SquareStmt` -/

private lemma Sq_vis_eq (v : Site d) (κ : KEnv d) (hf : (VisitedK nbr (δ₀ d) κ).Finite) :
    Sq_vis v κ = if v ∈ hf.toFinset then 1 else 0 := by
  classical
  unfold Sq_vis
  exact if_congr hf.mem_toFinset.symm rfl rfl

private lemma Sq_mom_one (κ : KEnv d) (s : Finset (Site d)) :
    ENNReal.ofReal (∑ v ∈ s, Sq_vis v κ) ≤ ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) ^ 1 := by
  classical
  by_cases hf : (VisitedK nbr (δ₀ d) κ).Finite
  · have e : RK nbr (δ₀ d) κ = (hf.toFinset.card : ℕ∞) := hf.encard_eq_coe_toFinset_card
    rw [e, pow_one, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Sq_vis_eq _ κ hf]
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2
  · have e : RK nbr (δ₀ d) κ = ⊤ := Set.Infinite.encard_eq hf
    rw [e, pow_one, ENat.toENNReal_top]
    exact le_top

private lemma Sq_mom_two (κ : KEnv d) (s : Finset (Site d)) :
    ENNReal.ofReal (∑ v ∈ s, ∑ f : Fin d × Bool, Sq_vis v κ * Sq_seen v f κ)
      ≤ ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) ^ 2 := by
  classical
  by_cases hf : (VisitedK nbr (δ₀ d) κ).Finite
  · have e : RK nbr (δ₀ d) κ = (hf.toFinset.card : ℕ∞) := hf.encard_eq_coe_toFinset_card
    rw [e, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    set F := hf.toFinset with hF
    have h1 : ∀ v : Site d, ∑ f : Fin d × Bool, Sq_vis v κ * Sq_seen v f κ
        ≤ if v ∈ F then (F.card : ℝ) else 0 := by
      intro v
      rw [← Finset.mul_sum, Sq_vis_eq v κ hf, ← hF]
      split_ifs with hv
      · rw [one_mul]
        have h2 : ∀ f, Sq_seen v f κ = if nbr v f ∈ F then 1 else 0 := by
          intro f
          unfold Sq_seen
          exact if_congr hf.mem_toFinset.symm rfl rfl
        simp only [h2]
        rw [Finset.sum_boole]
        exact_mod_cast Finset.card_le_card_of_injOn (nbr v)
          (fun f hf' => (Finset.mem_filter.1 hf').2) (fun a _ b _ h => Sq_nbr_inj h)
      · rw [zero_mul]
    refine (Finset.sum_le_sum fun v _ => h1 v).trans ?_
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, sq]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) (Nat.cast_nonneg _)
  · have e : RK nbr (δ₀ d) κ = ⊤ := Set.Infinite.encard_eq hf
    rw [e, ENat.toENNReal_top, ENNReal.top_pow two_ne_zero]
    exact le_top

private lemma Sq_le_of_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ)
    (hg0 : ∀ a, 0 ≤ g a) (hg : Measurable g) (C : ℝ)
    (h : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ ENNReal.ofReal C) : ∫ a, g a ∂μ ≤ max C 0 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
    (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- Two two-step returns in a row (l.259-266). -/
theorem SquareStmt_holds : SquareStmt := by
  intro hC _ hW hL hM hF hU _ lam hlam p hp0 hp8
  obtain ⟨C1, h1⟩ := hW lam hlam p hp0 hp8 1
  obtain ⟨C2, h2⟩ := hW lam hlam p hp0 hp8 2
  obtain ⟨CG, hCG0, hCG⟩ := Sq_exc_int hW lam hlam p hp0 hp8
  obtain ⟨C', ρ', d₀', hρ', hcons⟩ := hC lam hlam p hp0 hp8
  have hs0 : 0 < sOf lam := by
    unfold sOf
    exact div_pos hlam (by linarith)
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨(CG + 2) * max C1 0 + 6 * max C2 0, min ρ' (min (sOf lam) (1 - sOf lam)), max d₀' 1,
    lt_min hρ' (lt_min hs0 (by linarith)), fun d hd r hr => ?_⟩
  have hd0 : 0 < d := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hd)
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_le.1 (hr.trans (min_le_right _ _))
    have ha := min_le_left (sOf lam) (1 - sOf lam)
    have hb := min_le_right (sOf lam) (1 - sOf lam)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨hsum, hTm, -, -⟩ := hcons d ((le_max_left _ _).trans hd) r (hr.trans (min_le_left _ _))
  have hfin := (h1 d r hd0 hr').1
  obtain ⟨_, _⟩ := Sq_probs (p := p) hd0 hlam hr'
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have hτ0 : 0 < tauOf d := Sq_tau_pos d hd0
  set μ := lawK d lam r p with hμ
  set P : Site d → ℝ := fun v => μ.real {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ} with hP
  set q : Site d → ℝ := fun v => pRel d lam r p v 0 with hq
  set a : Site d → ℝ :=
    fun v => ∑ f : Fin d × Bool, ∫ κ, Sq_vis v κ * Sq_seen v f κ ∂μ with ha
  set M := uOf lam ^ 2 * p ^ 4 * (uOf lam + r) ^ 2 * tauOf d ^ 2 with hM'
  have hq0 : ∀ v, 0 ≤ q v := fun v => measureReal_nonneg
  have ha0 : ∀ v, 0 ≤ a v := fun v => Finset.sum_nonneg fun f _ => integral_nonneg fun κ =>
    mul_nonneg (Sq_vis_01 v κ).1 (Sq_seen_01 v f κ).1
  have hsite : ∀ v, |P v - M * q v| ≤ tauOf d ^ 3 * ((CG + 2) * q v + 6 * a v) := fun v =>
    Sq_site hL hM hF hU hd0 hlam hr' hp0.le hp8 hfin v hCG0 (hCG d v hd0)
  have hvi : ∀ v, Integrable (Sq_vis v) μ := fun v =>
    Sq_int μ _ (Sq_meas_vis v) 1 fun κ => by
      rw [abs_of_nonneg (Sq_vis_01 v κ).1]
      exact (Sq_vis_01 v κ).2
  have hvs : ∀ v f, Integrable (fun κ => Sq_vis v κ * Sq_seen v f κ) μ := fun v f =>
    Sq_int μ _ ((Sq_meas_vis v).mul (Sq_meas_seen v f)) 1 fun κ => by
      rw [abs_of_nonneg (mul_nonneg (Sq_vis_01 v κ).1 (Sq_seen_01 v f κ).1)]
      exact Sq_mul_le_one (Sq_vis_01 v κ).2 (Sq_seen_01 v f κ).1 (Sq_seen_01 v f κ).2
  have hqs : ∀ s : Finset (Site d), ∑ v ∈ s, q v ≤ max C1 0 := by
    intro s
    have e : ∑ v ∈ s, q v = ∫ κ, ∑ v ∈ s, Sq_vis v κ ∂μ := by
      rw [integral_finsetSum _ fun v _ => hvi v]
      exact Finset.sum_congr rfl fun v _ => (Sq_vis_int hd0 hlam hr' hfin v).symm
    rw [e]
    refine Sq_le_of_lintegral μ _ (fun κ => Finset.sum_nonneg fun v _ => (Sq_vis_01 v κ).1)
      (Finset.measurable_sum _ fun v _ => Sq_meas_vis v) C1 ?_
    exact (lintegral_mono fun κ => Sq_mom_one κ s).trans (h1 d r hd0 hr').2
  have has : ∀ s : Finset (Site d), ∑ v ∈ s, a v ≤ max C2 0 := by
    intro s
    have e : ∑ v ∈ s, a v
        = ∫ κ, ∑ v ∈ s, ∑ f : Fin d × Bool, Sq_vis v κ * Sq_seen v f κ ∂μ := by
      rw [integral_finsetSum _ fun v _ => integrable_finsetSum _ fun f _ => hvs v f]
      exact Finset.sum_congr rfl fun v _ => (integral_finsetSum _ fun f _ => hvs v f).symm
    rw [e]
    refine Sq_le_of_lintegral μ _ (fun κ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg
        fun f _ => mul_nonneg (Sq_vis_01 v κ).1 (Sq_seen_01 v f κ).1)
      (Finset.measurable_sum _ fun v _ => Finset.measurable_sum _ fun f _ =>
        (Sq_meas_vis v).mul (Sq_meas_seen v f)) C2 ?_
    exact (lintegral_mono fun κ => Sq_mom_two κ s).trans (h2 d r hd0 hr').2
  have hasum : Summable a := summable_of_sum_le ha0 has
  have hPs : Summable P := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
    (fun v => measureReal_mono (fun κ h => h.1.1) (measure_ne_top _ _)) hsum
  have hR : Summable fun v => tauOf d ^ 3 * ((CG + 2) * q v + 6 * a v) :=
    ((Summable.mul_left _ hsum).add (hasum.mul_left _)).mul_left _
  have habs : Summable fun v => |P v - M * q v| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hsite hR
  change |(∑' v, P v) - M * Tm d lam r p| ≤ _
  have hTm' : Tm d lam r p = ∑' v, q v := hTm
  rw [hTm', ← tsum_mul_left, ← Summable.tsum_sub hPs (Summable.mul_left M hsum)]
  have hnorm := norm_tsum_le_tsum_norm (f := fun v => P v - M * q v)
    (by simpa only [Real.norm_eq_abs] using habs)
  simp only [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ((habs.tsum_le_tsum hsite hR).trans ?_)
  rw [tsum_mul_left, Summable.tsum_add (Summable.mul_left _ hsum) (hasum.mul_left _),
    tsum_mul_left, tsum_mul_left, mul_comm _ (tauOf d ^ 3)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (pow_nonneg hτ0.le 3)
  · exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le hq0 hqs) (by linarith)
  · exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le ha0 has) (by norm_num)


end ArwHighDim.Seeded
