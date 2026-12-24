/-
Activated random walk in dimension one, section 8, the repeated trials (lines 1547 to 1554),
second half: scales in one residue class modulo `classes L` are separated, the maps of disjoint
portions are independent, and each trial succeeds with conditional probability at least `p`.

With `κ = (1 - p)⁻¹` the product over the trials of `κ` (the tail condition holds and the trial
fails), `0` (it holds and the trial succeeds) or `1` (it fails) has integral at most one. The
finest scale is removed first.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Steps

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-- The map of `(x, y]` read from the maps of all the pieces inside `[u, v]`. -/
noncomputable def CountTrialPiece_pick {u v : ℚ} (x y : ℚ)
    (w : {s : ℚ × ℚ // u ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ v} → ℝ → ℝ → ℝ × ℝ) : MapData :=
  if h : u ≤ x ∧ x < y ∧ y ≤ v then fun p => w ⟨(x, y), h⟩ p.1 p.2 else fun _ => 0

theorem CountTrialPiece_pickmeas {u v : ℚ} (x y : ℚ) :
    Measurable (CountTrialPiece_pick (u := u) (v := v) x y) := by
  unfold CountTrialPiece_pick
  by_cases h : u ≤ x ∧ x < y ∧ y ≤ v
  · simp only [dite_eq_left h]
    refine measurable_pi_iff.2 fun p => ?_
    exact (measurable_pi_apply (p.2 : ℝ)).comp
      ((measurable_pi_apply (p.1 : ℝ)).comp (measurable_pi_apply _))
  · simp only [dite_eq_right h]
    exact measurable_const

/-- Scales in one residue class are separated. -/
theorem CountTrialPiece_sep {L i j : ℕ} (hL : 2 ≤ L) (hij : i < j)
    (hmod : i % classes L = j % classes L) : dyad j ≤ cut1 L i := by
  have hge : i + classes L ≤ j := by
    have h1 : classes L ∣ j - i := (Nat.modEq_iff_dvd' hij.le).1 hmod
    have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) h1
    omega
  have hL0 : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (by omega : 0 < L)
  have hpow : (L : ℚ) ^ 10 ≤ 2 ^ classes L := by
    have hx : (0 : ℝ) < 2 + (L : ℝ) := by positivity
    have h1 : ((2 : ℝ) + L) ^ 12 ≤ (2 : ℝ) ^ classes L := by
      have h2 : ((2 : ℝ) + L) ^ 12 = (2 : ℝ) ^ (12 * Real.logb 2 (2 + L)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hx]
        norm_cast
      rw [h2, ← Real.rpow_natCast 2 (classes L)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    have h3 : (L : ℝ) ^ 10 ≤ (2 : ℝ) ^ classes L := by
      refine le_trans ?_ h1
      have h4 : (1 : ℝ) ≤ 2 + (L : ℝ) := by
        have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
        linarith
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 10).trans
        (pow_le_pow_right₀ h4 (by norm_num))
    exact_mod_cast h3
  have h5 : dyad j ≤ dyad (i + classes L) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
  refine h5.trans ?_
  unfold dyad cut1 dyad
  rw [pow_add, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [one_mul, inv_pow]
  exact inv_anti₀ (pow_pos hL0 10) hpow

theorem CountTrialPiece_holds : CountTrialPiece := by
  classical
  intro hRep hD Ω _ P _ F G q κ0 hU A₀ c₀ C₄ C₆ C₇ W M θ p hθ0 hθ1 hp0 hp1
  refine ⟨2, fun L hL J hJ r hr T s b hT hP n => ?_⟩
  have hmf := hU.family.toRowPaths.toRowBase.toMapFamily
  have hrep : ∀ j ∈ J, ∃ (Tl : Set MapData) (H : MapData → ℝ) (Su : Set (ℝ × MapData × MapData)),
      MeasurableSet Tl ∧ Measurable H ∧ MeasurableSet Su ∧
      ∀ᵐ ω ∂P, (TailCond F q A₀ c₀ C₄ (dyad j) T s b ω ↔ dataOf F G (dyad j) T ω ∈ Tl) ∧
        h0 F q A₀ (dyad j) T s b ω = H (dataOf F G (dyad j) T ω) ∧
        ∀ h : ℝ, Success F G q C₆ C₇ W M θ L j (r j) h s ω ↔
          (h, dataOf F G (cut1 L j) (cut1 L j + r j) ω,
            dataOf F G (cut1 L j + r j) (dyad j) ω) ∈ Su := fun j hj =>
    hRep Ω P F G q κ0 hU A₀ c₀ C₄ C₆ C₇ W M θ L j (r j) T hL (hr j hj).1 (hr j hj).2
      (hT j hj) s b
  choose! Tl H Su hTlm hHm hSum hae using hrep
  -- the order of the cuts
  have hord : ∀ j ∈ J, cut1 L j < cut1 L j + r j ∧ cut1 L j + r j < dyad j ∧
      cut1 L j ≤ dyad j := by
    intro j hj
    have hR : (0 : ℚ) < dyad j := pow_pos (by norm_num) j
    have hcut : cut1 L j ≤ dyad j / 2 := by
      refine div_le_div_of_nonneg_left hR.le (by norm_num) ?_
      have h1 : (2 : ℚ) ≤ L := by exact_mod_cast hL
      have h2 : (2 : ℚ) ^ 10 ≤ (L : ℚ) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
      exact le_trans (by norm_num) h2
    have h3 := hr j hj
    exact ⟨by linarith [h3.1], by linarith [h3.2], by linarith⟩
  set β : ℝ≥0∞ := ENNReal.ofReal (1 - p) with hβ
  have hβ1 : β ≤ 1 := by
    rw [hβ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  set κ : ℝ≥0∞ := β⁻¹ with hκ
  have hκ1 : 1 ≤ κ := ENNReal.one_le_inv.2 hβ1
  -- the factor of one scale, as a function of the three maps
  set gg : ℕ → MapData → MapData × MapData → ℝ≥0∞ := fun j d y =>
    if d ∈ Tl j then (if (H j d, y) ∈ Su j then 0 else κ) else 1 with hgg
  have hggm : ∀ j ∈ J, Measurable fun z : MapData × MapData × MapData => gg j z.1 z.2 := by
    intro j hj
    have m1 : MeasurableSet {z : MapData × MapData × MapData | z.1 ∈ Tl j} :=
      measurable_fst (hTlm j hj)
    have m2 : MeasurableSet {z : MapData × MapData × MapData | (H j z.1, z.2) ∈ Su j} :=
      (((hHm j hj).comp measurable_fst).prodMk measurable_snd) (hSum j hj)
    exact Measurable.ite m1 (Measurable.ite m2 measurable_const measurable_const)
      measurable_const
  set g : ℕ → Ω → ℝ≥0∞ := fun j ω => gg j (dataOf F G (dyad j) T ω)
    (dataOf F G (cut1 L j) (cut1 L j + r j) ω, dataOf F G (cut1 L j + r j) (dyad j) ω) with hg
  have hdm : ∀ x y : ℚ, x < y → Measurable (dataOf F G x y) := fun x y h =>
    (hD Ω P F G hmf x y h).1
  have hgm : ∀ j ∈ J, Measurable (g j) := by
    intro j hj
    have h1 := hord j hj
    exact Measurable.comp (hggm j hj)
      ((hdm _ _ (hT j hj)).prodMk ((hdm _ _ h1.1).prodMk (hdm _ _ h1.2.1)))
  -- the integral of the product over separated scales
  have hint : ∀ K : Finset ℕ, (∀ j ∈ K, j ∈ J) →
      (∀ i ∈ K, ∀ j ∈ K, i < j → dyad j ≤ cut1 L i) → ∫⁻ ω, ∏ j ∈ K, g j ω ∂P ≤ 1 := by
    intro K
    induction K using Finset.induction_on_max with
    | empty =>
      intro _ _
      simp
    | insert a K haK ih =>
      intro hKJ hsep
      have haJ : a ∈ J := hKJ a (Finset.mem_insert_self _ _)
      have hKJ' : ∀ j ∈ K, j ∈ J := fun j hj => hKJ j (Finset.mem_insert_of_mem hj)
      have hIH := ih hKJ' fun i hi j hj hij =>
        hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      have haK' : a ∉ K := fun h => lt_irrefl a (haK a h)
      have ha := hord a haJ
      have haT := hT a haJ
      set x1 : ℚ := cut1 L a with hx1
      set x2 : ℚ := cut1 L a + r a with hx2
      set x3 : ℚ := dyad a with hx3
      set pt : Fin 4 → ℚ := ![x1, x2, x3, T] with hpt
      have hmono : StrictMono pt := by
        refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
        fin_cases i
        · exact ha.1
        · exact ha.2.1
        · exact haT
      set V := fun (i : Fin 3) (ω : Ω)
          (s : {s : ℚ × ℚ // pt i.castSucc ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ pt i.succ}) (a c : ℝ) =>
        (F s.1.1 s.1.2 a c ω, G s.1.1 s.1.2 a c ω) with hV
      have hVi : iIndepFun V P := hmf.indep 3 pt hmono
      have hVm : ∀ i, Measurable (V i) := by
        intro i
        refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun a =>
          measurable_pi_iff.2 fun c => ?_
        have hz : Measurable fun ω : Ω => ((a, c), ω) := measurable_const.prodMk measurable_id
        exact ((hmf.measF _ _ s.2.2.1).comp hz).prodMk ((hmf.measG _ _ s.2.2.1).comp hz)
      have hpick : ∀ (i : Fin 3) (x y : ℚ), pt i.castSucc ≤ x → x < y → y ≤ pt i.succ →
          ∀ ω, CountTrialPiece_pick x y (V i ω) = dataOf F G x y ω := by
        intro i x y h1 h2 h3 ω
        unfold CountTrialPiece_pick
        rw [dite_eq_left ⟨h1, h2, h3⟩]
        rfl
      set Y : Ω → MapData × MapData := fun ω =>
        (CountTrialPiece_pick x1 x2 (V 0 ω), CountTrialPiece_pick x2 x3 (V 1 ω)) with hY
      set Z := V 2 with hZ
      have hYm : Measurable Y :=
        ((CountTrialPiece_pickmeas x1 x2).comp (hVm 0)).prodMk
          ((CountTrialPiece_pickmeas x2 x3).comp (hVm 1))
      have hZm : Measurable Z := hVm 2
      have hYZ : IndepFun Y Z P :=
        (hVi.indepFun_prodMk hVm 0 1 2 (by decide) (by decide)).comp
          (((CountTrialPiece_pickmeas x1 x2).comp measurable_fst).prodMk
            ((CountTrialPiece_pickmeas x2 x3).comp measurable_snd)) measurable_id
      have hYv : ∀ ω, Y ω = (dataOf F G x1 x2 ω, dataOf F G x2 x3 ω) := by
        intro ω
        simp only [hY]
        rw [hpick 0 x1 x2 le_rfl ha.1 le_rfl ω, hpick 1 x2 x3 le_rfl ha.2.1 le_rfl ω]
      -- the functions of the far pieces
      set far0 := fun w : {s : ℚ × ℚ // pt (2 : Fin 3).castSucc ≤ s.1 ∧ s.1 < s.2 ∧
          s.2 ≤ pt (2 : Fin 3).succ} → ℝ → ℝ → ℝ × ℝ => CountTrialPiece_pick x3 T w with hfar0
      set farK := fun w : {s : ℚ × ℚ // pt (2 : Fin 3).castSucc ≤ s.1 ∧ s.1 < s.2 ∧
          s.2 ≤ pt (2 : Fin 3).succ} → ℝ → ℝ → ℝ × ℝ =>
        ∏ j ∈ K, gg j (CountTrialPiece_pick (dyad j) T w)
          (CountTrialPiece_pick (cut1 L j) (cut1 L j + r j) w,
            CountTrialPiece_pick (cut1 L j + r j) (dyad j) w) with hfarK
      have hfar0m : Measurable far0 := CountTrialPiece_pickmeas x3 T
      have hfarKm : Measurable farK := by
        refine Finset.measurable_prod K fun j hj => ?_
        exact Measurable.comp (hggm j (hKJ' j hj))
          ((CountTrialPiece_pickmeas _ _).prodMk
            ((CountTrialPiece_pickmeas _ _).prodMk (CountTrialPiece_pickmeas _ _)))
      have hfar0v : ∀ ω, far0 (Z ω) = dataOf F G x3 T ω := fun ω =>
        hpick 2 x3 T le_rfl haT le_rfl ω
      have hfarKv : ∀ ω, farK (Z ω) = ∏ j ∈ K, g j ω := by
        intro ω
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj' := hord j (hKJ' j hj)
        have hjT := hT j (hKJ' j hj)
        have hs : x3 ≤ cut1 L j := hsep j (Finset.mem_insert_of_mem hj) a
          (Finset.mem_insert_self _ _) (haK j hj)
        have h1 : x3 ≤ dyad j := hs.trans hj'.2.2
        have h2 : x3 ≤ cut1 L j + r j := hs.trans hj'.1.le
        have h3 : cut1 L j + r j ≤ T := (hj'.2.1.trans hjT).le
        simp only [hg]
        rw [hpick 2 (dyad j) T h1 hjT le_rfl ω,
          hpick 2 (cut1 L j) (cut1 L j + r j) hs hj'.1 h3 ω,
          hpick 2 (cut1 L j + r j) (dyad j) h2 hj'.2.1 hjT.le ω]
      set Φ := fun z : (MapData × MapData) ×
          ({s : ℚ × ℚ // pt (2 : Fin 3).castSucc ≤ s.1 ∧ s.1 < s.2 ∧
            s.2 ≤ pt (2 : Fin 3).succ} → ℝ → ℝ → ℝ × ℝ) =>
        gg a (far0 z.2) z.1 * farK z.2 with hΦ
      have hΦm : Measurable Φ := by
        refine Measurable.mul ?_ (hfarKm.comp measurable_snd)
        exact Measurable.comp (hggm a haJ)
          ((hfar0m.comp measurable_snd).prodMk measurable_fst)
      have hprod : ∀ ω, ∏ j ∈ insert a K, g j ω = Φ (Y ω, Z ω) := by
        intro ω
        rw [Finset.prod_insert haK']
        simp only [hΦ]
        rw [hfar0v ω, hfarKv ω, hYv ω]
      have : IsProbabilityMeasure (P.map Y) := ⟨by
        rw [Measure.map_apply hYm MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (P.map Z) := ⟨by
        rw [Measure.map_apply hZm MeasurableSet.univ, preimage_univ, measure_univ]⟩
      -- one trial
      have hone : ∀ d : MapData, ∫⁻ y, gg a d y ∂(P.map Y) ≤ 1 := by
        intro d
        by_cases hd : d ∈ Tl a
        · set A : Set (MapData × MapData) := {y | (H a d, y) ∈ Su a} with hA
          have hAm : MeasurableSet A :=
            (measurable_const.prodMk measurable_id : Measurable fun y : MapData × MapData =>
              (H a d, y)) (hSum a haJ)
          have h1 : (fun y => gg a d y) = Aᶜ.indicator fun _ => κ := by
            funext y
            simp only [hgg, ite_eq_left hd]
            by_cases h : (H a d, y) ∈ Su a
            · rw [ite_eq_left h, indicator_of_notMem]
              exact fun hc => hc h
            · rw [ite_eq_right h, indicator_of_mem]
              exact h
          have h2 : ENNReal.ofReal p ≤ P (Y ⁻¹' A) := by
            refine (hP a haJ (H a d)).trans (le_of_eq (measure_congr ?_))
            filter_upwards [hae a haJ] with ω hω
            refine propext ?_
            change Success F G q C₆ C₇ W M θ L a (r a) (H a d) s ω ↔ (H a d, Y ω) ∈ Su a
            rw [hYv ω]
            exact hω.2.2 (H a d)
          have h3 : (P.map Y) Aᶜ ≤ β := by
            rw [Measure.map_apply hYm hAm.compl, preimage_compl, prob_compl_eq_one_sub (hYm hAm)]
            refine (tsub_le_tsub_left h2 1).trans (le_of_eq ?_)
            rw [hβ, ENNReal.ofReal_sub 1 hp0.le, ENNReal.ofReal_one]
          rw [h1, lintegral_indicator_const hAm.compl]
          exact (mul_le_mul_right h3 κ).trans (ENNReal.inv_mul_le_one β)
        · simp only [hgg, ite_eq_right hd]
          simp
      calc ∫⁻ ω, ∏ j ∈ insert a K, g j ω ∂P
          = ∫⁻ ω, Φ (Y ω, Z ω) ∂P := lintegral_congr hprod
        _ = ∫⁻ z, Φ z ∂(P.map fun ω => (Y ω, Z ω)) :=
            (lintegral_map hΦm (hYm.prodMk hZm)).symm
        _ = ∫⁻ z, Φ z ∂((P.map Y).prod (P.map Z)) := by
            rw [(indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hZm.aemeasurable).1 hYZ]
        _ = ∫⁻ w, ∫⁻ y, Φ (y, w) ∂(P.map Y) ∂(P.map Z) :=
            lintegral_prod_symm _ hΦm.aemeasurable
        _ ≤ ∫⁻ w, farK w ∂(P.map Z) := by
            refine lintegral_mono fun w => ?_
            have hm : Measurable fun y : MapData × MapData => gg a (far0 w) y :=
              Measurable.comp (hggm a haJ) (measurable_const.prodMk measurable_id)
            simp only [hΦ]
            rw [lintegral_mul_const _ hm]
            exact mul_le_of_le_one_left zero_le (hone (far0 w))
        _ = ∫⁻ ω, farK (Z ω) ∂P := lintegral_map hfarKm hZm
        _ = ∫⁻ ω, ∏ j ∈ K, g j ω ∂P := lintegral_congr hfarKv
        _ ≤ 1 := hIH
  -- the residue classes
  set c : ℕ := classes L with hc
  have hc0 : 0 < c := by
    rw [hc]
    unfold classes
    refine Nat.ceil_pos.2 (mul_pos (by norm_num) (Real.logb_pos (by norm_num) ?_))
    have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    linarith
  set m : ℕ := ⌈(n : ℝ) / c⌉₊ with hm
  set bad : ℕ → Set Ω := fun ρ =>
    {ω | m ≤ ((J.filter fun j => j % c = ρ).filter
        fun j => dataOf F G (dyad j) T ω ∈ Tl j).card ∧
      ∀ j ∈ J.filter (fun j => j % c = ρ), dataOf F G (dyad j) T ω ∈ Tl j →
        (H j (dataOf F G (dyad j) T ω), dataOf F G (cut1 L j) (cut1 L j + r j) ω,
          dataOf F G (cut1 L j + r j) (dyad j) ω) ∉ Su j} with hbad
  have hbadle : ∀ ρ, P (bad ρ) ≤ β ^ m := by
    intro ρ
    set K := J.filter fun j => j % c = ρ with hK
    have hKJ : ∀ j ∈ K, j ∈ J := fun j hj => (Finset.mem_filter.1 hj).1
    have hsep : ∀ i ∈ K, ∀ j ∈ K, i < j → dyad j ≤ cut1 L i := by
      intro i hi j hj hij
      refine CountTrialPiece_sep hL hij ?_
      rw [← hc, (Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]
    have h1 := hint K hKJ hsep
    have hfm : AEMeasurable (fun ω => ∏ j ∈ K, g j ω) P :=
      (Finset.measurable_prod K fun j hj => hgm j (hKJ j hj)).aemeasurable
    have h2 := mul_meas_ge_le_lintegral₀ hfm (κ ^ m)
    have h3 : bad ρ ⊆ {ω | κ ^ m ≤ ∏ j ∈ K, g j ω} := by
      rintro ω ⟨h4, h5⟩
      have h6 : ∏ j ∈ K, g j ω
          = κ ^ (K.filter fun j => dataOf F G (dyad j) T ω ∈ Tl j).card := by
        rw [← Finset.prod_const]
        conv_rhs => rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [hg, hgg]
        by_cases h7 : dataOf F G (dyad j) T ω ∈ Tl j
        · rw [ite_eq_left h7, ite_eq_left h7, ite_eq_right (h5 j hj h7)]
        · rw [ite_eq_right h7, ite_eq_right h7]
      change κ ^ m ≤ ∏ j ∈ K, g j ω
      rw [h6]
      exact pow_le_pow_right₀ hκ1 h4
    have h8 : P (bad ρ) ≤ (κ ^ m)⁻¹ := by
      rw [ENNReal.le_inv_iff_mul_le, mul_comm]
      exact (mul_le_mul_right (measure_mono h3) _).trans (h2.trans h1)
    rwa [hκ, ENNReal.inv_pow, inv_inv] at h8
  have hsub : {ω | n ≤ {j : ℕ | j ∈ J ∧ TailCond F q A₀ c₀ C₄ (dyad j) T s b ω}.ncard ∧
        ∀ j ∈ J, TailCond F q A₀ c₀ C₄ (dyad j) T s b ω →
          ¬ Success F G q C₆ C₇ W M θ L j (r j) (h0 F q A₀ (dyad j) T s b ω) s ω}
      ≤ᵐ[P] (⋃ ρ ∈ Finset.range c, bad ρ : Set Ω) := by
    filter_upwards [(Finset.eventually_all J).2 hae] with ω hω
    rintro ⟨h1, h2⟩
    set S := J.filter fun j => dataOf F G (dyad j) T ω ∈ Tl j with hS
    have h3 : {j : ℕ | j ∈ J ∧ TailCond F q A₀ c₀ C₄ (dyad j) T s b ω} = (S : Set ℕ) := by
      ext j
      simp only [hS, Finset.coe_filter, mem_ofPred_eq]
      exact and_congr_right fun hj => (hω j hj).1
    rw [h3, ncard_coe_finset] at h1
    have h4 : ∃ ρ ∈ Finset.range c, m ≤ (S.filter fun j => j % c = ρ).card := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact ⟨0, Finset.mem_range.2 hc0, by omega⟩
      · have h5 : (m - 1) * c < n := by
          have h6 : ((m - 1 : ℕ) : ℝ) < (n : ℝ) / c := Nat.lt_ceil.1 (by omega)
          rw [lt_div_iff₀ (by exact_mod_cast hc0)] at h6
          exact_mod_cast h6
        obtain ⟨ρ, hρ, h7⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
          (s := S) (t := Finset.range c) (f := fun j => j % c) (n := m - 1)
          (fun j _ => Finset.mem_range.2 (Nat.mod_lt _ hc0))
          (by rw [Finset.card_range, mul_comm]; omega)
        exact ⟨ρ, hρ, by omega⟩
    obtain ⟨ρ, hρ, h5⟩ := h4
    refine mem_iUnion₂.2 ⟨ρ, hρ, ?_, ?_⟩
    · rw [Finset.filter_comm]
      exact h5
    · intro j hj hjT
      have hjJ := (Finset.mem_filter.1 hj).1
      have h6 := h2 j hjJ ((hω j hjJ).1.2 hjT)
      rw [(hω j hjJ).2.2, (hω j hjJ).2.1] at h6
      exact h6
  refine (measure_mono_ae hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun ρ _ => hbadle ρ).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine mul_le_mul_right ?_ _
  rw [hβ, ← ENNReal.ofReal_pow (by linarith), ← Real.rpow_natCast]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge' (by linarith)
    (by linarith) (by positivity) ?_)
  exact Nat.le_ceil _

end ArwHyper.RunningMaxima
