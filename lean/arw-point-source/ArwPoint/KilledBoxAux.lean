/-
Translation of the data of a box: the interpolation, locally uniform limits and weak limits of the
occupations read around a moving center, and the identification of the limit density.
-/
import ArwPoint.PiecesB
import ArwDensity.StackProb
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

lemma isOpen_openCube (d : ℕ) (A : ℝ) : IsOpen (openCube d A) := by
  simp only [openCube, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const

lemma isOpen_boxE {d : ℕ} (x0 : E d) (A : ℝ) : IsOpen (boxE x0 A) := by
  simp only [boxE, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs continuous_const

lemma interp_shift {d : ℕ} (u : Site d → ℝ) {R : ℕ} (hR : 1 ≤ R) (z : Site d) (x : E d) :
    interp u R x = interp (fun w => u (w + z)) R (x - scaled R z) := by
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : ∀ i, (R : ℝ) * (x - scaled R z) i = (R : ℝ) * x i - (z i : ℝ) := fun i => by
    simp only [scaled, PiLp.sub_apply]
    field_simp
  unfold interp
  simp only [e, Int.fract_sub_intCast, Int.floor_sub_intCast]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 2
  funext i
  simp only [Pi.add_apply]
  ring

lemma tendstoLocallyUniformlyOn_shift {d : ℕ} {A : ℝ} {x0 : E d} {c : ℕ → E d}
    (hc : Tendsto c atTop (𝓝 x0)) {F : ℕ → E d → ℝ} {U : E d → ℝ}
    (hF : TendstoLocallyUniformlyOn F U atTop (openCube d A))
    (hU : ContinuousOn U (openCube d A)) :
    TendstoLocallyUniformlyOn (fun k x => F k (x - c k)) (fun x => U (x - x0)) atTop
      (boxE x0 A) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_boxE x0 A)]
  intro K hK hKc
  have hKc' : IsCompact ((fun x => x - x0) '' K) := hKc.image (continuous_id.sub continuous_const)
  have hsub : (fun x => x - x0) '' K ⊆ openCube d A := by
    rintro _ ⟨x, hx, rfl⟩ i
    exact hK hx i
  obtain ⟨δ, hδ, hδs⟩ := hKc'.exists_cthickening_subset_open (isOpen_openCube d A) hsub
  set L := Metric.cthickening δ ((fun x => x - x0) '' K) with hL
  have hLc : IsCompact L := hKc'.cthickening
  have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_openCube d A)).1 hF L hδs hLc
  have h2 := hLc.uniformContinuousOn_of_continuous (hU.mono hδs)
  rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
  rw [Metric.uniformContinuousOn_iff] at h2
  intro ε hε
  obtain ⟨η, hη, h3⟩ := h2 (ε / 2) (half_pos hε)
  filter_upwards [h1 (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hc (min δ η) (lt_min hδ hη)] with k hk hk' x hx
  have hd : dist (x - c k) (x - x0) = dist (c k) x0 := dist_sub_left _ _ _
  have hm : x - x0 ∈ (fun x => x - x0) '' K := Set.mem_image_of_mem _ hx
  have hy : x - c k ∈ L :=
    Metric.mem_cthickening_of_dist_le _ _ _ _ hm (hd.trans_le (hk'.le.trans (min_le_left _ _)))
  have hy0 : x - x0 ∈ L := Metric.self_subset_cthickening _ hm
  have h4 := h3 _ hy0 _ hy (by rw [dist_comm, hd]; exact hk'.trans_le (min_le_right _ _))
  calc dist (U (x - x0)) (F k (x - c k))
      ≤ dist (U (x - x0)) (U (x - c k)) + dist (U (x - c k)) (F k (x - c k)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h4 (hk _ hy)
    _ = ε := add_halves ε

lemma weakOcc_shift {d : ℕ} {A : ℝ} (hA : 0 < A) {x0 : E d} {R : ℕ → ℕ}
    (hR1 : ∀ k, 1 ≤ R k) {z : ℕ → Site d}
    (hz : Tendsto (fun k => scaled (R k) (z k)) atTop (𝓝 x0)) {η η' : ℕ → Site d → Bool}
    (hη : ∀ k w, η' k w = η k (w + z k)) (W : ℕ → Finset (Site d))
    (hW : ∀ k y, y ∉ W k → η k y = false) {ηb : E d → ℝ} (h : WeakOcc A R η' ηb)
    (φ : E d → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ boxE x0 A) :
    Tendsto (fun k => (∑ y ∈ W k, (if η k y then (1 : ℝ) else 0) * φ (scaled (R k) y))
      / (R k : ℝ) ^ d) atTop (𝓝 (∫ x, ηb (x - x0) * φ x)) := by
  set N : ℕ → ℕ := fun k => ⌈A * R k⌉₊ with hN
  have hψs : tsupport (fun y => φ (y + x0)) ⊆ openCube d A := by
    intro y hy i
    have h1 := hφs (tsupport_comp_subset_preimage φ (continuous_add_const x0) hy) i
    simpa using h1
  have h1 := h (fun y => φ (y + x0)) (hφ.comp (continuous_add_const x0))
    (hφc.comp_homeomorph (Homeomorph.addRight x0)) hψs
  have hint : ∫ y, ηb y * φ (y + x0) = ∫ x, ηb (x - x0) * φ x := by
    rw [← integral_sub_right_eq_self (fun y => ηb y * φ (y + x0)) x0]
    simp only [sub_add_cancel]
  rw [hint] at h1
  obtain ⟨δ, hδ, hδs⟩ := hφc.isCompact.exists_cthickening_subset_open (isOpen_boxE x0 A) hφs
  have hmargin : ∀ x ∈ tsupport φ, ∀ i, |x i - x0 i| + δ < A := by
    intro x hx i
    have key : ∀ t : ℝ, |t| = δ → |x i + t - x0 i| < A := by
      intro t ht
      have hm : x + EuclideanSpace.single i t ∈ boxE x0 A := by
        refine hδs (Metric.mem_cthickening_of_dist_le _ x _ _ hx ?_)
        rw [dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs, ht]
      simpa using hm i
    rcases le_total 0 (x i - x0 i) with h0 | h0
    · have := (abs_lt.1 (key δ (abs_of_pos hδ))).2
      rw [abs_of_nonneg h0]
      linarith
    · have := (abs_lt.1 (key (-δ) (by rw [abs_neg, abs_of_pos hδ]))).1
      rw [abs_of_nonpos h0]
      linarith
  set S' : ℕ → ℝ := fun k => (∑ w ∈ nbox (0 : Site d) (N k),
    (if η' k w then (1 : ℝ) else 0) * φ (scaled (R k) w + x0)) / (R k : ℝ) ^ d with hS'
  set S : ℕ → ℝ := fun k => (∑ y ∈ W k,
    (if η k y then (1 : ℝ) else 0) * φ (scaled (R k) y)) / (R k : ℝ) ^ d with hS
  suffices hd : Tendsto (fun k => S k - S' k) atTop (𝓝 0) by
    have := hd.add h1
    rw [zero_add] at this
    exact this.congr fun k => sub_add_cancel _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C : ℝ := (2 * A + 3) ^ d with hC
  have hC0 : 0 < C := pow_pos (by linarith) d
  obtain ⟨θ, hθ, huc⟩ := Metric.uniformContinuous_iff.1
    (hφc.uniformContinuous_of_continuous hφ) (ε / (2 * C)) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hz (min (δ / 2) θ) (lt_min (half_pos hδ) hθ)] with k hk
  have hRk : (1 : ℝ) ≤ R k := by exact_mod_cast hR1 k
  have hR0 : (0 : ℝ) < R k := one_pos.trans_le hRk
  have hNle : (N k : ℝ) ≤ A * R k + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hadd : ∀ w, scaled (R k) (w + z k) = scaled (R k) w + scaled (R k) (z k) := fun w => by
    ext i
    simp [scaled, add_div]
  have hsum : ∑ y ∈ W k, (if η k y then (1 : ℝ) else 0) * φ (scaled (R k) y)
      = ∑ w ∈ nbox (0 : Site d) (N k),
        (if η' k w then (1 : ℝ) else 0) * φ (scaled (R k) w + scaled (R k) (z k)) := by
    have himg : ∑ y ∈ (nbox (0 : Site d) (N k)).image (fun w => w + z k),
          (if η k y then (1 : ℝ) else 0) * φ (scaled (R k) y)
        = ∑ w ∈ nbox (0 : Site d) (N k),
          (if η' k w then (1 : ℝ) else 0) * φ (scaled (R k) w + scaled (R k) (z k)) := by
      rw [Finset.sum_image fun a _ b _ e => add_right_cancel e]
      simp only [hη, hadd]
    rw [← himg]
    refine Finset.sum_congr_of_eq_on_inter (fun y _ hy => ?_) (fun y _ hy => ?_)
      fun _ _ _ => rfl
    · have h0 : φ (scaled (R k) y) = 0 := by
        by_contra hne
        have hmem := hmargin _ (subset_tsupport φ hne)
        refine hy (Finset.mem_image.2 ⟨y - z k, ?_, sub_add_cancel _ _⟩)
        refine Fintype.mem_piFinset.2 fun i => ?_
        have h2 : |(z k i : ℝ) / R k - x0 i| ≤ δ / 2 := by
          have := (PiLp.dist_apply_le (scaled (R k) (z k)) x0 i).trans
            (hk.le.trans (min_le_left _ _))
          rwa [Real.dist_eq] at this
        have h3 : |(y i : ℝ) / R k - x0 i| + δ < A := hmem i
        have h4 : |(y i : ℝ) / R k - (z k i : ℝ) / R k| ≤ A := by
          have := abs_sub_le ((y i : ℝ) / R k) (x0 i) ((z k i : ℝ) / R k)
          rw [abs_sub_comm (x0 i)] at this
          linarith
        rw [← sub_div, abs_div, abs_of_pos hR0, div_le_iff₀ hR0] at h4
        have h5 : |((y i - z k i : ℤ) : ℝ)| ≤ (N k : ℝ) := by
          push_cast
          exact h4.trans (Nat.le_ceil _)
        have h6 : |y i - z k i| ≤ (N k : ℤ) := by exact_mod_cast h5
        simpa [Finset.mem_Icc, abs_le] using h6
      rw [h0, mul_zero]
    · rw [hW k y hy]
      simp
  have hcard : ((nbox (0 : Site d) (N k)).card : ℝ) ≤ C * (R k : ℝ) ^ d := by
    have e : (nbox (0 : Site d) (N k)).card = (2 * N k + 1) ^ d := by
      have h1 : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - N k) ((0 : Site d) i + N k)).card
          = 2 * N k + 1 := fun i => by
        rw [Int.card_Icc, Pi.zero_apply]
        omega
      rw [nbox, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [e, hC, ← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have hterm : ∀ w ∈ nbox (0 : Site d) (N k),
      |(if η' k w then (1 : ℝ) else 0) * (φ (scaled (R k) w + scaled (R k) (z k))
        - φ (scaled (R k) w + x0))| ≤ ε / (2 * C) := by
    intro w _
    have h2 : dist (φ (scaled (R k) w + scaled (R k) (z k))) (φ (scaled (R k) w + x0))
        < ε / (2 * C) := huc (by
      rw [dist_add_left]
      exact hk.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h2
    split
    · rw [one_mul]
      exact h2.le
    · rw [zero_mul, abs_zero]
      positivity
  have hbound : |S k - S' k| ≤ ε / 2 := by
    simp only [hS, hS', hsum]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (pow_pos hR0 d),
      div_le_iff₀ (pow_pos hR0 d)]
    simp only [← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    field_simp
  rw [Real.dist_eq, sub_zero]
  exact hbound.trans_lt (half_lt_self hε)

/-- The two forms of the equation of the limit give the density. -/
lemma density_of_eqs {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {U ηb : E d → ℝ} (hU : Measurable U)
    (hηb : Measurable ηb) (hb : ∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) (L : (E d → ℝ) → ℝ)
    (h1 : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      L φ = ∫ x, -ηb x * φ x)
    (h2 : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      L φ = ∫ x, -ρ * (if 0 < U x then 1 else 0) * φ x) :
    ∀ᵐ x : E d, x ∈ Ω → ηb x = if 0 < U x then ρ else 0 := by
  set f : E d → ℝ := fun x => ηb x - if 0 < U x then ρ else 0 with hf
  have hfm : Measurable f :=
    hηb.sub (Measurable.ite (measurableSet_lt measurable_const hU) measurable_const
      measurable_const)
  have hfb : ∀ x, ‖f x‖ ≤ 1 + |ρ| := fun x => by
    have h01 := hb x
    have h3 : |if 0 < U x then ρ else 0| ≤ |ρ| := by
      split
      · exact le_rfl
      · rw [abs_zero]
        exact abs_nonneg _
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ h3)
    rw [abs_of_nonneg h01.1]
    exact h01.2
  have hfl : LocallyIntegrable f volume :=
    (locallyIntegrable_const (1 + |ρ|)).mono hfm.aestronglyMeasurable
      (Eventually.of_forall fun x => (hfb x).trans (le_abs_self _))
  have h := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hfl.locallyIntegrableOn Ω)
    fun g hg hgc hgs => by
      have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
      have i1 : Integrable fun x => -ηb x * g x := by
        refine hgi.bdd_mul (c := 1) hηb.neg.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [norm_neg, Real.norm_of_nonneg (hb x).1]
        exact (hb x).2
      have i2 : Integrable fun x => -ρ * (if 0 < U x then 1 else 0) * g x := by
        refine hgi.bdd_mul (c := |ρ|) ((Measurable.ite (measurableSet_lt measurable_const hU)
          measurable_const measurable_const).const_mul (-ρ)).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        exact mul_le_of_le_one_right (abs_nonneg _) (by split <;> simp)
      have e : ∀ x, g x • f x = -ρ * (if 0 < U x then 1 else 0) * g x - -ηb x * g x := fun x => by
        simp only [hf, smul_eq_mul]
        split <;> ring
      simp only [e]
      rw [integral_sub i2 i1, ← h1 g hg hgc hgs, ← h2 g hg hgc hgs, sub_self]
  filter_upwards [h] with x hx hxΩ
  exact sub_eq_zero.1 (hx hxΩ)

/-- The faces of a cube are a null set. -/
lemma ae_abs_ne {d : ℕ} (K : ℝ) : ∀ᵐ x : E d, ∀ i, |x i| ≠ K := by
  have h : ∀ (i : Fin d) (c : ℝ), ∀ᵐ x : E d, x i ≠ c := fun i c => by
    have h0 : ∀ᵐ y : Fin d → ℝ, y i ≠ c := by
      refine ae_iff.2 ?_
      simp only [ne_eq, not_not]
      exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i c
    exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae h0
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [h i K, h i (-K)] with x h1 h2 h3
  rcases abs_cases (x i) with ⟨e, _⟩ | ⟨e, _⟩
  · exact h1 (e ▸ h3)
  · exact h2 (by linarith)

/-- At rate `0` the field is empty, so a bad set of pairs has the measure of its section at `0`,
and the shift of the instructions does not change it. -/
lemma poisson_zero_le {d : ℕ} [NeZero d] {lam : ℝ} (hlam : 0 < lam) (z : Site d)
    (hz : MeasurePreserving (fun ins : Site d → ℕ → Instr d => fun y => ins (y + z))
      (instrMeasure d lam) (instrMeasure d lam))
    (E : Set ((Site d → ℕ) × (Site d → ℕ → Instr d))) :
    instrMeasure d lam ((fun ins => ((0 : Site d → ℕ), fun y => ins (y + z))) ⁻¹' E)
      ≤ poissonInput (arwModel d lam) 0 E := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  have h0 : poissonMeasure 0 = Measure.dirac 0 := by
    refine Measure.ext_of_singleton fun n => ?_
    rw [poissonMeasure_singleton]
    cases n <;> simp
  have : SFinite (arwModel d lam).μ := inferInstanceAs (SFinite (instrMeasure d lam))
  have hP : poissonInput (arwModel d lam) 0 E
      = instrMeasure d lam (Prod.mk (0 : Site d → ℕ) ⁻¹' E) := by
    have e : poissonInput (arwModel d lam) 0
        = (instrMeasure d lam).map (Prod.mk (0 : Site d → ℕ)) := by
      unfold poissonInput
      rw [h0, Measure.infinitePi_dirac, Measure.dirac_prod]
      rfl
    rw [e]
    exact (measurableEmbedding_prodMk_left (0 : Site d → ℕ)).map_apply (instrMeasure d lam) E
  rw [hP]
  set F := Prod.mk (0 : Site d → ℕ) ⁻¹' E
  refine (measure_mono (Set.preimage_mono (subset_toMeasurable (instrMeasure d lam) F))).trans_eq ?_
  rw [hz.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet, measure_toMeasurable]

/-- `⌊R a⌋ / R → a` along scales `R → ∞`. -/
lemma tendsto_floor_div {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hR1 : ∀ k, 1 ≤ R k)
    (a : ℝ) : Tendsto (fun k => (⌊(R k : ℝ) * a⌋ : ℝ) / R k) atTop (𝓝 a) := by
  have h1 : Tendsto (fun k => a - 1 / (R k : ℝ)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hR)
  have hR0 : ∀ k, (0 : ℝ) < R k := fun k => by exact_mod_cast hR1 k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_) fun k => ?_
  · have h := Int.sub_one_lt_floor ((R k : ℝ) * a)
    have e : a - 1 / (R k : ℝ) = ((R k : ℝ) * a - 1) / R k := by
      have := (hR0 k).ne'
      field_simp
    dsimp only
    rw [e]
    exact div_le_div_of_nonneg_right h.le (hR0 k).le
  · rw [div_le_iff₀ (hR0 k), mul_comm a]
    exact Int.floor_le _

end ArwPoint
