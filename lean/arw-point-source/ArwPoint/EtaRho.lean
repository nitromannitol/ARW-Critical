/-
Where the limit odometer is positive the limit density is `ρ`. A compact set on which the limit is
positive is covered by grid cubes of side about `(α R) ^ (1 / d)` with a small `α`; (T5) controls
the density on each of them and a test function is nearly constant on each of them.
-/
import ArwPoint.PiecesB
import ArwPoint.EtaCells
import ArwPoint.RiemannSum

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-! ### Grid cubes -/

/-- The cube of side `m` of the grid with index `z`. -/
private def gridCube (m : ℕ) (z : Site d) : Finset (Site d) :=
  ArwDensity.shift d (fun i => (m : ℤ) * z i) (cube d m)

private lemma mem_gridCube {m : ℕ} (hm : 0 < m) (z y : Site d) :
    y ∈ gridCube m z ↔ (fun i => y i / (m : ℤ)) = z := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h : y ∈ gridCube m z ↔ ∀ i, z i * (m : ℤ) ≤ y i ∧ y i < (z i + 1) * (m : ℤ) := by
    have e : y ∈ gridCube m z ↔ (y - fun i => (m : ℤ) * z i) ∈ cube d m := by
      simp only [gridCube, ArwDensity.shift, Finset.mem_map_equiv, Equiv.addRight_symm,
        Equiv.coe_addRight, sub_eq_add_neg]
    rw [e, cube, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    rw [Finset.mem_Ico, Pi.sub_apply, add_mul, one_mul, mul_comm (z i)]
    omega
  rw [h, funext_iff]
  refine forall_congr' fun i => ?_
  rw [← Int.le_ediv_iff_mul_le hm', ← Int.ediv_lt_iff_lt_mul hm']
  omega

private lemma card_gridCube (m : ℕ) (z : Site d) : (gridCube m z).card = m ^ d := by
  simp [gridCube, ArwDensity.shift, cube]

/-- A sum of `f g` where `f` has small sums over the grid cubes which meet the support of `g`, and
`g` is nearly constant on them. -/
private lemma abs_sum_mul_le_of_grid {m : ℕ} (hm : 0 < m) (B Y : Finset (Site d))
    (f g : Site d → ℝ) (C γ ε Cg : ℝ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hCg : 0 ≤ Cg)
    (hg0 : ∀ y ∈ B, y ∉ Y → g y = 0) (hg : ∀ y, |g y| ≤ Cg) (hf : ∀ y, |f y| ≤ C)
    (hQB : ∀ x ∈ Y, gridCube m (fun i => x i / (m : ℤ)) ⊆ B)
    (hfQ : ∀ x ∈ Y, |∑ y ∈ gridCube m (fun i => x i / (m : ℤ)), f y| ≤ γ * (m : ℝ) ^ d)
    (hosc : ∀ x ∈ Y, ∀ y ∈ gridCube m (fun i => x i / (m : ℤ)), |g y - g x| ≤ ε) :
    |∑ y ∈ B, f y * g y| ≤ (γ * Cg + C * ε) * B.card := by
  set Z := Y.image fun x i => x i / (m : ℤ) with hZ
  have hdis : (Z : Set (Site d)).PairwiseDisjoint (gridCube m) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.2 fun y ha hb => hab ?_
    rw [← (mem_gridCube hm a y).1 ha, ← (mem_gridCube hm b y).1 hb]
  have hsub : Z.biUnion (gridCube m) ⊆ B := by
    refine Finset.biUnion_subset.2 fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact hQB x hx
  have hsum : ∑ y ∈ B, f y * g y = ∑ z ∈ Z, ∑ y ∈ gridCube m z, f y * g y := by
    rw [← Finset.sum_biUnion hdis]
    refine (Finset.sum_subset hsub fun y hy hyU => ?_).symm
    rw [hg0 y hy fun h => hyU ?_, mul_zero]
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_image_of_mem _ h, (mem_gridCube hm _ y).2 rfl⟩
  have hcube : ∀ z ∈ Z, |∑ y ∈ gridCube m z, f y * g y|
      ≤ (γ * Cg + C * ε) * (gridCube m z).card := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    have e : ∑ y ∈ gridCube m (fun i => x i / (m : ℤ)), f y * g y
        = g x * ∑ y ∈ gridCube m (fun i => x i / (m : ℤ)), f y
          + ∑ y ∈ gridCube m (fun i => x i / (m : ℤ)), f y * (g y - g x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have h1 : |g x * ∑ y ∈ gridCube m (fun i => x i / (m : ℤ)), f y|
        ≤ Cg * (γ * (m : ℝ) ^ d) := by
      rw [abs_mul]
      exact mul_le_mul (hg x) (hfQ x hx) (abs_nonneg _) hCg
    have h2 : |∑ y ∈ gridCube m (fun i => x i / (m : ℤ)), f y * (g y - g x)|
        ≤ (gridCube m (fun i => x i / (m : ℤ))).card * (C * ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
      rw [abs_mul]
      exact mul_le_mul (hf y) (hosc x hx y hy) (abs_nonneg _) hC
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [card_gridCube]
    push_cast
    ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcube).trans ?_)
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← Finset.card_biUnion hdis]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card hsub)) (by positivity)

/-! ### Geometry -/

private lemma norm_scaled_sub_le (R m : ℕ) (x y : Site d) (h : ∀ i, |x i - y i| ≤ (m : ℤ)) :
    ‖scaled R x - scaled R y‖ ≤ d * ((m : ℝ) / R) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (scaled R x - scaled R y)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (m : ℝ) / R)
    fun i _ => ?_).trans_eq (by simp))
  rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, EuclideanSpace.basisFun_repr,
    Real.norm_eq_abs]
  change |(x i : ℝ) / R - (y i : ℝ) / R| ≤ _
  rw [← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h i) (Nat.cast_nonneg _)

private lemma isOpen_openCube (A : ℝ) : IsOpen (openCube d A) := by
  have h : openCube d A = ⋂ i, {x : E d | |x i| < A} := by
    ext x; simp [openCube]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

private lemma isOpen_limitBox (lo hi : Fin d → EReal) : IsOpen (limitBox lo hi) := by
  have h : limitBox lo hi
      = ⋂ i, (fun x : E d => ((x i : ℝ) : EReal)) ⁻¹' Set.Ioo (lo i) (hi i) := by
    ext x; simp [limitBox]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (continuous_coe_real_ereal.comp (by fun_prop))

/-- The side `⌊(a R) ^ (1 / d)⌋` of the grid cubes is at most `a R`, as soon as `a R ≥ 1`. -/
private lemma side_div_le (hd : 1 ≤ d) {a R : ℝ} (hR : 0 < R) (ha : 1 ≤ a * R) :
    (⌊(a * R) ^ ((d : ℝ)⁻¹)⌋₊ : ℝ) / R ≤ a := by
  rw [div_le_iff₀ hR]
  refine (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans ha) _)).trans ?_
  calc (a * R) ^ ((d : ℝ)⁻¹) ≤ (a * R) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ha (inv_le_one_of_one_le₀ (by exact_mod_cast hd))
    _ = a * R := Real.rpow_one _

/-! ### The theorem -/

/-- **Where the limit odometer is positive the limit density is `ρ`.** -/
theorem EtaRho_holds : EtaRho := by
  intro hint hsupp d _ hd m A M p ρ hA _ s hs hT U hU hUc lo hi hF ηb hηm hη01 hW
  obtain ⟨hRtop, hR1, -, -, -⟩ := hs
  set O : Set (E d) := openCube d A ∩ U ⁻¹' Set.Ioi 0 ∩ limitBox lo hi with hOdef
  have hOo : IsOpen O :=
    (hUc.isOpen_inter_preimage (isOpen_openCube A) isOpen_Ioi).inter (isOpen_limitBox lo hi)
  have hηbd : ∀ x, ‖ηb x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (hη01 x).1]
    exact (hη01 x).2
  have hloc : LocallyIntegrableOn (fun x => ηb x - ρ) O := by
    refine ((locallyIntegrable_const (1 + |ρ|)).mono
      (hηm.sub_const ρ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)).locallyIntegrableOn
      _
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |ρ|)]
    exact (norm_sub_le _ _).trans (add_le_add (hηbd x) (Real.norm_eq_abs ρ).le)
  suffices h : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, φ x • (ηb x - ρ) = 0 by
    filter_upwards [hOo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc h] with x hx hc hb hpos
    exact sub_eq_zero.1 (hx ⟨⟨hc, hpos⟩, hb⟩)
  intro φ hφ hφs hφO
  have hφc : Continuous φ := hφ.continuous
  have hφcube : tsupport φ ⊆ openCube d A := fun x hx => (hφO hx).1.1
  obtain ⟨δ, hδ, hδO⟩ := hφs.isCompact.exists_cthickening_subset_open hOo hφO
  set K' := Metric.cthickening δ (tsupport φ) with hK'def
  have hK' : IsCompact K' := hφs.isCompact.cthickening
  have hK'cube : K' ⊆ openCube d A := fun x hx => (hδO hx).1.1
  obtain ⟨c, hc, hcU⟩ := hK'.exists_forall_le' (f := U) (a := 0) (hUc.mono hK'cube)
    fun x hx => (hδO hx).1.2
  obtain ⟨b, hb0, hbc⟩ := exists_rat_btwn (half_pos hc)
  have hb : 0 < b := by exact_mod_cast hb0
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_openCube A)).1 hU
    K' hK'cube hK'
  obtain ⟨Cg, hCg⟩ := hφs.exists_bound_of_continuous hφc
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  have hlim : Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
      ((if (s.t k).η y then (1 : ℝ) else 0) - ρ) * φ (scaled (s.R k) y)) / (s.R k : ℝ) ^ d)
      atTop (𝓝 ((∫ x, ηb x * φ x) - ρ * ∫ x, φ x)) := by
    have h := (hW φ hφc hφs hφcube).sub
      (((RiemannSum_holds d A hA φ hφc hφs hφcube).comp hRtop).const_mul ρ)
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, sub_mul, Finset.sum_sub_distrib, sub_div, ← Finset.mul_sum,
      mul_div_assoc]
  have hbound : ∀ γ : ℚ, 0 < γ → |(∫ x, ηb x * φ x) - ρ * ∫ x, φ x|
      ≤ γ * ((Cg + (1 + |ρ|)) * (2 * A + 3) ^ d) := by
    intro γ hγ
    have hγ' : (0 : ℝ) < γ := by exact_mod_cast hγ
    obtain ⟨δ', hδ', huc⟩ := Metric.uniformContinuous_iff.1
      (hφs.uniformContinuous_of_continuous hφc) γ hγ'
    -- a density `1 / (j + 1)` of the grid cubes which is small against the two moduli
    have hsmall : ∀ᶠ j : ℕ in atTop, (d : ℝ) * (1 / ((j : ℝ) + 1)) < min δ δ' := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (d : ℝ)
      rw [mul_zero] at h
      exact h.eventually_lt_const (lt_min hδ hδ')
    obtain ⟨j, hTj, hj⟩ := ((hT b γ hb hγ).and hsmall).exists
    set α : ℝ := 1 / ((j : ℝ) + 1) with hα
    have hα0 : 0 < α := by positivity
    refine le_of_tendsto hlim.abs ?_
    filter_upwards [((tendsto_natCast_atTop_atTop.comp hRtop).const_mul_atTop
        hα0).eventually_ge_atTop 1, hTj,
      hsupp d A hA (fun k => (s.t k).V) s.R lo hi hRtop hF K' hK'
        (fun x hx => ⟨(hδO hx).1.1, (hδO hx).2⟩),
      Metric.tendstoUniformlyOn_iff.1 hunif b hb0,
      ((tendsto_natCast_atTop_atTop.comp hRtop).const_mul_atTop hA).eventually_ge_atTop 2]
      with k hαR hT5 hin hUk hAR
    set R := s.R k with hR
    change 1 ≤ α * (R : ℝ) at hαR
    set n := ⌊(α * R) ^ ((d : ℝ)⁻¹)⌋₊ with hn
    set N := ⌈A * R⌉₊ with hN
    have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1 k
    have hR0 : (0 : ℝ) < R := by linarith
    have hn1 : 0 < n := Nat.le_floor (by
      simpa using Real.one_le_rpow hαR (inv_nonneg.2 (Nat.cast_nonneg d)))
    have hside : (d : ℝ) * ((n : ℝ) / R) < min δ δ' :=
      (mul_le_mul_of_nonneg_left (side_div_le hd hR0 hαR) (Nat.cast_nonneg d)).trans_lt hj
    have hN2 : 2 ≤ N := by
      have h : (2 : ℝ) ≤ N := hAR.trans (Nat.le_ceil _)
      exact_mod_cast h
    unfold T5 at hT5
    set Y := (nbox (0 : Site d) N).filter fun y => scaled R y ∈ tsupport φ with hY
    -- the sites of a cube which meets the support
    have hnear : ∀ x ∈ Y, ∀ y ∈ gridCube n (fun i => x i / (n : ℤ)),
        dist (scaled R y) (scaled R x) < δ' ∧ scaled R y ∈ K' := by
      intro x hx y hy
      have hx' := (mem_gridCube hn1 _ x).2 rfl
      have hxy : ∀ i, |y i - x i| ≤ (n : ℤ) := by
        intro i
        simp only [gridCube, ArwDensity.shift, Finset.mem_map, cube, Fintype.mem_piFinset,
          Finset.mem_Ico] at hx' hy
        obtain ⟨u, hu, rfl⟩ := hy
        obtain ⟨v, hv, hvx⟩ := hx'
        have := congr_fun hvx i
        simp only [Equiv.toEmbedding_apply, Equiv.coe_addRight, Pi.add_apply] at this ⊢
        rw [abs_le]
        have := hu i
        have := hv i
        omega
      have h := norm_scaled_sub_le R n y x hxy
      rw [← dist_eq_norm] at h
      refine ⟨(h.trans_lt hside).trans_le (min_le_right _ _), ?_⟩
      exact Metric.mem_cthickening_of_dist_le _ _ _ _ (Finset.mem_filter.1 hx).2
        ((h.trans_lt hside).trans_le (min_le_left _ _)).le
    have hbox : ∀ y : Site d, y ∈ nbox (0 : Site d) (N - 2) →
        y ∈ nbox (0 : Site d) N ∧ ∀ e, nbr y e ∈ nbox (0 : Site d) N := by
      intro y hy
      simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub,
        zero_add] at hy ⊢
      refine ⟨fun i => by have := hy i; omega, fun e i => ?_⟩
      have := hy i
      have h1 : y i - 1 ≤ nbr y e i ∧ nbr y e i ≤ y i + 1 := by
        unfold nbr
        rcases e with ⟨j, _ | _⟩ <;> rcases eq_or_ne i j with rfl | h
        all_goals simp [Function.update_of_ne, *]
        all_goals omega
      omega
    have hfQ : ∀ x ∈ Y, |∑ y ∈ gridCube n (fun i => x i / (n : ℤ)),
        ((if (s.t k).η y then (1 : ℝ) else 0) - ρ)| ≤ γ * (n : ℝ) ^ d := by
      intro x hx
      have hQ := hT5 (fun i => x i / (n : ℤ))
        (fun y hy => hbox y (hin y (hnear x hx y hy).2).1)
        (fun y hy => (hin y (hnear x hx y hy).2).2.1) fun y hy => by
          have hK := (hnear x hx y hy).2
          have h1 := hUk _ hK
          have h2 := hcU _ hK
          have e : s.U k (scaled R y) = ((s.t k).u y : ℝ) / (R : ℝ) ^ 2 := by
            unfold Seq.U
            rw [(hint d _ R (hR1 k)).2.1]
          rw [e, Real.dist_eq] at h1
          have h3 := (abs_lt.1 h1).2
          exact (le_div_iff₀ (by positivity)).1 (by linarith)
      change |(∑ y ∈ gridCube n (fun i => x i / (n : ℤ)), (if (s.t k).η y then (1 : ℝ) else 0))
        / (gridCube n (fun i => x i / (n : ℤ))).card - ρ| ≤ γ at hQ
      have hnd : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (by exact_mod_cast hn1) _
      rw [card_gridCube, Nat.cast_pow, div_sub' hnd.ne', abs_div, abs_of_pos hnd,
        div_le_iff₀ hnd] at hQ
      rwa [Finset.sum_sub_distrib, Finset.sum_const, card_gridCube, nsmul_eq_mul, Nat.cast_pow]
    have hmain := abs_sum_mul_le_of_grid hn1 (nbox 0 N) Y
      (fun y => (if (s.t k).η y then (1 : ℝ) else 0) - ρ) (fun y => φ (scaled R y))
      (1 + |ρ|) γ γ Cg (by positivity) hγ'.le hγ'.le hCg0
      (fun y hy hyY => image_eq_zero_of_notMem_tsupport fun h =>
        hyY (Finset.mem_filter.2 ⟨hy, h⟩))
      (fun y => hCg _)
      (fun y => (abs_sub _ _).trans (add_le_add (by split <;> simp) le_rfl))
      (fun x hx y hy => (hbox y (hin y (hnear x hx y hy).2).1).1) hfQ
      (fun x hx y hy => (huc (hnear x hx y hy).1).le)
    have hcard : ((nbox (0 : Site d) N).card : ℝ) ≤ (2 * A + 3) ^ d * (R : ℝ) ^ d := by
      rw [card_nbox_zero, ← mul_pow]
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have h := (Nat.ceil_lt_add_one (mul_nonneg hA.le hR0.le)).le
      rw [← hN] at h
      linarith
    rw [abs_div, abs_of_pos (pow_pos hR0 d), div_le_iff₀ (pow_pos hR0 d)]
    refine hmain.trans ((mul_le_mul_of_nonneg_left hcard (by positivity)).trans_eq ?_)
    ring
  have hzero : (∫ x, ηb x * φ x) - ρ * ∫ x, φ x = 0 := by
    set L := (∫ x, ηb x * φ x) - ρ * ∫ x, φ x with hL
    set D := (Cg + (1 + |ρ|)) * (2 * A + 3) ^ d with hD
    have hD0 : 0 < D := by
      have : 0 < Cg + (1 + |ρ|) := by positivity
      positivity
    by_contra h
    obtain ⟨γ, hγ0, hγ⟩ := exists_rat_btwn (div_pos (abs_pos.2 h) hD0)
    have h1 := hbound γ (by exact_mod_cast hγ0)
    rw [lt_div_iff₀ hD0] at hγ
    exact absurd (h1.trans_lt hγ) (lt_irrefl _)
  have hint1 : Integrable φ := hφc.integrable_of_hasCompactSupport hφs
  have hint2 : Integrable fun x => ηb x * φ x :=
    hint1.bdd_mul hηm.aestronglyMeasurable (Eventually.of_forall hηbd)
  have e : ∀ x, φ x • (ηb x - ρ) = ηb x * φ x - ρ * φ x := fun x => by
    rw [smul_eq_mul]
    ring
  simp_rw [e]
  rw [integral_sub hint2 (hint1.const_mul ρ), integral_const_mul]
  exact hzero

end ArwPoint
