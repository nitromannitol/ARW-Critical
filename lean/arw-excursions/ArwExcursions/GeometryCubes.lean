/-
The unit cubes around a set of sites and the star-shaped set of the geometry (l.223-232), used by points (ii)
and (iii). The cubes are half open: the cube of a site is the set of points which round to it. So the cubes of
a finite set `F` have volume `#F` exactly, and every point lies within `√d / 2` of the centre of its cube.
"l." is the line of excursions.tex.
-/
import ArwExcursions.GeometryFill

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint Filter
open scoped Topology NNReal ENNReal

namespace ArwExcursions

/-- The site to which a point rounds. -/
noncomputable def nearSite {d : ℕ} (x : E d) : Site d := fun k => ⌊x k + 1 / 2⌋

/-- `E` of the text: the union of the unit cubes centred at the points of `F`. -/
noncomputable def cubes {d : ℕ} (F : Set (Site d)) : Set (E d) := nearSite ⁻¹' F

/-- `D` of the text: the points with `|x| ≤ m - t b(x / |x|) + C0`. -/
noncomputable def starD (d : ℕ) (lam m t C0 : ℝ) : Set (E d) :=
  {x | ‖x‖ ≤ m - t * bRate d lam (‖x‖⁻¹ • x) + C0}

namespace Cubes

variable {d : ℕ} {lam : ℝ}

lemma nearSite_preimage_singleton (y : Site d) :
    nearSite ⁻¹' {y} = WithLp.ofLp ⁻¹'
      (Set.univ.pi fun k => Set.Ico ((y k : ℝ) - 1 / 2) ((y k : ℝ) + 1 / 2)) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_Ico]
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  unfold nearSite
  rw [Int.floor_eq_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma measurableSet_cell (y : Site d) : MeasurableSet (nearSite ⁻¹' {y} : Set (E d)) := by
  rw [nearSite_preimage_singleton]
  exact (PiLp.volume_preserving_ofLp (Fin d)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

lemma volume_cell (y : Site d) : volume (nearSite ⁻¹' {y} : Set (E d)) = 1 := by
  have hm : MeasurableSet (Set.univ.pi fun k => Set.Ico ((y k : ℝ) - 1 / 2) ((y k : ℝ) + 1 / 2)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [nearSite_preimage_singleton,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hm.nullMeasurableSet, Real.volume_pi_Ico]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [show (y k : ℝ) + 1 / 2 - ((y k : ℝ) - 1 / 2) = 1 by ring, ENNReal.ofReal_one]

lemma cubes_eq_biUnion (s : Finset (Site d)) : cubes (s : Set (Site d)) = ⋃ y ∈ s, nearSite ⁻¹' {y} := by
  ext x; simp [cubes]

lemma measurableSet_cubes {F : Set (Site d)} (hF : F.Finite) : MeasurableSet (cubes F) := by
  obtain ⟨s, rfl⟩ := hF.exists_finset_coe
  rw [cubes_eq_biUnion]
  exact s.measurableSet_biUnion fun y _ => measurableSet_cell y

/-- `vol(E) = #F`. -/
lemma volume_cubes {F : Set (Site d)} (hF : F.Finite) : volume (cubes F) = F.ncard := by
  obtain ⟨s, rfl⟩ := hF.exists_finset_coe
  rw [cubes_eq_biUnion, measure_biUnion_finset, Finset.sum_congr rfl fun y _ => volume_cell y,
    Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_coe_finset]
  · intro y _ z _ hyz
    exact (Set.disjoint_singleton.2 hyz).preimage nearSite
  · exact fun y _ => measurableSet_cell y

/-- A point lies within `√d / 2` of the site to which it rounds. -/
lemma norm_sub_nearSite_le (x : E d) : ‖x - toE d (nearSite x)‖ ≤ Real.sqrt d / 2 := by
  have h : ∀ k, (x k - (toE d (nearSite x)) k) ^ 2 ≤ 1 / 4 := by
    intro k
    have h1 := Int.floor_le (x k + 1 / 2)
    have h2 := Int.lt_floor_add_one (x k + 1 / 2)
    show (x k - ((⌊x k + 1 / 2⌋ : ℤ) : ℝ)) ^ 2 ≤ 1 / 4
    nlinarith
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ k, ‖(x - toE d (nearSite x)) k‖ ^ 2 ≤ ∑ _k : Fin d, (1 / 4 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
        exact h k
    _ = (d : ℝ) / 2 ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma bRate_nonneg (u : E d) : 0 ≤ bRate d lam u :=
  inv_nonneg.2 (Real.sInf_nonneg fun _ ha => ha.1.le)

/-- `b` is bounded on the unit sphere. -/
lemma exists_bRate_le (lip : RateLipschitzStatement) (hd : 1 ≤ d) (hlam : 0 < lam) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : E d, ‖u‖ = 1 → bRate d lam u ≤ B := by
  obtain ⟨⟨K, hK⟩, hax⟩ := lip d lam hd hlam
  refine ⟨|bStar d lam| + 2 * max K 0, by positivity, fun u hu => ?_⟩
  set e : E d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) with he
  have hen : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
  have h1 := (hK u e hu hen).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
  have h2 : ‖u - e‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hu, hen]; norm_num)
  have h3 : bRate d lam e = bStar d lam := hax _
  have h4 := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 (le_max_right K 0)))
  have h5 := le_abs_self (bStar d lam)
  linarith

/-- `x ↦ b(x / |x|)` is measurable. -/
lemma measurable_bRate_dir (lip : RateLipschitzStatement) (hd : 1 ≤ d) (hlam : 0 < lam) :
    Measurable fun x : E d => bRate d lam (‖x‖⁻¹ • x) := by
  obtain ⟨⟨K, hK⟩, -⟩ := lip d lam hd hlam
  refine measurable_of_continuousOn_compl_singleton (0 : E d) ?_
  have hunit : ∀ x : E d, x ∈ ({0}ᶜ : Set (E d)) → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => by
    exact_mod_cast norm_smul_inv_norm (𝕜 := ℝ) hx
  have hf : ContinuousOn (fun x : E d => ‖x‖⁻¹ • x) {0}ᶜ :=
    (continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul continuousOn_id
  have hb : LipschitzOnWith K.toNNReal (bRate d lam) (Metric.sphere (0 : E d) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact (hK u v (mem_sphere_zero_iff_norm.1 hu) (mem_sphere_zero_iff_norm.1 hv)).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  exact hb.continuousOn.comp hf fun x hx => mem_sphere_zero_iff_norm.2 (hunit x hx)

lemma measurableSet_starD (lip : RateLipschitzStatement) (hd : 1 ≤ d) (hlam : 0 < lam) (m t C0 : ℝ) :
    MeasurableSet (starD d lam m t C0) :=
  measurableSet_le measurable_norm
    ((measurable_const.sub ((measurable_bRate_dir lip hd hlam).const_mul t)).add measurable_const)

end Cubes

open Cubes Fill in
/-- Each cube centred at a point of `F` outside the shell lies in `D` (l.229-231). The constant `C0` and the
threshold depend on `d` and `lam` only. -/
theorem cube_mem_starD (lip : RateLipschitzStatement) (d : ℕ) (lam : ℝ) (hd : 2 ≤ d) (hlam : 0 < lam) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ x : E d, ‖toE d (nearSite x)‖ ≤ m →
      nearSite x ∉ shell d lam m (tOf d m) → x ∈ starD d lam m (tOf d m) C0 := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨B, hB, hbB⟩ := exists_bRate_le lip hd1 hlam
  obtain ⟨⟨K0, hK0⟩, -⟩ := lip d lam hd1 hlam
  set K : ℝ := max K0 0 with hKdef
  have hK : 0 ≤ K := le_max_right _ _
  have hKlip : ∀ u v : E d, ‖u‖ = 1 → ‖v‖ = 1 → |bRate d lam u - bRate d lam v| ≤ K * ‖u - v‖ :=
    fun u v hu hv => (hK0 u v hu hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  set s : ℝ := Real.sqrt d / 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set M : ℝ := 4 * B + 8 * K * s + 4 * s + 1 with hMdef
  have hM : 0 ≤ M := by positivity
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (large hd M hM)
  refine ⟨s + 1, by positivity, max m0 ⌈M⌉₊, fun m hm x hym hyS => ?_⟩
  obtain ⟨hL, ht0, htL, hLM⟩ := hm0 m (le_trans (le_max_left _ _) hm)
  set t : ℝ := tOf d m with ht
  have hMm : M ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)
  have htM : t * M ≤ m := (mul_le_mul_of_nonneg_right htL hM).trans hLM
  set y : Site d := nearSite x with hydef
  have hxy : ‖x - toE d y‖ ≤ s := norm_sub_nearSite_le x
  have hxle : ‖x‖ ≤ ‖toE d y‖ + s := by
    have := norm_le_norm_add_norm_sub' x (toE d y)
    linarith
  have hyle : ‖toE d y‖ ≤ ‖x‖ + s := by
    have := norm_le_norm_add_norm_sub' (toE d y) x
    rw [norm_sub_rev] at this
    linarith
  have hbx : t * bRate d lam (‖x‖⁻¹ • x) ≤ t * B := by
    refine mul_le_mul_of_nonneg_left ?_ ht0
    by_cases hx : x = 0
    · have h0 : bRate d lam (‖x‖⁻¹ • x) = 0 := by
        have : {a : ℝ | 0 < a ∧ 1 + lam ≤ (∑ i, Real.cosh (a * (0 : E d) i)) / d} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun a ha => ?_
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          have h := ha.2
          simp [div_self hd0] at h
          linarith
        rw [hx, smul_zero]
        unfold bRate rateRoot
        rw [this, Real.sInf_empty, inv_zero]
      rw [h0]; exact hB
    · exact hbB _ (by exact_mod_cast norm_smul_inv_norm (𝕜 := ℝ) hx)
  have htB : t * (4 * B) ≤ m :=
    (mul_le_mul_of_nonneg_left (by rw [hMdef]; nlinarith [mul_nonneg hK hs0]) ht0).trans htM
  have hmain : ‖x‖ ≤ m - t * bRate d lam (‖x‖⁻¹ • x) + (s + 1) := by
    by_cases hsmall : ‖toE d y‖ < m / 2
    · have h1 : 4 * s ≤ m := le_trans (by rw [hMdef]; nlinarith [mul_nonneg hK hs0]) hMm
      linarith
    rw [not_lt] at hsmall
    have hm1 : (0 : ℝ) < m := by
      have : (1 : ℝ) ≤ M := by rw [hMdef]; nlinarith [mul_nonneg hK hs0]
      linarith
    have hypos : 0 < ‖toE d y‖ := lt_of_lt_of_le (by linarith) hsmall
    have hyE : toE d y ≠ 0 := norm_pos_iff.1 hypos
    have hxpos : 0 < ‖x‖ := by
      have : 4 * s < m := lt_of_lt_of_le (by rw [hMdef]; nlinarith [mul_nonneg hK hs0]) hMm
      linarith
    have hxE : x ≠ 0 := norm_pos_iff.1 hxpos
    have hy0 : y ≠ 0 := by
      intro h
      apply hyE
      rw [h]
      ext k
      show (((0 : Site d) k : ℤ) : ℝ) = 0
      simp
    have hyt : ‖toE d y‖ < m - t * bRate d lam (‖toE d y‖⁻¹ • toE d y) := by
      by_contra h
      exact hyS ⟨hy0, not_lt.1 h, hym⟩
    have huy : ‖‖toE d y‖⁻¹ • toE d y‖ = 1 := by
      exact_mod_cast norm_smul_inv_norm (𝕜 := ℝ) hyE
    have hux : ‖‖x‖⁻¹ • x‖ = 1 := by
      exact_mod_cast norm_smul_inv_norm (𝕜 := ℝ) hxE
    have hdir : ‖‖x‖⁻¹ • x - ‖toE d y‖⁻¹ • toE d y‖ ≤ 4 * s / m := by
      refine (dir_sub_le hyE hxE).trans ?_
      rw [div_le_div_iff₀ hypos hm1]
      have h1 := mul_le_mul_of_nonneg_right hxy hm1.le
      have h2 := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ 2 * ‖toE d y‖ by linarith) hs0
      linarith
    have hb1 := (le_abs_self _).trans ((hKlip _ _ hux huy).trans (mul_le_mul_of_nonneg_left hdir hK))
    have hb2 := mul_le_mul_of_nonneg_left hb1 ht0
    have hb3 : t * (K * (4 * s / m)) ≤ 1 := by
      have e : t * (K * (4 * s / m)) = t * (4 * K * s) / m := by ring
      rw [e, div_le_one hm1]
      exact (mul_le_mul_of_nonneg_left (by rw [hMdef]; nlinarith [mul_nonneg hK hs0]) ht0).trans htM
    rw [mul_sub] at hb2
    linarith
  exact hmain

/-- G0 (l.223-232): `vol(E \ D) ≤ C1 L k`, with `C0` and the threshold independent of `C1`. -/
theorem cubes_diff_starD (lip : RateLipschitzStatement) (d : ℕ) (lam : ℝ) (hd : 2 ≤ d) (hlam : 0 < lam) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ m0 : ℕ, ∀ (C1 : ℝ) (m : ℕ), m0 ≤ m → ∀ F : Set (Site d),
      FewInShell d lam C1 m F →
        volume (cubes F \ starD d lam m (tOf d m) C0)
          ≤ ENNReal.ofReal (C1 * Real.log m * kOf d m) := by
  obtain ⟨C0, hC0, m0, h⟩ := cube_mem_starD lip d lam hd hlam
  refine ⟨C0, hC0, m0, fun C1 m hm F ⟨hFfin, hFR, hFS⟩ => ?_⟩
  have hfin : (F ∩ shell d lam m (tOf d m)).Finite := hFfin.inter_of_left _
  have hsub : cubes F \ starD d lam m (tOf d m) C0 ⊆ cubes (F ∩ shell d lam m (tOf d m)) := by
    rintro x ⟨hxF, hxD⟩
    refine ⟨hxF, ?_⟩
    by_contra hxS
    exact hxD (h m hm x (hFR _ hxF) hxS)
  refine (measure_mono hsub).trans ?_
  rw [Cubes.volume_cubes hfin, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hFS

end ArwExcursions

#print axioms ArwExcursions.cubes_diff_starD
#print axioms ArwExcursions.Cubes.volume_cubes
#print axioms ArwExcursions.Cubes.measurableSet_starD
