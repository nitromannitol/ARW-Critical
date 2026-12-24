import D4.Proofs.Shared.S14_coupling_Mod

/-!
# Rebuilding continuous fields from grid data
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Data on the grid whose oscillations tend to zero. -/
def S14_coupling_UC (z : (Fin 5 → ℚ) → ℝ) : Prop :=
  ∀ R n : ℕ, ∃ j, S14_coupling_osc R j z ≤ ENNReal.ofReal (1 / (n + 1))

lemma S14_coupling_osc_le {R j : ℕ} {z : (Fin 5 → ℚ) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : S14_coupling_osc R j z ≤ ENNReal.ofReal c) (d d' : Fin 5 → ℚ)
    (hd : ∀ i, |(d i : ℝ)| ≤ R) (hd' : ∀ i, |(d' i : ℝ)| ≤ R)
    (hdd : ∀ i, |(d i : ℝ) - d' i| ≤ (1 / 2) ^ j) : |z d - z d'| ≤ c := by
  have h1 : ENNReal.ofReal |z d - z d'| ≤ S14_coupling_osc R j z :=
    le_iSup (fun p : {p : (Fin 5 → ℚ) × (Fin 5 → ℚ) // (∀ i, |(p.1 i : ℝ)| ≤ R) ∧
      (∀ i, |(p.2 i : ℝ)| ≤ R) ∧ ∀ i, |(p.1 i : ℝ) - p.2 i| ≤ (1 / 2) ^ j} =>
      ENNReal.ofReal |z p.1.1 - z p.1.2|) ⟨(d, d'), hd, hd', hdd⟩
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 (h1.trans h)

lemma S14_coupling_UC_mod {z : (Fin 5 → ℚ) → ℝ} (hz : S14_coupling_UC z) (R : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ j : ℕ, ∀ d d' : Fin 5 → ℚ, (∀ i, |(d i : ℝ)| ≤ R) →
      (∀ i, |(d' i : ℝ)| ≤ R) → (∀ i, |(d i : ℝ) - d' i| ≤ (1 / 2) ^ j) →
      |z d - z d'| ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨j, hj⟩ := hz R n
  exact ⟨j, fun d d' h1 h2 h3 =>
    (S14_coupling_osc_le (by positivity) hj d d' h1 h2 h3).trans hn.le⟩

/-- The dyadic approximation from below. -/
noncomputable def S14_coupling_approx (n : ℕ) (u : Fin 5 → ℝ) : Fin 5 → ℚ :=
  fun i => (⌊u i * 2 ^ n⌋ : ℚ) / 2 ^ n

lemma S14_coupling_approx_tendsto (u : Fin 5 → ℝ) (i : Fin 5) :
    Tendsto (fun n => (S14_coupling_approx n u i : ℝ)) atTop (𝓝 (u i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have f1 := Int.floor_le (u i * 2 ^ n)
  have f2 := Int.lt_floor_add_one (u i * 2 ^ n)
  have e : (S14_coupling_approx n u i : ℝ) - u i = ((⌊u i * 2 ^ n⌋ : ℝ) - u i * 2 ^ n) / 2 ^ n := by
    unfold S14_coupling_approx
    push_cast
    field_simp
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos p, div_pow, one_pow]
  refine div_le_div_of_nonneg_right ?_ p.le
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The continuous extension of grid data. -/
noncomputable def S14_coupling_ext (z : (Fin 5 → ℚ) → ℝ) (u : Fin 5 → ℝ) : ℝ :=
  limUnder atTop fun n => z (S14_coupling_approx n u)

lemma S14_coupling_box_of {d : ℕ → Fin 5 → ℚ} {u : Fin 5 → ℝ}
    (hd : ∀ i, Tendsto (fun m => (d m i : ℝ)) atTop (𝓝 (u i))) {R : ℕ}
    (hR : ∀ i, |u i| < R) : ∀ᶠ m in atTop, ∀ i, |(d m i : ℝ)| ≤ R :=
  eventually_all.2 fun i => (hd i).abs.eventually (eventually_le_nhds (hR i))

lemma S14_coupling_R (u : Fin 5 → ℝ) : ∃ R : ℕ, ∀ i, |u i| < R := by
  obtain ⟨R, hR⟩ := exists_nat_gt (∑ i, |u i|)
  exact ⟨R, fun i => lt_of_le_of_lt
    (Finset.single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) hR⟩

/-- Two sequences with the same limit give the same values in the limit. -/
lemma S14_coupling_close {z : (Fin 5 → ℚ) → ℝ} (hz : S14_coupling_UC z)
    {d d' : ℕ → Fin 5 → ℚ} {u : Fin 5 → ℝ}
    (hd : ∀ i, Tendsto (fun m => (d m i : ℝ)) atTop (𝓝 (u i)))
    (hd' : ∀ i, Tendsto (fun m => (d' m i : ℝ)) atTop (𝓝 (u i))) :
    Tendsto (fun m => z (d m) - z (d' m)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := S14_coupling_R u
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := S14_coupling_UC_mod hz R (half_pos hε)
  have close : ∀ᶠ m in atTop, ∀ i, |(d m i : ℝ) - d' m i| ≤ (1 / 2) ^ j := by
    refine eventually_all.2 fun i => ?_
    have h := ((hd i).sub (hd' i)).abs
    rw [sub_self, abs_zero] at h
    exact h.eventually (eventually_le_nhds (by positivity))
  filter_upwards [S14_coupling_box_of hd hR, S14_coupling_box_of hd' hR, close] with m a b c
  rw [Real.dist_eq, sub_zero]
  exact (hj _ _ a b c).trans_lt (half_lt_self hε)

lemma S14_coupling_ext_tendsto {z : (Fin 5 → ℚ) → ℝ} (hz : S14_coupling_UC z)
    {d : ℕ → Fin 5 → ℚ} {u : Fin 5 → ℝ}
    (hd : ∀ i, Tendsto (fun m => (d m i : ℝ)) atTop (𝓝 (u i))) :
    Tendsto (fun m => z (d m)) atTop (𝓝 (S14_coupling_ext z u)) := by
  have ha := S14_coupling_approx_tendsto u
  have cau : CauchySeq fun n => z (S14_coupling_approx n u) := by
    obtain ⟨R, hR⟩ := S14_coupling_R u
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := S14_coupling_UC_mod hz R (half_pos hε)
    have half : ∀ᶠ m in atTop, ∀ i, |(S14_coupling_approx m u i : ℝ) - u i| ≤ (1 / 2) ^ j / 2 := by
      refine eventually_all.2 fun i => ?_
      have h := ((ha i).sub_const (u i)).abs
      rw [sub_self, abs_zero] at h
      exact h.eventually (eventually_le_nhds (by positivity))
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 (half.and (S14_coupling_box_of ha hR))
    refine ⟨m0, fun m hm m' hm' => ?_⟩
    rw [Real.dist_eq]
    refine (hj _ _ (hm0 m hm).2 (hm0 m' hm').2 fun i => ?_).trans_lt (half_lt_self hε)
    have a := (hm0 m hm).1 i
    have b := (hm0 m' hm').1 i
    rw [abs_sub_comm] at b
    exact (abs_sub_le _ (u i) _).trans (by linarith)
  have h1 : Tendsto (fun n => z (S14_coupling_approx n u)) atTop (𝓝 (S14_coupling_ext z u)) :=
    cau.tendsto_limUnder
  simpa using (S14_coupling_close hz hd ha).add h1

lemma S14_coupling_ext_rat {z : (Fin 5 → ℚ) → ℝ} (hz : S14_coupling_UC z) (d : Fin 5 → ℚ) :
    S14_coupling_ext z (fun i => (d i : ℝ)) = z d :=
  tendsto_nhds_unique (S14_coupling_ext_tendsto hz (d := fun _ => d)
    fun _ => tendsto_const_nhds) tendsto_const_nhds

lemma S14_coupling_ext_cont {z : (Fin 5 → ℚ) → ℝ} (hz : S14_coupling_UC z) :
    Continuous (S14_coupling_ext z) := by
  refine continuous_iff_continuousAt.2 fun u => Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨R, hR⟩ := S14_coupling_R fun i => |u i| + 1
  have hR' : ∀ i, |u i| + 1 < R := fun i => (le_abs_self _).trans_lt (hR i)
  obtain ⟨j, hj⟩ := S14_coupling_UC_mod hz R (half_pos hε)
  have j1 : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have jpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
  refine ⟨(1 / 2) ^ j / 2, by positivity, fun v hv => ?_⟩
  have vu : ∀ i, |v i - u i| < (1 / 2) ^ j / 2 := fun i => by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist v u i).trans_lt hv
  have au := S14_coupling_approx_tendsto u
  have av := S14_coupling_approx_tendsto v
  have lim := ((S14_coupling_ext_tendsto hz av).sub (S14_coupling_ext_tendsto hz au)).abs
  have ub : ∀ i, |u i| < R := fun i => by linarith [hR' i]
  have vb : ∀ i, |v i| < R := fun i => by
    have h1 := abs_sub_abs_le_abs_sub (v i) (u i)
    linarith [hR' i, vu i]
  have close : ∀ᶠ n in atTop, ∀ i,
      |(S14_coupling_approx n v i : ℝ) - S14_coupling_approx n u i| ≤ (1 / 2) ^ j := by
    refine eventually_all.2 fun i => ?_
    have h := ((av i).sub (au i)).abs
    exact (h.eventually (eventually_lt_nhds
      (show |v i - u i| < (1 / 2) ^ j by linarith [vu i]))).mono fun _ => le_of_lt
  rw [Real.dist_eq]
  refine (le_of_tendsto lim ?_).trans_lt (half_lt_self hε)
  filter_upwards [S14_coupling_box_of av vb, S14_coupling_box_of au ub, close] with n a b c
  exact hj _ _ a b c

/-- Grid values of a continuous function have small oscillations. -/
lemma S14_coupling_UC_of_cont {f : (Fin 5 → ℝ) → ℝ} (hf : Continuous f) :
    S14_coupling_UC (fun d => f fun i => (d i : ℝ)) ∧
      ∀ u, S14_coupling_ext (fun d => f fun i => (d i : ℝ)) u = f u := by
  have uc : S14_coupling_UC (fun d => f fun i => (d i : ℝ)) := by
    intro R n
    have comp : IsCompact (Metric.closedBall (0 : Fin 5 → ℝ) R) := isCompact_closedBall _ _
    obtain ⟨δ, δpos, hδ⟩ := Metric.uniformContinuousOn_iff.1
      (comp.uniformContinuousOn_of_continuous hf.continuousOn) (1 / (n + 1)) (by positivity)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one δpos (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨j, iSup_le fun ⟨⟨d, d'⟩, h1, h2, h3⟩ => ENNReal.ofReal_le_ofReal ?_⟩
    have mem : ∀ d : Fin 5 → ℚ, (∀ i, |(d i : ℝ)| ≤ R) →
        (fun i => (d i : ℝ)) ∈ Metric.closedBall (0 : Fin 5 → ℝ) R := fun d hd => by
      rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 hd
    have dd : dist (fun i => (d i : ℝ)) (fun i => (d' i : ℝ)) < δ :=
      (dist_pi_lt_iff δpos).2 fun i => (h3 i).trans_lt hj
    have := hδ _ (mem d h1) _ (mem d' h2) dd
    rw [Real.dist_eq] at this
    exact this.le
  refine ⟨uc, fun u => ?_⟩
  refine tendsto_nhds_unique (S14_coupling_ext_tendsto uc (S14_coupling_approx_tendsto u)) ?_
  exact (hf.tendsto u).comp (tendsto_pi_nhds.2 (S14_coupling_approx_tendsto u))

lemma S14_coupling_measurable_osc (R j : ℕ) :
    Measurable fun f : (Fin 5 → ℚ) → ℝ => S14_coupling_osc R j f :=
  Measurable.iSup fun p =>
    (((measurable_pi_apply p.1.1).sub (measurable_pi_apply p.1.2)).norm).ennreal_ofReal

lemma S14_coupling_measurableSet_UC {α : Type*} [MeasurableSpace α]
    {z : α → (Fin 5 → ℚ) → ℝ} (hz : Measurable z) :
    MeasurableSet {a | S14_coupling_UC (z a)} := by
  have e : {a | S14_coupling_UC (z a)} = ⋂ R : ℕ, ⋂ n : ℕ, ⋃ j : ℕ,
      {a | S14_coupling_osc R j (z a) ≤ ENNReal.ofReal (1 / (n + 1))} := by
    ext a
    simp [S14_coupling_UC]
  rw [e]
  refine MeasurableSet.iInter fun R => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun j =>
      ?_
  exact measurableSet_le ((S14_coupling_measurable_osc R j).comp hz) measurable_const

lemma S14_coupling_measurable_ext {α : Type*} [MeasurableSpace α]
    {z : α → (Fin 5 → ℚ) → ℝ} (hz : Measurable z) (huc : ∀ a, S14_coupling_UC (z a))
    (u : Fin 5 → ℝ) : Measurable fun a => S14_coupling_ext (z a) u :=
  measurable_of_tendsto_metrizable
    (f := fun n a => z a (S14_coupling_approx n u))
    (fun _n => (measurable_pi_apply _).comp hz)
    (tendsto_pi_nhds.2 fun a => S14_coupling_ext_tendsto (huc a) (S14_coupling_approx_tendsto u))

/-- Pointwise convergence with converging oscillations is locally uniform on the grid. -/
lemma S14_coupling_unif {f : ℕ → (Fin 5 → ℚ) → ℝ} {g : (Fin 5 → ℚ) → ℝ}
    {w : ℕ → ℕ → ℝ≥0∞} (hf : ∀ d, Tendsto (fun n => f n d) atTop (𝓝 (g d)))
    (hw : ∀ R j, Tendsto (fun n => S14_coupling_osc R j (f n)) atTop (𝓝 (w R j)))
    (hsmall : ∀ R n : ℕ, ∃ j, w R j ≤ ENNReal.ofReal (1 / (n + 1))) :
    S14_coupling_UC g ∧ ∀ (R : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ d : Fin 5 → ℚ,
      (∀ i, |(d i : ℝ)| ≤ R) → |f n d - g d| ≤ ε := by
  have lim : ∀ R j, S14_coupling_osc R j g ≤ w R j := by
    intro R j
    refine iSup_le fun ⟨⟨d, d'⟩, h⟩ => ?_
    refine le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal ((hf d).sub (hf d')).abs)
      (hw R j) fun n => ?_
    exact le_iSup (fun p : {p : (Fin 5 → ℚ) × (Fin 5 → ℚ) // (∀ i, |(p.1 i : ℝ)| ≤ R) ∧
      (∀ i, |(p.2 i : ℝ)| ≤ R) ∧ ∀ i, |(p.1 i : ℝ) - p.2 i| ≤ (1 / 2) ^ j} =>
      ENNReal.ofReal |f n p.1.1 - f n p.1.2|) ⟨(d, d'), h⟩
  have uc : S14_coupling_UC g := fun R n => by
    obtain ⟨j, hj⟩ := hsmall R n
    exact ⟨j, (lim R j).trans hj⟩
  refine ⟨uc, fun R ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  obtain ⟨j, hj⟩ := hsmall R n
  have wj : w R j < ENNReal.ofReal (ε / 3) :=
    hj.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  -- the finite net
  set M : ℤ := R * 2 ^ j with hM
  set net : Finset (Fin 5 → ℚ) := (Fintype.piFinset fun _ : Fin 5 => Finset.Icc (-M) M).image
    fun k i => (k i : ℚ) / 2 ^ j with hnet
  have h1 : ∀ᶠ m in atTop, ∀ e ∈ net, |f m e - g e| ≤ ε / 3 := by
    refine (eventually_all_finset net).2 fun e _ => ?_
    have h := ((hf e).sub_const (g e)).abs
    rw [sub_self, abs_zero] at h
    exact h.eventually (eventually_le_nhds (by positivity))
  filter_upwards [h1, (hw R j).eventually (eventually_lt_nhds wj)] with m h1 h2 d hd
  set k : Fin 5 → ℤ := fun i => ⌊(d i : ℝ) * 2 ^ j⌋ with hk
  set e : Fin 5 → ℚ := fun i => (k i : ℚ) / 2 ^ j with he
  have p : (0 : ℝ) < 2 ^ j := by positivity
  have kb : ∀ i, -M ≤ k i ∧ k i ≤ M := by
    intro i
    obtain ⟨a, b⟩ := abs_le.mp (hd i)
    have a' := mul_le_mul_of_nonneg_right a p.le
    have b' := mul_le_mul_of_nonneg_right b p.le
    constructor
    · refine Int.le_floor.2 ?_
      rw [hM]; push_cast; linarith
    · have hfl := (Int.floor_le ((d i : ℝ) * 2 ^ j)).trans b'
      have : ((k i : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ) := by rw [hM]; push_cast; exact hfl
      exact_mod_cast this
  have enet : e ∈ net :=
    Finset.mem_image.2 ⟨k, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (kb i), rfl⟩
  have ecast : ∀ i, (e i : ℝ) = (k i : ℝ) / 2 ^ j := fun i => by
    simp only [he]; push_cast; rfl
  have eR : ∀ i, |(e i : ℝ)| ≤ R := by
    intro i
    have a : ((-M : ℤ) : ℝ) ≤ (k i : ℝ) := by exact_mod_cast (kb i).1
    have b : (k i : ℝ) ≤ ((M : ℤ) : ℝ) := by exact_mod_cast (kb i).2
    rw [hM] at a b
    push_cast at a b
    rw [ecast i, abs_le, le_div_iff₀ p, div_le_iff₀ p]
    exact ⟨by linarith, b⟩
  have de : ∀ i, |(d i : ℝ) - e i| ≤ (1 / 2) ^ j := by
    intro i
    have f1 := Int.floor_le ((d i : ℝ) * 2 ^ j)
    have f2 := Int.lt_floor_add_one ((d i : ℝ) * 2 ^ j)
    have eq : (d i : ℝ) - e i = ((d i : ℝ) * 2 ^ j - (k i : ℝ)) / 2 ^ j := by
      rw [ecast i]; field_simp
    rw [eq, abs_div, abs_of_pos p, div_pow, one_pow]
    refine div_le_div_of_nonneg_right ?_ p.le
    simp only [hk]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have o1 : |f m d - f m e| ≤ ε / 3 :=
    S14_coupling_osc_le (by positivity) h2.le d e hd eR de
  have o2 : |g d - g e| ≤ ε / 4 :=
    S14_coupling_osc_le (by positivity) ((lim R j).trans
      (hj.trans (ENNReal.ofReal_le_ofReal hn.le))) d e hd eR de
  have o3 := h1 e enet
  rw [abs_sub_comm] at o2
  have t1 := abs_sub_le (f m d) (f m e) (g d)
  have t2 := abs_sub_le (f m e) (g e) (g d)
  linarith

end D4
