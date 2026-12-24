/-
Lines 950 and 992: the discrete cuts converge in law, jointly with the maps. The
discrete quantities are read on the copies of the family, where they converge in probability.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.DiscreteMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

private lemma L10c3_inUnit (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales}
    (hS : ScaleHyp 𝓜 lam b B κ q S) : Tendsto S.inUnit atTop atTop := by
  have hn : ∀ᶠ j in atTop, 1 ≤ S.n j := hS.n_top.eventually_ge_atTop 1
  have hU : Tendsto S.unit atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hS.low_top
    filter_upwards [hn] with j hj
    have h := (hS.ratio j 1 (S.n j) le_rfl hj).2
    have h1 : (((1 : ℕ) : ℝ) / (S.n j : ℝ)) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
      rw [Nat.cast_one]
      exact div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
    exact (div_le_one (hS.pos j _ hj)).1 (h.trans h1)
  refine tendsto_atTop_mono' _ ?_ hU
  filter_upwards [hn, hU.eventually_ge_atTop 0] with j hj h0
  exact le_mul_of_one_le_left h0 (by exact_mod_cast hj)

private lemma L10c3_floor {D : ℕ → ℝ} (hD : Tendsto D atTop atTop) (v : ℝ) :
    Tendsto (fun j => (⌊D j * v⌋ : ℝ) / D j) atTop (𝓝 v) := by
  have h0 : Tendsto (fun j => v - (D j)⁻¹) atTop (𝓝 v) := by
    simpa using tendsto_const_nhds.sub hD.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm v]
    exact Int.floor_le _

private lemma L10c3_ratIn {D : ℝ} (hD : 0 < D) (t : ℤ) : ⌊D * (ratIn D t : ℝ)⌋ = t := by
  have h : ∃ q : ℚ, ⌊D * (q : ℝ)⌋ = t := by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (t : ℝ) / D < (t + 1) / D by
      exact div_lt_div_of_pos_right (lt_add_one _) hD)
    rw [div_lt_iff₀ hD, mul_comm] at h1
    rw [lt_div_iff₀ hD, mul_comm] at h2
    exact ⟨q, Int.floor_eq_iff.2 ⟨h1.le, h2⟩⟩
  unfold ratIn
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The evaluations and the cuts, read on a point of the family at input unit `D`. -/
private noncomputable def L10c3_read {k k' : ℕ} (D : ℝ) (e : Fin k → Eval) (g : Fin k' → CutAt)
    (z : Coord → ℝ) : (Fin k → ℝ × ℝ) × (Fin k' → ℝ × ℝ) :=
  (fun i =>
    (z (vc (e i).x (e i).y (ratIn D ⌊D * (e i).a⌋) (ratIn D ⌊D * (e i).c⌋) false),
      z (vc (e i).x (e i).y (ratIn D ⌊D * (e i).a⌋) (ratIn D ⌊D * (e i).c⌋) true)),
    fun i =>
    (z (cc (g i).x (g i).w (g i).y (ratIn D ⌊D * (g i).a⌋) (ratIn D ⌊D * (g i).c⌋) false),
      z (cc (g i).x (g i).w (g i).y (ratIn D ⌊D * (g i).a⌋) (ratIn D ⌊D * (g i).c⌋) true)))

private lemma L10c3_read_meas {k k' : ℕ} (D : ℝ) (e : Fin k → Eval) (g : Fin k' → CutAt) :
    Measurable (L10c3_read D e g) := by
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun i => ?_)
  · exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  · exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)

private lemma L10c3_read_coord {k k' : ℕ} (lam : Model) (S : Scales) (j : ℕ) (hD : 0 < S.inUnit j)
    (e : Fin k → Eval) (g : Fin k' → CutAt) (ω : LineEnv) :
    L10c3_read (S.inUnit j) e g (coord lam S j ω)
      = (fun i => disc lam (S.θ j) S j (e i) ω, fun i => discCut lam (S.θ j) S j (g i) ω) := by
  unfold L10c3_read
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have hv : ∀ b : Bool, coord lam S j ω (vc (e i).x (e i).y
        (ratIn (S.inUnit j) ⌊S.inUnit j * (e i).a⌋)
        (ratIn (S.inUnit j) ⌊S.inUnit j * (e i).c⌋) b)
        = pick b (disc lam (S.θ j) S j (e i) ω) := by
      intro b
      simp only [coord, vc, ite_eq_left (e i).hxy, L10c3_ratIn hD, disc]
    dsimp only
    rw [hv, hv]
    rfl
  · have hc : ∀ b : Bool, coord lam S j ω (cc (g i).x (g i).w (g i).y
        (ratIn (S.inUnit j) ⌊S.inUnit j * (g i).a⌋)
        (ratIn (S.inUnit j) ⌊S.inUnit j * (g i).c⌋) b)
        = pick b (discCut lam (S.θ j) S j (g i) ω) := by
      intro b
      simp only [coord, cc, dite_eq_left (And.intro (g i).hxw (g i).hwy)]
      congr 1
      unfold discCut
      simp only [L10c3_ratIn hD]
    dsimp only
    rw [hc, hc]
    rfl

theorem L10c3_holds (𝓜 : Set Model) : L10c3 𝓜 := by
  intro shift points cutProb lam b B κ q S hS φ hφ r k k' e g f
  set D : ℕ → ℝ := fun j => S.inUnit (φ j) with hDdef
  have hD : Tendsto D atTop atTop := (L10c3_inUnit 𝓜 hS).comp hφ.tendsto_atTop
  set X : ℕ → r.Ω → (Fin k → ℝ × ℝ) × (Fin k' → ℝ × ℝ) :=
    fun j ω => L10c3_read (D j) e g (r.Yd j ω) with hXdef
  set Z : r.Ω → (Fin k → ℝ × ℝ) × (Fin k' → ℝ × ℝ) := fun ω =>
    (fun i => val (limF r) (limG r) (e i) ω, fun i =>
      (limR r (g i).x (g i).w (g i).y (g i).a (g i).c ω,
        limG r (g i).x (g i).w (g i).a
          (limR r (g i).x (g i).w (g i).y (g i).a (g i).c ω) ω)) with hZdef
  have hXm : ∀ j, Measurable (X j) := fun j => (L10c3_read_meas _ e g).comp (r.meas_d j)
  -- the integrals on the model are integrals on the copies
  have htrans : ∀ᶠ j in atTop,
      ∫ ω, f (X j ω) ∂r.P
        = ∫ ω, f (fun i => disc lam (S.θ (φ j)) S (φ j) (e i) ω,
            fun i => discCut lam (S.θ (φ j)) S (φ j) (g i) ω) ∂lawLeft lam := by
    filter_upwards [hD.eventually_gt_atTop 0] with j hj
    have hm : AEMeasurable (fun ω => coord lam S (φ j) ω) (lawLeft lam) :=
      (L5a_holds 𝓜 shift lam S hS.lam_mem _).aemeasurable
    have hF : Measurable fun z => f (L10c3_read (D j) e g z) :=
      f.continuous.measurable.comp (L10c3_read_meas _ e g)
    have h1 : ∫ ω, f (X j ω) ∂r.P = ∫ z, f (L10c3_read (D j) e g z) ∂(r.P.map (r.Yd j)) :=
      (integral_map (r.meas_d j).aemeasurable hF.aestronglyMeasurable).symm
    rw [h1, r.law j, integral_map hm hF.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact congrArg f (L10c3_read_coord lam S (φ j) hj e g ω)
  -- convergence in probability on the copies
  have hP : TendstoInMeasure r.P X atTop Z := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have h1 : ∀ i : Fin k, Tendsto (fun j => r.P {ω | ε / 2 < bigger
        (ydisc r j (e i).x (e i).y ⌊D j * (e i).a⌋ ⌊D j * (e i).c⌋ ω
          - (limF r (e i).x (e i).y (e i).a (e i).c ω,
              limG r (e i).x (e i).y (e i).a (e i).c ω))}) atTop (𝓝 0) := fun i =>
      (points lam b B κ q S hS φ hφ r (e i).x (e i).y (e i).hxy (e i).a (e i).c).2 _ _
        (L10c3_floor hD _) (L10c3_floor hD _) _ (half_pos hε)
    have h2 : ∀ i : Fin k', Tendsto (fun j => r.P {ω | ε / 2 < bigger
        (ycut r j (g i).x (g i).w (g i).y ⌊D j * (g i).a⌋ ⌊D j * (g i).c⌋ ω
          - (limR r (g i).x (g i).w (g i).y (g i).a (g i).c ω,
              limG r (g i).x (g i).w (g i).a
                (limR r (g i).x (g i).w (g i).y (g i).a (g i).c ω) ω))}) atTop (𝓝 0) := fun i =>
      cutProb lam b B κ q S hS φ hφ r (g i).x (g i).w (g i).y (g i).hxw (g i).hwy (g i).a
        (g i).c _ _ (L10c3_floor hD _) (L10c3_floor hD _) _ (half_pos hε)
    have hsum := (tendsto_finsetSum Finset.univ fun i _ => h1 i).add
      (tendsto_finsetSum Finset.univ fun i _ => h2 i)
    simp only [Finset.sum_const_zero, add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun j => ?_
    refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _)
      (add_le_add (measure_biUnion_finset_le Finset.univ _)
        (measure_biUnion_finset_le Finset.univ _)))
    intro ω hω
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    have c1 : ∀ i, ‖(X j ω).1 i - (Z ω).1 i‖ ≤ ε / 2 := fun i => le_of_not_gt fun h =>
      hc.1 (Set.mem_biUnion (Finset.mem_univ i) h)
    have c2 : ∀ i, ‖(X j ω).2 i - (Z ω).2 i‖ ≤ ε / 2 := fun i => le_of_not_gt fun h =>
      hc.2 (Set.mem_biUnion (Finset.mem_univ i) h)
    have hle : dist (X j ω) (Z ω) ≤ ε / 2 := by
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · exact (dist_pi_le_iff (half_pos hε).le).2 fun i => by rw [dist_eq_norm]; exact c1 i
      · exact (dist_pi_le_iff (half_pos hε).le).2 fun i => by rw [dist_eq_norm]; exact c2 i
    have : ε ≤ dist (X j ω) (Z ω) := hω
    linarith
  -- bounded convergence along subsequences
  have hlim : Tendsto (fun j => ∫ ω, f (X j ω) ∂r.P) atTop (𝓝 (∫ ω, f (Z ω) ∂r.P)) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, -, hae⟩ :=
      TendstoInMeasure.exists_seq_tendsto_ae (fun ε hε => (hP ε hε).comp hns)
    refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hXm _)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => f.norm_coe_le_norm _) ?_⟩
    filter_upwards [hae] with ω hω
    exact (f.continuous.tendsto _).comp hω
  exact hlim.congr' htrans

#print axioms L10c3_holds

end ArwHyper
