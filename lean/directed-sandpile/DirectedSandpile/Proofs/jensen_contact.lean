/-
Jensen's lemma (Step 3 of Lemma good-points): the contact points with small slopes of a
semiconvex function with an interior maximum have positive measure.

The lower bound at a contact point is obtained here from the midpoint inequality of
`H + lam/2 |z|^2` at `z` and the reflection of `z'` in `z`, instead of a supporting affine
function; this gives the constant `lam` in place of `lam/2`.

-/
import DirectedSandpile.Defs
import LatticeProb.Analysis.HessianAndViscosityEstimates.Alexandrov

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- Semiconvexity and a touching plane from above give a paraboloid from below. -/
private theorem jensen_contact_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E → ℝ) (S U : Set E) (lam r : ℝ) (z p : E)
    (hconv : ConvexOn ℝ U (fun z => H z + lam / 2 * ‖z‖ ^ 2))
    (hball : Metric.ball z r ⊆ S) (hSU : S ⊆ U)
    (htouch : ∀ z' ∈ S, H z' ≤ H z + inner ℝ p (z' - z))
    (z' : E) (hz' : z' ∈ Metric.ball z r) :
    H z + inner ℝ p (z' - z) - lam * ‖z' - z‖ ^ 2 ≤ H z' := by
  set h := z' - z with hh
  have hz'eq : z' = z + h := by rw [hh]; abel
  have hmem : z - h ∈ Metric.ball z r := by
    rw [mem_ball_iff_norm] at hz' ⊢
    have e : z - h - z = -h := by abel
    rw [e, norm_neg]
    exact hz'
  have hmid := hconv.2 (hSU (hball hz')) (hSU (hball hmem))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • z' + (1 / 2 : ℝ) • (z - h) = z := by
    rw [hz'eq]; module
  rw [e] at hmid
  simp only [smul_eq_mul] at hmid
  have hup := htouch (z - h) (hball hmem)
  have e2 : z - h - z = -h := by abel
  rw [e2, inner_neg_right] at hup
  have hpar : ‖z'‖ ^ 2 + ‖z - h‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 * ‖h‖ ^ 2 := by
    have h1 := parallelogram_law_with_norm ℝ z h
    rw [hz'eq]
    simp only [pow_two]
    linarith
  have hpar' := congrArg (fun t => lam / 2 * t) hpar
  simp only [mul_add] at hpar'
  linarith

/-- The slopes of two nearby contact points are close. -/
private theorem jensen_contact_slope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E → ℝ) (S U : Set E) (lam r s : ℝ) (y1 y2 p1 p2 : E) (hlam : 0 ≤ lam)
    (hconv : ConvexOn ℝ U (fun z => H z + lam / 2 * ‖z‖ ^ 2))
    (hSU : S ⊆ U) (h1 : Metric.ball y1 r ⊆ S) (h2 : Metric.ball y2 r ⊆ S)
    (ht1 : ∀ z' ∈ S, H z' ≤ H y1 + inner ℝ p1 (z' - y1))
    (ht2 : ∀ z' ∈ S, H z' ≤ H y2 + inner ℝ p2 (z' - y2))
    (hs : 0 < s) (hdist : ‖y1 - y2‖ ≤ s) (hsr : 2 * s < r) :
    ‖p2 - p1‖ ≤ 4 * lam * s := by
  rcases eq_or_lt_of_le (norm_nonneg (p2 - p1)) with h0 | h0
  · rw [← h0]; positivity
  set e := ‖p2 - p1‖⁻¹ • (p2 - p1) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  set z' := y1 + s • e with hz'
  have hz1 : z' - y1 = s • e := by rw [hz']; abel
  have hn1 : ‖z' - y1‖ = s := by rw [hz1, norm_smul, hen, Real.norm_of_nonneg hs.le, mul_one]
  have hn2 : ‖z' - y2‖ ≤ 2 * s := by
    have e3 : z' - y2 = (z' - y1) + (y1 - y2) := by abel
    rw [e3]
    exact (norm_add_le _ _).trans (by rw [hn1]; linarith)
  have hm2 : z' ∈ Metric.ball y2 r := by
    rw [mem_ball_iff_norm]; linarith
  have hm1 : z' ∈ S := h1 (by rw [mem_ball_iff_norm, hn1]; linarith)
  have hlow := jensen_contact_lower H S U lam r y2 p2 hconv h2 hSU ht2 z' hm2
  have hup := ht1 z' hm1
  have hy := ht2 y1 (h1 (Metric.mem_ball_self (by linarith)))
  have hsq : ‖z' - y2‖ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn2 2
  have hsq' := mul_le_mul_of_nonneg_left hsq hlam
  have hsplit : inner ℝ p2 (z' - y2) = inner ℝ p2 (z' - y1) + inner ℝ p2 (y1 - y2) := by
    rw [← inner_add_right]; congr 1; abel
  have hkey : inner ℝ (p2 - p1) (z' - y1) ≤ 4 * lam * s ^ 2 := by
    rw [inner_sub_left]; nlinarith
  have hval : inner ℝ (p2 - p1) (z' - y1) = s * ‖p2 - p1‖ := by
    rw [hz1, he, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [hval] at hkey
  have : s * ‖p2 - p1‖ ≤ s * (4 * lam * s) := by linarith [show 4 * lam * s ^ 2 = s * (4 * lam * s) by ring]
  exact le_of_mul_le_mul_left this hs

theorem jensen_contact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (H : E → ℝ) (Ω U : Set E)
    (lam κ δ : ℝ) (z0 : E) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (_hU : IsOpen U)
    (hUc : Convex ℝ U) (hsub : closure Ω ⊆ U) (hH : ContinuousOn H (closure Ω))
    (hconv : ConvexOn ℝ U (fun z => H z + lam / 2 * ‖z‖ ^ 2)) (hz0 : z0 ∈ Ω) (hκ : 0 < κ)
    (_hδ : 0 < δ) (hfr : ∀ z ∈ frontier Ω, H z + δ ≤ H z0)
    (hsmall : ∀ z ∈ closure Ω, κ * ‖z - z0‖ < δ) :
    0 < volume {z | z ∈ Ω ∧ ∃ p : E, ‖p‖ ≤ κ ∧
      ∀ z' ∈ closure Ω, H z' ≤ H z + inner ℝ p (z' - z)} := by
  -- contact points
  let T : E → E → Prop := fun z p => ‖p‖ ≤ κ ∧ ∀ z' ∈ closure Ω, H z' ≤ H z + inner ℝ p (z' - z)
  set K : Set E := {z | z ∈ Ω ∧ ∃ p, T z p} with hK
  show 0 < volume K
  have hex : ∀ p : E, ‖p‖ ≤ κ → ∃ z ∈ K, T z p := by
    intro p hp
    have hcpt : IsCompact (closure Ω) := hb.isCompact_closure
    have hcont : ContinuousOn (fun z => H z - inner ℝ p z) (closure Ω) :=
      hH.sub (Continuous.continuousOn (by fun_prop))
    obtain ⟨z, hz, hmax⟩ := hcpt.exists_isMaxOn ⟨z0, subset_closure hz0⟩ hcont
    have htouch : ∀ z' ∈ closure Ω, H z' ≤ H z + inner ℝ p (z' - z) := by
      intro z' hz'
      have h1 : H z' - inner ℝ p z' ≤ H z - inner ℝ p z := hmax hz'
      rw [inner_sub_right]; linarith
    refine ⟨z, ⟨?_, p, hp, htouch⟩, hp, htouch⟩
    by_contra hzΩ
    have hzfr : z ∈ frontier Ω := by
      rw [hΩ.frontier_eq]; exact ⟨hz, hzΩ⟩
    have h1 := hfr z hzfr
    have h2 := htouch z0 (subset_closure hz0)
    have h3 : inner ℝ p (z0 - z) ≤ κ * ‖z - z0‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    have h4 := hsmall z hz
    linarith
  -- semiconvexity with a nonnegative constant
  obtain ⟨L, hL, hconvL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ConvexOn ℝ U (fun z => H z + L / 2 * ‖z‖ ^ 2) := by
    refine ⟨max lam 0, le_max_right _ _, ?_⟩
    have hsq : ConvexOn ℝ U (fun z : E => ‖z‖ ^ 2) :=
      ((convexOn_norm hUc).pow (fun _ _ => norm_nonneg _) 2)
    have h2 := hconv.add (hsq.smul (show (0 : ℝ) ≤ (max lam 0 - lam) / 2 by
      have := le_max_left lam 0; linarith))
    refine h2.congr (fun z _ => ?_)
    simp only [Pi.add_apply, smul_eq_mul]
    ring
  have hSU : closure Ω ⊆ U := hsub
  -- balls inside Ω
  have hrad : ∀ c : E, ∃ r : ℝ, 0 < r ∧ (c ∈ Ω → Metric.ball c r ⊆ Ω) := by
    intro c
    by_cases hc : c ∈ Ω
    · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hΩ c hc
      exact ⟨r, hr, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  choose r hr hball using hrad
  have hchoose : ∀ z : E, ∃ p : E, z ∈ K → T z p := by
    intro z
    by_cases hz : z ∈ K
    · obtain ⟨p, hp⟩ := hz.2
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose P hP using hchoose
  -- the slopes are Lipschitz on small parts of K
  have hslope : ∀ c ∈ K, ∀ y1 ∈ K ∩ Metric.ball c (r c / 8), ∀ y2 ∈ K ∩ Metric.ball c (r c / 8),
      ∀ p1 p2, T y1 p1 → T y2 p2 → ∀ s, 0 < s → ‖y1 - y2‖ ≤ s → s ≤ r c / 4 →
        ‖p2 - p1‖ ≤ 4 * L * s := by
    intro c hc y1 hy1 y2 hy2 p1 p2 h1 h2 s hs hd hs4
    have hsmallball : ∀ y ∈ Metric.ball c (r c / 8), Metric.ball y (3 * r c / 4) ⊆ closure Ω := by
      intro y hy w hw
      refine subset_closure (hball c hc.1 ?_)
      rw [Metric.mem_ball] at hy hw ⊢
      have := dist_triangle w y c
      linarith [hr c]
    exact jensen_contact_slope H (closure Ω) U L (3 * r c / 4) s y1 y2 p1 p2 hL hconvL hSU
      (hsmallball y1 hy1.2) (hsmallball y2 hy2.2) h1.2 h2.2 hs hd (by linarith [hr c])
  have hlip : ∀ c ∈ K, LipschitzOnWith (Real.toNNReal (4 * L)) P (K ∩ Metric.ball c (r c / 8)) := by
    intro c hc
    refine LipschitzOnWith.of_dist_le_mul (fun y1 hy1 y2 hy2 => ?_)
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, norm_sub_rev]
    by_cases h12 : y1 = y2
    · subst h12; simp
    have hd : 0 < ‖y1 - y2‖ := by
      rw [norm_pos_iff, sub_ne_zero]; exact h12
    refine hslope c hc y1 hy1 y2 hy2 _ _ (hP y1 hy1.1) (hP y2 hy2.1) _ hd le_rfl ?_
    have h1 := hy1.2
    have h2 := hy2.2
    rw [Metric.mem_ball] at h1 h2
    have := dist_triangle_right y1 y2 c
    rw [← dist_eq_norm]
    linarith
  -- the slope at a contact point is unique
  have huniq : ∀ z ∈ K, ∀ p, T z p → p = P z := by
    intro z hz p hp
    have hzb : z ∈ K ∩ Metric.ball z (r z / 8) :=
      ⟨hz, Metric.mem_ball_self (by linarith [hr z])⟩
    have hle : ∀ s, 0 < s → s ≤ r z / 4 → ‖P z - p‖ ≤ 4 * L * s := fun s hs hs4 =>
      hslope z hz z hzb z hzb p (P z) hp (hP z hz) s hs (by simpa using hs.le) hs4
    have h0 : ‖P z - p‖ ≤ 0 := by
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hden : (0 : ℝ) < 4 * L + 1 := by positivity
      set s := min (r z / 4) (ε / (4 * L + 1)) with hs
      have hs0 : 0 < s := lt_min (by linarith [hr z]) (div_pos hε hden)
      have h1 := hle s hs0 (min_le_left _ _)
      have h2 : s * (4 * L + 1) ≤ ε := (le_div_iff₀ hden).1 (min_le_right _ _)
      nlinarith
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm
  -- the slopes cover a ball
  by_contra hpos
  have hK0 : volume K = 0 := le_antisymm (not_lt.1 hpos) zero_le
  obtain ⟨t, htK, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := K) (f := fun c => Metric.ball c (r c / 8))
    (fun c _ => mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c (by linarith [hr c])))
  have himg : volume (P '' K) = 0 := by
    have hsub' : P '' K ⊆ ⋃ c ∈ t, P '' (K ∩ Metric.ball c (r c / 8)) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 (hcover hz)
      exact Set.mem_iUnion₂.2 ⟨c, hc, z, ⟨hz, hzc⟩, rfl⟩
    refine measure_mono_null hsub' ((measure_biUnion_null_iff htc).2 (fun c hc => ?_))
    obtain ⟨g, hg, hgP⟩ := (hlip c (htK hc)).extend_finite_dimension
    rw [hgP.image_eq]
    exact LatticeProb.ConvexAnalysis.measure_image_eq_zero_of_lipschitzWith volume hg
      (measure_mono_null Set.inter_subset_left hK0)
  have hcovball : Metric.closedBall (0 : E) κ ⊆ P '' K := by
    intro p hp
    rw [mem_closedBall_zero_iff] at hp
    obtain ⟨z, hz, hTz⟩ := hex p hp
    exact ⟨z, hz, (huniq z hz p hTz).symm⟩
  exact (Metric.measure_closedBall_pos volume (0 : E) hκ).ne' (measure_mono_null hcovball himg)

end DirectedSandpile
