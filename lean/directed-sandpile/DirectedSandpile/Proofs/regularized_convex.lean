-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
eq. convolutions and l. 1249-1252: the two convolutions are semiconvex, their extrema are
attained, and `H` is semiconvex before the final time.
-/
import DirectedSandpile.Defs

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace DirectedSandpile

variable {d : ℕ}

private theorem regularized_convex_sqd (z' z : ℝ × Rd d) :
    sqd z' z = sqd z' 0 + sqd z 0 - 2 * (z'.1 * z.1 + ⟪z'.2, z.2⟫) := by
  simp only [sqd, Prod.fst_zero, Prod.snd_zero, sub_zero, norm_sub_sq_real]
  ring

/-- Attainment and semiconvexity of the sup-convolution over a compact set. -/
private theorem regularized_convex_sup (N : Set (ℝ × Rd d)) (hN : IsCompact N)
    (hne : N.Nonempty) (f : ℝ × Rd d → ℝ) (hf : ContinuousOn f N) (δ : ℝ) (_hδ : 0 < δ) :
    (∀ z, ∃ z' ∈ N, supConv N δ f z = f z' - sqd z' z / (2 * δ)) ∧
      ConvexOn ℝ Set.univ (fun z => supConv N δ f z + sqd z 0 / (2 * δ)) := by
  have hcont : ∀ z : ℝ × Rd d, ContinuousOn (fun z' => f z' - sqd z' z / (2 * δ)) N := by
    intro z
    refine hf.sub (Continuous.continuousOn ?_)
    unfold sqd
    exact (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).norm.pow 2)).div_const _
  have hbdd : ∀ z, BddAbove ((fun z' => f z' - sqd z' z / (2 * δ)) '' N) := fun z =>
    hN.bddAbove_image (hcont z)
  refine ⟨fun z => ?_, convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  · have h := (hN.image_of_continuousOn (hcont z)).sSup_mem (hne.image _)
    obtain ⟨z', hz', he⟩ := h
    exact ⟨z', hz', he.symm⟩
  · simp only [smul_eq_mul]
    have h : supConv N δ f (a • x + b • y)
        ≤ a * (supConv N δ f x + sqd x 0 / (2 * δ)) + b * (supConv N δ f y + sqd y 0 / (2 * δ))
          - sqd (a • x + b • y) 0 / (2 * δ) := by
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨z', hz', rfl⟩
      have hx : f z' - sqd z' x / (2 * δ) ≤ supConv N δ f x :=
        le_csSup (hbdd x) (Set.mem_image_of_mem _ hz')
      have hy : f z' - sqd z' y / (2 * δ) ≤ supConv N δ f y :=
        le_csSup (hbdd y) (Set.mem_image_of_mem _ hz')
      have e : f z' - sqd z' (a • x + b • y) / (2 * δ) + sqd (a • x + b • y) 0 / (2 * δ)
          = a * (f z' - sqd z' x / (2 * δ) + sqd x 0 / (2 * δ))
            + b * (f z' - sqd z' y / (2 * δ) + sqd y 0 / (2 * δ)) := by
        obtain rfl : b = 1 - a := by linarith
        rw [regularized_convex_sqd z' (a • x + (1 - a) • y), regularized_convex_sqd z' x,
          regularized_convex_sqd z' y]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          inner_add_right, real_inner_smul_right]
        ring
      have h1 := mul_le_mul_of_nonneg_left
        (add_le_add_left hx (sqd x 0 / (2 * δ))) ha
      have h2 := mul_le_mul_of_nonneg_left
        (add_le_add_left hy (sqd y 0 / (2 * δ))) hb
      dsimp only
      linarith
    linarith

/-- The time part of `χ` is semiconvex away from the final time. -/
private theorem regularized_convex_time (T e : ℝ) (he : 0 < e) :
    ConvexOn ℝ (Set.Iio (T - e)) (fun t => t ^ 2 / e ^ 3 - 1 / (T - t)) := by
  refine ⟨convex_Iio _, fun x hx y hy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  rw [Set.mem_Iio] at hx hy
  set u := T - x with hu
  set w := T - y with hw
  have hue : e < u := by linarith
  have hwe : e < w := by linarith
  have hu0 : 0 < u := he.trans hue
  have hw0 : 0 < w := he.trans hwe
  have hmid : T - (a * x + (1 - a) * y) = a * u + (1 - a) * w := by rw [hu, hw]; ring
  have hmide : e ≤ a * u + (1 - a) * w := by
    have h1 := mul_le_mul_of_nonneg_left hue.le ha
    have h2 := mul_le_mul_of_nonneg_left hwe.le hb
    linarith
  have hmid0 : 0 < a * u + (1 - a) * w := he.trans_le hmide
  have hxy : x - y = w - u := by rw [hu, hw]; ring
  have key : a * (1 / u) + (1 - a) * (1 / w) - 1 / (a * u + (1 - a) * w)
      = a * (1 - a) * (w - u) ^ 2 / (u * w * (a * u + (1 - a) * w)) := by
    have := hu0.ne'
    have := hw0.ne'
    have := hmid0.ne'
    field_simp
    ring
  have hden : e ^ 3 ≤ u * w * (a * u + (1 - a) * w) := by
    have : e ^ 3 = e * e * e := by ring
    rw [this]
    exact mul_le_mul (mul_le_mul hue.le hwe.le he.le hu0.le) hmide he.le
      (mul_nonneg hu0.le hw0.le)
  have hle : a * (1 - a) * (w - u) ^ 2 / (u * w * (a * u + (1 - a) * w))
      ≤ a * (1 - a) * (w - u) ^ 2 / e ^ 3 :=
    div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (pow_pos he 3) hden
  have hsq : a * (x ^ 2 / e ^ 3) + (1 - a) * (y ^ 2 / e ^ 3)
      - (a * x + (1 - a) * y) ^ 2 / e ^ 3 = a * (1 - a) * (w - u) ^ 2 / e ^ 3 := by
    rw [← hxy]
    ring
  rw [hmid]
  linarith

theorem regularized_convex (vbar v : ℝ × Rd d → ℝ) (R : Regularized vbar v)
    (hc1 : ContinuousOn vbar (Dom d)) (hc2 : ContinuousOn v (Dom d)) :
    ConvexOn ℝ Set.univ
        (fun z => supConv (Ncl d R.T R.r R.τ) R.δ vbar z + sqd z 0 / (2 * R.δ)) ∧
      ConvexOn ℝ Set.univ
        (fun z => -infConv (Ncl d R.T R.r R.τ) R.δ v z + sqd z 0 / (2 * R.δ)) ∧
      (∀ z, ∃ z' ∈ Ncl d R.T R.r R.τ,
        supConv (Ncl d R.T R.r R.τ) R.δ vbar z = vbar z' - sqd z' z / (2 * R.δ)) ∧
      (∀ z, ∃ z' ∈ Ncl d R.T R.r R.τ,
        infConv (Ncl d R.T R.r R.τ) R.δ v z = v z' + sqd z' z / (2 * R.δ)) ∧
      ContinuousOn R.H {z | z.1 < R.T} ∧
      ∃ lam : ℝ, 0 ≤ lam ∧
        ConvexOn ℝ {z : ℝ × Rd d | z.1 < R.T - R.τ / 2} (fun z => R.H z + lam / 2 * sqd z 0) := by
  set N := Ncl d R.T R.r R.τ with hNdef
  have hτ := R.τ_pos
  have hδ := R.δ_pos
  have hs := R.s_pos
  have hne : N.Nonempty := by
    obtain ⟨a, b, c⟩ := R.z0_mem
    exact ⟨R.z0, by linarith, by linarith, by linarith⟩
  have hNc : IsCompact N := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc.prod (isCompact_closedBall (0 : Rd d) R.r))
      (s := Set.Icc (R.τ / 2) (R.T - R.τ / 2) ×ˢ Metric.closedBall (0 : Rd d) R.r) ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_le continuous_snd.norm continuous_const))
    · rintro z ⟨a, b, c⟩
      exact ⟨⟨a, b⟩, mem_closedBall_zero_iff.2 (by linarith)⟩
  have hND : N ⊆ Dom d := by
    rintro z ⟨a, _, _⟩
    have hz : 0 < z.1 := by linarith
    exact ⟨hz.le, fun h => hz.ne' (by rw [h]; rfl)⟩
  obtain ⟨hatt1, hconv1⟩ := regularized_convex_sup N hNc hne vbar (hc1.mono hND) R.δ hδ
  obtain ⟨hatt2, hconv2⟩ :=
    regularized_convex_sup N hNc hne (fun z => -v z) (hc2.mono hND).neg R.δ hδ
  have hinf : ∀ z, infConv N R.δ v z = -supConv N R.δ (fun z => -v z) z := by
    intro z
    unfold infConv supConv
    rw [Real.sInf_def, ← Set.image_neg_eq_neg, Set.image_image]
    congr 2
    refine Set.image_congr fun z' _ => ?_
    ring
  have hconvb : ConvexOn ℝ Set.univ
      (fun z => -infConv N R.δ v z + sqd z 0 / (2 * R.δ)) := by
    simp only [hinf, neg_neg]
    exact hconv2
  have hsqd0 : Continuous fun z : ℝ × Rd d => sqd z 0 / (2 * R.δ) := by
    unfold sqd
    exact (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).norm.pow 2)).div_const _
  refine ⟨hconv1, hconvb, hatt1, fun z => ?_, ?_, ?_⟩
  · obtain ⟨z', hz', h⟩ := hatt2 z
    refine ⟨z', hz', ?_⟩
    rw [hinf, h]
    ring
  · have ha : Continuous fun z => supConv N R.δ vbar z := by
      have := ((hconv1.continuousOn isOpen_univ).sub hsqd0.continuousOn)
      rw [← continuousOn_univ]
      exact this.congr fun z _ => by simp
    have hb : Continuous fun z => infConv N R.δ v z := by
      have := (hsqd0.continuousOn.sub (hconvb.continuousOn isOpen_univ))
      rw [← continuousOn_univ]
      exact this.congr fun z _ => by simp
    have hchi : ContinuousOn (chi (d := d) R.s R.T R.r) {z | z.1 < R.T} := by
      unfold chi
      refine continuousOn_const.mul (ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_fst) ?_)
      · exact ((continuousOn_snd.norm.pow 2).sub continuousOn_const).div_const 2
      · exact continuousOn_const.div (continuousOn_const.sub continuousOn_fst)
          fun z hz => sub_ne_zero.2 (ne_of_gt hz)
    exact (ha.continuousOn.sub hb.continuousOn).add hchi
  · set e : ℝ := R.τ / 2 with he
    have he0 : 0 < e := half_pos hτ
    set c : ℝ := 2 / e ^ 3 with hc
    have hc0 : 0 ≤ c := by positivity
    refine ⟨2 / R.δ + R.s * c, by positivity, ?_⟩
    set S : Set (ℝ × Rd d) := {z | z.1 < R.T - e} with hS
    have hSc : Convex ℝ S :=
      (convex_Iio (R.T - e)).linear_preimage (LinearMap.fst ℝ ℝ (Rd d))
    have hA := hconv1.subset (Set.subset_univ S) hSc
    have hB := hconvb.subset (Set.subset_univ S) hSc
    have hx : ConvexOn ℝ S fun z => ‖z.2‖ ^ 2 :=
      (((convexOn_univ_norm (E := Rd d)).pow (fun _ _ => norm_nonneg _) 2).comp_linearMap
        (LinearMap.snd ℝ ℝ (Rd d))).subset (Set.subset_univ S) hSc
    have ht : ConvexOn ℝ S fun z => z.1 ^ 2 / e ^ 3 - 1 / (R.T - z.1) :=
      (regularized_convex_time R.T e he0).comp_linearMap (LinearMap.fst ℝ ℝ (Rd d))
    have hl : ConvexOn ℝ S fun z => -(R.s * z.1) :=
      ((-R.s) • LinearMap.fst ℝ ℝ (Rd d)).convexOn hSc |>.congr fun z _ => by
        simp
    have hall := ((((hA.add hB).add (hx.smul (show 0 ≤ (R.s + R.s * c) / 2 by positivity))).add
      (ht.smul hs.le)).add hl).add (convexOn_const (-(R.s * R.r ^ 2 / 2)) hSc)
    refine hall.congr fun z _ => ?_
    have hq : sqd z 0 = z.1 ^ 2 + ‖z.2‖ ^ 2 := by simp [sqd]
    simp only [Pi.add_apply, smul_eq_mul, Regularized.H, chi, ← hNdef, hq, hc]
    ring

end DirectedSandpile
