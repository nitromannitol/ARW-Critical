import StoredChipsThreshold.HarmonicSquare

/-!
The exit displacement of the walk from the centre of a cube: the mean of the square of its product
with a unit vector, a lower bound for the mean of the negative part of that product, and the lower
bound for the extension of `w_r` at a centre with `|x| ≤ r + 1`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights Concentration centred poissonInput)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-! ### The extension is linear and monotone in the exterior data -/

private lemma harm_add_mul (h3a : HarmonicExtension) [NeZero d] (Q : Finset (Site d))
    (f g : Site d → ℝ)
    (c : ℝ) (z : Site d) :
    harm Q (fun y => f y + c * g y) z = harm Q f z + c * harm Q g z := by
  have hf := (h3a d Q).1 f
  have hg := (h3a d Q).1 g
  have h : IsHarmExt Q (fun y => f y + c * g y) fun y => harm Q f y + c * harm Q g y := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · simp only [hf.1 y hy, hg.1 y hy]
    · change harm Q f y + c * harm Q g y = _
      rw [HarmSq.nbrAvg_add_mul, ← hf.2 y hy, ← hg.2 y hy]
  exact (congrFun ((h3a d Q).2.1 _ _ h) z).symm

/-- An affine function is its own extension. -/
private lemma harm_affine (h3a : HarmonicExtension) [NeZero d] (Q : Finset (Site d)) (k c : ℝ)
    (e : Fin d → ℝ) (x z : Site d) :
    harm Q (fun y => k + c * HarmSq.lin e x y) z = k + c * HarmSq.lin e x z := by
  have h : IsHarmExt Q (fun y => k + c * HarmSq.lin e x y)
      fun y => k + c * HarmSq.lin e x y := by
    refine ⟨fun _ _ => rfl, fun y _ => ?_⟩
    rw [HarmSq.nbrAvg_add_mul (fun _ => k), HarmSq.nbrAvg_const, HarmSq.nbrAvg_lin]
  exact (congrFun ((h3a d Q).2.1 _ _ h) z).symm

private lemma harm_nonneg (h3a : HarmonicExtension) [NeZero d] {Q : Finset (Site d)}
    {f : Site d → ℝ}
    (h : ∀ y ∈ outerBd Q, 0 ≤ f y) {x : Site d} (hx : x ∈ Q) : 0 ≤ harm Q f x :=
  ((h3a d Q).2.2.1 f 0 (∑ y ∈ outerBd Q, f y)
    (fun y hy => ⟨h y hy, Finset.single_le_sum (fun z hz => h z hz) hy⟩) x hx).1

private lemma harm_le (h3a : HarmonicExtension) [NeZero d] {Q : Finset (Site d)} {f g : Site d → ℝ}
    (h : ∀ y ∈ outerBd Q, f y ≤ g y) {x : Site d} (hx : x ∈ Q) : harm Q f x ≤ harm Q g x := by
  have h0 : ∀ y ∈ outerBd Q, 0 ≤ g y + (-1) * f y := fun y hy => by linarith [h y hy]
  have h1 := harm_nonneg h3a h0 hx
  rw [harm_add_mul h3a] at h1
  linarith

/-! ### The negative part of the displacement -/

/-- On the exterior boundary the displacement has length at most `√d L`. -/
private lemma abs_lin_le {x y : Site d} {L : ℕ} (hy : y ∈ outerBd (centred x L))
    {e : Fin d → ℝ} (he : ∑ i, e i ^ 2 = 1) : |HarmSq.lin e x y| ≤ Real.sqrt d * L := by
  have h1 : HarmSq.lin e x y ^ 2 ≤ (∑ i, e i ^ 2) * ∑ i, ((y i : ℝ) - x i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e fun i => (y i : ℝ) - x i
  have h2 : ∑ i, ((y i : ℝ) - x i) ^ 2 = normSq (y - x) := by
    unfold normSq
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, Int.cast_sub]
  have h3 := normSq_sub_le (Finset.mem_union_right (centred x L) hy)
  rw [he, one_mul, h2] at h1
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact h1.trans h3

private lemma sq_le_neg_part {v M : ℝ} (h : |v| ≤ M) :
    v ^ 2 ≤ 0 + M * v + 2 * M * max (-v) 0 := by
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at h
    rw [max_eq_right (neg_nonpos.2 hv)]
    nlinarith [mul_le_mul_of_nonneg_right h hv]
  · rw [abs_of_nonpos hv] at h
    rw [max_eq_left (neg_nonneg.2 hv)]
    nlinarith [mul_le_mul_of_nonneg_right h (neg_nonneg.2 hv)]

private lemma neg_part_ge (killedWalkGreenBounds : KilledWalkGreenBounds) (h3a : HarmonicExtension)
    [NeZero d] (x : Site d) {L : ℕ} (hL : 1 ≤ L)
    {e : Fin d → ℝ} (he : ∑ i, e i ^ 2 = 1) :
    (L : ℝ) / (2 * (d * Real.sqrt d))
      ≤ harm (centred x L) (fun y => max (-HarmSq.lin e x y) 0) x := by
  have hx := self_mem_centred x hL
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have h1 : harm (centred x L) (fun y => HarmSq.lin e x y ^ 2) x
      ≤ harm (centred x L) (fun y => 0 + Real.sqrt d * L * HarmSq.lin e x y
        + 2 * (Real.sqrt d * L) * max (-HarmSq.lin e x y) 0) x :=
    harm_le h3a (fun y hy => sq_le_neg_part (abs_lin_le hy he)) hx
  rw [harm_add_mul h3a, harm_affine h3a, HarmSq.lin_self] at h1
  have h2 : harm (centred x L) (fun y => HarmSq.lin e x y ^ 2) x = gpot (centred x L) 1 x / d :=
    harm_sq_linear h3a d x L hL e he
  have h3 := ((killedWalkGreenBounds d).2.2 x L hL).1
  rw [h2, div_le_iff₀ hd] at h1
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hL0
  linarith

/-! ### The extension of `w_r` -/

/-- The square of the norm around `x`; the linear term is `ρ` times the product with `x / ρ`. -/
private lemma normSq_expand (x y : Site d) {ρ : ℝ} (hρ : ρ ≠ 0) :
    normSq y = normSq x + 2 * (ρ * HarmSq.lin (fun i => (x i : ℝ) / ρ) x y) + normSq (y - x) := by
  have h : ρ * HarmSq.lin (fun i => (x i : ℝ) / ρ) x y
      = ∑ i, (x i : ℝ) * ((y i : ℝ) - x i) := by
    unfold HarmSq.lin
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [h]
  unfold normSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, Int.cast_sub]
  ring

private lemma bump_ge {a ρ v D n m : ℝ} {r : ℕ} {y : Site d} (ha : 0 < a) (_ : 0 < ρ)
    (hn : n ≤ ((r : ℝ) + 1) ^ 2) (hm : m ≤ D) (hD : 0 ≤ D)
    (hy : normSq y = n + 2 * (ρ * v) + m) :
    a * (-(2 * r + 1) - D) + 0 * v + a * (2 * ρ) * max (-v) 0 ≤ bump a r y := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rcases le_total 0 v with hv | hv
  · rw [max_eq_right (neg_nonpos.2 hv)]
    have h := mul_nonneg ha.le (show (0 : ℝ) ≤ 2 * r + 1 + D by linarith)
    linarith [bump_nonneg a r y]
  · rw [max_eq_left (neg_nonneg.2 hv)]
    have hb : a * ((r : ℝ) ^ 2 - normSq y) ≤ bump a r y := le_max_left _ _
    have key : -(2 * (r : ℝ) + 1) - D + 2 * ρ * (-v) ≤ (r : ℝ) ^ 2 - normSq y := by
      rw [hy]
      linarith
    linarith [mul_le_mul_of_nonneg_left key ha.le]

theorem exitDisplacement_holds : KilledWalkGreenBounds → HarmonicExtension → ExitDisplacement := by
  intro killedWalkGreenBounds h3a d _ x L hL
  refine ⟨fun e he => ⟨harm_sq_linear h3a d x L hL e he,
    neg_part_ge killedWalkGreenBounds h3a x hL he⟩, ?_⟩
  intro a r ha hr
  have hx := self_mem_centred x hL
  have hρ0 := Real.sqrt_nonneg (normSq x)
  have hρ2 := Real.mul_self_sqrt (normSq_nonneg x)
  generalize Real.sqrt (normSq x) = ρ at hρ0 hρ2 ⊢
  have hD : (0 : ℝ) ≤ d * (L : ℝ) ^ 2 := by positivity
  rcases hρ0.eq_or_lt with h | hρ
  · refine le_trans ?_ (harm_nonneg h3a (fun y _ => bump_nonneg a r y) hx)
    refine mul_nonpos_of_nonneg_of_nonpos ha.le ?_
    rw [← h, zero_mul, zero_div]
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  · have he : ∑ i, ((x i : ℝ) / ρ) ^ 2 = 1 := by
      simp only [div_pow]
      rw [← Finset.sum_div, div_eq_one_iff_eq (pow_pos hρ 2).ne', sq ρ, hρ2]
      rfl
    have h1 := neg_part_ge killedWalkGreenBounds h3a x hL he
    have h2 : harm (centred x L) (fun y => a * (-(2 * r + 1) - d * (L : ℝ) ^ 2)
          + 0 * HarmSq.lin (fun i => (x i : ℝ) / ρ) x y
          + a * (2 * ρ) * max (-HarmSq.lin (fun i => (x i : ℝ) / ρ) x y) 0) x
        ≤ harm (centred x L) (bump a r) x :=
      harm_le h3a (fun y hy => bump_ge ha hρ hr
        (normSq_sub_le (Finset.mem_union_right _ hy)) hD (normSq_expand x y hρ.ne')) hx
    rw [harm_add_mul h3a, harm_affine h3a, zero_mul, add_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ a * (2 * ρ) by positivity)
    have h4 : a * (ρ * L / (d * Real.sqrt d) - (2 * r + 1) - d * (L : ℝ) ^ 2)
        = a * (-(2 * r + 1) - d * (L : ℝ) ^ 2)
          + a * (2 * ρ) * (L / (2 * (d * Real.sqrt d))) := by ring
    rw [h4]
    linarith

end HeightStacks.Threshold
