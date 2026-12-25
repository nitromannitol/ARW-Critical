import StoredChipsThreshold.Claims
import ArwStacks.Restriction

/-!
Few characters of a cube lose little. With `v` the mean of the product of `σ` over one walk and `s =
P |v|^2 - |P v|^2`, one has `s ≥ 0` and `1 - |v|^2 = G_Q s`; and if the sum of `s` over the cube is
below `c / g_m`, then `σ` alternates between a root of unity and its inverse, so that it is one of
at most `a` vectors.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks ArwStacks.Restrict
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

namespace FewCharacterSteps

variable {d : ℕ}

/-- The mean square distance from the mean. -/
lemma sum_normSq_sub {ι : Type*} [Fintype ι] (w : ι → ℂ) (μ : ℂ)
    (h : ∑ a, w a = (Fintype.card ι : ℂ) * μ) :
    ∑ a, ‖w a - μ‖ ^ 2 = ∑ a, ‖w a‖ ^ 2 - (Fintype.card ι : ℝ) * ‖μ‖ ^ 2 := by
  have h2 : ∑ a, (w a * (starRingEnd ℂ) μ).re = (Fintype.card ι : ℝ) * Complex.normSq μ := by
    rw [← Complex.re_sum, ← Finset.sum_mul, h, mul_assoc, Complex.mul_conj,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma card_dirs : (Fintype.card (Fin d × Bool) : ℝ) = 2 * d := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  ring

/-- `s = P |v|^2 - |P v|^2` is the mean square distance of `v` at the neighbours from `P v`. -/
lemma s_eq [NeZero d] (v : Site d → ℂ) (x : Site d) :
    ArwStacks.nbrAvg (fun y => ‖v y‖ ^ 2) x - ‖nbrAvgC v x‖ ^ 2
      = (∑ a : Fin d × Bool, ‖v (nbr x a) - nbrAvgC v x‖ ^ 2) / (2 * (d : ℝ)) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hsum : ∑ a : Fin d × Bool, v (nbr x a)
      = (Fintype.card (Fin d × Bool) : ℂ) * nbrAvgC v x := by
    have hc : (Fintype.card (Fin d × Bool) : ℂ) = 2 * d := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      ring
    rw [hc]
    unfold nbrAvgC
    field_simp
  rw [sum_normSq_sub _ _ hsum, card_dirs]
  unfold ArwStacks.nbrAvg
  field_simp

/-- A function that vanishes off `Q` and has `w - P w = s` on `Q` is the potential of `s`. -/
lemma eq_gpot [NeZero d] (Q : Finset (Site d)) (w s : Site d → ℝ) (hw : ∀ x ∉ Q, w x = 0)
    (hs : ∀ x ∈ Q, w x - ArwStacks.nbrAvg w x = s x) : ∀ x ∈ Q, w x = gpot Q s x := by
  intro x hx
  have h : (fun j : Q => w j) - pot d Q (fun j => s j) = 0 := by
    refine eq_zero_of_harm Q _ (funext fun i => ?_)
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, walk_mulVec Q w hw i]
    have h1 := pot_eq Q (fun j => s j) i
    have h2 := hs i i.2
    linarith
  have h' := congrFun h ⟨x, hx⟩
  rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h'
  unfold gpot ext0
  rw [dite_eq_left hx]
  exact h'

lemma gpot_le (Q : Finset (Site d)) (s : Site d → ℝ) (K : ℝ) (hs : ∀ y, 0 ≤ s y)
    (hK : ∀ x y, greenAt d Q x y ≤ K) (x : Site d) (hx : x ∈ Q) :
    gpot Q s x ≤ K * ∑ y ∈ Q, s y := by
  unfold gpot ext0
  rw [dite_eq_left hx, ← Finset.sum_coe_sort Q s, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hs _)
  have h := hK x j
  unfold greenAt at h
  rwa [dite_eq_left ⟨hx, j.2⟩] at h

lemma half_le_gBound (d m : ℕ) (hm : 1 ≤ m) : (1 / 2 : ℝ) ≤ gBound d m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold gBound
  split_ifs
  · linarith
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 2 * m))
    have h : (2 * (m : ℝ))⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
    linarith

/-- The roots of unity of order `a` other than `1` stay away from `1`. -/
lemma root_sep (a : ℕ) (ha : 1 ≤ a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, w ^ a = 1 → ‖1 - w‖ < δ → w = 1 := by
  have hmem : ∀ w : ℂ, w ^ a = 1 → w ≠ 1 → w ∈ (Polynomial.nthRootsFinset a (1 : ℂ)).erase 1 :=
    fun w hw h1 => Finset.mem_erase.2 ⟨h1, (Polynomial.mem_nthRootsFinset (by omega) _).2 hw⟩
  by_cases hR : ((Polynomial.nthRootsFinset a (1 : ℂ)).erase 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ (fun w : ℂ => ‖1 - w‖) hR
    refine ⟨‖1 - u‖, norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hu).symm),
      fun w hw hlt => ?_⟩
    by_contra h1
    exact absurd (hmin w (hmem w hw h1)) (not_le.2 hlt)
  · refine ⟨1, one_pos, fun w hw _ => ?_⟩
    by_contra h1
    exact hR ⟨w, hmem w hw h1⟩

lemma mem_cube_iff (z x : Site d) (m : ℕ) :
    x ∈ shift d z (cube d m) ↔ ∀ i, z i ≤ x i ∧ x i < z i + m := by
  have h : x ∈ shift d z (cube d m) ↔ x - z ∈ cube d m := by
    unfold shift
    rw [Finset.mem_map_equiv]
    simp [sub_eq_add_neg]
  rw [h]
  unfold cube
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Ico, Pi.sub_apply]
  omega

/-- If neighbours in the cube have inverse values, then the value is that at the corner or its
inverse, by the parity of the distance from the corner. -/
lemma alternate (z : Site d) (m : ℕ) (_hm : 1 ≤ m) (σ : Site d → ℂ)
    (h : ∀ x ∈ shift d z (cube d m), ∀ b : Fin d × Bool, nbr x b ∈ shift d z (cube d m) →
      σ x * σ (nbr x b) = 1) (n : ℕ) :
    ∀ x ∈ shift d z (cube d m), ∑ i, (x i - z i) = (n : ℤ) →
      σ x = if Even n then σ z else (σ z)⁻¹ := by
  induction n with
  | zero =>
    intro x hx hsum
    have h0 : ∀ i ∈ Finset.univ, x i - z i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
        have := ((mem_cube_iff z x m).1 hx i).1
        omega).1 (by simpa using hsum)
    have hxz : x = z := funext fun i => by
      have := h0 i (Finset.mem_univ _)
      omega
    simp [hxz]
  | succ n ih =>
    intro x hx hsum
    have hex : ∃ i, z i < x i := by
      by_contra hcon
      have : ∑ i, (x i - z i) ≤ 0 := Finset.sum_nonpos fun i _ => by
        have := not_lt.1 fun hi => hcon ⟨i, hi⟩
        omega
      omega
    obtain ⟨i, hi⟩ := hex
    have hy : nbr x (i, false) = Function.update x i (x i - 1) := by
      simp [nbr, sub_eq_add_neg]
    have hyQ : nbr x (i, false) ∈ shift d z (cube d m) := by
      rw [mem_cube_iff]
      intro j
      have hj := (mem_cube_iff z x m).1 hx j
      rw [hy]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hji]
        exact hj
    have hysum : ∑ j, (nbr x (i, false) j - z j) = (n : ℤ) := by
      have h1 : ∀ j, nbr x (i, false) j - z j = (x j - z j) - if j = i then 1 else 0 := by
        intro j
        rw [hy]
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self, ite_eq_left rfl]
          ring
        · rw [Function.update_of_ne hji, ite_eq_right hji, sub_zero]
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_sub_distrib] at hsum
      push_cast at hsum
      omega
    have hinv : σ x = (σ (nbr x (i, false)))⁻¹ := eq_inv_of_mul_eq_one_left (h x hx _ hyQ)
    rw [hinv, ih _ hyQ hysum]
    by_cases he : Even n
    · rw [ite_eq_left he, ite_eq_right (by rw [Nat.even_add_one]; exact not_not_intro he)]
    · rw [ite_eq_right he, ite_eq_left (by rw [Nat.even_add_one]; exact he), inv_inv]

end FewCharacterSteps

open FewCharacterSteps in
/-- **`FewCharacters`**. -/
theorem fewCharacters_holds : KilledWalkGreenBounds → CharacterEquation → FewCharacters := by
  intro killedWalkGreenBounds h1 d _ a ha
  obtain ⟨C, hC, hG⟩ := (killedWalkGreenBounds d).1
  obtain ⟨δ, hδ, hsep⟩ := root_sep a ha
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  refine ⟨min (3 / (4 * C)) (δ ^ 2 / (128 * d)), lt_min (by positivity) (by positivity),
    fun m hm z => ?_⟩
  refine ⟨(Polynomial.nthRootsFinset a (1 : ℂ)).image
    (fun ζ (x : shift d z (cube d m)) => if Even (∑ i, (x.1 i - z i)) then ζ else ζ⁻¹), ?_,
    fun σ hσ => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots a 1)
  intro Q v s
  set c := min (3 / (4 * C)) (δ ^ 2 / (128 * d)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hv1 := h1 d Q a ha σ hσ
  have hn : ∀ x ∈ Q, ‖σ x‖ = 1 := fun x hx =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : a ≠ 0)).1
      (by rw [← norm_pow, hσ x hx, norm_one])
  have hs : ∀ x, s x = (∑ b : Fin d × Bool, ‖v (nbr x b) - nbrAvgC v x‖ ^ 2) / (2 * (d : ℝ)) :=
    fun x => s_eq v x
  have hs0 : ∀ x, 0 ≤ s x := fun x => by
    rw [hs x]
    positivity
  have hfix : ∀ x ∈ Q, v x = σ x * nbrAvgC v x := hv1.2.1
  have hout : ∀ x ∉ Q, v x = 1 := hv1.2.2
  set w : Site d → ℝ := fun x => 1 - ‖v x‖ ^ 2 with hwdef
  have hw0 : ∀ x ∉ Q, w x = 0 := fun x hx => by simp [hwdef, hout x hx]
  have hwP : ∀ x, ArwStacks.nbrAvg w x = 1 - ArwStacks.nbrAvg (fun y => ‖v y‖ ^ 2) x := by
    intro x
    have hd' : (d : ℝ) ≠ 0 := hd.ne'
    unfold ArwStacks.nbrAvg
    rw [hwdef]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_dirs]
    field_simp
  have hws : ∀ x ∈ Q, w x - ArwStacks.nbrAvg w x = s x := fun x hx => by
    have hnorm : ‖v x‖ = ‖nbrAvgC v x‖ := by
      refine (congrArg norm (hfix x hx)).trans ?_
      rw [norm_mul, hn x hx, one_mul]
    have hsx : s x = ArwStacks.nbrAvg (fun y => ‖v y‖ ^ 2) x - ‖nbrAvgC v x‖ ^ 2 := rfl
    rw [hwP, hsx, ← hnorm]
    simp only [hwdef]
    ring
  have hpot := eq_gpot Q w s hw0 hws
  refine ⟨hs0, hpot, fun hlt => ?_⟩
  have hg : (1 / 2 : ℝ) ≤ gBound d m := half_le_gBound d m hm
  have hg0 : 0 < gBound d m := lt_of_lt_of_le (by norm_num) hg
  have hcC : C * c ≤ 3 / 4 := by
    have h := mul_le_mul_of_nonneg_left (min_le_left (3 / (4 * C)) (δ ^ 2 / (128 * d))) hC.le
    rw [← hc] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have hv : ∀ x ∈ Q, 1 / 2 ≤ ‖v x‖ := fun x hx => by
    have h2 : w x ≤ C * gBound d m * ∑ y ∈ Q, s y := by
      rw [hpot x hx]
      exact gpot_le Q s _ hs0 (fun a b => ((hG m hm z Q subset_rfl).2 a b).2) x hx
    have h3 : C * gBound d m * ∑ y ∈ Q, s y ≤ C * gBound d m * (c / gBound d m) :=
      mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hC.le hg0.le)
    have h4 : C * gBound d m * (c / gBound d m) = C * c := by field_simp
    have h5 : 1 - ‖v x‖ ^ 2 ≤ 3 / 4 := h2.trans (h3.trans (h4.le.trans hcC))
    nlinarith [norm_nonneg (v x)]
  have hsmall : ∀ x ∈ Q, 2 * (d : ℝ) * s x ≤ (δ / 5) ^ 2 := fun x hx => by
    have h2 : s x ≤ ∑ y ∈ Q, s y := Finset.single_le_sum (fun y _ => hs0 y) hx
    have h3 : c / gBound d m ≤ 2 * c := by
      rw [div_le_iff₀ hg0]
      nlinarith
    have h4 : c * (128 * d) ≤ δ ^ 2 :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h5 : s x ≤ 2 * c := h2.trans (hlt.le.trans h3)
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * d)
    nlinarith [sq_nonneg δ]
  have hclose : ∀ x ∈ Q, ∀ b : Fin d × Bool, ‖v x - σ x * v (nbr x b)‖ ≤ δ / 5 := by
    intro x hx b
    have h2 : ‖v (nbr x b) - nbrAvgC v x‖ ^ 2 ≤ 2 * (d : ℝ) * s x := by
      rw [hs x, mul_div_cancel₀ _ (by positivity : (2 * (d : ℝ)) ≠ 0)]
      exact Finset.single_le_sum
        (f := fun b : Fin d × Bool => ‖v (nbr x b) - nbrAvgC v x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have h3 : v x - σ x * v (nbr x b) = σ x * (nbrAvgC v x - v (nbr x b)) := by
      rw [mul_sub, ← hfix x hx]
    rw [h3, norm_mul, hn x hx, one_mul, norm_sub_rev]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h2.trans (hsmall x hx))
  have hpair : ∀ x ∈ Q, ∀ b : Fin d × Bool, nbr x b ∈ Q → σ x * σ (nbr x b) = 1 := by
    intro x hx b hy
    have hback : nbr (nbr x b) (b.1, !b.2) = x := by
      obtain ⟨k, sg⟩ := b
      funext j
      by_cases hj : j = k
      · subst hj
        cases sg <;> simp [nbr]
      · simp [nbr, hj]
    have h2 := hclose x hx b
    have h3 := hclose _ hy (b.1, !b.2)
    rw [hback] at h3
    refine hsep _ (by rw [mul_pow, hσ x hx, hσ _ hy, one_mul]) ?_
    have h4 : v x * (1 - σ x * σ (nbr x b))
        = (v x - σ x * v (nbr x b)) + σ x * (v (nbr x b) - σ (nbr x b) * v x) := by ring
    have h5 : ‖v x‖ * ‖1 - σ x * σ (nbr x b)‖ ≤ δ / 5 + δ / 5 := by
      rw [← norm_mul, h4]
      refine (norm_add_le _ _).trans (add_le_add h2 ?_)
      rw [norm_mul, hn x hx, one_mul]
      exact h3
    have h6 := mul_le_mul_of_nonneg_right (hv x hx) (norm_nonneg (1 - σ x * σ (nbr x b)))
    linarith
  refine Finset.mem_image.2 ⟨σ z, (Polynomial.mem_nthRootsFinset (by omega) _).2 (hσ z ?_),
    funext fun x => ?_⟩
  · exact (mem_cube_iff z z m).2 fun i => ⟨le_rfl, by omega⟩
  · have h0' : 0 ≤ ∑ i, (x.1 i - z i) := Finset.sum_nonneg fun i _ => by
      have := ((mem_cube_iff z x.1 m).1 x.2 i).1
      omega
    obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le h0'
    rw [alternate z m hm σ hpair n x.1 x.2 hn', hn']
    simp only [Int.even_coe_nat]

end HeightStacks.Threshold
