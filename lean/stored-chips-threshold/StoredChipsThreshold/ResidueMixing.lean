import StoredChipsThreshold.CharacterMean

/-!
Lemma `mix`: on a cube of side `m`, if the mean visits are at least `b`, then every
vector of residues modulo `a` of the visit counts has probability at most
`a^(-|Q|) (a + a^|Q| exp (-c b / g_m))`.

The residues are detected by the characters `x ↦ ζ ^ k x` of `ZMod a` over the sites of the cube.
The mean of a character is a product of powers of the one-walk means. All but at most `a` characters
have a large defect sum, and the symmetry of the Green function turns the defect sum into decay.

The implication in `ThresholdFromClaims` also takes the almost sure finiteness of the walks; it is
not used here, since the event of the lemma lies in an event that reads the counts as natural
numbers.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

namespace Mixing

variable {d : ℕ}

private lemma gpot_sum (V : Finset (Site d)) (f : Site d → ℝ) {x : Site d} (hx : x ∈ V) :
    gpot V f x = ∑ y ∈ V, greenAt d V x y * f y := by
  rw [gpot, ext0, dite_eq_left hx, ← Finset.sum_coe_sort V fun y => greenAt d V x y * f y]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : greenAt d V x i = greenMat d V ⟨x, hx⟩ i := dite_eq_left ⟨hx, i.2⟩
  rw [h]

/-- A symmetric Green function moves the potential from one function to the other. -/
lemma gpot_swap (V : Finset (Site d)) (hsym : ∀ x y, greenAt d V x y = greenAt d V y x)
    (f g : Site d → ℝ) : ∑ x ∈ V, f x * gpot V g x = ∑ y ∈ V, g y * gpot V f y := by
  have h : ∀ f g : Site d → ℝ, ∑ x ∈ V, f x * gpot V g x
      = ∑ x ∈ V, ∑ y ∈ V, f x * (greenAt d V x y * g y) := fun f g =>
    Finset.sum_congr rfl fun x hx => by rw [gpot_sum V g hx, Finset.mul_sum]
  rw [h f g, h g f, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hsym x y]
  ring

/-- The sum over the powers of a root of unity of order `a`. -/
lemma geom_root (a : ℕ) (ω : ℂ) (h : ω ^ a = 1) :
    ∑ j : Fin a, ω ^ (j : ℕ) = if ω = 1 then (a : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range fun j => ω ^ j]
  split_ifs with h1
  · simp [h1]
  · rw [geom_sum_eq h1, h, sub_self, zero_div]

/-- The characters detect a vector of residues: the first step of the Fourier inversion of the
paper. -/
lemma residues_sum (a : ℕ) [NeZero a] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ a) (Q : Finset (Site d))
    (Z : Site d → ℕ) (β : Site d → ZMod a) :
    ∑ k : Q → Fin a, ∏ x : Q, (ζ ^ (Z x + (a - (β x).val))) ^ (k x : ℕ)
      = if ∀ x ∈ Q, (Z x : ZMod a) = β x then (a : ℂ) ^ Q.card else 0 := by
  rw [← Fintype.prod_sum fun (x : Q) (j : Fin a) => (ζ ^ (Z x + (a - (β x).val))) ^ (j : ℕ)]
  have h1 : ∀ x : Q, (∑ j : Fin a, (ζ ^ (Z x + (a - (β x).val))) ^ (j : ℕ))
      = if (Z x : ZMod a) = β x then (a : ℂ) else 0 := by
    intro x
    have hroot : (ζ ^ (Z x + (a - (β x).val))) ^ a = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hiff : ζ ^ (Z x + (a - (β x).val)) = 1 ↔ (Z x : ZMod a) = β x := by
      rw [hζ.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
        Nat.cast_sub (ZMod.val_lt (β x)).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub,
        ← sub_eq_add_neg, sub_eq_zero]
    rw [geom_root a _ hroot]
    simp only [hiff]
  rw [Finset.prod_congr rfl fun x _ => h1 x]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun (x : Q) _ => ite_eq_left (h x x.2), Finset.prod_const,
      Finset.card_univ, Fintype.card_coe]
  · push Not at h
    obtain ⟨x, hx, hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨x, hx⟩ : Q)) (ite_eq_right hne)

/-- A character with a large defect sum has a small mean. -/
lemma decay (Q : Finset (Site d)) (hsym : ∀ x y, greenAt d Q x y = greenAt d Q y x)
    (h : Site d → ℕ) (v : Site d → ℂ) (s : Site d → ℝ) (hs : ∀ x, 0 ≤ s x)
    (hv : ∀ x ∈ Q, 1 - ‖v x‖ ^ 2 = gpot Q s x) (b : ℝ)
    (hb : ∀ x ∈ Q, b ≤ gpot Q (fun y => (h y : ℝ)) x) :
    (∏ x ∈ Q, ‖v x‖ ^ h x) ^ 2 ≤ Real.exp (-(b * ∑ x ∈ Q, s x)) := by
  have h1 : ∀ x ∈ Q, (‖v x‖ ^ h x) ^ 2 ≤ Real.exp (-((h x : ℝ) * gpot Q s x)) := by
    intro x hx
    have h2 : ‖v x‖ ^ 2 ≤ Real.exp (-gpot Q s x) := by
      have h3 := Real.add_one_le_exp (-gpot Q s x)
      have h4 := hv x hx
      linarith
    rw [← pow_mul, mul_comm, pow_mul, ← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) h2 _
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod₀ (fun x _ => sq_nonneg _) h1).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib, neg_le_neg_iff,
    gpot_swap Q hsym, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (hb x hx) (hs x)

end Mixing

open Mixing in
/-- **`ResidueMixing`** (Lemma `mix`). -/
theorem residueMixing_holds : CharacterMean → FewCharacters → KilledWalkGreenBounds →
    JumpCountEquation → ResidueMixing := by
  intro characterMean fewCharacters killedWalkGreenBounds h1 d _ a ha
  have : NeZero a := ⟨by omega⟩
  have hprob : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  obtain ⟨c, hc, hch⟩ := fewCharacters d a ha
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ a := ⟨_, Complex.isPrimitiveRoot_exp a (by omega)⟩
  refine ⟨c / 2, by positivity, fun m hm z => ?_⟩
  intro Q h b hb β
  obtain ⟨T, hTcard, hT⟩ := hch m hm z
  have hg : 0 ≤ gBound d m := by
    unfold gBound
    split_ifs
    · positivity
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m))
  set E : ℝ := Real.exp (-(c / 2 * b / gBound d m)) with hE
  set σ : (Q → Fin a) → Site d → ℂ :=
    fun k x => if hx : x ∈ Q then ζ ^ (k ⟨x, hx⟩ : ℕ) else 1 with hσ
  have hσQ : ∀ (k : Q → Fin a) (x : Q), σ k x = ζ ^ (k x : ℕ) := fun k x => dite_eq_left x.2
  have hroot : ∀ k, ∀ x ∈ Q, σ k x ^ a = 1 := fun k x hx => by
    rw [hσQ k ⟨x, hx⟩, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hnorm : ∀ n : ℕ, ‖ζ ^ n‖ = 1 := fun n => by
    rw [norm_pow, hζ.norm'_eq_one (by omega), one_pow]
  set F : (Q → Fin a) → DirSt d → ℂ :=
    fun k e => ∏ x ∈ Q, σ k x ^ (walkVisits Q h e x).toNat with hF
  have hFm : ∀ k, Measurable (F k) := fun k =>
    Finset.measurable_prod _ fun x _ =>
      (measurable_of_countable fun n : ℕ∞ => σ k x ^ n.toNat).comp
        (Characters.measurable_walk h1 Q h x)
  have hFn : ∀ k e, ‖F k e‖ = 1 := fun k e => by
    rw [hF]
    simp only [norm_prod]
    refine Finset.prod_eq_one fun x hx => ?_
    rw [norm_pow, hσQ k ⟨x, hx⟩, hnorm, one_pow]
  have hFi : ∀ k, Integrable (F k) (dirLaw d) := fun k =>
    Integrable.of_bound (hFm k).aestronglyMeasurable 1 (ae_of_all _ fun e => (hFn k e).le)
  set w : (Q → Fin a) → ℂ := fun k => ∏ x : Q, (ζ ^ (a - (β x).val)) ^ (k x : ℕ) with hw
  have hwn : ∀ k, ‖w k‖ = 1 := fun k => by
    rw [hw]
    simp only [norm_prod]
    exact Finset.prod_eq_one fun x _ => by rw [norm_pow, hnorm, one_pow]
  set A : Set (DirSt d) := {e | ∀ x ∈ Q, ((walkVisits Q h e x).toNat : ZMod a) = β x} with hA
  have hAm : MeasurableSet A := by
    have : A = ⋂ x ∈ Q, (fun e => (walkVisits Q h e x).toNat) ⁻¹' {n : ℕ | (n : ZMod a) = β x} := by
      ext e
      simp [hA]
    rw [this]
    exact Finset.measurableSet_biInter _ fun x _ =>
      ((measurable_of_countable ENat.toNat).comp (Characters.measurable_walk h1 Q h x))
        (MeasurableSet.of_discrete)
  have hpt : ∀ e, ∑ k, w k * F k e = A.indicator (fun _ => (a : ℂ) ^ Q.card) e := by
    intro e
    have h2 : ∀ k, w k * F k e
        = ∏ x : Q, (ζ ^ ((walkVisits Q h e x).toNat + (a - (β x).val))) ^ (k x : ℕ) := by
      intro k
      rw [hw, hF]
      simp only
      rw [← Finset.prod_coe_sort Q fun x => σ k x ^ (walkVisits Q h e x).toNat,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [hσQ, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun k _ => h2 k,
      residues_sum a ζ hζ Q (fun x => (walkVisits Q h e x).toNat) β, Set.indicator_apply]
    exact if_congr Iff.rfl rfl rfl
  have hint : ∑ k, w k * ∫ e, F k e ∂dirLaw d
      = (((dirLaw d).real A * (a : ℝ) ^ Q.card : ℝ) : ℂ) := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (hFi k).const_mul _, integral_congr_ae (ae_of_all _ hpt),
      integral_indicator_const _ hAm, Complex.real_smul]
    push_cast
    ring
  have hone : ∀ k, ‖∫ e, F k e ∂dirLaw d‖ ≤ 1 := fun k =>
    (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun e => (hFn k e).le)).trans
      (by simp)
  set bad := Finset.univ.filter fun k : Q → Fin a => (fun x : Q => σ k x) ∈ T with hbad
  have hbadc : bad.card ≤ a := by
    refine le_trans (Finset.card_le_card_of_injOn (fun k (x : Q) => σ k x)
      (fun k hk => (Finset.mem_filter.1 hk).2) fun k _ k' _ hkk => ?_) hTcard
    funext x
    have h2 := congrFun hkk x
    simp only [hσQ] at h2
    exact Fin.ext (hζ.pow_inj (k x).2 (k' x).2 h2)
  have hterm : ∀ k, ‖∫ e, F k e ∂dirLaw d‖ ≤ E + if k ∈ bad then 1 else 0 := by
    intro k
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    by_cases hk : k ∈ bad
    · rw [ite_eq_left hk]
      exact (hone k).trans (le_add_of_nonneg_left hE0)
    rw [ite_eq_right hk, add_zero]
    rcases lt_or_ge b 0 with hb0 | hb0
    · refine (hone k).trans (Real.one_le_exp ?_)
      rw [neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb0.le) hg
    obtain ⟨hs, hgp, hsmall⟩ := hT (σ k) (hroot k)
    have hbig := not_lt.1 fun hlt => hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsmall hlt⟩)
    have h2 := decay Q ((killedWalkGreenBounds d).2.1 Q) h (charMean Q (σ k)) _ hs hgp b hb
    have h3 : ‖∫ e, F k e ∂dirLaw d‖ = ∏ x ∈ Q, ‖charMean Q (σ k) x‖ ^ h x := by
      have h4 := characterMean d Q a ha (σ k) (hroot k) h
      simp only [hF]
      rw [h4, norm_prod]
      simp only [norm_pow]
    rw [h3]
    refine (sq_le_sq₀ (Finset.prod_nonneg fun x _ => by positivity) hE0).1 (h2.trans ?_)
    rw [hE, ← Real.exp_nat_mul, Real.exp_le_exp]
    have h5 := mul_le_mul_of_nonneg_left hbig hb0
    have h6 : ((2 : ℕ) : ℝ) * -(c / 2 * b / gBound d m) = -(b * (c / gBound d m)) := by
      push_cast
      ring
    rw [h6]
    exact neg_le_neg h5
  have hsum : (dirLaw d).real A * (a : ℝ) ^ Q.card ≤ (a : ℝ) + (a : ℝ) ^ Q.card * E := by
    have h2 : ‖∑ k, w k * ∫ e, F k e ∂dirLaw d‖ ≤ ∑ k : Q → Fin a, (E + if k ∈ bad then 1 else 0) :=
      by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, hwn, one_mul]
      exact hterm k
    rw [hint, Complex.norm_real, Real.norm_of_nonneg (by positivity), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Finset.sum_boole, Finset.filter_univ_mem, nsmul_eq_mul, Nat.cast_pow] at h2
    have h3 : (bad.card : ℝ) ≤ a := by exact_mod_cast hbadc
    linarith
  have hsub : {e : DirSt d | ∀ x ∈ Q, ∃ r : ℕ, walkVisits Q h e x = r ∧ (r : ZMod a) = β x} ⊆ A :=
    by
    intro e he x hx
    obtain ⟨r, hr, hrβ⟩ := he x hx
    rw [hr, ENat.toNat_natCast, hrβ]
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  rw [le_div_iff₀ (by positivity)]
  exact hsum

end HeightStacks.Threshold
