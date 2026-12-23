/-
General lemmas for the upper tail on large cubes: measurability and mass of events that see a
finite set, translation to the other cube, the choice of the threshold, the union bound over
copies and the mean number of copies that show an event.
-/
import Incompressibility.Pieces
import ArwDensity.FamilyWired

open MeasureTheory Filter Topology
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility.UpperLargeAux

variable {d : ℕ}

lemma meas_local {W : Finset (Site d)} {E : Set (Site d → Bool)} (h : LocalTo W E) :
    MeasurableSet E := by
  have e : E = (fun (ω : Site d → Bool) (i : W) => ω i) ⁻¹'
      ((fun (ω : Site d → Bool) (i : W) => ω i) '' E) := by
    ext ω
    refine ⟨fun hω => ⟨ω, hω, rfl⟩, ?_⟩
    rintro ⟨ω', hω', he⟩
    exact (h ω' ω fun i hi => congrFun he ⟨i, hi⟩).1 hω'
  rw [e]
  exact (Measurable.of_eval fun i => measurable_pi_apply _) (Set.toFinite _).measurableSet

lemma wp_nonneg {lam : ℝ} (hF : Family d (wired d lam)) (V : Finset (Site d))
    (E : Set (Site d → Bool)) : 0 ≤ wiredPr lam V E :=
  Finset.sum_nonneg fun _ _ => hF.nonneg _ _

lemma wp_compl {lam : ℝ} (hF : Family d (wired d lam)) (V : Finset (Site d))
    (E : Set (Site d → Bool)) : wiredPr lam V E + wiredPr lam V Eᶜ = 1 := by
  rw [← hF.sum_one V]
  simp only [wiredPr, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : zeroExt V x ∈ E <;> simp [h]

/-- At least `a` particles per site in the cube `cube d L`. -/
def denseEv (d L : ℕ) (a : ℝ) : Set (Site d → Bool) :=
  {ω | a * (L : ℝ) ^ d ≤ (occ (cube d L) ω : ℝ)}

lemma pcube_eq (L : ℕ) : pcube d L = ArwDensity.shift d (fun _ => 1) (cube d L) := by
  ext x
  simp only [pcube, ArwDensity.shift, cube, Finset.mem_map_equiv, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  change _ ↔ 0 ≤ x i + -1 ∧ x i + -1 < (L : ℤ)
  omega

lemma occ_shift (z : Site d) (B : Finset (Site d)) (ω : Site d → Bool) :
    occ (ArwDensity.shift d z B) ω = occ B (fun y => ω (y + z)) := by
  rw [occ, occ, ArwDensity.shift, Finset.filter_map, Finset.card_map]
  rfl

lemma upper_local (L : ℕ) (a : ℝ) :
    LocalTo (cube d L) (denseEv d L a) ∧ IsUpperSet (denseEv d L a) := by
  constructor
  · intro ω ω' h
    have e : occ (cube d L) ω = occ (cube d L) ω' :=
      congrArg Finset.card (Finset.filter_congr fun i hi => by rw [h i hi])
    simp only [denseEv, Set.mem_ofPred_eq, e]
  · intro ω ω' h hω
    have e : occ (cube d L) ω ≤ occ (cube d L) ω' := by
      refine Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => ?_)
      have := h i
      rw [hi] at this
      exact top_le_iff.1 this
    exact le_trans (show a * (L : ℝ) ^ d ≤ (occ (cube d L) ω : ℝ) from hω) (by exact_mod_cast e)

lemma mu_upperEv {μ : Measure (Site d → Bool)}
    (hinv : ∀ z : Site d, μ.map (fun ω y => ω (y + z)) = μ) (L : ℕ) (a : ℝ) :
    μ.real (upperEv d L a) = μ.real (denseEv d L a) := by
  have e : upperEv d L a
      = (fun (ω : Site d → Bool) y => ω (y + fun _ => 1)) ⁻¹' denseEv d L a := by
    ext ω
    simp only [upperEv, denseEv, Set.mem_preimage, Set.mem_ofPred_eq, pcube_eq, occ_shift]
  have hm : Measurable fun (ω : Site d → Bool) (y : Site d) => ω (y + fun _ => 1) :=
    Measurable.of_eval fun y => measurable_pi_apply _
  rw [e, ← map_measureReal_apply hm (meas_local (upper_local L a).1), hinv]

/-- The bracket of the binomial estimate is at most `1 / 2` for all large `L`. -/
lemma bracket_small (hd : 2 ≤ d) {K b : ℝ} (hK : 0 < K) (hb : 0 < b) :
    ∀ᶠ L : ℕ in atTop, Real.exp 1 * (Real.exp (b * (L : ℝ) ^ d / 4)) *
      (K * (4 * ((L : ℝ) + 3) * Real.exp (b * (L : ℝ) ^ d / 8))) *
      Real.exp (K * (L : ℝ) ^ (d - 1)) * Real.exp (-(b * (L : ℝ) ^ d)) ≤ 1 / 2 := by
  have h0 : Tendsto (fun x : ℝ => 4 * Real.exp 1 * K *
      (2 / b * ((b / 2 * x) ^ 1 * Real.exp (-(b / 2 * x))) + 3 * Real.exp (-(b / 2 * x))))
      atTop (𝓝 (4 * Real.exp 1 * K * (2 / b * 0 + 3 * 0))) := by
    have hx : Tendsto (fun x : ℝ => b / 2 * x) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    exact ((((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx).const_mul _).add
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hx).const_mul _)).const_mul _
  simp only [mul_zero, add_zero] at h0
  have h1 := (h0.comp tendsto_natCast_atTop_atTop).eventually_le_const
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h1, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * K / b)] with L h hL hLK
  refine le_trans ?_ h
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpow : (L : ℝ) ^ d = (L : ℝ) ^ (d - 1) * L := by
    rw [← pow_succ]; congr 1; omega
  have hLd : (L : ℝ) ≤ (L : ℝ) ^ d := le_self_pow₀ hL1 (by omega)
  have hKL : K * (L : ℝ) ^ (d - 1) ≤ b * (L : ℝ) ^ d / 8 := by
    have h8 : 8 * K ≤ b * L := by rw [div_le_iff₀ hb] at hLK; linarith
    have := mul_le_mul_of_nonneg_right h8 (pow_nonneg (Nat.cast_nonneg L) (d - 1))
    rw [hpow]; nlinarith
  have hexp : Real.exp (b * (L : ℝ) ^ d / 4) * Real.exp (b * (L : ℝ) ^ d / 8) *
      Real.exp (K * (L : ℝ) ^ (d - 1)) * Real.exp (-(b * (L : ℝ) ^ d))
      ≤ Real.exp (-(b / 2 * L)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hLd hb.le
    linarith
  have h2 := mul_le_mul_of_nonneg_left hexp
    (show 0 ≤ 4 * Real.exp 1 * K * ((L : ℝ) + 3) by positivity)
  have e : 4 * Real.exp 1 * K * ((L : ℝ) + 3) * Real.exp (-(b / 2 * L))
      = 4 * Real.exp 1 * K *
        (2 / b * ((b / 2 * L) ^ 1 * Real.exp (-(b / 2 * L))) + 3 * Real.exp (-(b / 2 * L))) := by
    field_simp
  simp only [Function.comp_apply]
  rw [← e]
  refine le_trans (le_of_eq ?_) h2
  ring

/-- Union bound over the choices of `k` copies among `s`. -/
lemma many_bound {Ω ι : Type} [Fintype Ω] [DecidableEq ι] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (s : Finset ι) (A : ι → Ω → Prop) (k : ℕ) (hk : 0 < k) (β : ℝ) (hβ : 0 ≤ β)
    (h : ∀ I ⊆ s, I.card = k → (∑ x, if ∀ j ∈ I, A j x then p x else 0) ≤ β ^ k)
    (hb : Real.exp 1 * s.card / k * β ≤ 1 / 2) :
    (∑ x, if k ≤ (s.filter fun j => A j x).card then p x else 0) ≤ (1 / 2) ^ k := by
  have h1 : (∑ x, if k ≤ (s.filter fun j => A j x).card then p x else 0)
      ≤ ∑ I ∈ s.powersetCard k, ∑ x, if ∀ j ∈ I, A j x then p x else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have h0 : ∀ I ∈ s.powersetCard k, 0 ≤ (if ∀ j ∈ I, A j x then p x else 0) := by
      intro I _; split
      · exact hp x
      · exact le_rfl
    split
    case isFalse => exact Finset.sum_nonneg h0
    case isTrue hx =>
      obtain ⟨I, hI, hIk⟩ := Finset.exists_subset_card_eq hx
      refine le_trans ?_ (Finset.single_le_sum h0
        (Finset.mem_powersetCard.2 ⟨hI.trans (Finset.filter_subset _ _), hIk⟩))
      rw [ite_eq_left fun j hj => (Finset.mem_filter.1 (hI hj)).2]
  have h2 : (∑ I ∈ s.powersetCard k, ∑ x, if ∀ j ∈ I, A j x then p x else 0)
      ≤ (s.card.choose k : ℝ) * β ^ k := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (β ^ k) fun I hI => ?_) ?_
    · exact h I (Finset.mem_powersetCard.1 hI).1 (Finset.mem_powersetCard.1 hI).2
    · rw [Finset.card_powersetCard, nsmul_eq_mul]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 : (s.card.choose k : ℝ) ≤ (Real.exp 1 * s.card / k) ^ k := by
    refine (Nat.choose_le_pow_div k s.card).trans ?_
    have hfac := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
    rw [← Real.exp_one_pow, div_le_iff₀ (by positivity)] at hfac
    rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hfac (pow_nonneg (Nat.cast_nonneg (α := ℝ) s.card) k)
    nlinarith
  refine h1.trans (h2.trans ?_)
  refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg hβ k)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb k

/-- The mean number of copies that show the event. -/
lemma mean_copies {Ω ι : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h1 : ∑ x, p x = 1) (s : Finset ι) (A : ι → Ω → Prop) (k : ℕ) (w : ℝ)
    (h : ∀ j ∈ s, w ≤ ∑ x, if A j x then p x else 0) :
    (s.card : ℝ) * w
      ≤ k + s.card * ∑ x, if k ≤ (s.filter fun j => A j x).card then p x else 0 := by
  have h2 : (s.card : ℝ) * w ≤ ∑ x, p x * ((s.filter fun j => A j x).card : ℝ) := by
    have h3 := Finset.card_nsmul_le_sum s _ w h
    rw [nsmul_eq_mul, Finset.sum_comm] at h3
    refine h3.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h4 : (∑ x, p x * ((s.filter fun j => A j x).card : ℝ))
      ≤ ∑ x, (p x * k + s.card * if k ≤ (s.filter fun j => A j x).card then p x else 0) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hc : ((s.filter fun j => A j x).card : ℝ) ≤ s.card := by
      exact_mod_cast Finset.card_filter_le _ _
    split
    case isTrue =>
      have := mul_le_mul_of_nonneg_left hc (hp x)
      have := mul_nonneg (hp x) (Nat.cast_nonneg (α := ℝ) k)
      nlinarith
    case isFalse hn =>
      have hn' : ((s.filter fun j => A j x).card : ℝ) ≤ k := by
        exact_mod_cast (not_le.1 hn).le
      have := mul_le_mul_of_nonneg_left hn' (hp x)
      linarith
  refine h2.trans (h4.trans_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul, ← Finset.mul_sum]

end ArwIncompressibility.UpperLargeAux
