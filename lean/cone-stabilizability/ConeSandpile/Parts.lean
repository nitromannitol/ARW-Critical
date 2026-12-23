/-
Summation by parts against a supersolution.
-/
import ConeSandpile.Root

namespace ConeSandpile

namespace Parts

/-- The truncated test function has finite support. -/
private lemma support_finite {c : ℝ} (hc : 0 < c) : (Function.support (GG c)).Finite := by
  set B : ℤ := ⌈21 / c⌉ + 1 with hB
  refine Set.Finite.subset ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).finite_toSet) fun z hz => ?_
  have hD : |z.1| < z.2 := by
    by_contra h
    exact hz (ite_eq_right h)
  have hG : GG c z = PP z * max (1 / NN z ^ 2 + 20 / NN z ^ 3 - c) 0 := ite_eq_left hD
  have hy : 1 ≤ z.2 := lt_of_le_of_lt (abs_nonneg _) hD
  have hN : (1 : ℝ) ≤ NN z := by
    have h1 : (1 : ℝ) ≤ z.2 := by exact_mod_cast hy
    unfold NN
    nlinarith [sq_nonneg (z.1 : ℝ)]
  have hN0 : 0 < NN z := by linarith
  have hlt : c < 1 / NN z ^ 2 + 20 / NN z ^ 3 := by
    by_contra h
    refine hz ?_
    rw [hG, max_eq_right (by linarith [not_lt.1 h]), mul_zero]
  have h21 : 1 / NN z ^ 2 + 20 / NN z ^ 3 ≤ 21 / NN z := by
    have h2 : 20 / NN z ^ 3 ≤ 20 / NN z :=
      div_le_div_of_nonneg_left (by norm_num) hN0 (le_self_pow₀ hN (by norm_num))
    have h3 : 1 / NN z ^ 2 ≤ 1 / NN z :=
      div_le_div_of_nonneg_left (by norm_num) hN0 (le_self_pow₀ hN (by norm_num))
    have h4 : 1 / NN z + 20 / NN z = 21 / NN z := by ring
    linarith
  have hNc : NN z ≤ 21 / c := by
    have h := hlt.trans_le h21
    rw [lt_div_iff₀ hN0] at h
    rw [le_div_iff₀ hc]
    linarith
  have hNB : NN z ≤ (B : ℝ) := by
    refine hNc.trans ?_
    rw [hB]
    push_cast
    linarith [Int.le_ceil (21 / c)]
  have hsq : z.1 ^ 2 + z.2 ^ 2 ≤ B := by
    have : ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) ≤ (B : ℝ) := by
      push_cast
      exact hNB
    exact_mod_cast this
  have h1 : z.1 ≤ z.1 ^ 2 := Int.le_self_sq _
  have h2 : -z.1 ≤ z.1 ^ 2 := by simpa using Int.le_self_sq (-z.1)
  have h3 : z.2 ≤ z.2 ^ 2 := Int.le_self_sq _
  have h4 := sq_nonneg z.1
  have h5 := sq_nonneg z.2
  refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩ <;> omega

/-- A shift can be moved from one factor to the other. -/
private lemma shift_sum (G u : Site → ℝ) (e : Site) :
    ∑' z, G z * u (z + e) = ∑' z, G (z - e) * u z := by
  rw [← (Equiv.addRight e).tsum_eq fun z => G (z - e) * u z]
  refine tsum_congr fun z => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]

private lemma summable_left {G : Site → ℝ} (hG : (Function.support G).Finite) (u : Site → ℝ) :
    Summable fun z => G z * u z :=
  summable_of_hasFiniteSupport (hG.subset (Function.support_mul_subset_left _ _))

private lemma summable_shift {G : Site → ℝ} (hG : (Function.support G).Finite) (u : Site → ℝ)
    (e : Site) : Summable fun z => G (z - e) * u z := by
  have h : (Function.support fun z => G (z - e)).Finite :=
    hG.preimage (sub_left_injective.injOn)
  exact summable_left h u

private lemma lap_eq (f : Site → ℝ) (z : Site) :
    lap f z = f (z + (1, 0)) + f (z + (-1, 0)) + f (z + (0, 1)) + f (z + (0, -1)) - 4 * f z := by
  have h1 : z + (1, 0) = (z.1 + 1, z.2) := Prod.ext rfl (add_zero _)
  have h2 : z + (-1, 0) = (z.1 - 1, z.2) := Prod.ext (by simp [sub_eq_add_neg]) (add_zero _)
  have h3 : z + (0, 1) = (z.1, z.2 + 1) := Prod.ext (add_zero _) rfl
  have h4 : z + (0, -1) = (z.1, z.2 - 1) := Prod.ext (add_zero _) (by simp [sub_eq_add_neg])
  rw [h1, h2, h3, h4, lap]
  ring

private lemma lap_sub (f : Site → ℝ) (z : Site) :
    lap f z = f (z - (1, 0)) + f (z - (-1, 0)) + f (z - (0, 1)) + f (z - (0, -1)) - 4 * f z := by
  have h : ∀ a b : ℤ, z - (a, b) = z + (-a, -b) := fun a b => by
    rw [sub_eq_add_neg]
    rfl
  simp only [h, neg_neg, neg_zero]
  rw [lap_eq]
  ring

/-- The Laplacian is symmetric when one function has finite support. -/
private lemma parts {G : Site → ℝ} (hG : (Function.support G).Finite) (u : Site → ℝ) :
    Summable (fun z => G z * lap u z) ∧ Summable (fun z => u z * lap G z) ∧
      ∑' z, G z * lap u z = ∑' z, u z * lap G z := by
  have hl : ∀ z, G z * lap u z = G z * u (z + (1, 0)) + G z * u (z + (-1, 0))
      + G z * u (z + (0, 1)) + G z * u (z + (0, -1)) - 4 * (G z * u z) := fun z => by
    rw [lap_eq]
    ring
  have hr : ∀ z, u z * lap G z = G (z - (1, 0)) * u z + G (z - (-1, 0)) * u z
      + G (z - (0, 1)) * u z + G (z - (0, -1)) * u z - 4 * (G z * u z) := fun z => by
    rw [lap_sub]
    ring
  have a : ∀ e : Site, Summable fun z => G z * u (z + e) := fun e =>
    summable_left hG fun z => u (z + e)
  have b := summable_shift hG u
  have c := (summable_left hG u).mul_left 4
  have s1 := ((((a (1, 0)).add (a (-1, 0))).add (a (0, 1))).add (a (0, -1)))
  have s2 := ((((b (1, 0)).add (b (-1, 0))).add (b (0, 1))).add (b (0, -1)))
  refine ⟨(s1.sub c).congr fun z => (hl z).symm, (s2.sub c).congr fun z => (hr z).symm, ?_⟩
  rw [tsum_congr hl, tsum_congr hr, s1.tsum_sub c, s2.tsum_sub c,
    (((a (1, 0)).add (a (-1, 0))).add (a (0, 1))).tsum_add (a (0, -1)),
    ((a (1, 0)).add (a (-1, 0))).tsum_add (a (0, 1)), (a (1, 0)).tsum_add (a (-1, 0)),
    (((b (1, 0)).add (b (-1, 0))).add (b (0, 1))).tsum_add (b (0, -1)),
    ((b (1, 0)).add (b (-1, 0))).tsum_add (b (0, 1)), (b (1, 0)).tsum_add (b (-1, 0)),
    shift_sum, shift_sum, shift_sum, shift_sum]

private lemma GG_nonneg (c : ℝ) (z : Site) : 0 ≤ GG c z := by
  unfold GG
  split_ifs with h
  · refine mul_nonneg ?_ (le_max_right _ _)
    have h1 : |(z.1 : ℝ)| ≤ z.2 := by exact_mod_cast h.le
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at this
    exact sub_nonneg.2 this
  · exact le_rfl

end Parts

open Parts in
theorem partsPiece : PartsPiece := by
  intro hsub s u hu c hc
  have hfin := support_finite hc
  refine ⟨hfin, ?_⟩
  obtain ⟨s1, s2, heq⟩ := parts hfin u
  have h1 : ∑' z, GG c z * (s z - 1) ≤ -∑' z, GG c z * lap u z := by
    rw [← tsum_neg]
    refine (summable_left hfin fun z => s z - 1).tsum_le_tsum (fun z => ?_) s1.neg
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [hu.2 z]) (GG_nonneg c z)
  set w : Site → ℝ := fun z => if z ∈ EE then 4 * (hh z * u z) else 0 with hw
  have hwsum : ∑' z, w z = 4 * ∑ z ∈ EE, hh z * u z := by
    rw [tsum_eq_sum (s := EE) fun z hz => ite_eq_right hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z hz => ite_eq_left hz
  have hws : Summable w :=
    summable_of_ne_finset_zero (s := EE) fun z hz => ite_eq_right hz
  have h2 : -∑' z, u z * lap (GG c) z ≤ ∑' z, w z := by
    rw [← tsum_neg]
    refine s2.neg.tsum_le_tsum (fun z => ?_) hws
    have h3 := mul_le_mul_of_nonneg_left (hsub c hc.le z) (hu.1 z)
    simp only [hw]
    split_ifs with hz
    · rw [ite_eq_left hz] at h3
      nlinarith
    · rw [ite_eq_right hz] at h3
      nlinarith
  rw [heq] at h1
  linarith

end ConeSandpile
