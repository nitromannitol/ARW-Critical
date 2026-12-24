/-
The mean change of the test under the forced jump is bounded below (l.698-708): the identity of
the means is applied to the average of the translates of `phi`, and every translate is estimated.
-/
import Hyperuniformity.ShiftedTest
import ArwStacks.GreenFreeCut

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Classical Matrix

namespace ArwLower

private lemma coords {d L : ℕ} {x : Site d} (hx : x ∈ cube d L) (k : Fin d) :
    1 ≤ x k ∧ x k ≤ (L : ℤ) :=
  ⟨(Finset.mem_Icc.1 hx).1 k, (Finset.mem_Icc.1 hx).2 k⟩

/-- One translate: weights bounded below on the cube and above far from it. -/
private lemma translate_bound {d K L : ℕ} (hd : 3 ≤ d) (hL : 2 ≤ L) {y : Site d}
    (hy : y ∈ cube d L) {V : Finset (Site d)} (hV : box d ((K + 3) * L) ⊆ V) (w v : V → ℝ)
    (hv : ∀ j, 0 ≤ v j)
    (hin : ∀ j : V, (j : Site d) - y ∈ box d (K * L) →
      v j - (walk d V).mulVec v j
        = if (j : Site d) - y ∈ cube d L then ((L : ℝ) ^ 2)⁻¹ else 0)
    (hout : ∀ j : V, (j : Site d) - y ∉ box d (K * L) → v j = 0)
    (hflux : ∑ j ∈ Finset.univ.filter (fun j : V => (j : Site d) - y ∉ box d (K * L)),
      (walk d V).mulVec v j = (L : ℝ) ^ ((d : ℤ) - 2))
    (hsub : cube d L ⊆ box d (K * L))
    {a b : ℝ} (hlow : ∀ j : V, (j : Site d) - y ∈ cube d L → a * ((L : ℝ) ^ (d - 2))⁻¹ ≤ w j)
    (hup : ∀ j : V, (j : Site d) - y ∉ box d (K * L) → w j ≤ b * ((L : ℝ) ^ (d - 2))⁻¹) :
    a - b ≤ ∑ j, w j * (v j - (walk d V).mulVec v j) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hP : ∀ j, 0 ≤ (walk d V).mulVec v j := fun j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (by
      simp only [walk, Matrix.of_apply]
      split <;> positivity) (hv k)
  have hpow : (L : ℝ) ^ d = (L : ℝ) ^ (d - 2) * (L : ℝ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  have hz : (L : ℝ) ^ ((d : ℤ) - 2) = (L : ℝ) ^ (d - 2) := by
    rw [show (d : ℤ) - 2 = ((d - 2 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : V => (j : Site d) - y ∈ box d (K * L)), sub_eq_add_neg]
  refine add_le_add ?_ ?_
  · have h1 : ∀ j ∈ Finset.univ.filter (fun j : V => (j : Site d) - y ∈ box d (K * L)),
        w j * (v j - (walk d V).mulVec v j)
          = if (j : Site d) - y ∈ cube d L then w j * ((L : ℝ) ^ 2)⁻¹ else 0 := by
      intro j hj
      rw [hin j (Finset.mem_filter.1 hj).2, mul_ite, mul_zero]
    have h2 : (Finset.univ.filter fun j : V => (j : Site d) - y ∈ box d (K * L)).filter
        (fun j : V => (j : Site d) - y ∈ cube d L)
          = Finset.univ.filter (fun j : V => (j : Site d) - y ∈ cube d L) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun j _ => and_iff_right_of_imp fun h => hsub h
    rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, h2]
    have h3 := Finset.card_nsmul_le_sum
      (Finset.univ.filter fun j : V => (j : Site d) - y ∈ cube d L)
      (fun j => w j * ((L : ℝ) ^ 2)⁻¹) (a * ((L : ℝ) ^ (d - 2))⁻¹ * ((L : ℝ) ^ 2)⁻¹)
      fun j hj => mul_le_mul_of_nonneg_right (hlow j (Finset.mem_filter.1 hj).2)
        (by positivity)
    rw [card_filter_sub_mem_cube hy hV, nsmul_eq_mul, Nat.cast_pow, hpow] at h3
    refine le_of_eq_of_le ?_ h3
    field_simp
  · have h1 : ∀ j ∈ Finset.univ.filter (fun j : V => (j : Site d) - y ∉ box d (K * L)),
        -(b * ((L : ℝ) ^ (d - 2))⁻¹ * (walk d V).mulVec v j)
          ≤ w j * (v j - (walk d V).mulVec v j) := by
      intro j hj
      have hj' := (Finset.mem_filter.1 hj).2
      rw [hout j hj', zero_sub, mul_neg]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (hup j hj') (hP j))
    refine le_of_eq_of_le ?_ (Finset.sum_le_sum h1)
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hflux, hz]
    field_simp

theorem pR2_holds : pR2 := by
  intro _ _ _ gf me st d _ hd lam hlam
  obtain ⟨c, C, hc, hC, hfree, hle, M, -, hlow⟩ := gf d hd
  have hs : 0 < sleep lam := div_pos hlam (by linarith)
  set c0 : ℝ := sleep lam * c / C with hc0
  have hc0pos : 0 < c0 := div_pos (mul_pos hs hc) hC
  set K : ℕ := max 10 (⌈C / c0 * 2⌉₊ + 2) with hKdef
  have hK10 : 10 ≤ K := le_max_left _ _
  refine ⟨c0, hc0pos, K, hK10, fun L hL => ⟨box d (max M (K + 3) * L), fun V hV i hi => ?_⟩⟩
  have hbox : ∀ n : ℕ, n ≤ max M (K + 3) → box d (n * L) ⊆ V := by
    intro n hn x hx
    refine hV (Fintype.mem_piFinset.2 fun k => ?_)
    have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx k)
    have h2 : n * L ≤ max M (K + 3) * L := Nat.mul_le_mul_right L hn
    rw [Finset.mem_Icc]
    generalize n * L = p at h1 h2
    generalize max M (K + 3) * L = q at h2 ⊢
    omega
  have hVM := hbox M (le_max_left _ _)
  have hVK := hbox (K + 3) (le_max_right _ _)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (10 : ℝ) ≤ K := by exact_mod_cast hK10
    linarith
  have hsub : cube d L ⊆ box d (K * L) := by
    intro x hx
    have hLK : L ≤ K * L := Nat.le_mul_of_pos_left L (by omega)
    refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
    have h1 := coords hx k
    generalize K * L = p at hLK ⊢
    omega
  have hcube : ∀ x ∈ cube d L, supNorm x ≤ L := by
    intro x hx
    refine (GreenFreeCut.supNorm_le_iff _ _).2 fun k => ?_
    have h1 := coords hx k
    omega
  have hz : (L : ℝ) ^ ((2 : ℤ) - d) = ((L : ℝ) ^ (d - 2))⁻¹ :=
    GreenFreeCut.zpow_two_sub (by omega) _
  have hP : (gridSys d V lam hlam).net.P = walk d V := GridNetWalk_holds d V
  have hG : (gridSys d V lam hlam).net.green = greenMat d V := by
    unfold Net.green greenMat
    rw [hP]
    congr!
  set w : V → ℝ := fun j =>
    ∫ ω, ((gridSys d V lam hlam).W i j ω : ℝ) ∂(gridSys d V lam hlam).law with hw
  set v : Site d → V → ℝ := fun y j => phi d K L ((j : Site d) - y) with hv
  have hid : ∫ ω, fV d K L V (bits0 ω) - fV d K L V (gridForced d V i ω) ∂gridLaw d V lam
      = ∑ j : V, w j * (testWeight d K L j - ∑ k, walk d V j k * testWeight d K L k) := by
    rw [← hP]
    exact (me (gridSys d V lam hlam)).2 i fun j : V => testWeight d K L (j : Site d)
  have hsplit : ∀ j : V, testWeight d K L j - ∑ k, walk d V j k * testWeight d K L k
      = (∑ y ∈ cube d L, (v y j - (walk d V).mulVec (v y) j)) / (L : ℝ) ^ d := by
    intro j
    unfold testWeight
    rw [Finset.sum_sub_distrib, sub_div]
    congr 1
    simp only [Matrix.mulVec, dotProduct, mul_div_assoc', Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm]
  have htot : ∑ j : V, w j * (testWeight d K L j - ∑ k, walk d V j k * testWeight d K L k)
      = (∑ y ∈ cube d L, ∑ j, w j * (v y j - (walk d V).mulVec (v y) j)) / (L : ℝ) ^ d := by
    simp only [hsplit, mul_div_assoc', Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm]
  have hy : ∀ y ∈ cube d L, c0 / 2 ≤ ∑ j, w j * (v y j - (walk d V).mulVec (v y) j) := by
    intro y hy
    obtain ⟨⟨_, hphi⟩, htest⟩ := st d hd K hK10
    obtain ⟨hin, hout, hflux⟩ := htest L hL y hy V hVK
    have hfar : C * (((K : ℝ) - 1) ^ (d - 2))⁻¹ ≤ c0 / 2 := by
      have h1 : C / c0 * 2 ≤ (K : ℝ) - 1 := by
        have h2 : (⌈C / c0 * 2⌉₊ + 2 : ℝ) ≤ K := by exact_mod_cast le_max_right 10 _
        have h3 := Nat.le_ceil (C / c0 * 2)
        linarith
      have h4 : (K : ℝ) - 1 ≤ ((K : ℝ) - 1) ^ (d - 2) := by
        refine le_self_pow₀ ?_ (by omega)
        have : (10 : ℝ) ≤ K := by exact_mod_cast hK10
        linarith
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h5 : C / c0 * 2 * (c0 / 2) = C := by field_simp
      have h6 := mul_le_mul_of_nonneg_left (h1.trans h4) (half_pos hc0pos).le
      linarith
    have h := translate_bound hd hL hy hVK w (v y) (fun j => (hphi L hL _).1) hin hout hflux
      hsub (a := c0) (b := C * (((K : ℝ) - 1) ^ (d - 2))⁻¹) ?_ ?_
    · linarith
    · intro j hj
      have h5i : supNorm (i : Site d) ≤ 5 * L := (hcube _ hi).trans (by omega)
      have h5j : supNorm (j : Site d) ≤ 5 * L := by
        have h1 := GreenFreeCut.supNorm_add_le ((j : Site d) - y) y
        rw [sub_add_cancel] at h1
        have h2 := hcube _ hj
        have h3 := hcube _ hy
        omega
      have hGij := hlow L hL V hVM i j h5i h5j
      have hGii := hlow L hL V hVM i i h5i h5i
      have hGup : greenAt d V i i ≤ C := by
        have h1 := (hle V i i).trans (hfree (i : Site d) i).2
        have h0 : supNorm ((i : Site d) - (i : Site d)) = 0 := by
          rw [sub_self]
          exact Nat.le_zero.1 ((GreenFreeCut.supNorm_le_iff _ _).2 fun k => by simp)
        rwa [h0, Nat.cast_zero, add_zero, one_zpow, mul_one] at h1
      have hval : ∀ a b : V, greenMat d V a b = greenAt d V a b := by
        intro a b
        have hab : (a : Site d) ∈ V ∧ (b : Site d) ∈ V := ⟨a.2, b.2⟩
        unfold greenAt
        rw [dite_eq_left hab]
      have hb := (((me (gridSys d V lam hlam)).1 i j).2).1
      rw [hG] at hb
      change sleep lam / greenMat d V i i * greenMat d V i j ≤ w j at hb
      rw [hval, hval] at hb
      refine le_trans ?_ hb
      rw [hz] at hGij hGii
      have hpos : 0 < greenAt d V i i := lt_of_lt_of_le (by positivity) hGii
      have h1 : sleep lam / C ≤ sleep lam / greenAt d V i i :=
        div_le_div_of_nonneg_left hs.le hpos hGup
      have h2 := mul_le_mul h1 hGij (by positivity) (div_nonneg hs.le hpos.le)
      refine le_of_eq_of_le ?_ h2
      rw [hc0]
      ring
    · intro j hj
      have hdist : ((K : ℝ) - 1) * L ≤ 1 + (supNorm ((i : Site d) - (j : Site d)) : ℝ) := by
        have h1 := GreenFreeCut.lt_of_not_mem_box hj
        have h2 := GreenFreeCut.supNorm_sub_le ((i : Site d) - y) ((i : Site d) - (j : Site d))
        rw [sub_sub_sub_cancel_left] at h2
        have h3 : supNorm ((i : Site d) - y) ≤ L := by
          refine (GreenFreeCut.supNorm_le_iff _ _).2 fun k => ?_
          have a1 := coords hi k
          have a3 := coords hy k
          simp only [Pi.sub_apply]
          omega
        have h4 : K * L < L + supNorm ((i : Site d) - (j : Site d)) := by omega
        have h5 : (K : ℝ) * L < L + supNorm ((i : Site d) - (j : Site d)) := by exact_mod_cast h4
        nlinarith
      have hb := (((me (gridSys d V lam hlam)).1 i j).2).2
      rw [hG] at hb
      change w j ≤ greenMat d V i j at hb
      have hab : (i : Site d) ∈ V ∧ (j : Site d) ∈ V := ⟨i.2, j.2⟩
      have hval : greenMat d V i j = greenAt d V i j := by
        unfold greenAt
        rw [dite_eq_left hab]
      rw [hval] at hb
      refine hb.trans (((hle V i j).trans (hfree (i : Site d) j).2).trans ?_)
      rw [GreenFreeCut.zpow_two_sub (by omega : 2 ≤ d), mul_assoc, ← mul_inv, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hdist _)) hC.le
  rw [hid, htot, le_div_iff₀ (by positivity)]
  have hcard : (cube d L).card = L ^ d := by
    unfold cube
    rw [Pi.card_Icc]
    simp
  have h := Finset.card_nsmul_le_sum _ _ _ hy
  rw [hcard, nsmul_eq_mul, Nat.cast_pow, mul_comm] at h
  exact h

end ArwLower
