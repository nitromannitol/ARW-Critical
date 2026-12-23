/-
The mean potential of a centred configuration on the cube is bounded by its low sine coefficients
and a remainder `1 / K ^ 2`.
-/
import Incompressibility.Pieces
import ArwStacks.Restriction

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d : ℕ}

private lemma walk_transpose (V : Finset (Site d)) : (walk d V)ᵀ = walk d V := by
  ext i j
  have h : Adj (j : Site d) (i : Site d) ↔ Adj (i : Site d) (j : Site d) := by
    unfold Adj
    rw [Finset.sum_congr rfl fun k _ =>
      show ((j : Site d) k - (i : Site d) k).natAbs = ((i : Site d) k - (j : Site d) k).natAbs by
        omega]
  simp only [Matrix.transpose_apply, walk, Matrix.of_apply, h]

private lemma pairing [NeZero d] (V : Finset (Site d)) (v s : V → ℝ) (l : ℝ)
    (hs : walk d V *ᵥ s = l • s) :
    ∑ z, v z * s z = (1 - l) * ∑ z, pot d V v z * s z := by
  set u := pot d V v with hu
  have hv : v = u - walk d V *ᵥ u := funext fun i => (Restrict.pot_eq V v i).symm
  have h1 : (walk d V *ᵥ u) ⬝ᵥ s = l * (u ⬝ᵥ s) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, walk_transpose, hs,
      smul_dotProduct, smul_eq_mul, dotProduct_comm]
  change v ⬝ᵥ s = (1 - l) * (u ⬝ᵥ s)
  rw [hv, sub_dotProduct, h1]
  ring

private lemma sq_le_of_gap (a b l A : ℝ) (hab : a = (1 - l) * b) (hA : 0 < A)
    (hl : 1 / A ≤ 1 - l) : b ^ 2 ≤ A ^ 2 * a ^ 2 := by
  have h1 : 1 ≤ A * (1 - l) := by
    have := (div_le_iff₀ hA).1 hl
    linarith
  have h2 : b ^ 2 ≤ (A * (1 - l)) ^ 2 * b ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1)
  rw [hab]
  linarith [h2, show (A * (1 - l)) ^ 2 * b ^ 2 = A ^ 2 * ((1 - l) * b) ^ 2 by ring]

/-- The gap, when the squares of the frequencies sum to at least `M`. -/
private lemma gap_of (r : ℕ) (hd : 1 ≤ d) (k : Fin d → ℕ) (M : ℝ)
    (hk : M ≤ ∑ i, (k i : ℝ) ^ 2)
    (h : 2 * (∑ i, (k i : ℝ) ^ 2) / ((d : ℝ) * ((r : ℝ) + 1) ^ 2) ≤ 1 - lev r k) :
    1 / ((d : ℝ) * ((r : ℝ) + 1) ^ 2 / 2 / M) ≤ 1 - lev r k := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine le_trans ?_ h
  rw [div_div, one_div_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk zero_le_two) (by positivity)

private lemma sum_sq_pot (hb : SineBasis) (he : SineEigen) (r K : ℕ) (hd : 1 ≤ d) (hK : 1 ≤ K)
    (v : cube d r → ℝ) :
    ∑ z, pot d (cube d r) v z ^ 2 ≤ ((d : ℝ) * ((r : ℝ) + 1) ^ 2 / 2) ^ 2
      * ((2 / ((r : ℝ) + 1)) ^ d * ∑ k ∈ freqs d (min K r), (∑ z, v z * sine r k z) ^ 2
        + (∑ z, v z ^ 2) / (K : ℝ) ^ 4) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set A : ℝ := (d : ℝ) * ((r : ℝ) + 1) ^ 2 / 2 with hA
  have hA0 : 0 < A := by positivity
  set w : (Fin d → ℕ) → ℝ := fun k => ∑ z, v z * sine r k z with hw
  have hsub : freqs d (min K r) ⊆ freqs d r :=
    Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc_right (min_le_right _ _)
  have hpair : ∀ k ∈ freqs d r,
      w k = (1 - lev r k) * ∑ z, pot d (cube d r) v z * sine r k z := fun k hk =>
    pairing _ v (sine r k) (lev r k) (he d r hd k hk).1
  have hlow : ∀ k ∈ freqs d (min K r),
      (∑ z, pot d (cube d r) v z * sine r k z) ^ 2 ≤ A ^ 2 * w k ^ 2 := by
    intro k hk
    have hk' := hsub hk
    refine sq_le_of_gap _ _ _ A (hpair k hk') hA0 ?_
    have hsum : (1 : ℝ) ≤ ∑ i, (k i : ℝ) ^ 2 := by
      have h0 : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ)) h0)
      have := (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk' ⟨0, by omega⟩)).1
      exact one_le_pow₀ (by exact_mod_cast this)
    have := gap_of r hd k 1 hsum (he d r hd k hk').2
    rwa [div_one] at this
  have hhigh : ∀ k ∈ freqs d r \ freqs d (min K r),
      (∑ z, pot d (cube d r) v z * sine r k z) ^ 2 ≤ (A / (K : ℝ) ^ 2) ^ 2 * w k ^ 2 := by
    intro k hk
    obtain ⟨hk', hkn⟩ := Finset.mem_sdiff.1 hk
    refine sq_le_of_gap _ _ _ _ (hpair k hk') (by positivity) ?_
    obtain ⟨i, hi⟩ : ∃ i, K ≤ k i := by
      by_contra h
      push Not at h
      refine hkn (Fintype.mem_piFinset.2 fun i => ?_)
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk' i)
      exact Finset.mem_Icc.2 ⟨this.1, le_min (h i).le this.2⟩
    have hsum : (K : ℝ) ^ 2 ≤ ∑ i, (k i : ℝ) ^ 2 := by
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ))
        (Finset.mem_univ i))
      exact pow_le_pow_left₀ hK0.le (by exact_mod_cast hi) 2
    exact gap_of r hd k _ hsum (he d r hd k hk').2
  have hall : (2 / ((r : ℝ) + 1)) ^ d * ∑ k ∈ freqs d r, w k ^ 2 = ∑ z, v z ^ 2 :=
    ((hb d r).2 v).symm
  have hhi : ∑ k ∈ freqs d r \ freqs d (min K r), w k ^ 2 ≤ ∑ k ∈ freqs d r, w k ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
  rw [(hb d r).2 (pot d (cube d r) v), ← Finset.sum_sdiff hsub]
  have h1 := Finset.sum_le_sum hhigh
  have h2 := Finset.sum_le_sum hlow
  rw [← Finset.mul_sum] at h1 h2
  have h3 := add_le_add (h1.trans (mul_le_mul_of_nonneg_left hhi (sq_nonneg _))) h2
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  rw [← hall]
  ring

theorem PotBound_holds : SineBasis → SineEigen → PotBound := by
  intro hb he d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨2 * (d : ℝ) * 2 ^ d, by positivity, fun r K hr hK ρ hρ x => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set v : cube d r → ℝ := fun y => bitReal (x y) - ρ with hv
  set S := ∑ k ∈ freqs d (min K r), |modeCoef d r ρ k x| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcard : Fintype.card (cube d r) = r ^ d := by
    rw [Fintype.card_coe]
    simp [cube, Fintype.card_piFinset]
  have hcoef : ∀ k, ∑ z, v z * sine r k z = (r : ℝ) ^ d * modeCoef d r ρ k x := by
    intro k
    have h : modeCoef d r ρ k x = (∑ z, v z * sine r k z) / (r : ℝ) ^ d := rfl
    have h0 : (r : ℝ) ^ d ≠ 0 := by positivity
    rw [h, mul_div_cancel₀ _ h0]
  have hlow : ∑ k ∈ freqs d (min K r), (∑ z, v z * sine r k z) ^ 2
      ≤ ((r : ℝ) ^ d) ^ 2 * S ^ 2 := by
    simp only [hcoef, mul_pow, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := freqs d (min K r))
      (f := fun k => |modeCoef d r ρ k x|) fun _ _ => abs_nonneg _
    simpa only [sq_abs] using h
  have hv2 : ∑ z, v z ^ 2 ≤ (r : ℝ) ^ d := by
    have h1 : ∀ z, v z ^ 2 ≤ 1 := by
      intro z
      rw [sq_le_one_iff_abs_le_one, abs_le, hv]
      have h0 := hρ.1
      have h2 := hρ.2
      simp only [bitReal]
      split_ifs <;> constructor <;> linarith
    refine (Finset.sum_le_sum fun z _ => h1 z).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hcs : (∑ z, |pot d (cube d r) v z|) ^ 2 ≤ (r : ℝ) ^ d * ∑ z, pot d (cube d r) v z ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (cube d r)))
      (f := fun z => |pot d (cube d r) v z|)
    simpa only [sq_abs, Finset.card_univ, hcard, Nat.cast_pow] using h
  set A : ℝ := (d : ℝ) * ((r : ℝ) + 1) ^ 2 / 2 with hA
  set b : ℝ := (2 / ((r : ℝ) + 1)) ^ d with hbdef
  have hA2 : A ≤ 2 * d * (r : ℝ) ^ 2 := by
    have h : ((r : ℝ) + 1) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have := mul_le_mul_of_nonneg_left h hd0.le
    rw [hA]
    linarith [this, show (d : ℝ) * (2 * r) ^ 2 = 4 * d * (r : ℝ) ^ 2 by ring]
  have hbr : b * (r : ℝ) ^ d ≤ 2 ^ d := by
    rw [hbdef, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
  have hsum : ∑ z, pot d (cube d r) v z ^ 2
      ≤ A ^ 2 * (b * (((r : ℝ) ^ d) ^ 2 * S ^ 2) + (r : ℝ) ^ d / (K : ℝ) ^ 4) := by
    refine (sum_sq_pot hb he r K hd hK v).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact add_le_add (mul_le_mul_of_nonneg_left hlow (by positivity))
      (div_le_div_of_nonneg_right hv2 (by positivity))
  have hsq : (∑ z, |pot d (cube d r) v z|) ^ 2
      ≤ (2 * (d : ℝ) * 2 ^ d * (r : ℝ) ^ (d + 2) * (S + 1 / (K : ℝ) ^ 2)) ^ 2 := by
    set R : ℝ := (r : ℝ) ^ d with hR
    have hR0 : 0 ≤ R := by positivity
    have h1 : R * (b * (R ^ 2 * S ^ 2) + R / (K : ℝ) ^ 4)
        ≤ R ^ 2 * (2 ^ d * (S ^ 2 + (1 / (K : ℝ) ^ 2) ^ 2)) := by
      have h3 := mul_le_mul_of_nonneg_right hbr (by positivity : 0 ≤ R ^ 2 * S ^ 2)
      have h4 := mul_le_mul_of_nonneg_right h2d
        (by positivity : 0 ≤ R ^ 2 * (1 / (K : ℝ) ^ 2) ^ 2)
      have h5 : R * (R / (K : ℝ) ^ 4) = R ^ 2 * (1 / (K : ℝ) ^ 2) ^ 2 := by ring
      rw [mul_add, h5]
      linarith [h3, h4, show R * (b * (R ^ 2 * S ^ 2)) = b * R * (R ^ 2 * S ^ 2) by ring]
    have h6 : S ^ 2 + (1 / (K : ℝ) ^ 2) ^ 2 ≤ (S + 1 / (K : ℝ) ^ 2) ^ 2 := by
      have : 0 ≤ S * (1 / (K : ℝ) ^ 2) := by positivity
      linarith [this, show (S + 1 / (K : ℝ) ^ 2) ^ 2
        = S ^ 2 + (1 / (K : ℝ) ^ 2) ^ 2 + 2 * (S * (1 / (K : ℝ) ^ 2)) by ring]
    have h7 : (2 : ℝ) ^ d ≤ (2 ^ d) ^ 2 := le_self_pow₀ h2d two_ne_zero
    calc (∑ z, |pot d (cube d r) v z|) ^ 2
        ≤ R * (A ^ 2 * (b * (R ^ 2 * S ^ 2) + R / (K : ℝ) ^ 4)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum hR0)
      _ = A ^ 2 * (R * (b * (R ^ 2 * S ^ 2) + R / (K : ℝ) ^ 4)) := by ring
      _ ≤ (2 * d * (r : ℝ) ^ 2) ^ 2 * (R ^ 2 * ((2 ^ d) ^ 2 * (S + 1 / (K : ℝ) ^ 2) ^ 2)) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hA2 2) (h1.trans ?_)
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul h7 h6 (by positivity) (by positivity))
            (sq_nonneg _)
      _ = _ := by
          rw [hR, pow_add]
          ring
  have hfin := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  change (∑ z, |pot d (cube d r) v z|) / (r : ℝ) ^ (d + 2) ≤ _
  rw [div_le_iff₀ (by positivity)]
  exact hfin.trans (le_of_eq (by ring))

end ArwIncompressibility
