import StoredChipsThreshold.KilledWalkGreenBounds
import StoredChipsThreshold.ShiftedMeans
import ArwPoint.FreeLine
import ArwPoint.PieceKilledLine
import ArwPoint.LineSurvival
import ArwPoint.ProductGreen
import ArwPoint.PieceGradGreen

/-!
`PotentialOfSmallMeans`: on `Q_L(x)` a bounded function whose means over small cubes are at most `ε`
has a potential of at most `err ε L * L^2`. The paper argues by compactness; here the potential is
compared with its mean over the shifts of a small cube. The only input is that the Green function
changes by `O(L)` under a unit step, summed over all sites, for every starting site and in every
dimension.
-/

open Filter
open scoped Topology ENNReal
open ArwMonotonicity ArwDensity ArwStacks ArwPoint
open StoredChips (centred)

namespace HeightStacks.Threshold

variable {d : ℕ}

private lemma card_nbhd_shift_cube (z : Site d) (n : ℕ) :
    (nbhd (ArwDensity.shift d z (cube d n))).card ≤ (n + 2) ^ d := by
  have hsub : nbhd (ArwDensity.shift d z (cube d n))
      ⊆ ArwDensity.shift d (z - fun _ => 1) (cube d (n + 2)) := by
    have hmem : ∀ (z : Site d) (n : ℕ) (y : Site d), y ∈ ArwDensity.shift d z (cube d n) ↔
        ∀ i, z i ≤ y i ∧ y i < z i + n := fun z n y => by
      simp only [ArwDensity.shift, cube, Finset.mem_map_equiv, Fintype.mem_piFinset,
        Finset.mem_Ico, Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply]
      exact forall_congr' fun i => by omega
    intro y hy
    rw [hmem]
    intro i
    rw [Pi.sub_apply]
    rcases Finset.mem_union.1 hy with hy | hy
    · have := (hmem _ _ _).1 hy i
      push_cast
      omega
    · obtain ⟨w, hw, hy⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hy
      have := (hmem _ _ _).1 hw i
      push_cast
      by_cases hi : i = p.1
      · subst hi
        simp only [nbr, Function.update_self]
        split_ifs <;> omega
      · simp only [nbr, Function.update_of_ne hi]
        omega
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  simp only [ArwDensity.shift, Finset.card_map, cube, Fintype.card_piFinset, Int.card_Ico, sub_zero,
    Int.toNat_natCast, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The gradient of the Green function of a cube of side `n`, summed over all sites and directions,
is at most `K n`: Hölder's inequality from the bound with the exponent `2d / (2d - 1)`. -/
private lemma gradGreen_sum_le [NeZero d] : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ z : Site d,
    ∀ x ∈ ArwDensity.shift d z (cube d n),
      ∑ y ∈ nbhd (ArwDensity.shift d z (cube d n)), ∑ e : Fin d × Bool,
        |greenAt d (ArwDensity.shift d z (cube d n)) x (nbr y e)
          - greenAt d (ArwDensity.shift d z (cube d n)) x y| ≤ K * n := by
  obtain ⟨Cg, hCg, hG⟩ := PieceGradGreen_holds (PieceKilledLine_holds FreeLine_holds)
    LineSurvival_holds ProductGreen_holds d NeZero.one_le
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 NeZero.one_le
  set q : ℝ := 2 * d with hq
  set p : ℝ := 2 * d / (2 * d - 1) with hp
  have hq0 : 0 < q := by positivity
  have hpq : p.HolderConjugate q := by
    have h1 : (0 : ℝ) < 2 * d - 1 := by linarith
    refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
    · rw [hp, lt_div_iff₀ h1]
      linarith
    · rw [hp, hq, inv_div, inv_eq_one_div, ← add_div, sub_add_cancel, div_self hq0.ne']
  refine ⟨Cg * (3 ^ d * q) ^ q⁻¹, by positivity, fun n hn z x hx => ?_⟩
  set Q := ArwDensity.shift d z (cube d n) with hQ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := Real.inner_le_Lp_mul_Lq_of_nonneg (nbhd Q ×ˢ (Finset.univ : Finset (Fin d × Bool))) hpq
    (f := fun i => |greenAt d Q x (nbr i.1 i.2) - greenAt d Q x i.1|) (g := fun _ => 1)
    (fun i _ => abs_nonneg _) (fun i _ => zero_le_one)
  have h3 : (∑ i ∈ nbhd Q ×ˢ (Finset.univ : Finset (Fin d × Bool)),
      |greenAt d Q x (nbr i.1 i.2) - greenAt d Q x i.1| ^ p) ^ (1 / p)
      ≤ Cg * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [one_div, Finset.sum_product]
    exact hG n hn z x hx
  have h4 : (∑ _i ∈ nbhd Q ×ˢ (Finset.univ : Finset (Fin d × Bool)), (1 : ℝ) ^ q) ^ (1 / q)
      ≤ (3 ^ d * q) ^ q⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h5 : ((n : ℝ) ^ d) ^ q⁻¹ = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, hq]
      congr 1
      have : (d : ℝ) ≠ 0 := by positivity
      field_simp
    have h6 : ((nbhd Q).card : ℝ) ≤ 3 ^ d * (n : ℝ) ^ d := by
      rw [← mul_pow]
      refine le_trans (by exact_mod_cast card_nbhd_shift_cube z n : _ ≤ ((n : ℝ) + 2) ^ d) ?_
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      gcongr
      linarith
    rw [← h5, ← Real.mul_rpow (by positivity) (by positivity), one_div]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    simp only [Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    rw [hq]
    nlinarith [mul_le_mul_of_nonneg_right h6 hq0.le]
  simp only [mul_one] at h2
  rw [Finset.sum_product] at h2
  refine h2.trans ((mul_le_mul h3 h4 (by positivity) (by positivity)).trans (le_of_eq ?_))
  have h7 : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = n := by
    rw [← Real.rpow_add hn0]
    norm_num
  linear_combination (Cg * (3 ^ d * q) ^ q⁻¹) * h7

/-- The variation of the Green function under the unit steps. -/
private lemma shiftVar_green_le {Q : Finset (Site d)} (x : Site d) :
    ∑ k, shiftVar (greenAt d Q x) (Pi.single k 1)
      ≤ ENNReal.ofReal (∑ y ∈ nbhd Q, ∑ e : Fin d × Bool,
          |greenAt d Q x (nbr y e) - greenAt d Q x y|) := by
  have hQ : ∀ y ∉ Q, greenAt d Q x y = 0 := fun y hy => dite_eq_right fun h => hy h.2
  have hstep : ∀ (y : Site d) (k : Fin d), y - Pi.single k 1 = nbr y (k, false) := fun y k => by
    funext i
    by_cases hi : i = k
    · subst hi
      simp [nbr, sub_eq_add_neg]
    · simp [nbr, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  have hback : ∀ (y : Site d) (k : Fin d), nbr (nbr y (k, false)) (k, true) = y := fun y k => by
    funext i
    by_cases hi : i = k
    · subst hi
      simp [nbr]
    · simp [nbr, Function.update_of_ne hi]
  have hone : ∀ k, shiftVar (greenAt d Q x) (Pi.single k 1)
      = ENNReal.ofReal (∑ y ∈ nbhd Q, |greenAt d Q x (nbr y (k, false)) - greenAt d Q x y|) := by
    intro k
    rw [shiftVar, tsum_eq_sum (s := nbhd Q), ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [hstep, abs_sub_comm]
      exact Real.enorm_eq_ofReal_abs _
    · intro y hy
      have h1 : y ∉ Q := fun h => hy (Finset.mem_union_left _ h)
      have h2 : nbr y (k, false) ∉ Q := fun h => hy (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨_, h, Finset.mem_image.2 ⟨(k, true), Finset.mem_univ _, hback y k⟩⟩))
      rw [hstep, hQ y h1, hQ _ h2, sub_zero, enorm_zero]
  rw [Finset.sum_congr rfl fun k _ => hone k,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
    Finset.sum_comm]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun y _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Fintype.sum_bool]
  exact le_add_of_nonneg_left (abs_nonneg _)

/-- The small side is small against `L`. -/
private lemma tendsto_side_div [NeZero d] :
    Tendsto (fun L : ℕ => (side d L : ℝ) / L) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (Eventually.of_forall fun L => by positivity)
    ((eventually_ge_atTop 1).mono fun L hL => ?_) h
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 NeZero.one_le
  rw [Function.comp_apply, div_le_iff₀ hL0]
  calc (side d L : ℝ) ≤ (L : ℝ) ^ (1 / (2 * (d : ℝ))) := Nat.floor_le (by positivity)
    _ ≤ (L : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (one_div_le_one_div_of_le two_pos (by linarith))
    _ = (L : ℝ) ^ (-(1 / 2 : ℝ)) * L := by
        conv_rhs => rw [← Real.rpow_one (L : ℝ), ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
        norm_num

/-- `PotentialOfSmallMeans`, from `KilledWalkGreenBounds`. -/
theorem potentialOfSmallMeans_holds : KilledWalkGreenBounds → PotentialOfSmallMeans := by
  intro killedWalkGreenBounds d _ C
  obtain ⟨⟨CG, hCG, hpot⟩, -, -⟩ := killedWalkGreenBounds d
  obtain ⟨K, hK, hgrad⟩ := gradGreen_sum_le (d := d)
  refine ⟨fun ε L => 4 * CG * ε + 4 * |C| * K * ((side d L : ℝ) / L), ?_, ?_⟩
  · have h1 : Tendsto (fun q : ℝ × ℕ => q.1) (𝓝[≥] 0 ×ˢ atTop) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have h2 : Tendsto (fun q : ℝ × ℕ => (side d q.2 : ℝ) / q.2) (𝓝[≥] 0 ×ˢ atTop) (𝓝 0) :=
      tendsto_side_div.comp tendsto_snd
    simpa using (h1.const_mul (4 * CG)).add (h2.const_mul (4 * |C| * K))
  intro ε L hε hL x f hC hf y hy
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hm : 1 ≤ side d L := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hL) (by positivity))
  have hQ := centred_eq_shift x hL
  set Q := centred x L with hQdef
  have hn : 1 ≤ 2 * L - 1 := by omega
  have hn2 : ((2 * L - 1 : ℕ) : ℝ) ≤ 2 * L := by exact_mod_cast Nat.sub_le (2 * L) 1
  have hG := hpot _ hn _ Q hQ.le
  have hsum : ∑ j ∈ Q, greenAt d Q y j ≤ 4 * CG * (L : ℝ) ^ 2 := by
    have h1 : gpot Q 1 y = ∑ j ∈ Q, greenAt d Q y j := by
      rw [gpot_eq_sum Q 1 hy]
      exact Finset.sum_congr rfl fun j _ => mul_one _
    rw [← h1]
    refine (hG.1 y).2.trans ?_
    calc CG * ((2 * L - 1 : ℕ) : ℝ) ^ 2 ≤ CG * (2 * L) ^ 2 := by gcongr
      _ = _ := by ring
  have hvar : ∑ k, shiftVar (greenAt d Q y) (Pi.single k 1) ≤ ENNReal.ofReal (2 * K * L) := by
    refine (shiftVar_green_le y).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := hgrad _ hn _ y (hQ ▸ hy)
    rw [← hQ] at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hn2 hK.le])
  have hconv : ∀ i ∈ Q, ∀ v ∈ cube d (side d L), v + i ∉ Q →
      i + (fun _ => (side d L : ℤ) - 1) ∉ Q := by
    intro i hi v hv hvi h
    refine hvi (Fintype.mem_piFinset.2 fun k => ?_)
    have h1 := Finset.mem_Ioo.1 (Fintype.mem_piFinset.1 hi k)
    have h2 := Finset.mem_Ioo.1 (Fintype.mem_piFinset.1 h k)
    have h3 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hv k)
    simp only [Pi.add_apply] at h2
    rw [Finset.mem_Ioo, Pi.add_apply]
    omega
  have hmain := sum_mul_le_of_means hm (abs_nonneg C) hε (by positivity : (0 : ℝ) ≤ 2 * K * L)
    (fun j => (hG.2 y j).1) (fun j hj => dite_eq_right fun h => hj h.2) hvar hconv
    (fun j hj => (hC j hj).trans (le_abs_self C)) hf
  rw [gpot_eq_sum Q f hy]
  refine hmain.trans ((add_le_add (mul_le_mul_of_nonneg_left hsum hε) le_rfl).trans (le_of_eq ?_))
  field_simp
  ring

end HeightStacks.Threshold
