/-
The potential of the divergence of the direction discrepancies: summation by parts, the fact that the
discrepancies at one site add to zero, and Hölder's inequality.
-/
import ArwPoint.PiecesA

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwPoint

variable (d : ℕ)

lemma dirBound_nbr_nbr (x : Site d) (i : Fin d) (b : Bool) :
    nbr (nbr x (i, b)) (i, !b) = x := by
  funext j
  by_cases h : j = i
  · subst h
    cases b <;> simp [nbr]
  · simp [nbr, h]

private lemma sum_disc (hd : 0 < d) (a : Site d → ℕ → Fin d × Bool) (y : Site d) (l : ℕ) :
    ∑ e : Fin d × Bool, disc a y e l = 0 := by
  have h : ∑ e : Fin d × Bool, ((Finset.range l).filter fun k => a y k = e).card = l := by
    rw [← Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _, Finset.card_range]
  have h' : ∑ e : Fin d × Bool, (((Finset.range l).filter fun k => a y k = e).card : ℝ) = l := by
    exact_mod_cast h
  simp only [disc, Finset.sum_sub_distrib, h', Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  push_cast
  field_simp
  ring

private lemma abs_disc_le (a : Site d → ℕ → Fin d × Bool) (M : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (y : Site d) (e : Fin d × Bool) (l : ℕ) (hl : (l : ℝ) ≤ M * (R : ℝ) ^ 2) :
    |disc a y e l| ≤ R * phiDir a M R y := by
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hl' : l < ⌊M * (R : ℝ) ^ 2⌋₊ + 1 := Nat.lt_succ_of_le (Nat.le_floor hl)
  rw [phiDir, mul_div_cancel₀ _ hR0]
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove e)
  exact le_ciSup (f := fun k : Fin (⌊M * (R : ℝ) ^ 2⌋₊ + 1) => |disc a y e k|)
    (Set.finite_range _).bddAbove ⟨l, hl'⟩

private lemma mem_nbhd_of_nbr (Q : Finset (Site d)) (w : Site d) (hw : w ∈ Q)
    (p : Fin d × Bool) : nbr w p ∈ nbhd Q :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨w, hw, Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩⟩)

/-- The change of variable `w = y + e`, for a weight which vanishes off `Q`. -/
lemma dirBound_sum_shift (Q : Finset (Site d)) (ψ F : Site d → ℝ) (hψ : ∀ w ∉ Q, ψ w = 0)
    (e : Fin d × Bool) :
    ∑ w ∈ Q, ψ w * F (nbr w (e.1, !e.2)) = ∑ y ∈ nbhd Q, ψ (nbr y e) * F y := by
  have h1 : ∀ w : Site d, nbr (nbr w (e.1, !e.2)) e = w := by
    intro w
    have h := dirBound_nbr_nbr d w e.1 (!e.2)
    rwa [Bool.not_not] at h
  have hinj : Set.InjOn (fun w => nbr w (e.1, !e.2)) Q := by
    intro w _ w' _ h
    have := congrArg (fun z => nbr z e) h
    simpa only [h1] using this
  have h2 : ∑ y ∈ Q.image (fun w => nbr w (e.1, !e.2)), ψ (nbr y e) * F y
      = ∑ w ∈ Q, ψ w * F (nbr w (e.1, !e.2)) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun w _ => by rw [h1]
  rw [← h2]
  refine Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    exact mem_nbhd_of_nbr d Q w hw _
  · rw [hψ _ fun h => hy (Finset.mem_image.2 ⟨_, h, dirBound_nbr_nbr d y e.1 e.2⟩), zero_mul]

private lemma nbhd_subset_nbox (Q : Finset (Site d)) (N : ℕ) (hQ : Q ⊆ nbox (0 : Site d) N) :
    nbhd Q ⊆ nbox (0 : Site d) (N + 1) := by
  have h : ∀ w ∈ Q, ∀ i, -(N : ℤ) ≤ w i ∧ w i ≤ N := by
    intro w hw i
    have := Fintype.mem_piFinset.1 (hQ hw) i
    simpa using this
  intro y hy
  refine Fintype.mem_piFinset.2 fun i => ?_
  rw [Finset.mem_Icc, Pi.zero_apply]
  rcases Finset.mem_union.1 hy with hy | hy
  · have := h y hy i
    omega
  · obtain ⟨w, hw, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hy
    have := h w hw i
    by_cases hi : i = p.1
    · subst hi
      simp only [nbr, Function.update_self]
      split_ifs <;> omega
    · simp only [nbr, Function.update_of_ne hi]
      omega

theorem PieceDirBound_holds : PieceDirBound := by
  intro hgrad d hd M C1 hM
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Cg, hCg, hG⟩ := hgrad d hd
  set C1' := max C1 0 with hC1'
  have hC10 : 0 ≤ C1' := le_max_right _ _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set q : ℝ := 2 * d with hq
  set p : ℝ := 2 * d / (2 * d - 1) with hp
  have hq0 : 0 < q := by positivity
  have hpq : p.HolderConjugate q := by
    have h1 : (0 : ℝ) < 2 * d - 1 := by linarith
    refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
    · rw [hp, lt_div_iff₀ h1]
      linarith
    · rw [hp, hq, inv_div, inv_eq_one_div, ← add_div, sub_add_cancel, div_self hq0.ne']
  refine ⟨Cg * (q * C1') ^ q⁻¹, fun a N R hR u hu hT s hs z => ?_⟩
  intro Q hQ x
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set ψ : Site d → ℝ := fun w => greenAt d Q x w with hψ
  have hψ0 : ∀ w ∉ Q, ψ w = 0 := fun w hw => dite_eq_right fun h => hw h.2
  have hpot : pot d Q (fun i => divE a u i) x = ∑ w ∈ Q, ψ w * divE a u w := by
    rw [← Finset.sum_coe_sort Q fun w => ψ w * divE a u w]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ψ i = greenMat d Q x i := dite_eq_left ⟨x.2, i.2⟩
    rw [h]
  have hparts : pot d Q (fun i => divE a u i) x
      = ∑ i ∈ nbhd Q ×ˢ Finset.univ, (ψ (nbr i.1 i.2) - ψ i.1) * disc a i.1 i.2 (u i.1) := by
    rw [hpot, Finset.sum_product]
    have h1 : ∑ w ∈ Q, ψ w * divE a u w
        = ∑ y ∈ nbhd Q, ∑ e : Fin d × Bool, ψ (nbr y e) * disc a y e (u y) := by
      simp only [divE, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ =>
        dirBound_sum_shift d Q ψ (fun y => disc a y e (u y)) hψ0 e
    rw [h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum (a := ψ y), sum_disc d (by omega), mul_zero, sub_zero]
  have hsub := nbhd_subset_nbox d Q N hQ
  have hphi : ∀ y, 0 ≤ phiDir a M R y := fun y =>
    div_nonneg (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
      (Nat.cast_nonneg _)
  set f : Site d × (Fin d × Bool) → ℝ := fun i => |ψ (nbr i.1 i.2) - ψ i.1| with hf
  set g : Site d × (Fin d × Bool) → ℝ := fun i => R * phiDir a M R i.1 with hg
  have h1 : |pot d Q (fun i => divE a u i) x| ≤ ∑ i ∈ nbhd Q ×ˢ Finset.univ, f i * g i := by
    rw [hparts]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_disc_le d a M R hR _ _ _ (hu _ (hsub (Finset.mem_product.1 hi).1))) (abs_nonneg _)
  have h2 := Real.inner_le_Lp_mul_Lq_of_nonneg (nbhd Q ×ˢ Finset.univ) hpq (f := f) (g := g)
    (fun i _ => abs_nonneg _) (fun i _ => mul_nonneg hR0.le (hphi _))
  have h3 : (∑ i ∈ nbhd Q ×ˢ Finset.univ, f i ^ p) ^ (1 / p) ≤ Cg * (s : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [one_div, Finset.sum_product]
    exact hG s hs z x x.2
  have h4 : (∑ i ∈ nbhd Q ×ˢ Finset.univ, g i ^ q) ^ (1 / q)
      ≤ (q * C1') ^ q⁻¹ * (R : ℝ) ^ ((3 : ℝ) / 2) := by
    have hqn : q = ((2 * d : ℕ) : ℝ) := by
      rw [hq]
      push_cast
      ring
    have hsum : ∑ i ∈ nbhd Q ×ˢ Finset.univ, g i ^ q ≤ q * C1' * (R : ℝ) ^ (3 * d) := by
      have h5 : ∑ y ∈ nbhd Q, phiDir a M R y ^ (2 * d) ≤ C1' * (R : ℝ) ^ d :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => pow_nonneg (hphi y) _).trans
          (hT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      have h6 : ∑ i ∈ nbhd Q ×ˢ Finset.univ, g i ^ q
          = q * (R : ℝ) ^ (2 * d) * ∑ y ∈ nbhd Q, phiDir a M R y ^ (2 * d) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hg]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, hqn, Real.rpow_natCast, mul_pow]
        push_cast
        ring
      rw [h6, show 3 * d = 2 * d + d by ring, pow_add]
      refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
      ring
    have h7 : ((R : ℝ) ^ (3 * d)) ^ q⁻¹ = (R : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
      congr 1
      have : (d : ℝ) ≠ 0 := by positivity
      rw [hq]
      push_cast
      field_simp
    rw [one_div, ← h7, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (mul_nonneg hR0.le (hphi _)) _) hsum (by positivity)
  refine h1.trans (h2.trans ((mul_le_mul h3 h4 (Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (mul_nonneg hR0.le (hphi _)) _) _) (by positivity)).trans (le_of_eq ?_)))
  ring

end ArwPoint
