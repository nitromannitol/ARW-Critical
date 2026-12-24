/-
The number of lattice points of a scaled box (eq. count of `directed-limit.tex`), and the
monotonicity of `W^R` in the box.
-/
import DirectedSandpile.Defs

open Filter Topology

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem box_floor_tendsto (a : ℝ) : Tendsto (fun R : ℝ => (⌊R * a⌋ : ℝ) / R) atTop (𝓝 a) := by
  have h1 : Tendsto (fun R : ℝ => a - R⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [le_div_iff₀ hR]
    have := Int.sub_one_lt_floor (R * a)
    have e : (a - R⁻¹) * R = R * a - 1 := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [div_le_iff₀ hR, mul_comm a]
    exact Int.floor_le _

theorem box_side_tendsto {a b : ℝ} (h : a < b) :
    Tendsto (fun R : ℝ => (((Finset.Ioc ⌊R * a⌋ ⌊R * b⌋).card : ℕ) : ℝ) / R) atTop
      (𝓝 (b - a)) := by
  refine ((box_floor_tendsto b).sub (box_floor_tendsto a)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have hle : ⌊R * a⌋ ≤ ⌊R * b⌋ := Int.floor_le_floor (mul_le_mul_of_nonneg_left h.le hR)
  have e : ((⌊R * b⌋ - ⌊R * a⌋).toNat : ℤ) = ⌊R * b⌋ - ⌊R * a⌋ :=
    Int.toNat_of_nonneg (by omega)
  rw [Int.card_Ioc, ← sub_div, ← Int.cast_natCast (R := ℝ) (⌊R * b⌋ - ⌊R * a⌋).toNat, e,
    Int.cast_sub]

theorem box_vol_pos (W : Box d) : 0 < W.vol :=
  mul_pos (sub_pos.2 W.t_lt) (Finset.prod_pos fun i _ => sub_pos.2 (W.lt i))

theorem box_card_tendsto (W : Box d) :
    Tendsto (fun R : ℝ => ((W.lattice R).card : ℝ) / R ^ (d + 2)) atTop (𝓝 W.vol) := by
  have ht : Tendsto (fun R : ℝ =>
      (((Finset.Ioc ⌊R ^ 2 * W.t0⌋ ⌊R ^ 2 * W.t1⌋).card : ℕ) : ℝ) / R ^ 2) atTop
      (𝓝 (W.t1 - W.t0)) :=
    (box_side_tendsto W.t_lt).comp (tendsto_pow_atTop two_ne_zero)
  have hx : Tendsto (fun R : ℝ =>
      ∏ i, (((Finset.Ioc ⌊R * W.lo i⌋ ⌊R * W.hi i⌋).card : ℕ) : ℝ) / R) atTop
      (𝓝 (∏ i, (W.hi i - W.lo i))) :=
    tendsto_finsetProd _ fun i _ => box_side_tendsto (W.lt i)
  refine (ht.mul hx).congr fun R => ?_
  rw [Box.lattice, Finset.card_product, Fintype.card_piFinset, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_mul_div_comm, ← pow_add,
    add_comm 2 d, Nat.cast_mul, Nat.cast_prod]

theorem box_card_pos (W : Box d) : ∀ᶠ R in atTop, 0 < ((W.lattice R).card : ℝ) := by
  filter_upwards [(box_card_tendsto W).eventually_const_lt (box_vol_pos W),
    eventually_gt_atTop 0] with R h hR
  exact (div_pos_iff_of_pos_right (pow_pos hR _)).1 h

theorem box_lattice_mono {V W : Box d} (h : V.Sub W) {R : ℝ} (hR : 0 ≤ R) :
    V.lattice R ⊆ W.lattice R :=
  Finset.product_subset_product
    (Finset.Ioc_subset_Ioc
      (Int.floor_le_floor (mul_le_mul_of_nonneg_left h.1 (sq_nonneg R)))
      (Int.floor_le_floor (mul_le_mul_of_nonneg_left h.2.1 (sq_nonneg R))))
    (Fintype.piFinset_subset _ _ fun i => Finset.Ioc_subset_Ioc
      (Int.floor_le_floor (mul_le_mul_of_nonneg_left (h.2.2 i).1 hR))
      (Int.floor_le_floor (mul_le_mul_of_nonneg_left (h.2.2 i).2 hR)))

end DirectedSandpile
