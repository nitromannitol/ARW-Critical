/-
The test function `phi` and its translates by the points of the cube: the bounds of `phi`, its
discrete Laplacian, and the flux out of the translated box (l.683-697).
-/
import Hyperuniformity.PenaltySteps
import ArwStacks.NetExt
import ArwStacks.Restriction

open ArwMonotonicity ArwDensity ArwStacks
open scoped Classical Matrix

namespace ArwLower

variable {d K L : ℕ}

private lemma mem_box' {x : Site d} {n : ℕ} :
    x ∈ box d n ↔ ∀ k, -(n : ℤ) ≤ x k ∧ x k ≤ n := by
  simp [box, Fintype.mem_piFinset]

private lemma mem_cube' {x : Site d} : x ∈ cube d L ↔ ∀ k, 1 ≤ x k ∧ x k ≤ (L : ℤ) := by
  simp [cube, Pi.le_def, forall_and]

private lemma cube_subset_box' (hK : 1 ≤ K) : cube d L ⊆ box d (K * L) := by
  intro x hx
  have hL : L ≤ K * L := Nat.le_mul_of_pos_left L hK
  refine mem_box'.2 fun k => ?_
  have := mem_cube'.1 hx k
  omega

private lemma nbr_sub' (x y : Site d) (p : Fin d × Bool) : nbr x p - y = nbr (x - y) p := by
  funext k
  simp only [nbr, Pi.sub_apply, Function.update_apply]
  split
  · subst k
    ring
  · rfl

/-- A point within `KL` of a point of the cube lies in `V`, and so do its neighbours. -/
private lemma near_mem (hL : 2 ≤ L) {y x : Site d} (hy : y ∈ cube d L) {V : Finset (Site d)}
    (hV : box d ((K + 3) * L) ⊆ V) (hx : x - y ∈ box d (K * L)) :
    x ∈ V ∧ ∀ p, nbr x p ∈ V := by
  have h3 : (K + 3) * L = K * L + 3 * L := add_mul K 3 L
  have hb : ∀ k, -((K * L : ℕ) : ℤ) - L ≤ x k ∧ x k ≤ ((K * L : ℕ) : ℤ) + L := by
    intro k
    have h1 := mem_box'.1 hx k
    have h2 := mem_cube'.1 hy k
    simp only [Pi.sub_apply] at h1
    omega
  constructor
  · refine hV (mem_box'.2 fun k => ?_)
    have := hb k
    omega
  · intro p
    refine hV (mem_box'.2 fun k => ?_)
    have := hb k
    have h := hb p.1
    unfold nbr
    rw [Function.update_apply]
    split
    · split <;> omega
    · omega

private lemma phi_eq_zero {x : Site d} (hx : x ∉ box d (K * L)) : phi d K L x = 0 := by
  unfold phi
  rw [Finset.sum_eq_zero fun z _ => ?_, zero_div]
  unfold greenAt
  exact dite_eq_right (not_and_of_not_left _ hx)

/-- `phi` is `L ^ (-2)` times the potential of the indicator of the cube in the box. -/
theorem phi_eq_ext0 (hK : 1 ≤ K) (x : Site d) :
    phi d K L x = ((L : ℝ) ^ 2)⁻¹ * ext0 (box d (K * L))
      (pot d (box d (K * L)) fun j => if (j : Site d) ∈ cube d L then 1 else 0) x := by
  by_cases hx : x ∈ box d (K * L)
  · unfold phi
    rw [div_eq_inv_mul]
    congr 1
    have h : ∀ j : box d (K * L), greenMat d (box d (K * L)) ⟨x, hx⟩ j
        = greenAt d (box d (K * L)) x j := by
      intro j
      have hb : x ∈ box d (K * L) ∧ (j : Site d) ∈ box d (K * L) := ⟨hx, j.2⟩
      unfold greenAt
      rw [dite_eq_left hb]
    unfold ext0
    rw [dite_eq_left hx]
    unfold pot Matrix.mulVec dotProduct
    simp only [h, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_coe_sort (box d (K * L))
      (fun z => if z ∈ cube d L then greenAt d (box d (K * L)) x z else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.2 (cube_subset_box' hK)]
  · rw [phi_eq_zero hx]
    unfold ext0
    rw [dite_eq_right hx, mul_zero]

/-- The discrete Laplacian of `phi` in the box. -/
theorem phi_lap [NeZero d] (hK : 1 ≤ K) {w : Site d} (hw : w ∈ box d (K * L)) :
    phi d K L w - nbrAvg (phi d K L) w
      = if w ∈ cube d L then ((L : ℝ) ^ 2)⁻¹ else 0 := by
  have hmul : ∀ (c : ℝ) (f : Site d → ℝ), nbrAvg (fun x => c * f x) w = c * nbrAvg f w := by
    intro c f
    unfold nbrAvg
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [funext (phi_eq_ext0 (d := d) (L := L) hK), hmul, ← mul_sub,
    NetExt.ext0_lap (box d (K * L)) _ w hw]
  split <;> simp_all

/-- The walk on `V` applied to a translate of `phi` is the neighbour average. -/
theorem walk_mulVec_phi (hL : 2 ≤ L) {y : Site d} (hy : y ∈ cube d L)
    {V : Finset (Site d)} (hV : box d ((K + 3) * L) ⊆ V) (j : V) :
    ((walk d V).mulVec fun i : V => phi d K L ((i : Site d) - y)) j
      = nbrAvg (phi d K L) ((j : Site d) - y) := by
  have h0 : ∀ x ∉ V, phi d K L (x - y) = 0 := fun x hx =>
    phi_eq_zero fun h => hx (near_mem hL hy hV h).1
  rw [Restrict.walk_mulVec V (fun x => phi d K L (x - y)) h0 j]
  unfold nbrAvg
  simp only [nbr_sub']

/-- The translated cube has `L ^ d` points in `V`. -/
theorem card_filter_sub_mem_cube {y : Site d} (hy : y ∈ cube d L)
    {V : Finset (Site d)} (hV : box d ((K + 3) * L) ⊆ V) :
    (Finset.univ.filter fun j : V => (j : Site d) - y ∈ cube d L).card = L ^ d := by
  have hc : (cube d L).card = L ^ d := by
    unfold cube
    rw [Pi.card_Icc]
    simp
  rw [← hc]
  refine Finset.card_bij (fun j _ => (j : Site d) - y)
    (fun j hj => (Finset.mem_filter.1 hj).2)
    (fun a _ b _ h => Subtype.ext (sub_left_injective h)) fun z hz => ?_
  have h3 : (K + 3) * L = K * L + 3 * L := add_mul K 3 L
  have hm : z + y ∈ V := by
    refine hV (mem_box'.2 fun k => ?_)
    have h1 := mem_cube'.1 hz k
    have h2 := mem_cube'.1 hy k
    simp only [Pi.add_apply]
    omega
  refine ⟨⟨z + y, hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right z y⟩
  show z + y - y ∈ cube d L
  rwa [add_sub_cancel_right]

private lemma walk_symm' (V : Finset (Site d)) (i j : V) : walk d V i j = walk d V j i := by
  have h : Adj (i : Site d) (j : Site d) ↔ Adj (j : Site d) (i : Site d) := by
    have e : ∀ k, ((i : Site d) k - (j : Site d) k).natAbs
        = ((j : Site d) k - (i : Site d) k).natAbs := fun k => by omega
    unfold Adj
    simp only [e]
  unfold walk
  simp only [Matrix.of_apply, h]

private lemma row_one [NeZero d] (V : Finset (Site d)) (i : V)
    (hi : ∀ p, nbr (i : Site d) p ∈ V) : ∑ j, walk d V i j = 1 := by
  have h := Restrict.walk_mulVec V (fun x => if x ∈ V then 1 else 0)
    (fun x hx => ite_eq_right hx) i
  have h1 : (fun j : V => if (j : Site d) ∈ V then (1 : ℝ) else 0) = fun _ => 1 :=
    funext fun j => ite_eq_left j.2
  rw [h1] at h
  have h2 : (walk d V *ᵥ fun _ => (1 : ℝ)) i = ∑ j, walk d V i j := by
    simp [Matrix.mulVec, dotProduct]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [← h2, h]
  unfold nbrAvg
  simp only [hi, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one]
  push_cast
  field_simp

/-- The flux of a translate of `phi` out of the translated box. -/
private lemma flux [NeZero d] (hK : 1 ≤ K) (hL : 2 ≤ L) {y : Site d} (hy : y ∈ cube d L)
    {V : Finset (Site d)} (hV : box d ((K + 3) * L) ⊆ V) :
    ∑ j ∈ Finset.univ.filter (fun j : V => (j : Site d) - y ∉ box d (K * L)),
        ((walk d V).mulVec fun i : V => phi d K L ((i : Site d) - y)) j
      = (L : ℝ) ^ ((d : ℤ) - 2) := by
  set v : V → ℝ := fun i => phi d K L ((i : Site d) - y) with hv
  have htot : ∑ j, ((walk d V).mulVec v) j = ∑ j, v j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul]
    by_cases hk : (k : Site d) - y ∈ box d (K * L)
    · simp only [fun j => walk_symm' V j k]
      rw [row_one V k (near_mem hL hy hV hk).2, one_mul]
    · have : v k = 0 := phi_eq_zero hk
      rw [this, mul_zero]
  set p : V → Prop := fun j => (j : Site d) - y ∈ box d (K * L) with hp
  have hin : ∑ j ∈ Finset.univ.filter p, (v j - ((walk d V).mulVec v) j)
      = (L : ℝ) ^ d * ((L : ℝ) ^ 2)⁻¹ := by
    have h1 : ∀ j ∈ Finset.univ.filter p, v j - ((walk d V).mulVec v) j
        = if (j : Site d) - y ∈ cube d L then ((L : ℝ) ^ 2)⁻¹ else 0 := by
      intro j hj
      rw [hv, walk_mulVec_phi hL hy hV]
      exact phi_lap hK (Finset.mem_filter.1 hj).2
    have h2 : (Finset.univ.filter p).filter (fun j : V => (j : Site d) - y ∈ cube d L)
        = Finset.univ.filter (fun j : V => (j : Site d) - y ∈ cube d L) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun j _ =>
        and_iff_right_of_imp fun h => cube_subset_box' hK h
    rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, h2, card_filter_sub_mem_cube hy hV, nsmul_eq_mul]
    push_cast
    rfl
  have hout : ∑ j ∈ Finset.univ.filter (fun j => ¬p j), (v j - ((walk d V).mulVec v) j)
      = -∑ j ∈ Finset.univ.filter (fun j => ¬p j), ((walk d V).mulVec v) j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : v j = 0 := phi_eq_zero (Finset.mem_filter.1 hj).2
    rw [this, zero_sub]
  have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ p
    (fun j => v j - ((walk d V).mulVec v) j)
  rw [hin, hout, Finset.sum_sub_distrib, htot, sub_self] at hsum
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hz : (L : ℝ) ^ ((d : ℤ) - 2) = (L : ℝ) ^ d * ((L : ℝ) ^ 2)⁻¹ := by
    rw [zpow_sub₀ hL0, zpow_natCast, div_eq_mul_inv]
    rfl
  rw [hz]
  linarith

/-- The bounds of `phi`, uniform in the side of the cube. -/
private lemma phi_bounds (gb : GreenBasic) (hd : 2 ≤ d) (hK : 1 ≤ K) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ x : Site d, 0 ≤ phi d K L x ∧ phi d K L x ≤ C := by
  obtain ⟨C, hC, h⟩ := gb d hd
  refine ⟨C * (2 * K + 1) ^ 2, fun L hL x => ?_⟩
  by_cases hx : x ∈ box d (K * L)
  swap
  · rw [phi_eq_zero hx]
    exact ⟨le_rfl, by positivity⟩
  have hsub : box d (K * L)
      ⊆ ArwDensity.shift d (fun _ => -((K * L : ℕ) : ℤ)) (ArwDensity.cube d (2 * (K * L) + 1)) := by
    intro w hw
    refine Finset.mem_map.2 ⟨w - fun _ => -((K * L : ℕ) : ℤ), ?_, sub_add_cancel _ _⟩
    refine Fintype.mem_piFinset.2 fun k => Finset.mem_Ico.2 ?_
    have := mem_box'.1 hw k
    simp only [Pi.sub_apply]
    omega
  obtain ⟨hpot, hgreen⟩ := h (2 * (K * L) + 1) (by omega) _ _ hsub
  set ind : box d (K * L) → ℝ := fun j => if (j : Site d) ∈ cube d L then 1 else 0 with hind
  have h0 : 0 ≤ pot d (box d (K * L)) ind ⟨x, hx⟩ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hgreen _ j).1 (by rw [hind]; positivity)
  have h1 : pot d (box d (K * L)) ind ⟨x, hx⟩ ≤ pot d (box d (K * L)) (fun _ => 1) ⟨x, hx⟩ := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hgreen _ j).1
    rw [hind]
    dsimp only
    split <;> norm_num
  have h2 := h1.trans (hpot _)
  have heq : phi d K L x = ((L : ℝ) ^ 2)⁻¹ * pot d (box d (K * L)) ind ⟨x, hx⟩ := by
    rw [phi_eq_ext0 hK]
    unfold ext0
    rw [dite_eq_left hx]
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  rw [heq]
  refine ⟨mul_nonneg (by positivity) h0, ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  refine h2.trans ?_
  have hm : ((2 * (K * L) + 1 : ℕ) : ℝ) ≤ (2 * K + 1) * L := by
    have h1L : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (by omega)
    push_cast
    nlinarith
  calc C * ((2 * (K * L) + 1 : ℕ) : ℝ) ^ 2 ≤ C * ((2 * K + 1) * L) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) hC.le
    _ = (L : ℝ) ^ 2 * (C * (2 * K + 1) ^ 2) := by ring

theorem pR1_holds : pR1 := by
  intro _ gb _ d _ hd K hK
  have hK1 : 1 ≤ K := by omega
  refine ⟨phi_bounds gb (by omega) hK1, fun L hL y hy V hV => ?_⟩
  refine ⟨fun j hj => ?_, fun j hj => phi_eq_zero hj, flux hK1 hL hy hV⟩
  rw [walk_mulVec_phi hL hy hV]
  exact phi_lap hK1 hj

end ArwLower
