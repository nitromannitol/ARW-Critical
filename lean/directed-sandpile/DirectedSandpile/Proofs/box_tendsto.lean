/-
Step 3 of Lemma ergodic: almost sure convergence over one box.
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.box_covering
import DirectedSandpile.Proofs.card_straddle_le

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-! ### Translated cubes and the tiles -/

private theorem box_tendsto_mem_shift (n : ℕ) (y w : Pt d) :
    w ∈ (isoCube d n).image (· + y) ↔
      (y.1 < w.1 ∧ w.1 ≤ y.1 + n) ∧ ∀ i, y.2 i < w.2 i ∧ w.2 i ≤ y.2 i + n := by
  have h1 : w ∈ (isoCube d n).image (· + y) ↔ w - y ∈ isoCube d n := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [add_sub_cancel_right]
    · exact fun h => ⟨_, h, sub_add_cancel _ _⟩
  rw [h1, isoCube, Finset.mem_product, Fintype.mem_piFinset]
  simp only [Finset.mem_Ioc, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  exact and_congr (by omega) (forall_congr' fun i => by omega)

private theorem box_tendsto_card_shift (n : ℕ) (y : Pt d) :
    ((isoCube d n).image (· + y)).card = n ^ (d + 1) := by
  rw [Finset.card_image_of_injective _ (add_left_injective y)]
  simp [isoCube, Finset.card_product, Fintype.card_piFinset, pow_succ']

private def box_tendsto_idx (k : ℕ) (w : Pt d) : Pt d :=
  ((w.1 - 1) / (k : ℤ), fun i => (w.2 i - 1) / (k : ℤ))

private theorem box_tendsto_mem_tile {k : ℕ} (hk : 1 ≤ k) (q w : Pt d) :
    w ∈ tile d k q ↔ box_tendsto_idx k w = q := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have key : ∀ a b : ℤ, ((k : ℤ) * b < a ∧ a ≤ k * b + k) ↔ (a - 1) / (k : ℤ) = b := by
    intro a b
    rw [le_antisymm_iff, ← Int.lt_add_one_iff (a := (a - 1) / (k : ℤ)) (b := b),
      Int.ediv_lt_iff_lt_mul hk',
      Int.le_ediv_iff_mul_le hk']
    have e1 : (b + 1) * (k : ℤ) = k * b + k := by ring
    have e2 : b * (k : ℤ) = k * b := by ring
    omega
  rw [tile, box_tendsto_mem_shift, box_tendsto_idx, Prod.ext_iff, funext_iff]
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  exact and_congr (key _ _) (forall_congr' fun i => key _ _)

private theorem box_tendsto_card_tile (k : ℕ) (q : Pt d) : (tile d k q).card = k ^ (d + 1) :=
  box_tendsto_card_shift k _

private theorem box_tendsto_tile_nonempty {k : ℕ} (hk : 1 ≤ k) (q : Pt d) :
    (tile d k q).Nonempty := by
  rw [← Finset.card_pos, box_tendsto_card_tile]
  exact pow_pos hk _

/-- The indices of the tiles contained in `A`. -/
private def box_tendsto_in (k : ℕ) (A : Finset (Pt d)) : Finset (Pt d) :=
  (A.image (box_tendsto_idx k)).filter fun q => tile d k q ⊆ A

private theorem box_tendsto_mem_in {k : ℕ} (hk : 1 ≤ k) (A : Finset (Pt d)) (q : Pt d) :
    q ∈ box_tendsto_in k A ↔ tile d k q ⊆ A := by
  rw [box_tendsto_in, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨w, hw⟩ := box_tendsto_tile_nonempty hk q
  exact Finset.mem_image.2 ⟨w, h hw, (box_tendsto_mem_tile hk q w).1 hw⟩

private theorem box_tendsto_disj {k : ℕ} (hk : 1 ≤ k) (s : Set (Pt d)) :
    s.PairwiseDisjoint (tile d k) := by
  intro q _ q' _ hne
  refine Finset.disjoint_left.2 fun w hw hw' => hne ?_
  rw [← (box_tendsto_mem_tile hk q w).1 hw, ← (box_tendsto_mem_tile hk q' w).1 hw']

/-- The points of `A` which are in no tile contained in `A`. -/
private def box_tendsto_rest (k : ℕ) (A : Finset (Pt d)) : Finset (Pt d) :=
  A \ (box_tendsto_in k A).biUnion (tile d k)

private theorem box_tendsto_mem_rest {k : ℕ} (hk : 1 ≤ k) (A : Finset (Pt d)) (w : Pt d) :
    w ∈ box_tendsto_rest k A ↔ w ∈ A ∧ ¬ tile d k (box_tendsto_idx k w) ⊆ A := by
  rw [box_tendsto_rest, Finset.mem_sdiff, Finset.mem_biUnion]
  refine and_congr_right fun _ => not_congr ⟨?_, fun h => ?_⟩
  · rintro ⟨q, hq, hwq⟩
    rw [(box_tendsto_mem_tile hk q w).1 hwq]
    exact (box_tendsto_mem_in hk A q).1 hq
  · exact ⟨_, (box_tendsto_mem_in hk A _).2 h, (box_tendsto_mem_tile hk _ w).2 rfl⟩

private theorem box_tendsto_rest_le {k : ℕ} (hk : 1 ≤ k) (A : Finset (Pt d))
    (hfin : (straddle d k A).Finite) :
    ((box_tendsto_rest k A).card : ℝ) ≤ ((straddle d k A).ncard : ℝ) := by
  rw [Nat.cast_le, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun w hw => ?_) hfin
  obtain ⟨hwA, hns⟩ := (box_tendsto_mem_rest hk A w).1 hw
  obtain ⟨b, hb, hbA⟩ := Finset.not_subset.1 hns
  have hw' := (box_tendsto_mem_tile hk _ w).2 rfl
  exact ⟨_, hw', ⟨w, hw', hwA⟩, b, hb, hbA⟩

private theorem box_tendsto_biUnion_le (m : Finset (Pt d) → ℝ) (h0 : m ∅ = 0)
    (hun : ∀ A B, m (A ∪ B) ≤ m A + m B) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A : ι → Finset (Pt d)) : m (s.biUnion A) ≤ ∑ i ∈ s, m (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (hun _ _).trans (by linarith)

/-- `S(A)` of the text. -/
private noncomputable def box_tendsto_S (m : Finset (Pt d) → Config d → ℝ) (γ : ℝ) (k : ℕ)
    (A : Finset (Pt d)) (η : Config d) : ℝ :=
  ∑ q ∈ box_tendsto_in k A, |m (tile d k q) η - γ * (k : ℝ) ^ (d + 1)|

/-- The tiling inequality (eq. tiling). -/
private theorem box_tendsto_tiling {ηmin ηmax : ℤ} {C γ : ℝ} {m : Finset (Pt d) → Config d → ℝ}
    (hm : SubaddFn ηmin ηmax C m) (hγ : 0 ≤ γ) {k : ℕ} (hk : 1 ≤ k) (A : Finset (Pt d))
    (η : Config d) (hη : Bdd ηmin ηmax η) :
    m A η ≤ γ * A.card + box_tendsto_S m γ k A η + C * (box_tendsto_rest k A).card := by
  set U := (box_tendsto_in k A).biUnion (tile d k) with hU
  have hUA : U ⊆ A := Finset.biUnion_subset.2 fun q hq => (box_tendsto_mem_in hk A q).1 hq
  have h1 := hm.union U (box_tendsto_rest k A) η
  rw [box_tendsto_rest, ← hU, Finset.union_sdiff_of_subset hUA] at h1
  have h2 := box_tendsto_biUnion_le (fun B => m B η) (hm.empty η) (fun B B' => hm.union B B' η)
    (box_tendsto_in k A) (tile d k)
  have h3 : ∑ q ∈ box_tendsto_in k A, m (tile d k q) η ≤
      ∑ q ∈ box_tendsto_in k A,
        (γ * (k : ℝ) ^ (d + 1) + |m (tile d k q) η - γ * (k : ℝ) ^ (d + 1)|) :=
    Finset.sum_le_sum fun q _ => by
      linarith [le_abs_self (m (tile d k q) η - γ * (k : ℝ) ^ (d + 1))]
  have h4 : (U.card : ℝ) = (box_tendsto_in k A).card * (k : ℝ) ^ (d + 1) := by
    rw [hU, Finset.card_biUnion (box_tendsto_disj hk _)]
    simp [box_tendsto_card_tile]
  have h5 : γ * (U.card : ℝ) ≤ γ * A.card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hUA) hγ
  have h6 := hm.le (box_tendsto_rest k A) η hη
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h3
  have h7 : ((box_tendsto_in k A).card : ℝ) * (γ * (k : ℝ) ^ (d + 1)) = γ * U.card := by
    rw [h4]; ring
  rw [box_tendsto_S, box_tendsto_rest, ← hU]
  rw [box_tendsto_rest, ← hU] at h6
  change m U η ≤ ∑ q ∈ box_tendsto_in k A, m (tile d k q) η at h2
  linarith

private theorem box_tendsto_S_sum {k : ℕ} (hk : 1 ≤ k) (m : Finset (Pt d) → Config d → ℝ)
    (γ : ℝ) (η : Config d) {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → Finset (Pt d))
    (D : Finset (Pt d)) (hsub : ∀ i ∈ s, A i ⊆ D)
    (hdisj : (s : Set ι).PairwiseDisjoint A) :
    ∑ i ∈ s, box_tendsto_S m γ k (A i) η ≤ box_tendsto_S m γ k D η := by
  have hd' : (s : Set ι).PairwiseDisjoint fun i => box_tendsto_in k (A i) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.2 fun q hq hq' => ?_
    obtain ⟨w, hw⟩ := box_tendsto_tile_nonempty hk q
    exact Finset.disjoint_left.1 (hdisj hi hj hij) ((box_tendsto_mem_in hk _ q).1 hq hw)
      ((box_tendsto_mem_in hk _ q).1 hq' hw)
  unfold box_tendsto_S
  rw [← Finset.sum_biUnion hd']
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 fun i hi q hq => ?_)
    fun _ _ _ => abs_nonneg _
  exact (box_tendsto_mem_in hk D q).2 (((box_tendsto_mem_in hk _ q).1 hq).trans (hsub i hi))

/-! ### The lattice boxes lie in a cube -/

private theorem box_tendsto_bound (W : Box d) (n : ℕ) :
    ∃ r : ℕ, ∀ R : ℝ, 1 ≤ R → R ≤ n → ∀ w ∈ W.lattice R,
      (-(r : ℤ) < w.1 ∧ w.1 ≤ r) ∧ ∀ i, -(r : ℤ) < w.2 i ∧ w.2 i ≤ r := by
  set ρ : ℝ := |W.t0| + |W.t1| + ∑ i, (|W.lo i| + |W.hi i|) with hρ
  have hsum : 0 ≤ ∑ i, (|W.lo i| + |W.hi i|) :=
    Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hρ0 : 0 ≤ ρ := by positivity
  refine ⟨⌈(n : ℝ) ^ 2 * ρ⌉₊ + 1, fun R hR hRn w hw => ?_⟩
  set r : ℕ := ⌈(n : ℝ) ^ 2 * ρ⌉₊ + 1 with hr
  have hrr : (n : ℝ) ^ 2 * ρ + 1 ≤ (r : ℝ) := by
    rw [hr]; push_cast
    linarith [Nat.le_ceil ((n : ℝ) ^ 2 * ρ)]
  have key : ∀ x a : ℝ, 0 ≤ x → x ≤ (n : ℝ) ^ 2 → |a| ≤ ρ →
      -(r : ℤ) ≤ ⌊x * a⌋ ∧ ⌊x * a⌋ ≤ (r : ℤ) := by
    intro x a hx hxn ha
    have h1 : |x * a| ≤ (n : ℝ) ^ 2 * ρ := by
      rw [abs_mul, abs_of_nonneg hx]
      exact mul_le_mul hxn ha (abs_nonneg _) (sq_nonneg _)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    constructor
    · rw [Int.le_floor]; push_cast; linarith
    · rw [Int.floor_le_iff]; push_cast; linarith
  have hR2 : R ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hRn 2
  have hR1 : R ≤ (n : ℝ) ^ 2 := le_trans (le_self_pow₀ hR two_ne_zero) hR2
  have ht0 : |W.t0| ≤ ρ := by linarith [abs_nonneg W.t1]
  have ht1 : |W.t1| ≤ ρ := by linarith [abs_nonneg W.t0]
  have hx : ∀ i, |W.lo i| ≤ ρ ∧ |W.hi i| ≤ ρ := by
    intro i
    have h := Finset.single_le_sum (f := fun i => |W.lo i| + |W.hi i|)
      (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    constructor <;>
      linarith [abs_nonneg W.t0, abs_nonneg W.t1, abs_nonneg (W.lo i), abs_nonneg (W.hi i)]
  rw [Box.lattice, Finset.mem_product, Fintype.mem_piFinset] at hw
  simp only [Finset.mem_Ioc] at hw
  obtain ⟨hwt, hwx⟩ := hw
  refine ⟨?_, fun i => ?_⟩
  · have a := (key _ _ (sq_nonneg R) hR2 ht0).1
    have b := (key _ _ (sq_nonneg R) hR2 ht1).2
    omega
  · have a := (key _ _ (by linarith) hR1 (hx i).1).1
    have b := (key _ _ (by linarith) hR1 (hx i).2).2
    have := hwx i
    omega

private theorem box_tendsto_ratio (c : ℝ) :
    Tendsto (fun N : ℕ => ((N : ℝ) + c) / N) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => 1 + c / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### The result -/

theorem box_tendsto (_hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ) (hP : Hyp P ηmin ηmax)
    (C : ℝ) (hC : 0 ≤ C) (m : Finset (Pt d) → Config d → ℝ) (hm : SubaddFn ηmin ηmax C m)
    (γ : ℝ) (hγ : 0 ≤ γ)
    (hlow : ∀ k : ℕ, 1 ≤ k → γ * (k : ℝ) ^ (d + 1) ≤ ∫ η, m (isoCube d k) η ∂P)
    (hL1 : Tendsto (fun k : ℕ => ∫ η, |m (isoCube d k) η / (k : ℝ) ^ (d + 1) - γ| ∂P)
      atTop (𝓝 0)) (W : Box d) :
    ∀ᵐ η ∂P, Tendsto (fun R : ℝ => m (W.lattice R) η / ((W.lattice R).card : ℝ)) atTop (𝓝 γ) := by
  have := hP.prob
  obtain ⟨K, R0, hK, hR0, hcount, hcov⟩ := DirectedSandpile.box_covering W
  have hint : ∀ A, Integrable (m A) P := fun A =>
    Integrable.of_bound (hm.meas A).aestronglyMeasurable (C * A.card)
      (hP.bounds.mono fun η h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hm.nonneg _ _)]
        exact hm.le A η h)
  have htr : ∀ (y : Pt d) (g : Config d → ℝ), Measurable g →
      ∫ η, g (shift y η) ∂P = ∫ η, g η ∂P := by
    intro y g hg
    conv_rhs => rw [← (hP.stationary y).map_eq]
    exact (integral_map (hP.stationary y).measurable.aemeasurable hg.aestronglyMeasurable).symm
  -- the probability that the box is bad at some large scale
  have main : ∀ ε δ : ℝ, 0 < δ → δ < ε → ∃ R1 : ℝ, 1 ≤ R1 ∧
      P.real {η | ∃ R : ℝ, R1 ≤ R ∧
        ε * ((W.lattice R).card : ℝ) <
          |m (W.lattice R) η - γ * ((W.lattice R).card : ℝ)|} ≤ 2 * K * δ / (ε - δ) := by
    intro ε δ hδ hδε
    obtain ⟨k, hkδ, hk⟩ := ((hL1.eventually_lt_const hδ).and (eventually_ge_atTop 1)).exists
    obtain ⟨c, hc, hstr⟩ := DirectedSandpile.card_straddle_le W k hk
    have hv : 0 < W.vol := mul_pos (sub_pos.2 W.t_lt)
      (Finset.prod_pos fun i _ => sub_pos.2 (W.lt i))
    set R1 : ℝ := max R0 (2 * C * c / (δ * W.vol)) with hR1def
    have hR10 : R0 ≤ R1 := le_max_left _ _
    have hR11 : 1 ≤ R1 := hR0.trans hR10
    have hstr' : ∀ R : ℝ, R1 ≤ R → ∀ z : Pt d,
        (straddle d k ((W.lattice R).image (· + z))).Finite ∧
          C * ((straddle d k ((W.lattice R).image (· + z))).ncard : ℝ) ≤
            δ * ((W.lattice R).card : ℝ) := by
      intro R hR z
      have hR1' : 1 ≤ R := hR11.trans hR
      obtain ⟨hfin, hle⟩ := hstr R hR1' z
      refine ⟨hfin, ?_⟩
      have h2 : 2 * C * c ≤ R * (δ * W.vol) :=
        (div_le_iff₀ (mul_pos hδ hv)).1 (le_trans (le_max_right _ _) hR)
      have h3 := hcount R (hR10.trans hR)
      have hpow : (0 : ℝ) ≤ R ^ (d + 1) := by positivity
      calc C * ((straddle d k ((W.lattice R).image (· + z))).ncard : ℝ)
          ≤ C * (c * R ^ (d + 1)) := mul_le_mul_of_nonneg_left hle hC
        _ = (2 * C * c) * R ^ (d + 1) / 2 := by ring
        _ ≤ (R * (δ * W.vol)) * R ^ (d + 1) / 2 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hpow) zero_le_two
        _ = δ * (W.vol / 2 * R ^ (d + 2)) := by ring
        _ ≤ δ * ((W.lattice R).card : ℝ) := mul_le_mul_of_nonneg_left h3 hδ.le
    have hk0 : (0 : ℝ) < (k : ℝ) ^ (d + 1) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    -- the mean of `S(A)`
    have htile : ∀ q : Pt d,
        ∫ η, |m (tile d k q) η - γ * (k : ℝ) ^ (d + 1)| ∂P ≤ δ * (k : ℝ) ^ (d + 1) := by
      intro q
      have e1 : ∀ η, m (tile d k q) η = m (isoCube d k) (shift ((k : ℤ) • q) η) :=
        fun η => hm.cov _ _ _
      simp only [e1]
      rw [htr ((k : ℤ) • q) (fun η => |m (isoCube d k) η - γ * (k : ℝ) ^ (d + 1)|)
        ((hm.meas _).sub_const _).abs]
      have e2 : ∀ η, |m (isoCube d k) η - γ * (k : ℝ) ^ (d + 1)| =
          |m (isoCube d k) η / (k : ℝ) ^ (d + 1) - γ| * (k : ℝ) ^ (d + 1) := by
        intro η
        rw [← abs_of_pos hk0, ← abs_mul, abs_of_pos hk0, sub_mul, div_mul_cancel₀ _ hk0.ne']
      simp only [e2]
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hkδ.le hk0.le
    have hSint : ∀ A : Finset (Pt d), Integrable (box_tendsto_S m γ k A) P := fun A =>
      integrable_finsetSum _ fun q _ => ((hint _).sub (integrable_const _)).abs
    have hSle : ∀ A : Finset (Pt d), ∫ η, box_tendsto_S m γ k A η ∂P ≤ δ * A.card := by
      intro A
      unfold box_tendsto_S
      rw [integral_finsetSum (box_tendsto_in k A)
        (f := fun q η => |m (tile d k q) η - γ * (k : ℝ) ^ (d + 1)|)
        fun q _ => ((hint (tile d k q)).sub (integrable_const _)).abs]
      refine (Finset.sum_le_sum fun q _ => htile q).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : ((box_tendsto_in k A).card : ℝ) * (k : ℝ) ^ (d + 1) ≤ A.card := by
        have h2 : ((box_tendsto_in k A).biUnion (tile d k)).card ≤ A.card :=
          Finset.card_le_card (Finset.biUnion_subset.2 fun q hq =>
            (box_tendsto_mem_in hk A q).1 hq)
        rw [Finset.card_biUnion (box_tendsto_disj hk _)] at h2
        simp only [box_tendsto_card_tile, Finset.sum_const, smul_eq_mul] at h2
        exact_mod_cast h2
      nlinarith
    -- the bad events
    set G : ℕ → Set (Config d) := fun n => {η | ∃ R : ℝ, R1 ≤ R ∧ R ≤ n ∧
      ε * ((W.lattice R).card : ℝ) < |m (W.lattice R) η - γ * ((W.lattice R).card : ℝ)|}
      with hGdef
    have hGm : ∀ n, MeasurableSet (G n) := by
      intro n
      have e : G n = ⋃ A ∈ W.lattice '' Set.Icc R1 n,
          {η | ε * (A.card : ℝ) < |m A η - γ * (A.card : ℝ)|} := by
        ext η
        simp only [hGdef, Set.mem_iUnion, Set.mem_image, Set.mem_Icc, exists_prop,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨R, h1, h2, h3⟩
          exact ⟨_, ⟨R, ⟨h1, h2⟩, rfl⟩, h3⟩
        · rintro ⟨A, ⟨R, ⟨h1, h2⟩, rfl⟩, h3⟩
          exact ⟨R, h1, h2, h3⟩
      rw [e]
      exact MeasurableSet.biUnion (Set.to_countable _) fun A _ =>
        measurableSet_lt measurable_const ((hm.meas A).sub_const _).abs
    have hGle : ∀ n, (ε - δ) * P.real (G n) ≤ 2 * K * δ := by
      intro n
      obtain ⟨r, hr⟩ := box_tendsto_bound W n
      set D : ℕ → Finset (Pt d) := fun N =>
        (isoCube d (N + 2 * r)).image (· + ((-(r : ℤ), fun _ => -(r : ℤ)) : Pt d)) with hDdef
      have hDcard : ∀ N, ((D N).card : ℝ) = ((N : ℝ) + 2 * r) ^ (d + 1) := by
        intro N
        simp only [hDdef, box_tendsto_card_shift]
        push_cast; ring
      have hDint : ∀ N, 1 ≤ N → γ * ((D N).card : ℝ) ≤ ∫ η, m (D N) η ∂P := by
        intro N hN
        have e1 : ∀ η, m (D N) η =
            m (isoCube d (N + 2 * r)) (shift ((-(r : ℤ), fun _ => -(r : ℤ)) : Pt d) η) :=
          fun η => hm.cov _ _ _
        simp only [e1]
        rw [htr _ _ (hm.meas _), hDcard]
        have := hlow (N + 2 * r) (by omega)
        push_cast at this
        exact this
      -- the inequality for one `N`
      have hN : ∀ N : ℕ, 2 * k ≤ N → (ε - δ) * P.real (G n) * (N : ℝ) ^ (d + 1) ≤
          K * (2 * δ * ((N : ℝ) + 2 * r) ^ (d + 1) +
            C * (((N : ℝ) + 2 * r) ^ (d + 1) - ((N : ℝ) + (2 * r - 2 * k)) ^ (d + 1))) := by
        intro N hN
        have hN1 : 1 ≤ N := by omega
        set I : Finset (Pt d) := (isoCube d (N + 2 * r - 2 * k)).image
          (· + ((-(r : ℤ) + k, fun _ => -(r : ℤ) + k) : Pt d)) with hIdef
        have hcast : ((N + 2 * r - 2 * k : ℕ) : ℤ) = (N : ℤ) + 2 * r - 2 * k := by omega
        have hID : I ⊆ D N := by
          intro w hw
          simp only [hIdef, hDdef, box_tendsto_mem_shift] at hw ⊢
          rw [hcast] at hw
          push_cast
          exact ⟨by omega, fun i => by have := hw.2 i; omega⟩
        have hrestD : box_tendsto_rest k (D N) ⊆ D N \ I := by
          intro w hw
          obtain ⟨hwD, hns⟩ := (box_tendsto_mem_rest hk _ w).1 hw
          refine Finset.mem_sdiff.2 ⟨hwD, fun hwI => hns fun w' hw' => ?_⟩
          have hww := (box_tendsto_mem_tile hk _ w).2 rfl
          rw [tile, box_tendsto_mem_shift] at hw' hww
          simp only [hIdef, box_tendsto_mem_shift] at hwI
          rw [hcast] at hwI
          simp only [hDdef, box_tendsto_mem_shift]
          push_cast
          refine ⟨by omega, fun i => ?_⟩
          have := hwI.2 i
          have := hww.2 i
          have := hw'.2 i
          omega
        have hIcard : ((D N \ I).card : ℝ) =
            ((N : ℝ) + 2 * r) ^ (d + 1) - ((N : ℝ) + (2 * r - 2 * k)) ^ (d + 1) := by
          have h1 : (((D N \ I).card : ℝ)) + I.card = (D N).card := by
            exact_mod_cast Finset.card_sdiff_add_card_eq_card hID
          have h2 : (I.card : ℝ) = ((N : ℝ) + (2 * r - 2 * k)) ^ (d + 1) := by
            have h3 : ((N + 2 * r - 2 * k : ℕ) : ℝ) = (N : ℝ) + (2 * r - 2 * k) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [hIdef, box_tendsto_card_shift, Nat.cast_pow, h3]
          rw [hDcard, h2] at h1
          linarith
        -- the inequality for one background
        have hpt : ∀ η, Bdd ηmin ηmax η →
            (ε - δ) * ∑ z ∈ isoCube d N, (shift z ⁻¹' G n).indicator (fun _ => (1 : ℝ)) η ≤
              K * (2 * box_tendsto_S m γ k (D N) η + γ * (D N).card - m (D N) η +
                C * (D N \ I).card) := by
          intro η hη
          classical
          set F := (isoCube d N).filter fun z => shift z η ∈ G n with hF
          have hFsum : ∑ z ∈ isoCube d N, (shift z ⁻¹' G n).indicator (fun _ => (1 : ℝ)) η =
              (F.card : ℝ) := by
            rw [hF, ← Finset.sum_boole]
            exact Finset.sum_congr rfl fun z _ => by
              simp only [Set.indicator_apply, Set.mem_preimage]
          set Rz : Pt d → ℝ := fun z => if h : shift z η ∈ G n then h.choose else R1 with hRz
          have hRz1 : ∀ z, R1 ≤ Rz z := by
            intro z
            by_cases h : shift z η ∈ G n
            · rw [hRz]; simp only [dite_eq_left h]; exact h.choose_spec.1
            · rw [hRz]; simp only [dite_eq_right h]; exact le_rfl
          have hRz2 : ∀ z ∈ F, Rz z ≤ n ∧ ε * ((W.lattice (Rz z)).card : ℝ) <
              |m (W.lattice (Rz z)) (shift z η) - γ * ((W.lattice (Rz z)).card : ℝ)| := by
            intro z hz
            have h : shift z η ∈ G n := (Finset.mem_filter.1 hz).2
            rw [hRz]; simp only [dite_eq_left h]
            exact h.choose_spec.2
          set A : Pt d → Finset (Pt d) := fun z => (W.lattice (Rz z)).image (· + z) with hA
          have hAcard : ∀ z, (A z).card = (W.lattice (Rz z)).card := fun z =>
            Finset.card_image_of_injective _ (add_left_injective z)
          obtain ⟨F', hF'F, hF'd, hF'K⟩ := hcov F Rz fun z _ => hR10.trans (hRz1 z)
          have hAD : ∀ z ∈ F', A z ⊆ D N := by
            intro z hz w hw
            have hzF := hF'F hz
            have hzN : z ∈ isoCube d N := (Finset.mem_filter.1 hzF).1
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
            have hb := hr (Rz z) (hR11.trans (hRz1 z)) (hRz2 z hzF).1 a ha
            have hzN' : z ∈ (isoCube d N).image (· + (0 : Pt d)) := by simpa using hzN
            rw [box_tendsto_mem_shift] at hzN'
            simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_add] at hzN'
            simp only [hDdef, box_tendsto_mem_shift, Prod.fst_add, Prod.snd_add, Pi.add_apply]
            push_cast
            refine ⟨by omega, fun i => ?_⟩
            have := hb.2 i
            have := hzN'.2 i
            omega
          set Tp := F'.filter fun z => (γ + ε) * ((A z).card : ℝ) < m (A z) η with hTp
          set Tm := F'.filter fun z => ¬ (γ + ε) * ((A z).card : ℝ) < m (A z) η with hTm
          have hstrA : ∀ z, (straddle d k (A z)).Finite ∧
              C * ((straddle d k (A z)).ncard : ℝ) ≤ δ * ((A z).card : ℝ) := by
            intro z
            rw [hAcard]
            exact hstr' (Rz z) (hRz1 z) z
          have hplus : (ε - δ) * ∑ z ∈ Tp, ((A z).card : ℝ) ≤ box_tendsto_S m γ k (D N) η := by
            rw [Finset.mul_sum]
            refine le_trans (Finset.sum_le_sum fun z hz => ?_)
              (box_tendsto_S_sum hk m γ η Tp A (D N)
                (fun z hz => hAD z (Finset.mem_filter.1 hz).1)
                (hF'd.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))))
            have hbig := (Finset.mem_filter.1 hz).2
            have h1 := box_tendsto_tiling hm hγ hk (A z) η hη
            have h2 := mul_le_mul_of_nonneg_left
              (box_tendsto_rest_le hk (A z) (hstrA z).1) hC
            have h3 := (hstrA z).2
            linarith
          have hsmall : ∀ z ∈ Tm, m (A z) η ≤ (γ - ε) * ((A z).card : ℝ) := by
            intro z hz
            obtain ⟨hzF', hnot⟩ := Finset.mem_filter.1 hz
            have h1 := (hRz2 z (hF'F hzF')).2
            have e1 : m (W.lattice (Rz z)) (shift z η) = m (A z) η := (hm.cov _ _ _).symm
            rw [e1, ← hAcard] at h1
            rcases lt_abs.1 h1 with h | h
            · exact absurd (by linarith) hnot
            · linarith
          set U := Tm.biUnion A with hU
          have hUD : U ⊆ D N := Finset.biUnion_subset.2 fun z hz =>
            hAD z (Finset.mem_filter.1 hz).1
          have hTmd : (Tm : Set (Pt d)).PairwiseDisjoint A :=
            hF'd.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
          have hUcard : (U.card : ℝ) = ∑ z ∈ Tm, ((A z).card : ℝ) := by
            rw [hU, Finset.card_biUnion hTmd, Nat.cast_sum]
          have hmD : m (D N) η ≤ (∑ z ∈ Tm, m (A z) η) + m (D N \ U) η := by
            have h1 := hm.union U (D N \ U) η
            rw [Finset.union_sdiff_of_subset hUD] at h1
            have h2 := box_tendsto_biUnion_le (fun B => m B η) (hm.empty η)
              (fun B B' => hm.union B B' η) Tm A
            change m U η ≤ ∑ z ∈ Tm, m (A z) η at h2
            linarith
          have hrest : ((box_tendsto_rest k (D N \ U)).card : ℝ) ≤
              (D N \ I).card + ∑ z ∈ Tm, ((straddle d k (A z)).ncard : ℝ) := by
            have hsub : box_tendsto_rest k (D N \ U) ⊆
                (D N \ I) ∪ Tm.biUnion fun z => (hstrA z).1.toFinset := by
              intro w hw
              obtain ⟨hwDU, hns⟩ := (box_tendsto_mem_rest hk _ w).1 hw
              obtain ⟨hwD, hwU⟩ := Finset.mem_sdiff.1 hwDU
              have hww := (box_tendsto_mem_tile hk _ w).2 rfl
              rw [Finset.mem_union]
              by_cases hsubD : tile d k (box_tendsto_idx k w) ⊆ D N
              · right
                obtain ⟨b, hb, hbn⟩ := Finset.not_subset.1 hns
                have hbU : b ∈ U := by
                  by_contra h
                  exact hbn (Finset.mem_sdiff.2 ⟨hsubD hb, h⟩)
                obtain ⟨z, hz, hbA⟩ := Finset.mem_biUnion.1 hbU
                refine Finset.mem_biUnion.2 ⟨z, hz, (hstrA z).1.mem_toFinset.2 ?_⟩
                exact ⟨_, hww, ⟨b, hb, hbA⟩, w, hww,
                  fun h => hwU (Finset.mem_biUnion.2 ⟨z, hz, h⟩)⟩
              · left
                exact hrestD ((box_tendsto_mem_rest hk _ w).2 ⟨hwD, hsubD⟩)
            have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h2 := h1.trans (Nat.add_le_add_left Finset.card_biUnion_le _)
            have h3 : ∀ z, (hstrA z).1.toFinset.card = (straddle d k (A z)).ncard := fun z =>
              (Set.ncard_eq_toFinset_card _ (hstrA z).1).symm
            simp only [h3] at h2
            exact_mod_cast h2
          have hS' : box_tendsto_S m γ k (D N \ U) η ≤ box_tendsto_S m γ k (D N) η := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => abs_nonneg _
            exact (box_tendsto_mem_in hk _ q).2
              (((box_tendsto_mem_in hk _ q).1 hq).trans Finset.sdiff_subset)
          have hminus : (ε - δ) * ∑ z ∈ Tm, ((A z).card : ℝ) ≤
              box_tendsto_S m γ k (D N) η + γ * (D N).card - m (D N) η + C * (D N \ I).card := by
            have h1 := box_tendsto_tiling hm hγ hk (D N \ U) η hη
            have h2 : (((D N \ U).card : ℝ)) = (D N).card - ∑ z ∈ Tm, ((A z).card : ℝ) := by
              have h3 : (((D N \ U).card : ℝ)) + U.card = (D N).card := by
                exact_mod_cast Finset.card_sdiff_add_card_eq_card hUD
              rw [hUcard] at h3
              linarith
            have h4 : ∑ z ∈ Tm, m (A z) η ≤ (γ - ε) * ∑ z ∈ Tm, ((A z).card : ℝ) := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum hsmall
            have h5 : C * ((box_tendsto_rest k (D N \ U)).card : ℝ) ≤
                C * (D N \ I).card + δ * ∑ z ∈ Tm, ((A z).card : ℝ) := by
              refine (mul_le_mul_of_nonneg_left hrest hC).trans ?_
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
              exact add_le_add le_rfl (Finset.sum_le_sum fun z _ => (hstrA z).2)
            rw [h2] at h1
            linarith
          have hsplit : ∑ z ∈ F', ((A z).card : ℝ) =
              (∑ z ∈ Tp, ((A z).card : ℝ)) + ∑ z ∈ Tm, ((A z).card : ℝ) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          have hF'K' : (F.card : ℝ) ≤ K * ∑ z ∈ F', ((A z).card : ℝ) := by
            simp only [hAcard]
            exact hF'K
          rw [hFsum]
          have h6 := mul_le_mul_of_nonneg_left hF'K' (sub_pos.2 hδε).le
          have h7 : (ε - δ) * ∑ z ∈ F', ((A z).card : ℝ) ≤
              2 * box_tendsto_S m γ k (D N) η + γ * (D N).card - m (D N) η +
                C * (D N \ I).card := by
            rw [hsplit, mul_add]
            linarith
          have h8 := mul_le_mul_of_nonneg_left h7 hK.le
          linarith
        -- the expectation
        have hind : ∀ z : Pt d,
            Integrable ((shift z ⁻¹' G n).indicator fun _ => (1 : ℝ)) P := fun z =>
          (integrable_const 1).indicator ((hP.stationary z).measurable (hGm n))
        have hL : ∫ η, (ε - δ) *
              ∑ z ∈ isoCube d N, (shift z ⁻¹' G n).indicator (fun _ => (1 : ℝ)) η ∂P =
            (ε - δ) * P.real (G n) * (N : ℝ) ^ (d + 1) := by
          rw [integral_const_mul, integral_finsetSum _ fun z _ => hind z]
          have e1 : ∀ z : Pt d, ∫ η, (shift z ⁻¹' G n).indicator (fun _ => (1 : ℝ)) η ∂P =
              P.real (G n) := by
            intro z
            rw [integral_indicator_const _ ((hP.stationary z).measurable (hGm n)), smul_eq_mul,
              mul_one, measureReal_def, measureReal_def,
              (hP.stationary z).measure_preimage (hGm n).nullMeasurableSet]
          have e2 : (isoCube d N).card = N ^ (d + 1) := by
            simpa using box_tendsto_card_shift (d := d) N 0
          rw [Finset.sum_congr rfl fun z _ => e1 z, Finset.sum_const, nsmul_eq_mul, e2]
          push_cast; ring
        have i1 : Integrable (fun η => 2 * box_tendsto_S m γ k (D N) η + γ * (D N).card) P :=
          ((hSint _).const_mul 2).add (integrable_const _)
        have i2 : Integrable (fun η => 2 * box_tendsto_S m γ k (D N) η + γ * (D N).card -
            m (D N) η) P := i1.sub (hint _)
        have i3 : Integrable (fun η => K * (2 * box_tendsto_S m γ k (D N) η + γ * (D N).card -
            m (D N) η + C * (D N \ I).card)) P := (i2.add (integrable_const _)).const_mul K
        have hmono := integral_mono_ae
          ((integrable_finsetSum _ fun z _ => hind z).const_mul (ε - δ)) i3
          (hP.bounds.mono fun η h => hpt η h)
        rw [hL, integral_const_mul, integral_add i2 (integrable_const _), integral_sub i1 (hint _),
          integral_add ((hSint _).const_mul 2) (integrable_const _), integral_const_mul] at hmono
        simp only [integral_const, probReal_univ, one_smul] at hmono
        refine hmono.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
        have h1 := hSle (D N)
        have h2 := hDint N hN1
        rw [hIcard]
        rw [hDcard] at h1 h2 ⊢
        linarith
      -- `N → ∞`
      have hlim : Tendsto (fun N : ℕ => K * (2 * δ * (((N : ℝ) + 2 * r) / N) ^ (d + 1) +
            C * ((((N : ℝ) + 2 * r) / N) ^ (d + 1) -
              (((N : ℝ) + (2 * r - 2 * k)) / N) ^ (d + 1)))) atTop
          (𝓝 (K * (2 * δ * 1 ^ (d + 1) + C * (1 ^ (d + 1) - 1 ^ (d + 1))))) :=
        ((((box_tendsto_ratio _).pow _).const_mul _).add
          ((((box_tendsto_ratio _).pow _).sub ((box_tendsto_ratio _).pow _)).const_mul _)).const_mul
          _
      have h := ge_of_tendsto (b := (ε - δ) * P.real (G n)) hlim (by
        filter_upwards [eventually_ge_atTop (2 * k)] with N h2k
        have hN0 : (0 : ℝ) < (N : ℝ) ^ (d + 1) := by
          have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
          positivity
        have e : K * (2 * δ * (((N : ℝ) + 2 * r) / N) ^ (d + 1) +
            C * ((((N : ℝ) + 2 * r) / N) ^ (d + 1) -
              (((N : ℝ) + (2 * r - 2 * k)) / N) ^ (d + 1))) =
            K * (2 * δ * ((N : ℝ) + 2 * r) ^ (d + 1) +
              C * (((N : ℝ) + 2 * r) ^ (d + 1) - ((N : ℝ) + (2 * r - 2 * k)) ^ (d + 1))) /
              (N : ℝ) ^ (d + 1) := by
          rw [div_pow, div_pow]; ring
        rw [e, le_div_iff₀ hN0]
        exact hN N h2k)
      simp only [one_pow, sub_self, mul_zero, add_zero, mul_one] at h
      linarith
    refine ⟨R1, hR11, ?_⟩
    have hmono : Monotone G := by
      intro a b hab η h
      obtain ⟨R, h1, h2, h3⟩ := h
      exact ⟨R, h1, h2.trans (by exact_mod_cast hab), h3⟩
    have hU : {η | ∃ R : ℝ, R1 ≤ R ∧ ε * ((W.lattice R).card : ℝ) <
        |m (W.lattice R) η - γ * ((W.lattice R).card : ℝ)|} = ⋃ n, G n := by
      ext η
      simp only [hGdef, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨R, h1, h3⟩
        exact ⟨⌈R⌉₊, R, h1, Nat.le_ceil _, h3⟩
      · rintro ⟨n, R, h1, _, h3⟩
        exact ⟨R, h1, h3⟩
    have hεδ : 0 < ε - δ := sub_pos.2 hδε
    have hb : 0 ≤ 2 * K * δ / (ε - δ) := div_nonneg (by positivity) hεδ.le
    rw [hU, measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal hb ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun n => ?_
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb, ← measureReal_def,
      le_div_iff₀ hεδ, mul_comm]
    exact hGle n
  -- for one `ε`, almost surely the box is good at all large scales
  have one : ∀ ε : ℝ, 0 < ε → ∀ᵐ η ∂P, ∀ᶠ R in atTop,
      |m (W.lattice R) η - γ * ((W.lattice R).card : ℝ)| ≤ ε * ((W.lattice R).card : ℝ) := by
    intro ε hε
    set Z : Set (Config d) := ⋂ n : ℕ, {η | ∃ R : ℝ, (n : ℝ) ≤ R ∧
      ε * ((W.lattice R).card : ℝ) < |m (W.lattice R) η - γ * ((W.lattice R).card : ℝ)|} with hZ
    have hZ0 : P.real Z ≤ 0 := by
      refine le_of_forall_pos_le_add fun e he => ?_
      rw [zero_add]
      set δ := min (ε / 2) (e * ε / (4 * K)) with hδdef
      have hδ : 0 < δ := lt_min (half_pos hε) (div_pos (mul_pos he hε) (by positivity))
      have hδ2 : δ ≤ ε / 2 := min_le_left _ _
      have hδK : δ * (4 * K) ≤ e * ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      obtain ⟨R1, _, h⟩ := main ε δ hδ (by linarith)
      have hsub : Z ⊆ {η | ∃ R : ℝ, R1 ≤ R ∧ ε * ((W.lattice R).card : ℝ) <
          |m (W.lattice R) η - γ * ((W.lattice R).card : ℝ)|} := by
        intro η hη
        obtain ⟨R, h1, h2⟩ := Set.mem_iInter.1 hη ⌈R1⌉₊
        exact ⟨R, (Nat.le_ceil _).trans h1, h2⟩
      refine (measureReal_mono hsub).trans (h.trans ?_)
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hZ1 : P Z = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm hZ0 measureReal_nonneg)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ1] with η hη
    rw [hZ, Set.mem_iInter, not_forall] at hη
    obtain ⟨n, hn⟩ := hη
    filter_upwards [eventually_ge_atTop (n : ℝ)] with R hR
    by_contra h
    exact hn ⟨R, hR, not_le.1 h⟩
  have all : ∀ᵐ η ∂P, ∀ j : ℕ, ∀ᶠ R in atTop,
      |m (W.lattice R) η - γ * ((W.lattice R).card : ℝ)| ≤
        1 / ((j : ℝ) + 1) * ((W.lattice R).card : ℝ) :=
    ae_all_iff.2 fun j => one _ (by positivity)
  filter_upwards [all] with η hη
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have hv : 0 < W.vol := mul_pos (sub_pos.2 W.t_lt)
    (Finset.prod_pos fun i _ => sub_pos.2 (W.lt i))
  filter_upwards [hη j, eventually_ge_atTop R0] with R h hR
  have hn : (0 : ℝ) < ((W.lattice R).card : ℝ) := by
    have hR' : (0 : ℝ) < R := by linarith
    exact lt_of_lt_of_le (mul_pos (half_pos hv) (pow_pos hR' _)) (hcount R hR)
  have e : m (W.lattice R) η / ((W.lattice R).card : ℝ) - γ =
      (m (W.lattice R) η - γ * ((W.lattice R).card : ℝ)) / ((W.lattice R).card : ℝ) := by
    rw [sub_div, mul_div_cancel_right₀ _ hn.ne']
  rw [Real.dist_eq, e, abs_div, abs_of_pos hn, div_lt_iff₀ hn]
  exact h.trans_lt (mul_lt_mul_of_pos_right hj hn)

end DirectedSandpile
