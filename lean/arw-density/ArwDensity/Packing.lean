import ArwDensity.Statements
/-
Activated random walk, the packing of a box by smaller boxes which neither share nor neighbour
sites, Chebyshev's inequality for counts with the first two moments of independent copies, and the
upper tail of a density from its lower tail and its mean.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ}

/-! ### The packing: boxes of radius `k` with centres in `(2k+2){-J..J}^d` -/

def centres (d J k : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ => (Finset.Icc (-(J : ℤ)) J).image fun j => j * (2 * (k : ℤ) + 2)

def packing (d J k : ℕ) : Finset (Site d) :=
  (centres d J k).biUnion fun c => shift d c (box d k)

/-- Number of occupied sites of `y` in the box with centre `c`. -/
def boxCount {U : Finset (Site d)} (k : ℕ) (c : Site d) (y : U → Bool) : ℕ :=
  (Finset.univ.filter fun u : U => (u : Site d) ∈ shift d c (box d k) ∧ y u = true).card

lemma mem_shift_box {k : ℕ} {c x : Site d} :
    x ∈ shift d c (box d k) ↔ ∀ i, -(k : ℤ) ≤ x i - c i ∧ x i - c i ≤ k := by
  simp only [shift, box, Finset.mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight,
    Fintype.mem_piFinset, Finset.mem_Icc, ← sub_eq_add_neg, Pi.sub_apply]

lemma card_centres (J k : ℕ) : (centres d J k).card = (2 * J + 1) ^ d := by
  have h : ((Finset.Icc (-(J : ℤ)) J).image fun j => j * (2 * (k : ℤ) + 2)).card = 2 * J + 1 := by
    rw [Finset.card_image_of_injective _ fun a b h =>
      mul_right_cancel₀ (by positivity : (2 * (k : ℤ) + 2) ≠ 0) h, Int.card_Icc]
    omega
  rw [centres, Fintype.card_piFinset, Finset.prod_const, h, Finset.card_univ, Fintype.card_fin]

/-- Different boxes of the packing share no site and have no neighbouring sites. -/
lemma boxes_apart {J k : ℕ} {c c' : Site d} (hc : c ∈ centres d J k) (hc' : c' ∈ centres d J k)
    (h : c ≠ c') {x y : Site d} (hx : x ∈ shift d c (box d k)) (hy : y ∈ shift d c' (box d k)) :
    x ≠ y ∧ ¬ Adj x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hfar : 2 ≤ (x i - y i).natAbs := by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hc i)
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hc' i)
    have h1 := mem_shift_box.mp hx i
    have h2 := mem_shift_box.mp hy i
    have hw : (0 : ℤ) ≤ 2 * (k : ℤ) + 2 := by positivity
    have hjj : j ≠ j' := fun e => hi (by rw [← hj, ← hj', e])
    rcases lt_or_gt_of_ne hjj with hl | hl
    · have := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hl) hw
      rw [add_mul, one_mul, hj, hj'] at this
      omega
    · have := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hl) hw
      rw [add_mul, one_mul, hj, hj'] at this
      omega
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e, sub_self] at hfar
    simp at hfar
  · have := Finset.single_le_sum (f := fun l => (x l - y l).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    unfold Adj at e
    omega

lemma packing_subset {J k n : ℕ} (h : J * (2 * k + 2) + k ≤ n) : packing d J k ⊆ box d n := by
  intro x hx
  obtain ⟨c, hc, hx⟩ := Finset.mem_biUnion.mp hx
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hc i)
  rw [Finset.mem_Icc] at hj
  have h1 := mem_shift_box.mp hx i
  have hw : (0 : ℤ) ≤ 2 * (k : ℤ) + 2 := by positivity
  have hu := mul_le_mul_of_nonneg_right hj.2 hw
  have hl := mul_le_mul_of_nonneg_right hj.1 hw
  rw [neg_mul] at hl
  have hn : (J : ℤ) * (2 * (k : ℤ) + 2) + k ≤ n := by exact_mod_cast h
  omega

lemma card_packing (J k : ℕ) : (packing d J k).card = (2 * J + 1) ^ d * (box d k).card := by
  rw [packing, Finset.card_biUnion]
  · simp only [shift, Finset.card_map, Finset.sum_const, smul_eq_mul, card_centres]
  · intro c hc c' hc' h
    exact Finset.disjoint_left.mpr fun x hx hy => (boxes_apart hc hc' h hx hy).1 rfl

lemma occ_packing (J k : ℕ) (y : packing d J k → Bool) :
    occ y = ∑ c ∈ centres d J k, boxCount k c y := by
  have h : (Finset.univ.filter fun u : packing d J k => y u = true)
      = (centres d J k).biUnion fun c => Finset.univ.filter fun u : packing d J k =>
          (u : Site d) ∈ shift d c (box d k) ∧ y u = true := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hu
      obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.mp u.2
      exact ⟨c, hc, h, hu⟩
    · rintro ⟨_, _, _, hu⟩
      exact hu
  unfold occ boxCount
  rw [h, Finset.card_biUnion]
  intro c hc c' hc' hne
  exact Finset.disjoint_left.mpr fun u hu hu' =>
    (boxes_apart hc hc' hne (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hu').2.1).1 rfl

lemma boxCount_le {U : Finset (Site d)} (k : ℕ) (c : Site d) (y : U → Bool) :
    boxCount k c y ≤ (box d k).card := by
  refine (Finset.card_le_card_of_injOn (fun u : U => (u : Site d)) (t := shift d c (box d k))
    (fun u hu => (Finset.mem_filter.mp hu).2.1) Subtype.val_injective.injOn).trans_eq ?_
  rw [shift, Finset.card_map]

/-! ### Chebyshev for counts with the moments of independent copies -/

lemma chebyshev_pairs {Ω ι : Type*} [Fintype Ω] [DecidableEq ι] (p : Ω → ℝ) (hp : ∀ y, 0 ≤ p y)
    (hp1 : ∑ y, p y = 1) (C : Finset ι) (X : ι → Ω → ℝ) (M B t : ℝ) (ht : 0 < t)
    (hX : ∀ c ∈ C, ∀ y, 0 ≤ X c y ∧ X c y ≤ B) (h1 : ∀ c ∈ C, ∑ y, p y * X c y = M)
    (h2 : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∑ y, p y * (X c y * X c' y) = M ^ 2) :
    ∑ y ∈ Finset.univ.filter (fun y => ∑ c ∈ C, X c y < C.card * M - t), p y
      ≤ C.card * B ^ 2 / t ^ 2 := by
  have hexp : ∀ c ∈ C, ∀ c' ∈ C, ∑ y, p y * ((X c y - M) * (X c' y - M))
      = ∑ y, p y * (X c y * X c' y) - M ^ 2 := by
    intro c hc c' hc'
    have e : ∀ y, p y * ((X c y - M) * (X c' y - M))
        = p y * (X c y * X c' y) - M * (p y * X c y) - M * (p y * X c' y) + M ^ 2 * p y :=
      fun y => by ring
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h1 c hc,
      h1 c' hc', hp1]
    ring
  have hvar : ∑ y, p y * (∑ c ∈ C, (X c y - M)) ^ 2 ≤ C.card * B ^ 2 := by
    have e : ∑ y, p y * (∑ c ∈ C, (X c y - M)) ^ 2
        = ∑ c ∈ C, ∑ c' ∈ C, ∑ y, p y * ((X c y - M) * (X c' y - M)) := by
      have e' : ∀ y, p y * (∑ c ∈ C, (X c y - M)) ^ 2
          = ∑ c ∈ C, ∑ c' ∈ C, p y * ((X c y - M) * (X c' y - M)) := fun y => by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp only [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun y _ => e' y, Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    rw [e, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul C _ _ fun c hc => ?_
    rw [Finset.sum_eq_single_of_mem c hc fun c' hc' h => by
      rw [hexp c hc c' hc', h2 c hc c' hc' h.symm, sub_self], hexp c hc c hc]
    have : ∑ y, p y * (X c y * X c y) ≤ ∑ y, p y * B ^ 2 :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_self_le_mul_self (hX c hc y).1 (hX c hc y).2) (hp y)
    rw [← Finset.sum_mul, hp1, one_mul] at this
    nlinarith [sq_nonneg M]
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans ?_ hvar
  refine le_trans (Finset.sum_le_sum fun y hy => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun y _ _ => mul_nonneg (hp y) (sq_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ (hp y)
  have h := (Finset.mem_filter.mp hy).2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  nlinarith [mul_self_le_mul_self ht.le
    (show t ≤ (C.card : ℝ) * M - ∑ c ∈ C, X c y by linarith)]

/-! ### The upper tail from the lower tail and the mean -/

lemma upper_of_lower {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (p X : ∀ n, Ω n → ℝ) (m : ℝ)
    (hp : ∀ n y, 0 ≤ p n y) (hp1 : ∀ n, ∑ y, p n y = 1) (hX : ∀ n y, 0 ≤ X n y ∧ X n y ≤ 1)
    (hmean : Tendsto (fun n => ∑ y, p n y * X n y) atTop (𝓝 m))
    (hlow : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      ∑ y ∈ Finset.univ.filter (fun y => X n y < m - δ), p n y) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      ∑ y ∈ Finset.univ.filter (fun y => m + ε < X n y), p n y) atTop (𝓝 0) := by
  intro ε hε
  have hm : m ≤ 1 := le_of_tendsto' hmean fun n =>
    (Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hp n y) (hX n y).2).trans_eq (hp1 n)
  have key : ∀ δ : ℝ, 0 ≤ δ → ∀ n,
      ε * ∑ y ∈ Finset.univ.filter (fun y => m + ε < X n y), p n y
        ≤ (∑ y, p n y * X n y - m) + δ
          + ∑ y ∈ Finset.univ.filter (fun y => X n y < m - δ), p n y := by
    intro δ hδ n
    have e : (∑ y, p n y * X n y - m) + δ
          + ∑ y ∈ Finset.univ.filter (fun y => X n y < m - δ), p n y
        = ∑ y, (p n y * X n y - p n y * m + p n y * δ
            + if X n y < m - δ then p n y else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, hp1, one_mul, one_mul, Finset.sum_filter]
    rw [e, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h0 := hp n y
    have h1 := (hX n y).1
    split_ifs with hu hl hl
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left (show ε ≤ X n y - m + δ by linarith) h0]
    · nlinarith [mul_nonneg h0 (show 0 ≤ X n y - m + δ + 1 by linarith)]
    · nlinarith [mul_nonneg h0 (show 0 ≤ X n y - m + δ by linarith)]
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hη' : 0 < ε * η / 3 := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp hmean) _ hη',
    (Metric.tendsto_nhds.mp (hlow _ hη')) _ hη'] with n h1 h2
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [sub_zero] at h2 ⊢
  have h3 := key _ hη'.le n
  have h4 := (abs_lt.mp h1).2
  have h5 := (abs_lt.mp h2).2
  rw [abs_of_nonneg (Finset.sum_nonneg fun y _ => hp n y)]
  refine lt_of_mul_lt_mul_left ?_ hε.le
  linarith

end ArwDensity
