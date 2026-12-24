/-
Step 2 of `t:thermo`, the part without probability (l.633-640): a configuration close to `ξ` with a
deviating density gives many disjoint cubes of side `r` on which `ξ` itself is detected.
-/
import ArwStacks.ThermoCut
import ArwStacks.Restriction

open ArwMonotonicity ArwDensity
open scoped Matrix Classical

namespace ArwStacks

namespace Th

namespace ManyAux

variable {d : ℕ}

lemma mem_cube_iff {w : ℕ} {x : Site d} : x ∈ cube d w ↔ ∀ i, 0 ≤ x i ∧ x i < w := by
  simp [cube, Fintype.mem_piFinset]

lemma mem_shift_iff {w : ℕ} {z x : Site d} :
    x ∈ ArwDensity.shift d z (cube d w) ↔ ∀ i, 0 ≤ x i - z i ∧ x i - z i < w := by
  unfold ArwDensity.shift
  rw [Finset.mem_map_equiv, mem_cube_iff]
  simp [sub_eq_add_neg]

lemma card_cube_pow (w : ℕ) : (cube d w).card = w ^ d := by
  simp [cube, Fintype.card_piFinset]

/-- The corner of the small cube with index `k`. -/
def corner (r : ℕ) (k : Site d) : Site d := fun i => (r : ℤ) * k i

lemma corner_injective {r : ℕ} (hr : 1 ≤ r) : Function.Injective (corner (d := d) r) := by
  intro k k' h
  funext i
  have h0 : (r : ℤ) ≠ 0 := by omega
  exact mul_left_cancel₀ h0 (congrFun h i)

lemma small_sub {r q : ℕ} {k : Site d} (hk : k ∈ cube d q) :
    ArwDensity.shift d (corner r k) (cube d r) ⊆ cube d (r * q) := by
  intro x hx
  rw [mem_cube_iff]
  intro i
  have h1 := mem_shift_iff.1 hx i
  have h2 := mem_cube_iff.1 hk i
  unfold corner at h1
  have h3 : (r : ℤ) * (k i + 1) ≤ (r : ℤ) * (q : ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg r)
  have h5 : 0 ≤ (r : ℤ) * k i := mul_nonneg (Int.natCast_nonneg r) h2.1
  rw [mul_add, mul_one] at h3
  rw [Nat.cast_mul]
  omega

lemma small_disjoint {r : ℕ} {k k' : Site d} (h : k ≠ k') :
    Disjoint (ArwDensity.shift d (corner r k) (cube d r))
      (ArwDensity.shift d (corner r k') (cube d r)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  refine h (funext fun i => ?_)
  have h1 := mem_shift_iff.1 hx i
  have h2 := mem_shift_iff.1 hx' i
  unfold corner at h1 h2
  have key : ∀ a b : ℤ, 0 ≤ x i - (r : ℤ) * a → x i - (r : ℤ) * b < r → a < b + 1 := by
    intro a b ha hb
    refine lt_of_mul_lt_mul_left ?_ (Int.natCast_nonneg r)
    rw [mul_add, mul_one]
    omega
  have h3 := key _ _ h1.1 h2.2
  have h4 := key _ _ h2.1 h1.2
  omega

/-- The small cubes cover the large one. -/
lemma small_cover {r q : ℕ} (hr : 1 ≤ r) :
    cube d (r * q)
      = (cube d q).biUnion fun k => ArwDensity.shift d (corner r k) (cube d r) := by
  refine Finset.Subset.antisymm (fun x hx => ?_) (Finset.biUnion_subset.2 fun k hk => small_sub hk)
  have hr0 : (0 : ℤ) < r := by omega
  rw [Finset.mem_biUnion]
  refine ⟨fun i => x i / (r : ℤ), mem_cube_iff.2 fun i => ?_, mem_shift_iff.2 fun i => ?_⟩
  · have h := mem_cube_iff.1 hx i
    refine ⟨Int.ediv_nonneg h.1 hr0.le, Int.ediv_lt_of_lt_mul hr0 ?_⟩
    refine h.2.trans_eq ?_
    push_cast
    ring
  · have h : x i - (r : ℤ) * (x i / (r : ℤ)) = x i % (r : ℤ) := (Int.emod_def _ _).symm
    unfold corner
    rw [h]
    exact ⟨Int.emod_nonneg _ hr0.ne', Int.emod_lt_of_pos _ hr0⟩

lemma sum_small {r q : ℕ} (hr : 1 ≤ r) (f : Site d → ℝ) :
    ∑ x ∈ cube d (r * q), f x
      = ∑ k ∈ cube d q, ∑ x ∈ ArwDensity.shift d (corner r k) (cube d r), f x := by
  rw [small_cover hr, Finset.sum_biUnion]
  exact fun k _ k' _ h => small_disjoint h

/-- If numbers at most `M` have mean above `δ M`, then a proportion `δ / 2` of them is at least
`δ / 2 * M`. -/
lemma many_large {ι : Type*} (s : Finset ι) (a : ι → ℝ) {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 < M)
    (ha : ∀ k ∈ s, a k ≤ M) (h : δ * M * s.card < ∑ k ∈ s, a k) :
    δ / 2 * (s.card : ℝ) ≤ (s.filter fun k => δ / 2 * M ≤ a k).card := by
  have h1 : ∑ k ∈ s, a k ≤ ∑ k ∈ s, ((if δ / 2 * M ≤ a k then M else 0) + δ / 2 * M) := by
    refine Finset.sum_le_sum fun k hk => ?_
    split
    · exact (ha k hk).trans (le_add_of_nonneg_right (by positivity))
    · rw [zero_add]
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
    Finset.sum_const, add_zero, nsmul_eq_mul, nsmul_eq_mul] at h1
  have h2 : (δ / 2 * (s.card : ℝ)) * M
      ≤ ((s.filter fun k => δ / 2 * M ≤ a k).card : ℝ) * M := by
    linarith
  exact le_of_mul_le_mul_right h2 hM

/-- A bound for the potential on a set gives twice the bound on a subset. -/
lemma pot_sub_le (hd : 1 ≤ d) {U A : Finset (Site d)} (h : A ⊆ U) (u : U → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hu : ∀ x, |pot d U u x| ≤ M) (x : A) :
    |pot d A (fun y => u ⟨y.1, h y.2⟩) x| ≤ 2 * M := by
  refine (Restriction_holds d hd U A h u).2.2 M (fun y => ?_) x
  unfold ext0
  split
  · exact hu _
  · rwa [abs_zero]

end ManyAux

open ManyAux in
/-- `Many`. -/
theorem Many_holds : Many := by
  intro d _ hd ρ hρ δ c ε σ hδ hc hε hσ r hr hDet
  obtain ⟨q, hq⟩ := dvd_bigSide d r
  have hqm : q ^ d = manyCount d r := by
    rw [← bigSide_div_pow d hr, hq, Nat.mul_div_cancel_left q hr]
  have hrq : 0 < r * q := hq ▸ lt_of_lt_of_le hr (le_bigSide d hr)
  have hmc : (0 : ℝ) < ((manyCount d r : ℕ) : ℝ) := by
    rw [← hqm]
    exact_mod_cast pow_pos (Nat.pos_of_mul_pos_left hrq) d
  rw [hq]
  intro η ξ hfit hdev
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hbit : ∀ b : Bool, |σ * (bitReal b - ρ)| ≤ 1 := by
    intro b
    rw [abs_mul, hσ1, one_mul, abs_le]
    unfold bitReal
    split <;> constructor <;> linarith [hρ.1, hρ.2]
  let U := cube d (r * q)
  let v : Site d → ℝ := fun x => if h : x ∈ U then σ * (bitReal (η ⟨x, h⟩) - ρ) else 0
  have hv1 : ∀ x, |v x| ≤ 1 := by
    intro x
    simp only [v]
    split
    · exact hbit _
    · simp
  have hvU : ∀ x (h : x ∈ U), v x = σ * (bitReal (η ⟨x, h⟩) - ρ) := fun x h => dite_eq_left h
  -- the sum of `v` on the large cube
  have hcardU : (U.card : ℝ) = (r : ℝ) ^ d * ((manyCount d r : ℕ) : ℝ) := by
    simp only [U, card_cube_pow]
    rw [mul_pow, hqm, Nat.cast_mul, Nat.cast_pow]
  have hsumv : ∑ x ∈ U, v x = σ * dev d U ρ η * U.card := by
    have hne : (U.card : ℝ) ≠ 0 := by
      rw [hcardU]
      exact mul_ne_zero (pow_ne_zero d hr0.ne') hmc.ne'
    rw [← Finset.sum_coe_sort U v,
      Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hvU x.1 x.2,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, mul_assoc]
    unfold dev
    rw [sub_mul, div_mul_cancel₀ _ hne, mul_comm ρ]
  -- half of the small cubes have a deviating mean
  let a : Site d → ℝ := fun k => ∑ x ∈ ArwDensity.shift d (corner r k) (cube d r), v x
  have hcardS : ∀ z : Site d, (ArwDensity.shift d z (cube d r)).card = r ^ d := by
    intro z
    unfold ArwDensity.shift
    rw [Finset.card_map, card_cube_pow]
  have hcardI : (cube d q).card = manyCount d r := by
    rw [card_cube_pow, hqm]
  have ha : ∀ k ∈ cube d q, a k ≤ (r : ℝ) ^ d := by
    intro k _
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ =>
      (le_abs_self _).trans (hv1 x)).trans_eq ?_
    rw [Finset.sum_const, hcardS, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hlarge : δ * (r : ℝ) ^ d * (cube d q).card
      < ∑ k ∈ cube d q, a k := by
    rw [hcardI, ← sum_small hr v, hsumv, mul_assoc, ← hcardU]
    exact mul_lt_mul_of_pos_right hdev (by rw [hcardU]; exact mul_pos (pow_pos hr0 d) hmc)
  have hmany := many_large _ a hδ.le (pow_pos hr0 d) ha hlarge
  rw [hcardI] at hmany
  let G := (cube d q).filter fun k => δ / 2 * (r : ℝ) ^ d ≤ a k
  refine ⟨G.image (corner r), ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    exact small_sub (Finset.mem_filter.1 hk).1
  · intro z hz z' hz' hne
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hz'
    exact small_disjoint fun h => hne (congrArg _ h)
  · rw [Finset.card_image_of_injective _ (corner_injective hr)]
    exact hmany
  · intro z hz h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    let A := ArwDensity.shift d (corner r k) (cube d r)
    let vA : A → ℝ := fun x => v x
    let w : A → ℝ := fun x => σ * (bitReal (res d h ξ x) - ρ)
    let u : U → ℝ := fun y => bitReal (η y) - bitReal (ξ y)
    let uA : A → ℝ := fun y => u ⟨y.1, h y.2⟩
    have hdet : c * (r : ℝ) ^ (d + 2) ≤ ∑ x, max (pot d A vA x) 0 := by
      refine hDet (corner r k) vA (fun x => hv1 _) ?_
      exact (Finset.mem_filter.1 hk).2.trans_eq (Finset.sum_coe_sort A v).symm
    have hw : w = vA - σ • uA := by
      funext x
      simp only [w, vA, uA, u, res, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hvU x.1 (h x.2)]
      ring
    have hM : 0 ≤ ε * (r : ℝ) ^ 2 := by
      have h0 : (0 : Site d) ∈ U := mem_cube_iff.2 fun i =>
        ⟨le_rfl, Int.natCast_pos.2 hrq⟩
      exact (abs_nonneg _).trans (hfit ⟨0, h0⟩)
    have hpot : ∀ x, max (pot d A vA x) 0 - 2 * (ε * (r : ℝ) ^ 2) ≤ max (pot d A w x) 0 := by
      intro x
      have hu : |pot d A uA x| ≤ 2 * (ε * (r : ℝ) ^ 2) :=
        pot_sub_le (by omega) h u hM hfit x
      have hsplit : pot d A w x = pot d A vA x - σ * pot d A uA x := by
        unfold pot
        rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : σ * pot d A uA x ≤ 2 * (ε * (r : ℝ) ^ 2) := by
        refine (le_abs_self _).trans ?_
        rwa [abs_mul, hσ1, one_mul]
      rw [sub_le_iff_le_add]
      refine max_le ?_ (add_nonneg (le_max_right _ _) (by linarith))
      have := le_max_left (pot d A w x) 0
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpot x
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcardS,
      nsmul_eq_mul, Nat.cast_pow] at hsum
    have he : (r : ℝ) ^ d * (2 * (ε * (r : ℝ) ^ 2)) = 2 * ε * (r : ℝ) ^ (d + 2) := by
      rw [pow_add]
      ring
    have hle : 2 * ε * (r : ℝ) ^ (d + 2) ≤ c / 2 * (r : ℝ) ^ (d + 2) :=
      mul_le_mul_of_nonneg_right hε (by positivity)
    unfold dPos
    rw [le_div_iff₀ (pow_pos hr0 _)]
    change _ ≤ ∑ x, max (pot d A w x) 0
    linarith

end Th

end ArwStacks
