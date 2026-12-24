import StoredChips.Network
import ArwStacks.ThermoMany
import StoredChips.ConcentrationSteps
import ArwStacks.Restriction

/-
Taken from `lean/arw-stacks/ArwStacks/ThermoMany.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
Step 2 of `t:thermo`, the part without probability (l.633-640): a configuration close to `ξ` with a
deviating density gives many disjoint cubes of side `r` on which `ξ` itself is detected.
-/

open ArwMonotonicity ArwDensity
open scoped Matrix Classical

open ArwStacks

namespace HeightStacks

namespace Th

variable {Ht : Type} [Alphabet Ht]

open ArwStacks.Th.ManyAux in
/-- `Many`. -/
theorem Many_holds : Many Ht := by
  intro hB d _ hd ρ hρ δ c ε σ hδ hc hε hσ r hr hDet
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
  have hB0 : (0 : ℝ) < topHgt Ht := by exact_mod_cast hB
  have hbit : ∀ b : Ht, |σ * (bitReal b - ρ)| ≤ topHgt Ht := by
    intro b
    rw [abs_mul, hσ1, one_mul, abs_le]
    constructor <;> linarith [hρ.1, hρ.2, bitReal_nonneg b, bitReal_le b]
  let U := cube d (r * q)
  let v : Site d → ℝ := fun x => if h : x ∈ U then σ * (bitReal (η ⟨x, h⟩) - ρ) else 0
  have hv1 : ∀ x, |v x| ≤ topHgt Ht := by
    intro x
    simp only [v]
    split
    · exact hbit _
    · rw [abs_zero]
      exact hB0.le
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
  have ha : ∀ k ∈ cube d q, a k ≤ topHgt Ht * (r : ℝ) ^ d := by
    intro k _
    refine (Finset.sum_le_sum (g := fun _ => ((topHgt Ht : ℕ) : ℝ)) fun x _ =>
      (le_abs_self _).trans (hv1 x)).trans_eq ?_
    rw [Finset.sum_const, hcardS, nsmul_eq_mul, Nat.cast_pow, mul_comm]
  have hδB : δ / topHgt Ht * (topHgt Ht * (r : ℝ) ^ d) = δ * (r : ℝ) ^ d := by
    rw [← mul_assoc, div_mul_cancel₀ _ hB0.ne']
  have hδB2 : δ / 2 * (r : ℝ) ^ d = δ / topHgt Ht / 2 * (topHgt Ht * (r : ℝ) ^ d) := by
    rw [div_right_comm, ← mul_assoc, div_mul_cancel₀ _ hB0.ne']
  have hlarge : δ / topHgt Ht * (topHgt Ht * (r : ℝ) ^ d) * (cube d q).card
      < ∑ k ∈ cube d q, a k := by
    rw [hδB, hcardI, ← sum_small hr v, hsumv, mul_assoc, ← hcardU]
    exact mul_lt_mul_of_pos_right hdev (by rw [hcardU]; exact mul_pos (pow_pos hr0 d) hmc)
  have hmany := many_large _ a (div_pos hδ hB0).le (mul_pos hB0 (pow_pos hr0 d)) ha hlarge
  rw [hcardI] at hmany
  let G := (cube d q).filter fun k => δ / topHgt Ht / 2 * (topHgt Ht * (r : ℝ) ^ d) ≤ a k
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
      exact (hδB2.trans_le (Finset.mem_filter.1 hk).2).trans_eq (Finset.sum_coe_sort A v).symm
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

end HeightStacks
