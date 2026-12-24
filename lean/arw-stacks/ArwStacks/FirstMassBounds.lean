/-
`MassBounds` of `FirstCut.lean`: `D_r(1)` of a cube is of order one (l.612).

The lower bound compares the potential of one with the product of `(x k + 1) (r - x k)`, which
vanishes on the outer boundary of the cube.
-/
import ArwStacks.FirstCut
import ArwStacks.Restriction
import ArwStacks.GreenBasic

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Fi

/-- One factor of the barrier. -/
private def tent (r : ℕ) (t : ℤ) : ℝ := ((t : ℝ) + 1) * ((r : ℝ) - t)

/-- The barrier. -/
private def barrier (d r : ℕ) (x : Site d) : ℝ := ∏ k, tent r (x k)

private lemma tent_nonneg {r : ℕ} {t : ℤ} (h0 : 0 ≤ t) (h1 : t < r) : 0 ≤ tent r t := by
  have a : (0 : ℝ) ≤ t := by exact_mod_cast h0
  have b : (t : ℝ) ≤ r := by exact_mod_cast h1.le
  exact mul_nonneg (by linarith) (by linarith)

private lemma tent_le (r : ℕ) (t : ℤ) : tent r t ≤ (((r : ℝ) + 1) / 2) ^ 2 := by
  unfold tent
  nlinarith [sq_nonneg (((t : ℝ) + 1) - ((r : ℝ) - t))]

/-- The sum of the barrier over the two neighbours in one direction. -/
private lemma barrier_nbr {d r : ℕ} (x : Site d) (i : Fin d) :
    barrier d r (nbr x (i, true)) + barrier d r (nbr x (i, false))
      = 2 * barrier d r x - 2 * ∏ k ∈ Finset.univ.erase i, tent r (x k) := by
  have h : ∀ s : Bool, barrier d r (nbr x (i, s))
      = tent r (x i + if s then 1 else -1) * ∏ k ∈ Finset.univ.erase i, tent r (x k) := by
    intro s
    unfold barrier
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [nbr]
    · refine Finset.prod_congr rfl fun k hk => ?_
      simp [nbr, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have h0 : barrier d r x = tent r (x i) * ∏ k ∈ Finset.univ.erase i, tent r (x k) :=
    (Finset.mul_prod_erase _ (fun k => tent r (x k)) (Finset.mem_univ i)).symm
  rw [h, h, h0]
  simp only [tent, ite_true, Bool.false_eq_true, ite_false]
  push_cast
  ring

private lemma sum_tent (m n : ℕ) :
    ∑ t ∈ Finset.range n, ((t : ℝ) + 1) * ((m : ℝ) - t)
      = (n : ℝ) * (n + 1) * (3 * m - 2 * n + 2) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_barrier (d r : ℕ) :
    ∑ x ∈ cube d r, barrier d r x = ((r : ℝ) * (r + 1) * (r + 2) / 6) ^ d := by
  have h1 : ∑ t ∈ Finset.Ico (0 : ℤ) r, tent r t = (r : ℝ) * (r + 1) * (r + 2) / 6 := by
    have h2 : Finset.Ico (0 : ℤ) r = (Finset.range r).map Nat.castEmbedding := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
      constructor
      · intro h
        exact ⟨t.toNat, by omega, by omega⟩
      · rintro ⟨n, hn, rfl⟩
        omega
    rw [h2, Finset.sum_map]
    simp only [tent, Nat.castEmbedding_apply, Int.cast_natCast]
    rw [sum_tent]
    ring
  unfold cube barrier
  rw [Finset.sum_prod_piFinset (Finset.Ico (0 : ℤ) r) fun _ t => tent r t,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]

theorem MassBounds_of : MassBounds := by
  intro d _ hd
  obtain ⟨C, hC, hG⟩ := GreenBasicAll_holds d hd
  refine ⟨4 ^ (d - 1) / 6 ^ d, C, by positivity, 1, fun r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsub : cube d r ⊆ ArwDensity.shift d 0 (cube d r) := fun x hx =>
    Finset.mem_map.2 ⟨x, hx, by simp⟩
  have hG' := hG r hr 0 (cube d r) hsub
  have hnonneg : ∀ i : cube d r, 0 ≤ pot d (cube d r) (fun _ => 1) i := fun i => by
    unfold pot Matrix.mulVec dotProduct
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hG'.2 i j).1 zero_le_one
  have hcard : (cube d r).card = r ^ d := by simp [cube, Fintype.card_piFinset]
  have habs : ∑ x, |pot d (cube d r) (fun _ => 1) x| = ∑ x, pot d (cube d r) (fun _ => 1) x :=
    Finset.sum_congr rfl fun x _ => abs_of_nonneg (hnonneg x)
  have hd1 : d - 1 + 1 = d := by omega
  set B : ℝ := ((((r : ℝ) + 1) / 2) ^ 2) ^ (d - 1) with hB
  have hB0 : 0 < B := by positivity
  -- the barrier is at most `B` times the potential of one
  have hbar : ∀ i : cube d r, barrier d r i.1 ≤ B * pot d (cube d r) (fun _ => 1) i := by
    set f : Site d → ℝ := fun x => if x ∈ cube d r then barrier d r x else 0 with hf
    have hmem : ∀ x : Site d, x ∈ cube d r ↔ ∀ k, 0 ≤ x k ∧ x k < r := fun x => by
      simp [cube, Fintype.mem_piFinset]
    have hfnbr : ∀ i : cube d r, ∀ a, f (nbr i.1 a) = barrier d r (nbr i.1 a) := by
      intro i a
      by_cases h : nbr i.1 a ∈ cube d r
      · simp only [hf, h, ite_true]
      simp only [hf, h, ite_false]
      have hi := (hmem i.1).1 i.2
      obtain ⟨k, hk⟩ := not_forall.1 (mt (hmem _).2 h)
      have hka : k = a.1 := by
        by_contra hne
        exact hk (by simpa [nbr, Function.update_of_ne hne] using hi k)
      have h0 : tent r (nbr i.1 a k) = 0 := by
        subst hka
        have hik := hi a.1
        have hv : nbr i.1 a a.1 = -1 ∨ nbr i.1 a a.1 = r := by
          rcases a with ⟨j, s⟩
          cases s <;> simp [nbr] at hk hik ⊢ <;> omega
        unfold tent
        rcases hv with hv | hv <;> rw [hv] <;> push_cast <;> ring
      exact (Finset.prod_eq_zero (Finset.mem_univ k) h0).symm
    have hstep : ∀ i : cube d r, barrier d r i.1 - (walk d (cube d r) *ᵥ fun j => f j) i
        ≤ B := by
      intro i
      have hi := (hmem i.1).1 i.2
      rw [Restrict.walk_mulVec (cube d r) f (fun x hx => by simp only [hf, hx, ite_false]) i]
      have hsum : ∑ a : Fin d × Bool, f (nbr i.1 a)
          = 2 * d * barrier d r i.1 - 2 * ∑ k, ∏ l ∈ Finset.univ.erase k, tent r (i.1 l) := by
        rw [Finset.sum_congr rfl fun a _ => hfnbr i a, Fintype.sum_prod_type,
          Finset.sum_congr rfl fun k _ => (Fintype.sum_bool _).trans (barrier_nbr i.1 k),
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have hprod : ∀ k : Fin d, ∏ l ∈ Finset.univ.erase k, tent r (i.1 l) ≤ B := by
        intro k
        refine (Finset.prod_le_prod₀ (fun l _ => tent_nonneg (hi l).1 (hi l).2)
          fun l _ => tent_le r (i.1 l)).trans_eq ?_
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
          Fintype.card_fin]
      have hS : ∑ k, ∏ l ∈ Finset.univ.erase k, tent r (i.1 l) ≤ d * B := by
        refine (Finset.sum_le_sum fun k _ => hprod k).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
      unfold nbrAvg
      rw [hsum, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      linarith
    have h := Restrict.nonneg_of_super (cube d r)
      (B • pot d (cube d r) (fun _ => 1) - fun j : cube d r => f j) (fun i => by
        have h1 := Restrict.pot_eq (cube d r) (fun _ => 1) i
        have h2 := hstep i
        have h3 : f i.1 = barrier d r i.1 := by simp only [hf, i.2, ite_true]
        have h4 : B * pot d (cube d r) (fun _ => 1) i
            - B * (walk d (cube d r) *ᵥ pot d (cube d r) (fun _ => 1)) i = B := by
          rw [← mul_sub, h1, mul_one]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith)
    intro i
    have h1 := h i
    have h3 : f i.1 = barrier d r i.1 := by simp only [hf, i.2, ite_true]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    linarith
  unfold dAbs
  rw [habs, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · have h1 : ((r : ℝ) * (r + 1) * (r + 2) / 6) ^ d
        ≤ B * ∑ x, pot d (cube d r) (fun _ => 1) x := by
      rw [← sum_barrier, ← Finset.sum_coe_sort (cube d r), Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hbar i
    have h2 : (4 : ℝ) ^ (d - 1) / 6 ^ d * (r : ℝ) ^ (d + 2) * B
        ≤ ((r : ℝ) * (r + 1) * (r + 2) / 6) ^ d := by
      have h3 : (4 : ℝ) ^ (d - 1) * B = (((r : ℝ) + 1) ^ 2) ^ (d - 1) := by
        rw [hB, ← mul_pow]
        congr 1; ring
      have h4 : (r : ℝ) * (r + 1) ^ 2 ≤ r * (r + 1) * (r + 2) := by
        nlinarith [mul_pos hr0 (add_pos hr0 one_pos)]
      have h5 : (r : ℝ) ^ (d + 2) * (((r : ℝ) + 1) ^ 2) ^ (d - 1)
          ≤ ((r : ℝ) * (r + 1) ^ 2) ^ d := by
        have h6 : ((r : ℝ) * (r + 1) ^ 2) ^ d
            = (r : ℝ) ^ d * (((r : ℝ) + 1) ^ 2) ^ (d - 1) * (((r : ℝ) + 1) ^ 2) := by
          rw [mul_pow, mul_assoc, ← pow_succ, hd1]
        rw [h6, pow_add, mul_right_comm]
        gcongr
        linarith
      calc (4 : ℝ) ^ (d - 1) / 6 ^ d * (r : ℝ) ^ (d + 2) * B
          = (r : ℝ) ^ (d + 2) * ((4 : ℝ) ^ (d - 1) * B) / 6 ^ d := by ring
        _ ≤ ((r : ℝ) * (r + 1) * (r + 2)) ^ d / 6 ^ d := by
            rw [h3]
            exact div_le_div_of_nonneg_right
              (h5.trans (pow_le_pow_left₀ (by positivity) h4 d)) (by positivity)
        _ = _ := (div_pow _ _ _).symm
    have h7 := h2.trans h1
    rw [mul_comm B] at h7
    exact le_of_mul_le_mul_right h7 hB0
  · have h1 := Finset.sum_le_card_nsmul Finset.univ
      (fun x => pot d (cube d r) (fun _ => 1) x) (C * (r : ℝ) ^ 2) fun x _ => hG'.1 x
    rw [Finset.card_univ, Fintype.card_coe, hcard, nsmul_eq_mul, Nat.cast_pow] at h1
    refine h1.trans_eq ?_
    rw [pow_add]; ring

end Fi

end ArwStacks
