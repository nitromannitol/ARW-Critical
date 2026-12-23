/-
Quadratic interpolation on `3 ^ d` points: the weights are products of the three Lagrange weights at
`0`, `1`, `2` in each coordinate.
-/
import ArwStacks.PotentialNetCut

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

open PotentialNetCut

/-- The Lagrange weight of the point `i ∈ {0, 1, 2}` at `u`. -/
private noncomputable def lag (i : Fin 3) (u : ℝ) : ℝ :=
  ![(u - 1) * (u - 2) / 2, u * (2 - u), u * (u - 1) / 2] i

private lemma abs_lag (i : Fin 3) {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) : |lag i u| ≤ 1 := by
  have hu : 0 ≤ u * (2 - u) := mul_nonneg h0 (by linarith)
  rw [abs_le]
  unfold lag
  fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (u - 1), sq_nonneg (2 * u - 3),
    sq_nonneg (2 * u - 1)]

private lemma sum_lag (u a b : ℝ) {m : ℕ} (hm : m ≤ 2) :
    ∑ i : Fin 3, lag i u * (a + b * ((i : ℕ) : ℝ)) ^ m = (a + b * u) ^ m := by
  unfold lag
  rw [Fin.sum_univ_three]
  interval_cases m <;> simp <;> ring

private lemma monomial {d : ℕ} (u a : Fin d → ℝ) (b : ℝ) (m : Fin d → ℕ) (hm : ∀ j, m j ≤ 2) :
    ∑ e : Fin d → Fin 3, (∏ j, lag (e j) (u j)) * ∏ j, (a j + b * ((e j : ℕ) : ℝ)) ^ m j
      = ∏ j, (a j + b * u j) ^ m j := by
  simp_rw [← Finset.prod_mul_distrib, ← fun j => sum_lag (u j) (a j) b (hm j)]
  exact (Fintype.prod_sum fun j i => lag i (u j) * (a j + b * ((i : ℕ) : ℝ)) ^ m j).symm

private lemma prod_single {d : ℕ} (f : Fin d → ℝ) (k : Fin d) :
    ∏ j, f j ^ (Pi.single k 1 : Fin d → ℕ) j = f k := by
  rw [Finset.prod_eq_single k (fun j _ h => by rw [Pi.single_eq_of_ne h, pow_zero])
    (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, pow_one]

theorem NetInterp_of : NetInterp := by
  intro d
  refine ⟨3 ^ d, by positivity, fun t ht c y hy => ?_⟩
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  set u : Fin d → ℝ := fun j => ((y j : ℝ) - c j) / t with hu
  have hu0 : ∀ j, 0 ≤ u j ∧ u j ≤ 2 := fun j => by
    have h1 : (c j : ℝ) ≤ y j := by exact_mod_cast (hy j).1
    have h2 : (y j : ℝ) ≤ c j + 2 * t := by exact_mod_cast (hy j).2
    refine ⟨div_nonneg (by linarith) ht0.le, ?_⟩
    rw [hu]
    dsimp only
    rw [div_le_iff₀ ht0]
    linarith
  set w : (Fin d → Fin 3) → ℝ := fun e => ∏ j, lag (e j) (u j) with hw
  refine ⟨w, ?_, fun p hp => ?_⟩
  · refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun e _ => ?_).trans (by simp)
    rw [hw]
    dsimp only
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => abs_lag _ (hu0 j).1 (hu0 j).2
  set pt : (Fin d → Fin 3) → Site d := fun e => c + fun k => (t : ℤ) * ((e k : ℕ) : ℤ) with hpt
  have hptr : ∀ e j, ((pt e j : ℤ) : ℝ) = (c j : ℝ) + t * ((e j : ℕ) : ℝ) := fun e j => by
    simp [hpt]
  have hyu : ∀ j, (c j : ℝ) + t * u j = y j := fun j => by
    rw [hu]
    dsimp only
    rw [mul_div_cancel₀ _ ht0.ne']
    ring
  have mono : ∀ m : Fin d → ℕ, (∀ j, m j ≤ 2) →
      ∑ e, w e * ∏ j, (pt e j : ℝ) ^ m j = ∏ j, (y j : ℝ) ^ m j := by
    intro m hm
    have h := monomial u (fun j => (c j : ℝ)) t m hm
    simp only [hyu] at h
    simpa only [hw, hptr] using h
  have h0 : ∑ e, w e = 1 := by simpa using mono 0 fun _ => Nat.zero_le _
  have hle : ∀ k j : Fin d, (Pi.single k 1 : Fin d → ℕ) j ≤ 1 := fun k j => by
    rw [Pi.single_apply]
    split_ifs <;> omega
  have h1 : ∀ k, ∑ e, w e * (pt e k : ℝ) = y k := fun k => by
    have h := mono (Pi.single k 1) fun j => (hle k j).trans one_le_two
    simpa only [prod_single] using h
  have h2 : ∀ k l, ∑ e, w e * ((pt e k : ℝ) * (pt e l : ℝ)) = (y k : ℝ) * y l := fun k l => by
    have h := mono (Pi.single k 1 + Pi.single l 1) fun j => by
      have h1 := hle k j
      have h2 := hle l j
      rw [Pi.add_apply]
      omega
    simpa only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_single] using h
  obtain ⟨a, b, q, hpq⟩ := hp
  change p y = ∑ e, w e * p (pt e)
  have e1 : ∑ e, w e * ∑ k, b k * (pt e k : ℝ) = ∑ k, b k * (y k : ℝ) := by
    simp_rw [Finset.mul_sum, ← h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => by ring
  have e2 : ∑ e, w e * ∑ k, ∑ l, q k l * ((pt e k : ℝ) * (pt e l : ℝ))
      = ∑ k, ∑ l, q k l * ((y k : ℝ) * (y l : ℝ)) := by
    simp_rw [Finset.mul_sum, ← h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e _ => by ring
  simp only [hpq, mul_add, Finset.sum_add_distrib, e1, e2]
  rw [← Finset.sum_mul, h0, one_mul]

end ArwStacks
