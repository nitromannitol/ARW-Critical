/-
The cube of side `r` cut into tiles of side `s`: the mean deviation of the number of particles on a
tile from a given number.  Used for the sine coefficients of the wired configuration.
-/
import Incompressibility.Pieces
import ArwDensity.Means
import ArwDensity.FamilyWired

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility.Mode

variable {d : ℕ}

lemma prod_sin_sub (t : Finset (Fin d)) (a b : Fin d → ℝ) :
    |∏ i ∈ t, Real.sin (a i) - ∏ i ∈ t, Real.sin (b i)| ≤ ∑ i ∈ t, |a i - b i| := by
  induction t using Finset.induction with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    set P := ∏ i ∈ t, Real.sin (a i)
    set Q := ∏ i ∈ t, Real.sin (b i)
    have hP : |P| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_sin_le_one _
    have h : Real.sin (a j) * P - Real.sin (b j) * Q
        = (Real.sin (a j) - Real.sin (b j)) * P + Real.sin (b j) * (P - Q) := by ring
    rw [h]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hP).trans (Real.abs_sin_sub_sin_le _ _)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans ih

lemma bit_mono : Monotone bitReal := by
  intro a b h
  revert h
  cases a <;> cases b <;> simp [bitReal]

lemma tile_le {p : (V : Finset (Site d)) → (V → Bool) → ℝ} (hp : Family d p)
    (z : Site d) (W U : Finset (Site d)) (h : ArwDensity.shift d z W ⊆ U) (g : ℝ → ℝ)
    (hg : Monotone g) :
    ∑ y : W → Bool, p W y * g (∑ w, bitReal (y w)) ≤
      ∑ x : U → Bool, p U x * g (∑ w : W,
        bitReal (x ⟨(w : Site d) + z, h (Finset.mem_map_of_mem _ w.2)⟩)) := by
  set V := ArwDensity.shift d z W with hV
  let e : W ≃ V := (Equiv.addRight z).subtypeEquiv fun a => by
    simp [hV, ArwDensity.shift, Finset.mem_map_equiv]
  let F : (V → Bool) → ℝ := fun y => g (∑ w : W, bitReal (y (e w)))
  have hF : Monotone F := fun y y' hy => hg (Finset.sum_le_sum fun w _ => bit_mono (hy (e w)))
  have h1 := hp.mono V U h F hF
  have hl : ∑ y : V → Bool, F y * p V y
      = ∑ y : W → Bool, p W y * g (∑ w, bitReal (y w)) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun y => ?_
    have hc : p V y = p W (fun w => y (e w)) := hp.cov z W y
    rw [hc, mul_comm]
    rfl
  have hr : ∑ y : V → Bool, F y * marginal (fun u : V => (⟨u, h u.2⟩ : U)) (p U) y
      = ∑ x : U → Bool, p U x * F (x ∘ fun u : V => (⟨u, h u.2⟩ : U)) := by
    rw [← Finset.sum_fiberwise Finset.univ
      (fun x : U → Bool => x ∘ fun u : V => (⟨u, h u.2⟩ : U))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [marginal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2, mul_comm]
  rw [hl, hr] at h1
  exact h1

/-- The corner of the tile number `j` of side `s`. -/
def tau (s : ℕ) (j : Site d) : Site d := fun i => (s : ℤ) * j i

lemma mem_tile (s : ℕ) (j z : Site d) :
    z ∈ ArwDensity.shift d (tau s j) (cube d s) ↔
      ∀ i, (s : ℤ) * j i ≤ z i ∧ z i < s * j i + s := by
  simp only [ArwDensity.shift, cube, Finset.mem_map_equiv, Equiv.addRight_symm,
    Equiv.coe_addRight, Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply, Pi.neg_apply, tau]
  exact forall_congr' fun i => by omega

lemma tile_sub {n s r : ℕ} (hr : n * s ≤ r) {j : Site d} (hj : j ∈ cube d n) :
    ArwDensity.shift d (tau s j) (cube d s) ⊆ cube d r := by
  intro z hz
  rw [mem_tile] at hz
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
  have hj' := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hj i)
  have h1 : (0 : ℤ) ≤ s * j i := mul_nonneg (by positivity) hj'.1
  have h2 : (s : ℤ) * (j i + 1) ≤ s * n :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h3 : (n : ℤ) * s ≤ r := by exact_mod_cast hr
  constructor
  · exact h1.trans (hz i).1
  · linarith [(hz i).2]

lemma tile_disjoint (s : ℕ) (J : Set (Site d)) :
    J.PairwiseDisjoint fun j => ArwDensity.shift d (tau s j) (cube d s) := by
  intro j _ j' _ hne
  refine Finset.disjoint_left.2 fun z hz hz' => hne (funext fun i => ?_)
  rw [mem_tile] at hz hz'
  have key : ∀ a b : ℤ, (s : ℤ) * a ≤ z i → z i < s * b + s → a ≤ b := by
    intro a b h1 h2
    by_contra h
    have : (s : ℤ) * (b + 1) ≤ s * a :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  exact le_antisymm (key _ _ (hz i).1 (hz' i).2) (key _ _ (hz' i).1 (hz i).2)

lemma sum_tile (z : Site d) (s : ℕ) (f : Site d → ℝ) :
    ∑ a ∈ ArwDensity.shift d z (cube d s), f a = ∑ w : cube d s, f ((w : Site d) + z) := by
  rw [ArwDensity.shift, Finset.sum_map]
  exact (Finset.sum_coe_sort (cube d s) fun a => f (a + z)).symm

lemma card_cube' (n : ℕ) : (cube d n).card = n ^ d := by
  simp [cube, Fintype.card_piFinset]

/-- The configuration as a function on all sites. -/
noncomputable def ext0 (U : Finset (Site d)) (x : U → Bool) (z : Site d) : ℝ :=
  if h : z ∈ U then bitReal (x ⟨z, h⟩) else 0

lemma ext0_mem (U : Finset (Site d)) (x : U → Bool) (z : U) :
    ext0 U x z = bitReal (x z) := by
  simp [ext0, z.2]

lemma ext0_bounds (U : Finset (Site d)) (x : U → Bool) (z : Site d) :
    0 ≤ ext0 U x z ∧ ext0 U x z ≤ 1 := by
  unfold ext0 bitReal
  split_ifs <;> norm_num

/-- The mean number of particles on `V`. -/
noncomputable def meanN (p : (V : Finset (Site d)) → (V → Bool) → ℝ)
    (V : Finset (Site d)) : ℝ :=
  ∑ x : V → Bool, p V x * ∑ z, bitReal (x z)

lemma tile_dev {p : (V : Finset (Site d)) → (V → Bool) → ℝ} (hp : Family d p)
    {n s r : ℕ} (hr : n * s ≤ r) {j : Site d} (hj : j ∈ cube d n) (c : ℝ) :
    ∑ x : cube d r → Bool,
        p (cube d r) x * |∑ w : cube d s, ext0 (cube d r) x ((w : Site d) + tau s j) - c| ≤
      meanN p (cube d r) - ((n : ℝ) ^ d - 1) * meanN p (cube d s) - c
        + 2 * ∑ y : cube d s → Bool, p (cube d s) y * |∑ w, bitReal (y w) - c| := by
  set N : Site d → (cube d r → Bool) → ℝ :=
    fun i x => ∑ w : cube d s, ext0 (cube d r) x ((w : Site d) + tau s i) with hN
  have hle : ∀ i ∈ cube d n, ∀ g : ℝ → ℝ, Monotone g →
      ∑ y : cube d s → Bool, p (cube d s) y * g (∑ w, bitReal (y w)) ≤
        ∑ x : cube d r → Bool, p (cube d r) x * g (N i x) := by
    intro i hi g hg
    refine (tile_le hp (tau s i) (cube d s) (cube d r) (tile_sub hr hi) g hg).trans
      (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    refine congrArg _ (congrArg g (Finset.sum_congr rfl fun w _ => ?_))
    exact (ext0_mem (cube d r) x ⟨_, tile_sub hr hi (Finset.mem_map_of_mem _ w.2)⟩).symm
  have hsum : ∑ i ∈ cube d n, ∑ x, p (cube d r) x * N i x ≤ meanN p (cube d r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg _ _)
    have h1 : ∑ i ∈ cube d n, N i x = ∑ a ∈ (cube d n).biUnion
        (fun i => ArwDensity.shift d (tau s i) (cube d s)), ext0 (cube d r) x a := by
      rw [Finset.sum_biUnion (tile_disjoint s _)]
      exact Finset.sum_congr rfl fun i _ => (sum_tile _ _ _).symm
    have h2 : ∑ z : cube d r, bitReal (x z) = ∑ a ∈ cube d r, ext0 (cube d r) x a := by
      rw [← Finset.sum_coe_sort (cube d r)]
      exact Finset.sum_congr rfl fun z _ => (ext0_mem _ _ _).symm
    rw [h1, h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.2 fun i hi => tile_sub hr hi) fun a _ _ => (ext0_bounds _ _ _).1
  have hmean : ∑ x, p (cube d r) x * N j x ≤
      meanN p (cube d r) - ((n : ℝ) ^ d - 1) * meanN p (cube d s) := by
    have h1 : ∑ i ∈ (cube d n).erase j, meanN p (cube d s) ≤
        ∑ i ∈ (cube d n).erase j, ∑ x, p (cube d r) x * N i x :=
      Finset.sum_le_sum fun i hi => hle i (Finset.mem_of_mem_erase hi) id monotone_id
    have h2 : (((cube d n).erase j).card : ℝ) = (n : ℝ) ^ d - 1 := by
      rw [Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.2 ⟨j, hj⟩), card_cube']
      push_cast
      rfl
    rw [Finset.sum_const, nsmul_eq_mul, h2] at h1
    rw [← Finset.add_sum_erase _ _ hj] at hsum
    linarith
  have hlow : ∑ x, p (cube d r) x * max (c - N j x) 0 ≤
      ∑ y : cube d s → Bool, p (cube d s) y * |∑ w, bitReal (y w) - c| := by
    have h1 := hle j hj (fun t => -max (c - t) 0)
      (fun a b hab => neg_le_neg (max_le_max (by linarith) le_rfl))
    simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h1
    refine h1.trans (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (max_le ?_ (abs_nonneg _)) (hp.nonneg _ _))
    rw [abs_sub_comm]
    exact le_abs_self _
  have habs : ∀ t : ℝ, |t - c| = t - c + 2 * max (c - t) 0 := by
    intro t
    rcases le_total c t with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
  have hsplit : ∑ x : cube d r → Bool, p (cube d r) x * |N j x - c| =
      ∑ x, p (cube d r) x * N j x - c + 2 * ∑ x, p (cube d r) x * max (c - N j x) 0 := by
    have h1 : ∀ x : cube d r → Bool, p (cube d r) x * |N j x - c| =
        p (cube d r) x * N j x - p (cube d r) x * c
          + 2 * (p (cube d r) x * max (c - N j x) 0) := by
      intro x
      rw [habs]
      ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp.sum_one, one_mul]
  change ∑ x : cube d r → Bool, p (cube d r) x * |N j x - c| ≤ _
  rw [hsplit]
  linarith

end ArwIncompressibility.Mode
