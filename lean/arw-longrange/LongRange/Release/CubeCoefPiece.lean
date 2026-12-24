import LongRange.StageBReleaseBasic

/-!
# Weighted sums over the cube, and the bound on the coefficients

A sum over `V → Bool` with a product weight `∏ i, w i (x i)`: the weights of one coordinate can be
exchanged for weights of mass one, a coordinate which is not read and whose weights add to zero kills
the sum, and the sum is at most the bound of the function times the total absolute mass. With these,
a function which reads the sites of `T` only has coefficients on subsets of `T` only, and their
absolute values add up to at most `3 ^ T.card` times the bound of the function.
-/

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A sum over the cube is the sum of its values at the two states of the coordinate `v`, averaged
with any two weights of mass one. -/
private lemma sum_update_avg (v : V) (u : Bool → ℝ) (hu : u true + u false = 1)
    (K : (V → Bool) → ℝ) :
    ∑ x : V → Bool, K x = ∑ x : V → Bool, u (x v) * ∑ b : Bool, K (Function.update x v b) := by
  let e : (V → Bool) × Bool → (V → Bool) × Bool := fun p => (Function.update p.1 v p.2, p.1 v)
  have he : Function.Involutive e := by
    intro p
    simp [e, Function.update_self]
  have h1 : ∑ p : (V → Bool) × Bool, u (p.1 v) * K (Function.update p.1 v p.2) =
      ∑ p : (V → Bool) × Bool, u p.2 * K p.1 :=
    Fintype.sum_bijective e he.bijective _ _ fun _ => rfl
  simp only [Fintype.sum_prod_type] at h1
  simp only [Finset.mul_sum]
  rw [h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool, ← add_mul, hu, one_mul]

/-- The weights of the coordinate `v` can be exchanged for weights of mass one, if the function is
replaced by its sum over the two states of `v` with the old weights. -/
lemma cube_split (w w' : V → Bool → ℝ) (h : (V → Bool) → ℝ) (v : V)
    (hw : ∀ i, i ≠ v → w' i = w i) (h1 : w' v true + w' v false = 1) :
    ∑ x : V → Bool, h x * ∏ i, w i (x i) =
      ∑ x : V → Bool, (w v true * h (Function.update x v true) +
        w v false * h (Function.update x v false)) * ∏ i, w' i (x i) := by
  rw [sum_update_avg v (w' v) h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hrest : ∀ b : Bool, ∏ i, w i (Function.update x v b i) =
      w v b * ∏ i ∈ Finset.univ.erase v, w i (x i) := by
    intro b
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hw' : ∏ i, w' i (x i) = w' v (x v) * ∏ i ∈ Finset.univ.erase v, w i (x i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hw i (Finset.ne_of_mem_erase hi)]
  rw [Fintype.sum_bool, hrest, hrest, hw']
  ring

/-- A coordinate which the function does not read and whose two weights add to zero kills the sum. -/
lemma cube_sum_zero (w : V → Bool → ℝ) (h : (V → Bool) → ℝ) (v : V)
    (h0 : w v true + w v false = 0) (hh : ∀ x b, h (Function.update x v b) = h x) :
    ∑ x : V → Bool, h x * ∏ i, w i (x i) = 0 := by
  rw [cube_split w (Function.update w v fun b => if b then 1 else 0) h v
    (fun i hi => Function.update_of_ne hi _ _) (by simp)]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [hh, hh, ← add_mul, h0, zero_mul, zero_mul]

/-- The sum is at most the bound of the function times the total absolute mass of the weights. -/
lemma cube_sum_bound (w : V → Bool → ℝ) (h : (V → Bool) → ℝ) (M : ℝ) (hM : ∀ x, |h x| ≤ M) :
    |∑ x : V → Bool, h x * ∏ i, w i (x i)| ≤ M * ∏ i, (|w i true| + |w i false|) := by
  have hprod : ∏ i, (|w i true| + |w i false|) = ∑ x : V → Bool, ∏ i, |w i (x i)| := by
    rw [← Fintype.prod_sum fun i b => |w i b|]
    simp only [Fintype.sum_bool]
  rw [hprod, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right (hM x) (Finset.prod_nonneg fun _ _ => abs_nonneg _)

theorem CubeCoefPiece_holds : CubeCoefPiece := by
  intro V _ _ ρ f T M hρ hf hM
  have hzero : ∀ B : Finset V, ¬B ⊆ T → cf ρ f B = 0 := by
    intro B hB
    obtain ⟨v, hvB, hvT⟩ := Finset.not_subset.1 hB
    refine cube_sum_zero
      (fun i b => if i ∈ B then (if b then 1 else -1) else (if b then ρ i else 1 - ρ i)) f v
      (by simp [hvB]) fun x b => hf _ _ fun i hi => ?_
    exact Function.update_of_ne (fun h : i = v => hvT (h ▸ hi)) _ _
  have hbound : ∀ B : Finset V, |cf ρ f B| ≤ 2 ^ B.card * M := by
    intro B
    have h := cube_sum_bound
      (fun i b => if i ∈ B then (if b then 1 else -1) else (if b then ρ i else 1 - ρ i)) f M hM
    have h2 : ∀ i : V,
        |if i ∈ B then (if true then (1 : ℝ) else -1) else (if true then ρ i else 1 - ρ i)| +
          |if i ∈ B then (if false then (1 : ℝ) else -1) else (if false then ρ i else 1 - ρ i)| =
        if i ∈ B then 2 else 1 := by
      intro i
      by_cases hi : i ∈ B
      · simp [hi]
        norm_num
      · simp [hi, abs_of_nonneg (hρ i).1, abs_of_nonneg (sub_nonneg.2 (hρ i).2)]
    rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const, mul_comm] at h
    exact h
  refine ⟨hzero, ?_⟩
  have hsub : ∑ B ∈ T.powerset, |cf ρ f B| = ∑ B : Finset V, |cf ρ f B| := by
    refine Finset.sum_subset (Finset.subset_univ _) fun B _ hB => ?_
    rw [hzero B (fun h => hB (Finset.mem_powerset.2 h)), abs_zero]
  have hcount : ∑ B ∈ T.powerset, (2 : ℝ) ^ B.card = 3 ^ T.card := by
    have h := Finset.sum_pow_mul_eq_add_pow (2 : ℝ) 1 T
    simp only [one_pow, mul_one] at h
    rw [h]
    norm_num
  rw [← hsub, ← hcount, Finset.sum_mul]
  exact Finset.sum_le_sum fun B _ => hbound B

end Release
end StageB
end ArwLongrange
