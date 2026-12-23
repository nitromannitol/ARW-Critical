import ArwDensity.LossPieces
/-
The Green function of the box with pole at the origin, and the lower bound for its sum.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

namespace GreenBoxAux

section Network

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V}

lemma pow_entry_nonneg (hN : Admissible N) (n : ℕ) (i j : V) : 0 ≤ (N.P ^ n) i j := by
  induction n generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hN.nonneg k j)

lemma tendsto_pow_mulVec (hN : Admissible N) (f : V → ℝ) (z : V) :
    Tendsto (fun n => ((N.P ^ n).mulVec f) z) atTop (𝓝 0) := by
  have h : ∀ y, Tendsto (fun n => (N.P ^ n) z y * f y) atTop (𝓝 0) := fun y => by
    have h0 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hN.transient z) y
    simpa using h0.mul_const (f y)
  have := tendsto_finsetSum Finset.univ fun y _ => h y
  rw [Finset.sum_const_zero] at this
  exact this

/-- The Green function with pole at `o` exists. -/
lemma exists_isGreen (hN : Admissible N) (o : V) : ∃ g : V → ℝ, IsGreen N o g := by
  have hinj : Function.Injective (Matrix.mulVecLin (1 - N.P)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h1 : N.P.mulVec f = f := by
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hf
      exact hf.symm
    have h2 : ∀ n, (N.P ^ n).mulVec f = f := by
      intro n
      induction n with
      | zero => rw [pow_zero, Matrix.one_mulVec]
      | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]
    funext z
    have := tendsto_pow_mulVec hN f z
    simp only [h2] at this
    exact tendsto_nhds_unique tendsto_const_nhds this
  obtain ⟨g, hg⟩ := LinearMap.surjective_of_injective hinj (Pi.single o 1)
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec] at hg
  have h1 : g = Pi.single o 1 + N.P.mulVec g := by rw [← hg]; abel
  have h2 : ∀ n, g = (∑ j ∈ Finset.range n, (N.P ^ j).mulVec (Pi.single o 1))
      + (N.P ^ n).mulVec g := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      conv_lhs => rw [ih]
      rw [Finset.sum_range_succ, add_assoc]
      congr 1
      conv_lhs => rw [h1]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ]
  refine ⟨g, fun z => ?_, fun z => ?_⟩
  · refine le_of_tendsto' (tendsto_pow_mulVec hN g z) fun n => ?_
    have hsum : 0 ≤ (∑ j ∈ Finset.range n, (N.P ^ j).mulVec (Pi.single o 1)) z := by
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun y _ => ?_
      refine mul_nonneg (pow_entry_nonneg hN j z y) ?_
      rw [Pi.single_apply]
      split <;> norm_num
    have := congrFun (h2 n) z
    rw [Pi.add_apply] at this
    linarith
  · have := congrFun hg z
    rw [Pi.sub_apply, Pi.single_apply] at this
    exact this

/-- For a symmetric walk, a function with `(1 - P) u ≤ 1` has its value at the pole bounded by
the total Green mass. -/
lemma le_sum_isGreen {o : V} {g : V → ℝ} (hg : IsGreen N o g) (hsym : ∀ i j, N.P i j = N.P j i)
    (u : V → ℝ) (hu : ∀ z, u z - ∑ y, N.P z y * u y ≤ 1) : u o ≤ ∑ y, g y := by
  have h1 : ∑ z, g z * (u z - ∑ y, N.P z y * u y)
      = ∑ z, (g z - ∑ y, N.P z y * g y) * u z := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hsym y z]
    ring
  have h2 : ∑ z, (g z - ∑ y, N.P z y * g y) * u z = u o := by
    simp only [hg.2, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ o]
    simp
  rw [← h2, ← h1]
  exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (hg.1 z) (hu z)

end Network

section Box

variable {d : ℕ}

lemma adj_nbr (x : Site d) (p : Fin d × Bool) : Adj x (nbr x p) := by
  unfold Adj
  rw [Finset.sum_eq_single p.1]
  · rcases p with ⟨k, b⟩
    cases b <;> simp [nbr]
  · intro k _ hk
    simp [nbr, hk]
  · simp

lemma nbr_injective (x : Site d) : Function.Injective (nbr x) := by
  rintro ⟨k, b⟩ ⟨l, c⟩ h
  have hk := congrFun h k
  by_cases hkl : k = l
  · subst hkl
    cases b <;> cases c <;> simp [nbr] at hk ⊢
  · cases b <;> simp [nbr, hkl] at hk

lemma sum_sq_nbr (x : Site d) (k : Fin d) (b : Bool) :
    ∑ i, ((nbr x (k, b) i : ℝ)) ^ 2
      = (∑ i, (x i : ℝ) ^ 2) + (2 * (if b then 1 else -1) * (x k : ℝ) + 1) := by
  have h : ∀ i, ((nbr x (k, b) i : ℝ)) ^ 2
      = (x i : ℝ) ^ 2 + if i = k then 2 * (if b then 1 else -1) * (x k : ℝ) + 1 else 0 := by
    intro i
    unfold nbr
    rw [Function.update_apply]
    by_cases hi : i = k
    · subst hi
      cases b <;> simp <;> ring
    · simp [hi]
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]
  simp

/-- `(n+1)^2 - |x|^2`. -/
noncomputable def bowl (n : ℕ) (x : Site d) : ℝ := ((n : ℝ) + 1) ^ 2 - ∑ i, (x i : ℝ) ^ 2

lemma sum_bowl_nbr (n : ℕ) (x : Site d) :
    ∑ p, bowl n (nbr x p) = 2 * d * bowl n x - 2 * d := by
  have h : ∀ k : Fin d, ∑ b : Bool, bowl n (nbr x (k, b)) = 2 * bowl n x - 2 := by
    intro k
    rw [Fintype.sum_bool]
    simp only [bowl, sum_sq_nbr, ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [Fintype.sum_prod_type]
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma bowl_nbr_nonpos (n : ℕ) (x : Site d) (p : Fin d × Bool) (hx : x ∈ box d n)
    (hp : nbr x p ∉ box d n) : bowl n (nbr x p) ≤ 0 := by
  have hx' := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  obtain ⟨k, hk⟩ : ∃ k, nbr x p k ∉ Finset.Icc (-(n : ℤ)) n := by
    by_contra h
    push Not at h
    exact hp (Fintype.mem_piFinset.mpr h)
  have hkp : k = p.1 := by
    by_contra hne
    refine hk (Finset.mem_Icc.mpr ?_)
    have : nbr x p k = x k := by simp [nbr, hne]
    rw [this]
    exact hx' k
  have h1 : (n : ℤ) + 1 ≤ nbr x p k ∨ nbr x p k ≤ -((n : ℤ) + 1) := by
    rw [Finset.mem_Icc] at hk
    omega
  have h2 : ((n : ℝ) + 1) ^ 2 ≤ (nbr x p k : ℝ) ^ 2 := by
    refine sq_le_sq.mpr ?_
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [abs_of_nonneg hn]
    rcases h1 with h1 | h1
    · have : (n : ℝ) + 1 ≤ (nbr x p k : ℝ) := by exact_mod_cast h1
      exact this.trans (le_abs_self _)
    · have : (nbr x p k : ℝ) ≤ -((n : ℝ) + 1) := by exact_mod_cast h1
      exact (le_neg.mpr this).trans (neg_le_abs _)
  have h3 : (nbr x p k : ℝ) ^ 2 ≤ ∑ i, (nbr x p i : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun i => (nbr x p i : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)
  unfold bowl
  linarith

lemma bowl_sub_le (lam : ℝ) (n : ℕ) (hd : 1 ≤ d) (z : box d n) :
    bowl n (z : Site d) - ∑ y, (grid d lam (box d n)).P z y * bowl n (y : Site d) ≤ 1 := by
  have h2d : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have h1 : ∑ y, (grid d lam (box d n)).P z y * bowl n (y : Site d)
      = (∑ y ∈ (box d n).filter (fun y => Adj (z : Site d) y), bowl n y) / (2 * d) := by
    have hP : ∀ y : box d n, (grid d lam (box d n)).P z y
        = if Adj (z : Site d) (y : Site d) then 1 / (2 * (d : ℝ)) else 0 := fun _ => rfl
    simp only [hP]
    rw [Finset.sum_coe_sort (box d n)
      (fun y => (if Adj (z : Site d) y then 1 / (2 * (d : ℝ)) else 0) * bowl n y),
      Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split
    · ring
    · simp
  have h2 : (box d n).filter (fun y => Adj (z : Site d) y)
      = (Finset.univ.image (nbr (z : Site d))).filter (fun y => y ∈ box d n) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy, ha⟩
      obtain ⟨p, hp⟩ := exists_nbr_of_adj ha
      exact ⟨⟨p, hp.symm⟩, hy⟩
    · rintro ⟨⟨p, hp⟩, hy⟩
      exact ⟨hy, hp ▸ adj_nbr _ p⟩
  have h3 : ∑ p, bowl n (nbr (z : Site d) p)
      ≤ ∑ y ∈ (box d n).filter (fun y => Adj (z : Site d) y), bowl n y := by
    rw [h2, Finset.sum_filter, Finset.sum_image fun a _ b _ h => nbr_injective _ h]
    refine Finset.sum_le_sum fun p _ => ?_
    split
    · exact le_rfl
    · next hp => exact bowl_nbr_nonpos n _ p z.2 hp
  rw [sum_bowl_nbr] at h3
  have h4 : bowl n (z : Site d) - 1
      ≤ (∑ y ∈ (box d n).filter (fun y => Adj (z : Site d) y), bowl n y) / (2 * d) := by
    rw [le_div_iff₀ h2d]
    linarith
  rw [h1]
  linarith

lemma grid_symm (lam : ℝ) (V : Finset (Site d)) (i j : V) :
    (grid d lam V).P i j = (grid d lam V).P j i := by
  have h : Adj (i : Site d) (j : Site d) ↔ Adj (j : Site d) (i : Site d) := by
    unfold Adj
    rw [Finset.sum_congr rfl fun k _ => show ((i : Site d) k - (j : Site d) k).natAbs
      = ((j : Site d) k - (i : Site d) k).natAbs by omega]
  exact if_congr h rfl rfl

end Box

end GreenBoxAux

open GreenBoxAux in
theorem greenBox_holds : GreenBox := by
  intro d lam n hd hlam
  have hN : Admissible (grid d lam (box d n)) := gridAdmissible d hd lam hlam _
  obtain ⟨g, hg⟩ := exists_isGreen hN (origin d n)
  refine ⟨g, hg, ?_⟩
  have h := le_sum_isGreen hg (grid_symm lam (box d n)) (fun y => bowl n (y : Site d))
    (bowl_sub_le lam n hd)
  have h0 : bowl n ((origin d n : box d n) : Site d) = ((n : ℝ) + 1) ^ 2 := by
    simp [bowl, origin]
  rwa [h0] at h

end ArwDensity
