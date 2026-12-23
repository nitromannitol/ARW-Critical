/-
`S1a`: the Green matrix of the walk is symmetric and `G_V p_V = 1`, where `p_V` is the probability
of leaving `V` in one step. That the matrix of the network is the walk matrix is a hypothesis.
-/
import ArwStacks.S1

open Filter
open scoped Topology Classical
open ArwMonotonicity ArwDensity

namespace ArwStacks

private lemma walk_symm (d : ℕ) (V : Finset (Site d)) (i j : V) :
    walk d V i j = walk d V j i := by
  have h : Adj (i : Site d) (j : Site d) ↔ Adj (j : Site d) (i : Site d) := by
    unfold Adj
    rw [Finset.sum_congr rfl fun k _ =>
      show ((i : Site d) k - (j : Site d) k).natAbs = ((j : Site d) k - (i : Site d) k).natAbs by
        omega]
  simp only [walk, Matrix.of_apply, h]

private lemma det_walk_ne_zero (d : ℕ) [NeZero d] (V : Finset (Site d)) :
    (1 - walk d V).det ≠ 0 := by
  have htr : Tendsto (fun n : ℕ => walk d V ^ n) atTop (𝓝 0) :=
    (gridAdmissible d (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) 1 one_pos V).transient
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hfix : (walk d V).mulVec v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have hpow : ∀ n : ℕ, (walk d V ^ n).mulVec v = v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hfix, ih]
  have hlim : Tendsto (fun n : ℕ => (walk d V ^ n).mulVec v) atTop
      (𝓝 ((0 : Matrix V V ℝ).mulVec v)) :=
    ((Continuous.matrix_mulVec continuous_id continuous_const).tendsto _).comp htr
  simp only [hpow, Matrix.zero_mulVec] at hlim
  exact hv0 (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- `S1a`. -/
theorem S1a_holds (hwalk : GridNetWalk) : S1a := by
  intro d _ V
  have hdet : IsUnit (1 - walk d V).det := isUnit_iff_ne_zero.2 (det_walk_ne_zero d V)
  refine ⟨?_, ?_, ?_⟩
  · unfold Net.green greenMat
    rw [hwalk]
  · intro i j
    rw [hwalk]
    exact walk_symm d V i j
  · intro i
    have hd0 : (0 : ℝ) < 2 * d := by
      have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      positivity
    -- one row of the walk
    have hrow : ∀ k : V, ∑ j, walk d V k j = 1 - (exits V k : ℝ) / (2 * d) := by
      intro k
      have hp : ∀ a, ((gridNet d V).p k a).toReal = 1 / (2 * (d : ℝ)) := by
        intro a
        simp [gridNet, PMF.uniformOfFintype_apply, mul_comm]
      have hone : ∀ a, (∑ j : V, if (gridNet d V).head k a = some j then 1 / (2 * (d : ℝ)) else 0)
          = if nbr (k : Site d) a ∈ V then 1 / (2 * (d : ℝ)) else 0 := by
        intro a
        simp only [gridNet]
        by_cases h : nbr (k : Site d) a ∈ V
        · simp only [dite_eq_left h, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left h,
            ite_true]
        · simp [h]
      rw [← hwalk d V]
      simp only [Net.P, Matrix.of_apply, hp]
      rw [Finset.sum_comm]
      simp only [hone]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun a : Fin d × Bool => nbr (k : Site d) a ∈ V)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
      have hex : exits V k
          = (Finset.univ.filter fun a : Fin d × Bool => nbr (k : Site d) a ∉ V).card := rfl
      rw [← hex] at hcard
      have hcard' : (((Finset.univ.filter fun a : Fin d × Bool => nbr (k : Site d) a ∈ V).card : ℕ)
          : ℝ) = 2 * d - exits V k := by
        have : (((Finset.univ.filter fun a : Fin d × Bool => nbr (k : Site d) a ∈ V).card : ℕ) : ℝ)
            + (exits V k : ℝ) = (d : ℝ) * 2 := by exact_mod_cast hcard
        linarith
      rw [hcard']
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
      field_simp
      try ring
    have hone : (1 - walk d V).mulVec (fun _ => (1 : ℝ))
        = fun k => (exits V k : ℝ) / (2 * d) := by
      funext k
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      have : (walk d V).mulVec (fun _ => (1 : ℝ)) k = ∑ j, walk d V k j := by
        simp [Matrix.mulVec, dotProduct]
      rw [this, hrow]
      ring
    have h2 : (greenMat d V).mulVec (fun k => (exits V k : ℝ) / (2 * d))
        = fun _ => (1 : ℝ) := by
      rw [← hone, Matrix.mulVec_mulVec]
      unfold greenMat
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have h3 := congrFun h2 i
    simp only [Matrix.mulVec, dotProduct] at h3
    have h4 : ∑ j, greenMat d V i j * ((exits V j : ℝ) / (2 * d))
        = (∑ j, greenMat d V i j * (exits V j : ℝ)) / (2 * d) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h4, div_eq_one_iff_eq hd0.ne'] at h3
    exact h3

end ArwStacks
