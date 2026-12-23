/-
`S1b2`: the popped counts are small everywhere. The count at a site has a geometric tail with
parameter the inverse of the diagonal of the Green matrix, which is at most a multiple of
`log (2 N)`; then a union bound. The other statements which are used are hypotheses.
-/
import ArwStacks.S1

open MeasureTheory
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity

namespace ArwStacks

private lemma nbr_injective {d : ℕ} (x : Site d) : Function.Injective (nbr x) := by
  rintro ⟨k, s⟩ ⟨l, u⟩ h
  have hk := congrFun h k
  by_cases hkl : k = l
  · subst hkl
    simp only [nbr, Function.update_self] at hk
    cases s <;> cases u <;> simp_all
  · simp only [nbr, Function.update_self, Function.update_of_ne hkl] at hk
    cases s <;> simp at hk

private lemma adj_nbr {d : ℕ} (x : Site d) (a : Fin d × Bool) : Adj x (nbr x a) := by
  obtain ⟨k, s⟩ := a
  unfold Adj
  rw [Finset.sum_eq_single k]
  · cases s <;> simp [nbr]
  · intro j _ hj
    simp [nbr, Function.update_of_ne hj]
  · simp

private lemma gridP_eq_walk (d : ℕ) [NeZero d] (V : Finset (Site d)) :
    (gridNet d V).P = walk d V := by
  ext i j
  have hhead : ∀ a, ((gridNet d V).head i a = some j) ↔ nbr (i : Site d) a = (j : Site d) := by
    intro a
    simp only [gridNet]
    constructor
    · intro h
      split at h
      · simp only [Option.some.injEq] at h
        exact congrArg Subtype.val h
      · exact absurd h (by simp)
    · intro h
      rw [dite_eq_left (h ▸ j.2)]
      exact congrArg some (Subtype.ext h)
  have hp : ∀ a, ((gridNet d V).p i a).toReal = 1 / (2 * (d : ℝ)) := by
    intro a
    simp [gridNet, PMF.uniformOfFintype_apply, mul_comm]
  simp only [Net.P, walk, Matrix.of_apply, hhead, hp]
  by_cases h : Adj (i : Site d) (j : Site d)
  · rw [ite_eq_left h]
    obtain ⟨b, hb⟩ := exists_nbr_of_adj h
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left hb.symm]
    · intro a _ ha
      rw [ite_eq_right fun h' => ha (nbr_injective _ (h'.trans hb))]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h' => h ?_
    rw [← h']
    exact adj_nbr _ _

/-- On a transient network with nonnegative Green matrix the diagonal is at least one. -/
private lemma one_le_diag {V : Type*} [Fintype V] [DecidableEq V] {A : V → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (htr : net.Transient) (hG : ∀ i j, 0 ≤ net.green i j) (i : V) :
    1 ≤ net.green i i := by
  have hdet : (1 - net.P).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hfix : net.P.mulVec v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
      exact hv.symm
    have hpow : ∀ n : ℕ, (net.P ^ n).mulVec v = v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hfix, ih]
    have hlim : Filter.Tendsto (fun n : ℕ => (net.P ^ n).mulVec v) Filter.atTop
        (nhds ((0 : Matrix V V ℝ).mulVec v)) :=
      ((Continuous.matrix_mulVec continuous_id continuous_const).tendsto _).comp htr
    simp only [hpow, Matrix.zero_mulVec] at hlim
    exact hv0 (tendsto_nhds_unique tendsto_const_nhds hlim)
  have hmul : (1 - net.P) * net.green = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have h := congrFun (congrFun hmul i) i
  rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.one_apply_eq] at h
  have h2 : 0 ≤ (net.P * net.green) i i := by
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (hG k i)
    refine Finset.sum_nonneg fun a _ => ?_
    split
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  linarith

/-- `S1b2`. -/
theorem S1b2_holds (hf : S1f)
    (htail : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), PopTail (gridNet d V))
    (hgreen : GreenBasic) (htr : GridTransient) : S1b2 := by
  intro d _ hd K0 ε τ hK0 hε hτ
  obtain ⟨C0, hC0, HG⟩ := hgreen d hd
  obtain ⟨r0, hr0, HF⟩ := hf d K0 1 C0 4 ε τ (le_trans (by norm_num : 1 ≤ 2) hd) hK0 one_pos hC0 hε hτ
  refine ⟨r0, hr0, ?_⟩
  intro r N hr hrN hN z0 V hV
  have hN1 : 1 ≤ N := le_trans hr0 (le_trans hr hrN)
  obtain ⟨-, -, -, -, hlast⟩ := HF r N hr hrN hN (4 * (r : ℝ) ^ 2) le_rfl le_rfl
  set g : ℝ := max 1 (C0 * Real.log (2 * N)) with hg
  set m : ℕ := ⌊ε * (r : ℝ) ^ 2⌋₊ + 1 with hm
  have hg1 : (1 : ℝ) ≤ g := le_max_left _ _
  have hg0 : (0 : ℝ) ≤ 1 - 1 / g := by
    rw [sub_nonneg, div_le_one (lt_of_lt_of_le one_pos hg1)]
    exact hg1
  have hgr : (gridNet d V).green = greenMat d V := by
    unfold Net.green greenMat
    rw [gridP_eq_walk]
  have hone : ∀ i : V, (gridNet d V).dirLaw {e | m ≤ (gridNet d V).kappa e i}
      ≤ ENNReal.ofReal ((1 - 1 / g) ^ m) := by
    intro i
    rw [htail d V (htr d V) i m]
    have hG := (HG N hN1 z0 V hV).2
    have h1 : 1 ≤ (gridNet d V).green i i :=
      one_le_diag _ (htr d V) (fun a b => by rw [hgr]; exact (hG a b).1) i
    have h2 : (gridNet d V).green i i ≤ g := by
      rw [hgr]
      exact le_trans (hG i i).2.2 (le_max_right _ _)
    have h3 : (0 : ℝ) ≤ 1 - 1 / (gridNet d V).green i i := by
      rw [sub_nonneg, div_le_one (lt_of_lt_of_le one_pos h1)]
      exact h1
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h3 ?_ m)
    gcongr
  have hsub : {e | ∃ i, ε * (r : ℝ) ^ 2 < ((gridNet d V).kappa e i : ℝ)}
      ⊆ ⋃ i ∈ (Finset.univ : Finset V), {e | m ≤ (gridNet d V).kappa e i} := by
    rintro e ⟨i, hi⟩
    simp only [Set.mem_iUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have : ⌊ε * (r : ℝ) ^ 2⌋₊ < (gridNet d V).kappa e i := (Nat.floor_lt (by positivity)).2 hi
    exact this
  refine le_trans (measure_mono hsub) (le_trans (measure_biUnion_finset_le _ _) ?_)
  refine le_trans (Finset.sum_le_sum fun i _ => hone i) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hlast)
  have hcard : Fintype.card V ≤ N ^ d := by
    rw [Fintype.card_coe]
    refine le_trans (Finset.card_le_card hV) (le_of_eq ?_)
    simp [ArwDensity.shift, ArwDensity.cube]
  have hcard' : (Fintype.card V : ℝ) ≤ (N : ℝ) ^ d := by exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right hcard' (pow_nonneg hg0 _)

end ArwStacks
