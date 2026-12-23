/-
Part 3 of `le:inverse`: the Green function of a transient symmetric network.  The maximum
principle gives `0 ≤ G j x ≤ G x x`; the variances of `zinc` sum to at most `2 G x x`.
-/
import ArwStacks.InvCut

open Filter
open scoped Topology Classical Matrix

namespace ArwStacks

universe u v

namespace InvG

variable {W : Type u} [Fintype W] [DecidableEq W] {L : W → Type v} [∀ i, Fintype (L i)]
  (net : Net W L)

omit [Fintype W] in
lemma P_nonneg (i j : W) : 0 ≤ net.P i j := by
  unfold Net.P
  rw [Matrix.of_apply]
  exact Finset.sum_nonneg fun a _ => by split <;> simp

omit [Fintype W] [DecidableEq W] in
lemma sum_p (i : W) : ∑ a, (net.p i a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ => (net.p i).apply_ne_top a, ← tsum_fintype
    (L := SummationFilter.unconditional _), PMF.tsum_coe, ENNReal.toReal_one]

/-- The mean of a function of the head of the letter at `i`. -/
lemma mean_head (f : W → ℝ) (i : W) :
    ∑ a, (net.p i a).toReal * (net.head i a).elim 0 f = (net.P *ᵥ f) i := by
  unfold Matrix.mulVec dotProduct Net.P
  simp only [Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases net.head i a with
  | none => simp
  | some k => simp [ite_mul, Finset.sum_ite_eq]

lemma row_le (i : W) : ∑ j, net.P i j ≤ 1 := by
  have h := mean_head net (fun _ => 1) i
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  rw [← h]
  refine (Finset.sum_le_sum (g := fun a => (net.p i a).toReal) fun a _ => ?_).trans_eq
    (sum_p net i)
  refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
  cases net.head i a <;> simp

lemma mulVec_mono {u w : W → ℝ} (h : ∀ i, u i ≤ w i) (i : W) :
    (net.P *ᵥ u) i ≤ (net.P *ᵥ w) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (P_nonneg net i j)

/-- The maximum principle. -/
lemma maxP (h : net.Transient) (u : W → ℝ) (hu : ∀ i, 0 < u i → u i ≤ (net.P *ᵥ u) i) :
    ∀ i, u i ≤ 0 := by
  set w : W → ℝ := fun i => max (u i) 0 with hw
  have h1 : ∀ i, w i ≤ (net.P *ᵥ w) i := by
    intro i
    have h0 : 0 ≤ (net.P *ᵥ w) i := Finset.sum_nonneg fun j _ =>
      mul_nonneg (P_nonneg net i j) (le_max_right _ _)
    refine max_le ?_ h0
    rcases le_or_gt (u i) 0 with hi | hi
    · exact hi.trans h0
    · exact (hu i hi).trans (mulVec_mono net (fun j => le_max_left _ _) i)
  have h2 : ∀ n i, w i ≤ (net.P ^ n *ᵥ w) i := by
    intro n
    induction n with
    | zero => intro i; rw [pow_zero, Matrix.one_mulVec]
    | succ n ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (h1 i).trans (mulVec_mono net ih i)
  intro i
  have h3 : Tendsto (fun n => (net.P ^ n *ᵥ w) i) atTop (𝓝 0) := by
    have h4 : ∀ j, Tendsto (fun n => (net.P ^ n) i j) atTop (𝓝 0) := fun j =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j
    have h5 := tendsto_finsetSum (Finset.univ : Finset W) fun j _ => (h4 j).mul_const (w j)
    simpa [Matrix.mulVec, dotProduct] using h5
  exact (le_max_left _ _).trans (ge_of_tendsto' h3 fun n => h2 n i)

lemma det_ne (h : net.Transient) : (1 - net.P).det ≠ 0 := by
  intro h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu
  refine hu0 (funext fun i => le_antisymm (maxP net h u (fun j _ => (congrFun hu j).le) i) ?_)
  have := maxP net h (-u) (fun j _ => by rw [Matrix.mulVec_neg, ← hu]) i
  simpa using this

lemma green_symm (hs : ∀ i j, net.P i j = net.P j i) (i j : W) : net.green i j = net.green j i := by
  have ht : (1 - net.P)ᵀ = 1 - net.P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
    congr 1
    ext a b; exact hs b a
  have : net.greenᵀ = net.green := by unfold Net.green; rw [Matrix.transpose_nonsing_inv, ht]
  exact congrFun (congrFun this j) i

/-- `(P G) j x = G j x - δ`. -/
lemma col (h1 : (1 - net.P) * net.green = 1) (x j : W) :
    (net.P *ᵥ fun k => net.green k x) j = net.green j x - if j = x then 1 else 0 := by
  have := congrFun (congrFun h1 j) x
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at this
  change ∑ k, net.P j k * net.green k x = _
  linarith

lemma col_nonneg (h : net.Transient) (h1 : (1 - net.P) * net.green = 1) (x j : W) :
    0 ≤ net.green j x := by
  have := maxP net h (-fun k => net.green k x) (fun i _ => by
    rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply, col net h1]
    split <;> linarith) j
  simpa using this

lemma col_le (h : net.Transient) (h1 : (1 - net.P) * net.green = 1) (x j : W) :
    net.green j x ≤ net.green x x := by
  have h0 := col_nonneg net h h1 x x
  have := maxP net h ((fun k => net.green k x) - fun _ => net.green x x) (fun i hi => by
    have hix : i ≠ x := by
      intro e
      rw [e] at hi
      simp at hi
    have hc : (net.P *ᵥ fun _ => net.green x x) i ≤ net.green x x := by
      unfold Matrix.mulVec dotProduct
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left h0 (row_le net i)
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, col net h1, ite_eq_right hix, sub_zero]
    exact sub_le_sub_left hc _) j
  simpa using this

lemma zinc_mean (x i : W) : ∑ a, (net.p i a).toReal * Inv.zinc net x i a = 0 := by
  unfold Inv.zinc Inv.psi
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [mean_head, ← Finset.sum_mul, sum_p, one_mul, sub_self]

lemma zinc_le (h : net.Transient) (h1 : (1 - net.P) * net.green = 1) {g : ℝ} (x : W)
    (hg : net.green x x ≤ g) (i : W) (a : L i) : |Inv.zinc net x i a| ≤ g := by
  have h0 := col_nonneg net h h1 x
  have hle : ∀ j, net.green j x ≤ g := fun j => (col_le net h h1 x j).trans hg
  have hpsi : 0 ≤ Inv.psi net x (net.head i a) ∧ Inv.psi net x (net.head i a) ≤ g := by
    unfold Inv.psi
    cases net.head i a with
    | none => exact ⟨le_rfl, (h0 x).trans hg⟩
    | some j => exact ⟨h0 j, hle j⟩
  have hm0 : 0 ≤ (net.P *ᵥ fun j => net.green j x) i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (P_nonneg net i j) (h0 j)
  have hm1 : (net.P *ᵥ fun j => net.green j x) i ≤ g := by
    rw [col net h1]
    have := hle i
    split <;> linarith
  unfold Inv.zinc
  rw [abs_le]
  exact ⟨by linarith [hpsi.1], by linarith [hpsi.2]⟩

lemma zinc_var (h1 : (1 - net.P) * net.green = 1) (hs : ∀ i j, net.P i j = net.P j i) (x : W) :
    ∑ i, ∑ a, (net.p i a).toReal * Inv.zinc net x i a ^ 2 ≤ 2 * net.green x x := by
  set h : W → ℝ := fun k => net.green k x with hh
  have hv : ∀ i, ∑ a, (net.p i a).toReal * Inv.zinc net x i a ^ 2
      = (net.P *ᵥ fun k => h k ^ 2) i - (net.P *ᵥ h) i ^ 2 := by
    intro i
    have e : ∀ a, (net.p i a).toReal * Inv.zinc net x i a ^ 2
        = (net.p i a).toReal * (net.head i a).elim 0 (fun k => h k ^ 2)
          - 2 * (net.P *ᵥ h) i * ((net.p i a).toReal * (net.head i a).elim 0 h)
          + (net.P *ᵥ h) i ^ 2 * (net.p i a).toReal := by
      intro a
      have : (net.head i a).elim 0 (fun k => h k ^ 2) = (net.head i a).elim 0 h ^ 2 := by
        cases net.head i a <;> simp
      rw [this]
      change (net.p i a).toReal * ((net.head i a).elim 0 h - (net.P *ᵥ h) i) ^ 2 = _
      ring
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, mean_head, mean_head, sum_p]
    ring
  rw [Finset.sum_congr rfl fun i _ => hv i, Finset.sum_sub_distrib]
  have hA : ∑ i, (net.P *ᵥ fun k => h k ^ 2) i ≤ ∑ k, h k ^ 2 := by
    unfold Matrix.mulVec dotProduct
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [Finset.sum_congr rfl fun i _ => hs i k]
    exact row_le net k
  have hB : ∑ i, (net.P *ᵥ h) i ^ 2 = ∑ k, h k ^ 2 - 2 * h x + 1 := by
    have e : ∀ i, (net.P *ᵥ h) i ^ 2
        = h i ^ 2 - 2 * (if i = x then h i else 0) + if i = x then 1 else 0 := by
      intro i
      rw [show (net.P *ᵥ h) i = h i - if i = x then 1 else 0 from col net h1 x i]
      split <;> ring
    rw [Finset.sum_congr rfl fun i _ => e i]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have : h x = net.green x x := rfl
  linarith

end InvG

theorem InvGreen_holds : InvGreen.{u, v} := by
  intro W _ _ L _ net ht hs
  have hdet := isUnit_iff_ne_zero.2 (InvG.det_ne net ht)
  have h1 : (1 - net.P) * net.green = 1 := Matrix.mul_nonsing_inv _ hdet
  refine ⟨InvG.maxP net ht, h1, Matrix.nonsing_inv_mul _ hdet, InvG.green_symm net hs,
    fun g hg hd x => ⟨InvG.zinc_mean net x, InvG.zinc_le net ht h1 x (hd x), ?_⟩⟩
  exact (InvG.zinc_var net h1 hs x).trans (mul_le_mul_of_nonneg_left (hd x) two_pos.le)

end ArwStacks
