/-
The simple eigenvalue near `1` of a family of matrices whose `h`-th power at the base point is a
projection of rank one. With the rank-one correction `M = γ - A + w ν` the eigenvalue equation
becomes the scalar equation `ν ⬝ M⁻¹ w = 1`, whose left side equals `1 / γ` at the base point, so
a root close to `1` exists nearby by the intermediate value theorem. No derivative is used.
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

open Filter Matrix
open scoped Topology

namespace ArwHighDim.Seeded

theorem PerronSolveStmt_holds : PerronSolveStmt := by
  classical
  intro S _ _ h hh A s w ν hA hpow hw hνw _ hzero
  set x₀ : ℝ × ℝ := (s, 0) with hx₀
  set A₀ : Matrix S S ℝ := A s 0 with hA₀
  set M : ℝ × ℝ → ℝ → Matrix S S ℝ := fun x g => g • 1 - A x.1 x.2 + vecMulVec w ν with hM
  have hMv : ∀ x g (v : S → ℝ),
      M x g *ᵥ v = g • v - A x.1 x.2 *ᵥ v + (ν ⬝ᵥ v) • w := by
    intro x g v
    simp only [hM, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul]
  -- `ν` is a left eigenvector at the base point
  have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hνw
  have hleft : ν ᵥ* A₀ = ν := by
    have h1 : vecMulVec w (ν ᵥ* A₀) = vecMulVec w ν := by
      rw [← vecMulVec_mul, ← hpow, ← pow_succ, pow_succ', hpow, mul_vecMulVec, hw]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
    funext j
    have := congrFun (congrFun h1 i) j
    simp only [vecMulVec_apply] at this
    exact mul_left_cancel₀ hi this
  have hpowv : ∀ v : S → ℝ, A₀ ^ h *ᵥ v = (ν ⬝ᵥ v) • w := by
    intro v
    rw [hpow, vecMulVec_mulVec, op_smul_eq_smul]
  have hiter : ∀ (g : ℝ) (v : S → ℝ), A₀ *ᵥ v = g • v → ∀ n : ℕ, A₀ ^ n *ᵥ v = g ^ n • v := by
    intro g v hv n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, ← pow_succ']
  have hdet0 : ∀ g : ℝ, g ≠ 0 → (M x₀ g).det ≠ 0 := by
    intro g hg hd
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hd
    rw [hMv] at hv
    have h1 : ν ⬝ᵥ v = 0 := by
      have h2 := congrArg (fun u => ν ⬝ᵥ u) hv
      simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_mulVec,
        dotProduct_zero, smul_eq_mul, hνw, mul_one] at h2
      rw [show ν ᵥ* A x₀.1 x₀.2 = ν from hleft] at h2
      have h3 : g * ν ⬝ᵥ v = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left hg
    rw [h1, zero_smul, add_zero, sub_eq_zero] at hv
    have h4 := hiter g v hv.symm h
    rw [hpowv, h1, zero_smul] at h4
    exact hv0 ((smul_eq_zero.1 h4.symm).resolve_left (pow_ne_zero _ hg))
  -- continuity
  have hAc : ∀ t t', Continuous fun x : ℝ × ℝ => A x.1 x.2 t t' := fun t t' => (hA t t').continuous
  have hMc : Continuous fun z : (ℝ × ℝ) × ℝ => M z.1 z.2 := by
    refine continuous_matrix fun i j => ?_
    simp only [hM, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((continuous_snd.mul continuous_const).sub
      ((hAc i j).comp continuous_fst)).add continuous_const
  have hdetc : Continuous fun z : (ℝ × ℝ) × ℝ => (M z.1 z.2).det := hMc.matrix_det
  have hinvc : ∀ z : (ℝ × ℝ) × ℝ, (M z.1 z.2).det ≠ 0 →
      ContinuousAt (fun z : (ℝ × ℝ) × ℝ => (M z.1 z.2)⁻¹) z := by
    intro z hz
    refine (continuousAt_matrix_inv _ ?_).comp (f := fun z : (ℝ × ℝ) × ℝ => M z.1 z.2)
      hMc.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hz
  have hVc : ∀ z : (ℝ × ℝ) × ℝ, (M z.1 z.2).det ≠ 0 →
      ContinuousAt (fun z : (ℝ × ℝ) × ℝ => (M z.1 z.2)⁻¹ *ᵥ w) z := by
    intro z hz
    exact (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp
      (f := fun z : (ℝ × ℝ) × ℝ => (M z.1 z.2)⁻¹) (hinvc z hz)
  set f : ℝ × ℝ → ℝ → ℝ := fun x g => ν ⬝ᵥ ((M x g)⁻¹ *ᵥ w) - 1 with hf
  have hfc : ∀ z : (ℝ × ℝ) × ℝ, (M z.1 z.2).det ≠ 0 →
      ContinuousAt (fun z : (ℝ × ℝ) × ℝ => f z.1 z.2) z := by
    intro z hz
    have h1 : Continuous fun v : S → ℝ => ν ⬝ᵥ v - 1 :=
      (Continuous.dotProduct continuous_const continuous_id).sub continuous_const
    exact h1.continuousAt.comp (f := fun z : (ℝ × ℝ) × ℝ => (M z.1 z.2)⁻¹ *ᵥ w) (hVc z hz)
  -- the base point
  have hbase : ∀ g : ℝ, g ≠ 0 → (M x₀ g)⁻¹ *ᵥ w = g⁻¹ • w := by
    intro g hg
    have h1 : M x₀ g *ᵥ (g⁻¹ • w) = w := by
      rw [hMv, mulVec_smul, dotProduct_smul, hνw, smul_eq_mul, mul_one,
        show A x₀.1 x₀.2 *ᵥ w = w from hw, smul_smul, mul_inv_cancel₀ hg, one_smul,
        sub_add_cancel]
    have h2 := congrArg (fun u => (M x₀ g)⁻¹ *ᵥ u) h1
    simp only [mulVec_mulVec] at h2
    rw [nonsing_inv_mul _ (Ne.isUnit (hdet0 g hg)), one_mulVec] at h2
    exact h2.symm
  have hfbase : ∀ g : ℝ, g ≠ 0 → f x₀ g = g⁻¹ - 1 := by
    intro g hg
    simp only [hf, hbase g hg, dotProduct_smul, hνw, smul_eq_mul, mul_one]
  clear_value M f
  set K : Set ℝ := Set.Icc (1 / 2) (3 / 2) with hK
  have hKne : ∀ g ∈ K, g ≠ 0 := fun g hg => by
    have := hg.1
    exact (by linarith : (0 : ℝ) < g).ne'
  have h1K : (1 : ℝ) ∈ K := ⟨by norm_num, by norm_num⟩
  have hdet : ∀ᶠ x in 𝓝 x₀, ∀ g ∈ K, (M x g).det ≠ 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun g hg =>
      hdetc.continuousAt.eventually_ne (hdet0 g (hKne g hg))
  set γ : ℝ × ℝ → ℝ := fun x =>
    if hx : ∃ g ∈ K, (M x g).det ≠ 0 ∧ f x g = 0 then hx.choose else 1 with hγ
  have hroot : ∀ x, (∃ g ∈ K, (M x g).det ≠ 0 ∧ f x g = 0) →
      γ x ∈ K ∧ (M x (γ x)).det ≠ 0 ∧ f x (γ x) = 0 := by
    intro x hx
    simp only [hγ, dite_eq_left hx]
    exact hx.choose_spec
  clear_value γ
  have hex0 : ∃ g ∈ K, (M x₀ g).det ≠ 0 ∧ f x₀ g = 0 :=
    ⟨1, h1K, hdet0 1 one_ne_zero, by rw [hfbase 1 one_ne_zero, inv_one, sub_self]⟩
  have hγ0 : γ x₀ = 1 := by
    obtain ⟨hm, -, h0⟩ := hroot x₀ hex0
    rw [hfbase _ (hKne _ hm), sub_eq_zero, inv_eq_one] at h0
    exact h0
  have hnear : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∀ᶠ x in 𝓝 x₀, (∃ g ∈ K, (M x g).det ≠ 0 ∧ f x g = 0) ∧ dist (γ x) 1 < δ := by
    intro δ hδ hδ2
    have hfar : ∀ᶠ x in 𝓝 x₀, ∀ g ∈ K ∩ {g | δ ≤ |g - 1|}, f x g ≠ 0 := by
      have hc : IsCompact (K ∩ {g : ℝ | δ ≤ |g - 1|}) :=
        isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
      refine hc.eventually_forall_of_forall_eventually fun g hg => ?_
      have hg0 := hKne g hg.1
      refine (hfc (x₀, g) (hdet0 g hg0)).eventually_ne ?_
      show f x₀ g ≠ 0
      rw [hfbase g hg0, Ne, sub_eq_zero, inv_eq_one]
      intro h1
      have h2 : δ ≤ |g - 1| := hg.2
      rw [h1, sub_self, abs_zero] at h2
      exact absurd h2 (not_le.2 hδ)
    have hlo : (1 : ℝ) - δ ∈ K := ⟨by linarith, by linarith⟩
    have hhi : (1 : ℝ) + δ ∈ K := ⟨by linarith, by linarith⟩
    have hsign : ∀ g : ℝ, g ∈ K → ContinuousAt (fun x => f x g) x₀ := fun g hg =>
      (hfc (x₀, g) (hdet0 g (hKne g hg))).comp (f := fun x : ℝ × ℝ => (x, g))
        (continuousAt_id.prodMk continuousAt_const)
    have hpos : ∀ᶠ x in 𝓝 x₀, 0 < f x (1 - δ) := by
      refine (hsign _ hlo).eventually_const_lt ?_
      show 0 < f x₀ (1 - δ)
      rw [hfbase _ (hKne _ hlo), sub_pos]
      exact (one_lt_inv₀ (by linarith)).2 (by linarith)
    have hneg : ∀ᶠ x in 𝓝 x₀, f x (1 + δ) < 0 := by
      refine (hsign _ hhi).eventually_lt_const ?_
      show f x₀ (1 + δ) < 0
      rw [hfbase _ (hKne _ hhi), sub_neg]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    filter_upwards [hdet, hfar, hpos, hneg] with x hd hfa hp hn
    have hsub : Set.Icc (1 - δ) (1 + δ) ⊆ K := Set.Icc_subset_Icc hlo.1 hhi.2
    have hcont : ContinuousOn (fun g => f x g) (Set.Icc (1 - δ) (1 + δ)) := fun g hg =>
      ((hfc (x, g) (hd g (hsub hg))).comp (f := fun g : ℝ => (x, g))
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    obtain ⟨g, hg, hg0⟩ := intermediate_value_Icc' (by linarith) hcont ⟨hn.le, hp.le⟩
    have hex : ∃ g ∈ K, (M x g).det ≠ 0 ∧ f x g = 0 := ⟨g, hsub hg, hd g (hsub hg), hg0⟩
    refine ⟨hex, ?_⟩
    obtain ⟨hm, -, h0⟩ := hroot x hex
    rw [Real.dist_eq]
    by_contra hcon
    exact hfa _ ⟨hm, not_lt.1 hcon⟩ h0
  have hγc : Tendsto γ (𝓝 x₀) (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hm : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
    filter_upwards [hnear _ hm ((min_le_right _ _).trans_lt (by norm_num))] with x hx
    exact hx.2.trans_le (min_le_left _ _)
  have hγcont : ContinuousAt γ x₀ := by
    unfold ContinuousAt
    rw [hγ0]
    exact hγc
  set V : ℝ × ℝ → S → ℝ := fun x => (M x (γ x))⁻¹ *ᵥ w with hV
  have hVcont : ContinuousAt V x₀ := by
    have h1 : ContinuousAt (fun x => (x, γ x)) x₀ := continuousAt_id.prodMk hγcont
    have h2 : (M x₀ (γ x₀)).det ≠ 0 := by
      rw [hγ0]
      exact hdet0 1 one_ne_zero
    exact (hVc (x₀, γ x₀) h2).comp (f := fun x : ℝ × ℝ => (x, γ x)) h1
  have hV0 : V x₀ = w := by
    show (M x₀ (γ x₀))⁻¹ *ᵥ w = w
    rw [hγ0, hbase 1 one_ne_zero, inv_one, one_smul]
  -- the block of the zeros of `w`
  set N : ℝ × ℝ → ℝ → Matrix {t // w t = 0} {t // w t = 0} ℝ := fun x g =>
    g • 1 - (A x.1 x.2).submatrix Subtype.val Subtype.val with hN
  have hsum : ∀ (B : Matrix S S ℝ), (∀ t t', w t = 0 → w t' ≠ 0 → B t t' = 0) →
      ∀ (v : S → ℝ) (t : {t // w t = 0}),
        (B *ᵥ v) t.1 = (B.submatrix Subtype.val Subtype.val *ᵥ fun u : {t // w t = 0} => v u.1) t := by
    intro B hB v t
    show ∑ t', B t.1 t' * v t' = ∑ u : {t // w t = 0}, B t.1 u.1 * v u.1
    rw [← Finset.sum_subtype (Finset.univ.filter fun t' => w t' = 0) (by simp)
      (fun t' => B t.1 t' * v t'), Finset.sum_filter_of_ne]
    intro t' _ hne
    by_contra h0
    exact hne (by rw [hB _ _ t.2 h0, zero_mul])
  have hNdet0 : ∀ g : ℝ, g ≠ 0 → (N x₀ g).det ≠ 0 := by
    intro g hg hd
    obtain ⟨u, hu0, hu⟩ := exists_mulVec_eq_zero_iff.2 hd
    simp only [hN, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hu
    set v : S → ℝ := fun t => if ht : w t = 0 then u ⟨t, ht⟩ else 0 with hv
    have hvu : (fun t : {t // w t = 0} => v t.1) = u := by
      funext t
      simp only [hv, dite_eq_left t.2]
    have h1 : ∀ n : ℕ, (fun t : {t // w t = 0} => (A₀ ^ n *ᵥ v) t.1) = g ^ n • u := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul, hvu]
      | succ n ih =>
        funext t
        rw [pow_succ', ← mulVec_mulVec, hsum A₀ (hzero s 0) _ t, ih, mulVec_smul,
          show (A₀.submatrix Subtype.val Subtype.val *ᵥ u) = g • u from hu.symm, smul_smul,
          ← pow_succ]
    have h2 : g ^ h • u = 0 := by
      rw [← h1 h]
      funext t
      rw [hpowv, Pi.smul_apply, t.2, smul_zero, Pi.zero_apply]
    exact hu0 ((smul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hg))
  have hNc : Continuous fun z : (ℝ × ℝ) × ℝ => (N z.1 z.2).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [hN, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, submatrix_apply]
    exact (continuous_snd.mul continuous_const).sub ((hAc i.1 j.1).comp continuous_fst)
  have hNev : ∀ᶠ x in 𝓝 x₀, ∀ g ∈ K, (N x g).det ≠ 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun g hg =>
      hNc.continuousAt.eventually_ne (hNdet0 g (hKne g hg))
  refine ⟨fun r τ => γ (r, τ), fun r τ => V (r, τ), hγcont, hVcont, hγ0, hV0, ?_⟩
  filter_upwards [hnear (1 / 4) (by norm_num) (by norm_num), hdet, hNev] with x hx hd hNd
  obtain ⟨hm, hd', h0⟩ := hroot x hx.1
  have hMV : M x (γ x) *ᵥ V x = w := by
    simp only [hV, mulVec_mulVec]
    rw [mul_nonsing_inv _ (Ne.isUnit hd'), one_mulVec]
  rw [hf] at h0
  have hνV : ν ⬝ᵥ V x = 1 := sub_eq_zero.1 h0
  have heig : A x.1 x.2 *ᵥ V x = γ x • V x := by
    rw [hMv, hνV, one_smul] at hMV
    have h1 : γ x • V x - A x.1 x.2 *ᵥ V x = 0 := by
      have := congrArg (fun u => u - w) hMV
      simpa using this
    exact (sub_eq_zero.1 h1).symm
  refine ⟨heig, fun t ht => ?_⟩
  have h1 : N x (γ x) *ᵥ (fun u : {t // w t = 0} => V x u.1) = 0 := by
    funext u
    have h2 := congrFun heig u.1
    rw [hsum _ (hzero x.1 x.2) _ u] at h2
    simp only [hN, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.zero_apply]
    rw [h2, Pi.smul_apply, Pi.smul_apply, sub_self]
  have h3 : (fun u : {t // w t = 0} => V x u.1) = 0 := by
    by_contra h4
    exact hNd _ hm (exists_mulVec_eq_zero_iff.1 ⟨_, h4, h1⟩)
  exact congrFun h3 ⟨t, ht⟩

end ArwHighDim.Seeded
