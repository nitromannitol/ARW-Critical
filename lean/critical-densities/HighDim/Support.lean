/-
A14 (l.327): only strongly connected edge sets with at most `n` edges count.

Put weight `y` on the edges of `E'`. By inclusion and exclusion `Phic` is a polynomial in `y`, and
every term of the expansion of `log Phic` is a monomial in `y` which vanishes unless `E'` contains
the edges it uses. In the alternating sum over `E' ⊆ E` only the terms using exactly the edges of
`E` remain, and these have degree larger than `n`.
-/
import HighDim.Pieces
import HighDim.Shared
import HighDim.CutAgree

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

omit [Fintype V] in
theorem supp_ind_le (E : Finset (V × V)) (y : ℝ) (hy : 0 ≤ y) (i j : V) :
    ind E y i j ≤ y := by
  simp only [ind, Matrix.of_apply]
  split_ifs
  exacts [le_rfl, hy]

/-! ### The terms as monomials -/

noncomputable def suppW (β : ℝ → Measure (ℤ → Bool)) (t : ℝ)
    (τ : List (Finset (Spec V ℓ))) : ℝ :=
  (τ.map fun F => edgeWt β t Finset.univ F).prod

theorem supp_slots_union (F G : Finset (Spec V ℓ)) :
    slots (F ∪ G) = slots F ∪ slots G := by
  ext a
  simp only [slots, Finset.mem_biUnion, Finset.mem_union, or_and_right, exists_or]

theorem supp_used_union (F G : Finset (Spec V ℓ)) :
    usedEdges (F ∪ G) = usedEdges F ∪ usedEdges G := by
  simp only [usedEdges, supp_slots_union, Finset.image_union]

theorem supp_tval (hFa : Factorization) (β : ℝ → Measure (ℤ → Bool))
    [∀ t, IsProbabilityMeasure (β t)] (E : Finset (V × V)) (y t : ℝ) (hsub : Sub (ind E y))
    (τ : List (Finset (Spec V ℓ))) :
    tval β (ind E y) t τ
      = (if usedEdges (tunion τ) ⊆ E then suppW β t τ else 0) * y ^ tslots τ := by
  induction τ with
  | nil =>
    have h : usedEdges (tunion ([] : List (Finset (Spec V ℓ)))) = ∅ := by
      simp [tunion, usedEdges, slots]
    rw [h, ite_eq_left (Finset.empty_subset E)]
    simp [tval, suppW, tslots]
  | cons F τ ih =>
    have h1 : tval β (ind E y) t (F :: τ)
        = probI β (ind E y) t F * tval β (ind E y) t τ := by simp [tval]
    have h2 : suppW β t (F :: τ) = edgeWt β t Finset.univ F * suppW β t τ := by simp [suppW]
    have h3 : tslots (F :: τ) = (slots F).card + tslots τ := by simp [tslots]
    have h4 : edgeWt β t E F = if usedEdges F ⊆ E then edgeWt β t Finset.univ F else 0 := by
      by_cases hu : usedEdges F ⊆ E <;> simp [edgeWt, hu]
    rw [h1, ih, probI_ind hFa β E y t hsub, h2, h3, h4, tunion_cons, supp_used_union,
      pow_add]
    by_cases hu : usedEdges F ⊆ E <;> by_cases hv : usedEdges (tunion τ) ⊆ E <;>
      (simp [hu, hv, Finset.union_subset_iff]; try ring)

/-- A connected family of specifications uses a strongly connected edge set. -/
theorem supp_strong (τ : List (Finset (Spec V ℓ))) (h : TConn τ) :
    StrongE (usedEdges (tunion τ)) := by
  set G := tunion τ with hG
  have hverts : ∀ v, v ∈ verts (usedEdges G) ↔ ∃ S ∈ G, v ∈ sverts S.1 := by
    intro v
    simp only [verts, usedEdges, sverts, slots, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion]
    constructor
    · rintro (⟨e, ⟨a, ⟨S, hS, ha⟩, rfl⟩, rfl⟩ | ⟨e, ⟨a, ⟨S, hS, ha⟩, rfl⟩, rfl⟩)
      · exact ⟨S, hS, Or.inl ⟨a, ha, rfl⟩⟩
      · exact ⟨S, hS, Or.inr ⟨a, ha, rfl⟩⟩
    · rintro ⟨S, hS, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · exact Or.inl ⟨_, ⟨a, ⟨S, hS, ha⟩, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨a, ⟨S, hS, ha⟩, rfl⟩, rfl⟩
  have hspec : ∀ S ∈ G, ∀ u ∈ sverts S.1, ∀ v ∈ sverts S.1,
      Relation.ReflTransGen (fun p q => (p, q) ∈ usedEdges G) u v := by
    intro S hS u hu v hv
    refine Relation.ReflTransGen.mono ?_ _ _ (S.2.strong u hu v hv)
    rintro p q ⟨a, ha, hp, hq⟩
    refine Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨S, hS, ha⟩, ?_⟩
    rw [hp, hq]
  intro a ha b hb
  obtain ⟨S0, hS0, ha0⟩ := (hverts a).mp ha
  obtain ⟨S1, hS1, hb1⟩ := (hverts b).mp hb
  set U : Finset (Finset V) := G.image fun S => sverts S.1 with hU
  set T := U.filter fun A => ∀ v ∈ A,
    Relation.ReflTransGen (fun p q => (p, q) ∈ usedEdges G) a v ∧
    Relation.ReflTransGen (fun p q => (p, q) ∈ usedEdges G) v a with hT
  have hTne : T.Nonempty := by
    refine ⟨sverts S0.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hS0, fun v hv => ?_⟩⟩
    exact ⟨hspec S0 hS0 a ha0 v hv, hspec S0 hS0 v hv a ha0⟩
  have hTU : T = U := by
    by_contra hne
    have hss : T ⊂ U := (Finset.filter_subset _ _).ssubset_of_ne hne
    obtain ⟨A, hA, B, hB, hAB⟩ := h T hss hTne
    obtain ⟨w, hwA, hwB⟩ := Finset.not_disjoint_iff.mp hAB
    obtain ⟨hBU, hBT⟩ := Finset.mem_sdiff.mp hB
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hBU
    have hw := (Finset.mem_filter.mp hA).2 w hwA
    refine hBT (Finset.mem_filter.mpr ⟨hBU, fun v hv => ?_⟩)
    exact ⟨hw.1.trans (hspec S hS w hwB v hv), (hspec S hS v hv w hwB).trans hw.2⟩
  have h1 : sverts S1.1 ∈ T := by
    rw [hTU]; exact Finset.mem_image_of_mem _ hS1
  exact ((Finset.mem_filter.mp h1).2 b hb1).1

end

/-! ### Two elementary facts -/

theorem supp_alt {α : Type*} [DecidableEq α] (E U : Finset α) :
    ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) * (if U ⊆ E' then 1 else 0)
      = if U = E then 1 else 0 := by
  by_cases hUE : U = E
  · subst hUE
    rw [ite_eq_left rfl, Finset.sum_eq_single U]
    · simp
    · intro E' hE' hne
      rw [ite_eq_right, mul_zero]
      intro h
      exact hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hE') h)
    · intro h
      exact absurd (Finset.mem_powerset_self U) h
  rw [ite_eq_right hUE]
  by_cases hsub : U ⊆ E
  swap
  · refine Finset.sum_eq_zero fun E' hE' => ?_
    rw [ite_eq_right, mul_zero]
    exact fun h => hsub (h.trans (Finset.mem_powerset.mp hE'))
  obtain ⟨e, heE, heU⟩ : ∃ e ∈ E, e ∉ U := by
    by_contra h
    push Not at h
    exact hUE (Finset.Subset.antisymm hsub h)
  have hE : E = insert e (E.erase e) := (Finset.insert_erase heE).symm
  have hne : e ∉ E.erase e := Finset.notMem_erase _ _
  conv_lhs => arg 1; rw [hE]
  rw [Finset.sum_powerset_insert hne, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun E' hE' => ?_
  have hE'sub := Finset.mem_powerset.mp hE'
  have heE' : e ∉ E' := fun h => hne (hE'sub h)
  have hcard : E.card - E'.card = (E.card - (insert e E').card) + 1 := by
    have h1 : (insert e E').card = E'.card + 1 := Finset.card_insert_of_notMem heE'
    have h2 : (insert e E').card ≤ E.card := by
      refine Finset.card_le_card (Finset.insert_subset heE (hE'sub.trans ?_))
      exact Finset.erase_subset _ _
    omega
  have hiff : U ⊆ insert e E' ↔ U ⊆ E' := Finset.subset_insert_iff_of_notMem heU
  simp only [hiff, hcard, pow_succ]
  ring

/-! ### The alternating sum of the logarithms -/

/-- For every law of the bits: the alternating sum over the subsets of `E` of the coefficient of
degree `n` of `log Phic` vanishes if `E` is not strongly connected or has more than `n` edges. -/
theorem supp_vanish (hVi : Violations) (hFa : Factorization) (hBo : Bonferroni) (hOS : OneStep)
    (hEA : ExpAlgebra) (hDS : DepthStep) (hCE : CondExpansion) (hLE : LogExpansion)
    (hTS : TinySmall) (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    {V : Type} [Fintype V] [DecidableEq V] (n ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hnℓ : n ≤ ℓ)
    (E : Finset (V × V)) (hbad : ¬ StrongE E ∨ n < E.card) (t : ℝ) :
    ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card)
      * coef (fun y => Real.log (Phic β ℓ (ind E' y) t)) n = 0 := by
  set σ : Finset (V × V) → ℝ := fun E' => (-1 : ℝ) ^ (E.card - E'.card) with hσ
  set g : Finset (V × V) → ℝ → ℝ := fun E' t =>
    coef (fun y => Real.log (Phic β ℓ (ind E' y) t)) n with hg
  show ∑ E' ∈ E.powerset, σ E' * g E' t = 0
  obtain ⟨M, C, hLE'⟩ := hLE hVi hFa hOS hBo hEA hDS hCE ℓ hℓ1
  obtain ⟨T, R, c, r, hbd, hcr, hR, hlog⟩ := hLE' V
  obtain ⟨y0, hy0, hsmall⟩ := hTS hFa V ℓ M
  set y1 : ℝ := min y0 (1 / ((Fintype.card V : ℝ) + 1)) with hy1
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
  have hy10 : 0 < y1 := lt_min hy0 (by positivity)
  have hy11 : y1 ≤ 1 := by
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_one hN]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hsubE : ∀ E' : Finset (V × V), ∀ y ∈ Set.Icc (0 : ℝ) y1, Sub (ind E' y) := by
    intro E' y hy
    refine sub_ind E' y hy.1 ?_
    have h1 : y ≤ 1 / ((Fintype.card V : ℝ) + 1) := le_trans hy.2 (min_le_right _ _)
    rw [le_div_iff₀ hN] at h1
    nlinarith [hy.1]
  have hboth : ∀ E' : Finset (V × V), ∀ y ∈ Set.Icc (0 : ℝ) y1,
      0 < Phic β ℓ (ind E' y) t ∧
      |Real.log (Phic β ℓ (ind E' y) t) - ∑ τ ∈ T, c τ * tval β (ind E' y) t τ|
        ≤ ∑ τ ∈ R, r τ * tval β (ind E' y) t τ := by
    intro E' y hy
    refine hlog β (ind E' y) t (hsubE E' y hy) (hsmall β (ind E' y) t (hsubE E' y hy) ?_)
    intro i j
    exact le_trans (supp_ind_le E' y hy.1 i j) (le_trans hy.2 (min_le_left _ _))
  -- the polynomial
  set Q : Finset (V × V) → ℝ → ℝ := fun E' y =>
    ∑ F ∈ (Finset.univ : Finset (Spec V ℓ)).powerset,
      (-1 : ℝ) ^ F.card * (edgeWt β t E' F * y ^ (slots F).card) with hQ
  have hPQ : ∀ E' : Finset (V × V), ∀ y ∈ Set.Icc (0 : ℝ) y1,
      Phic β ℓ (ind E' y) t = Q E' y := by
    intro E' y hy
    rw [Phic_eq_sum hVi]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [probI_ind hFa β E' y t (hsubE E' y hy)]
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y1 := ⟨le_rfl, hy10.le⟩
  have hQ0 : ∀ E' : Finset (V × V), Q E' 0 ≠ 0 := by
    intro E'
    rw [← hPQ E' 0 h0mem]
    exact (hboth E' 0 h0mem).1.ne'
  have hsmooth : ∀ E' : Finset (V × V), ContDiffAt ℝ n (fun y => Real.log (Q E' y)) 0 := by
    intro E'
    refine ContDiffAt.log ?_ (hQ0 E')
    simp only [hQ]
    exact ContDiffAt.sum fun F _ =>
      contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_id.pow _))
  have hg' : ∀ E' : Finset (V × V),
      g E' t = iteratedDeriv n (fun y => Real.log (Q E' y)) 0 / n.factorial := by
    intro E'
    simp only [hg, coef]
    congr 1
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) (hsmooth E')
      Set.self_mem_Ici]
    have heq : (fun y => Real.log (Phic β ℓ (ind E' y) t))
        =ᶠ[𝓝[Set.Ici 0] 0] fun y => Real.log (Q E' y) := by
      filter_upwards [Icc_mem_nhdsGE hy10] with y hy
      rw [hPQ E' y hy]
    exact heq.iteratedDerivWithin_eq (by rw [hPQ E' 0 h0mem])
  set H : ℝ → ℝ := fun y => ∑ E' ∈ E.powerset, σ E' * Real.log (Q E' y) with hH
  have hHsmooth : ContDiffAt ℝ n H 0 :=
    ContDiffAt.sum fun E' _ => contDiffAt_const.mul (hsmooth E')
  have hHder : iteratedDeriv n H 0
      = ∑ E' ∈ E.powerset, σ E' * iteratedDeriv n (fun y => Real.log (Q E' y)) 0 := by
    rw [hH, iteratedDeriv_fun_sum fun E' _ => contDiffAt_const.mul (hsmooth E')]
    exact Finset.sum_congr rfl fun E' _ => iteratedDeriv_const_mul_field _ _
  -- the terms which remain have degree larger than `n`
  have hdeg : ∀ τ ∈ T, usedEdges (tunion τ) = E → n + 1 ≤ tslots τ := by
    intro τ hτ hU
    rcases hbad with hns | hcard
    · refine absurd ?_ hns
      rw [← hU]
      exact supp_strong τ (hbd τ (Finset.mem_union_left _ hτ)).1.2.2
    · have h1 : E.card ≤ (slots (tunion τ)).card := by
        rw [← hU]; exact Finset.card_image_le
      have h2 := card_slots_tunion_le τ
      omega
  set K : ℝ := (∑ τ ∈ T, |c τ * suppW β t τ|)
    + ∑ E' ∈ E.powerset, ∑ τ ∈ R,
        r τ * |if usedEdges (tunion τ) ⊆ E' then suppW β t τ else 0| with hK
  have hbound : ∀ y ∈ Set.Icc (0 : ℝ) y1, |H y| ≤ K * y ^ (n + 1) := by
    intro y hy
    have hy1' : y ≤ 1 := le_trans hy.2 hy11
    set P : Finset (V × V) → ℝ := fun E' => ∑ τ ∈ T, c τ * tval β (ind E' y) t τ with hP
    have hsplit : H y = ∑ E' ∈ E.powerset, σ E' * P E'
        + ∑ E' ∈ E.powerset, σ E' * (Real.log (Phic β ℓ (ind E' y) t) - P E') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun E' _ => ?_
      rw [hPQ E' y hy]
      ring
    have hmainpart : ∑ E' ∈ E.powerset, σ E' * P E'
        = ∑ τ ∈ T, c τ * suppW β t τ * y ^ tslots τ
            * (if usedEdges (tunion τ) = E then 1 else 0) := by
      simp only [hP, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← supp_alt E (usedEdges (tunion τ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun E' hE' => ?_
      rw [supp_tval hFa β E' y t (hsubE E' y hy)]
      simp only [hσ]
      split_ifs <;> ring
    have h1 : |∑ E' ∈ E.powerset, σ E' * P E'|
        ≤ (∑ τ ∈ T, |c τ * suppW β t τ|) * y ^ (n + 1) := by
      rw [hmainpart, Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun τ hτ => ?_)
      split_ifs with hU
      · rw [mul_one, abs_mul, abs_of_nonneg (pow_nonneg hy.1 _)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hy.1 hy1' (hdeg τ hτ hU)) (abs_nonneg _)
      · rw [mul_zero, abs_zero]
        exact mul_nonneg (abs_nonneg _) (pow_nonneg hy.1 _)
    have h2 : |∑ E' ∈ E.powerset, σ E' * (Real.log (Phic β ℓ (ind E' y) t) - P E')|
        ≤ (∑ E' ∈ E.powerset, ∑ τ ∈ R,
            r τ * |if usedEdges (tunion τ) ⊆ E' then suppW β t τ else 0|) * y ^ (n + 1) := by
      rw [Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun E' _ => ?_)
      have hσ1 : |σ E'| = 1 := by simp [hσ]
      rw [abs_mul, hσ1, one_mul, Finset.sum_mul]
      refine le_trans (hboth E' y hy).2 (Finset.sum_le_sum fun τ hτ => ?_)
      rw [supp_tval hFa β E' y t (hsubE E' y hy), ← mul_assoc]
      have hr0 : 0 ≤ r τ := (hcr τ).2.1
      refine mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) hr0)
        (pow_le_pow_of_le_one hy.1 hy1' ?_) (pow_nonneg hy.1 _)
        (mul_nonneg hr0 (abs_nonneg _))
      have := hR τ hτ
      omega
    rw [hsplit, hK, add_mul]
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  have hz := iteratedDeriv_eq_zero_of_le_pow H n hHsmooth K y1 hy10 hbound
  rw [hHder] at hz
  have : ∑ E' ∈ E.powerset, σ E' * g E' t
      = (∑ E' ∈ E.powerset, σ E' * iteratedDeriv n (fun y => Real.log (Q E' y)) 0)
          / n.factorial := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun E' _ => ?_
    rw [hg' E', mul_div_assoc]
  rw [this, hz, zero_div]

/-! ### The piece -/

/-- A14 from the agreement of the coefficients of `meanW` with those of `log Phic`. -/
theorem support_of_cutAgree
    (hCA : TiltIdentity → ∀ lam : ℝ, 0 < lam → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (X : Matrix V V ℝ), (∀ i j, 0 ≤ X i j) → (∀ i, X i i = 0) → ∀ ℓ n : ℕ, n ≤ ℓ →
      let s := lam / (1 + lam)
      let g : ℝ → ℝ := fun t => coef (fun y => Real.log (Phic (arwSite s) ℓ (y • X) t)) n
      DifferentiableAt ℝ g 0 ∧
      coef (fun y => meanW lam (y • X)) n
        = (if n = 0 then s * (Fintype.card V : ℝ) else 0) + deriv g 0 ∧
      g 0 = coef (fun y => Real.log (1 - y • X).det) n) :
    Support := by
  intro hTI hVi hFa hBo hOS hEA hDS hCE hLE hTS lam hlam V _ _ n E hOD hEne hbad
  set s := lam / (1 + lam) with hs
  set ℓ := n + 1 with hℓ
  have hnℓ : n ≤ ℓ := by omega
  set σ : Finset (V × V) → ℝ := fun E' => (-1 : ℝ) ^ (E.card - E'.card) with hσ
  set g : Finset (V × V) → ℝ → ℝ := fun E' t =>
    coef (fun y => Real.log (Phic (arwSite s) ℓ (ind E' y) t)) n with hg
  -- the coefficients of `meanW`
  have hCA' : ∀ E' ∈ E.powerset, DifferentiableAt ℝ (g E') 0 ∧
      coef (fun y => meanW lam (ind E' y)) n
        = (if n = 0 then s * (Fintype.card V : ℝ) else 0) + deriv (g E') 0 := by
    intro E' hE'
    have h0 : ∀ i j, 0 ≤ ind E' 1 i j := by
      intro i j
      simp only [ind, Matrix.of_apply]
      split_ifs <;> norm_num
    have h1 : ∀ i, ind E' 1 i i = 0 := by
      intro i
      have : (i, i) ∉ E' := fun h => hOD _ (Finset.mem_powerset.mp hE' h) rfl
      simp [ind, this]
    have h := hCA hTI lam hlam V (ind E' 1) h0 h1 ℓ n hnℓ
    simp only [← ind_eq_smul] at h
    exact ⟨h.1, h.2.1⟩
  have halt0 : ∑ E' ∈ E.powerset, σ E' = 0 := by
    have h := supp_alt E ∅
    rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp hEne).symm] at h
    simpa only [Finset.empty_subset, ite_true, mul_one] using h
  -- the alternating sum of the coefficients of `log Phic` vanishes at every `t`
  have hmain : ∀ t : ℝ, ∑ E' ∈ E.powerset, σ E' * g E' t = 0 := fun t =>
    supp_vanish hVi hFa hBo hOS hEA hDS hCE hLE hTS (arwSite s) n ℓ (by omega) hnℓ E hbad t
  have hderiv : ∑ E' ∈ E.powerset, σ E' * deriv (g E') 0 = 0 := by
    have h := HasDerivAt.fun_sum (u := E.powerset) (x := (0 : ℝ))
      (A := fun E' t => σ E' * g E' t) (A' := fun E' => σ E' * deriv (g E') 0)
      fun E' hE' => (hCA' E' hE').1.hasDerivAt.const_mul (σ E')
    have hz : (fun t => ∑ E' ∈ E.powerset, σ E' * g E' t) = fun _ => (0 : ℝ) := funext hmain
    rw [hz] at h
    exact h.unique (hasDerivAt_const _ _)
  unfold kappa
  calc ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) * coef (fun y => meanW lam (ind E' y)) n
      = ∑ E' ∈ E.powerset,
          (σ E' * (if n = 0 then s * (Fintype.card V : ℝ) else 0)
            + σ E' * deriv (g E') 0) := by
        refine Finset.sum_congr rfl fun E' hE' => ?_
        rw [(hCA' E' hE').2, mul_add]
    _ = 0 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, halt0, hderiv, zero_mul, add_zero]

theorem Support_holds : Support := support_of_cutAgree cutAgree_holds

end ArwHighDim
