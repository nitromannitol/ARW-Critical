import HighDimSeeded.Lower.Cuts.Poly
import HighDimSeeded.Lower.Proofs.Free
import HighDimSeeded.Lower.Proofs.Shared.RunTree

/-!
The coefficients after `k` release steps are the average, over independent choices of directions
for every release, of the polynomials of the tree runs.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n b₀ : ℕ}

private lemma pathV_eq (S E : Finset (Torus d n)) (x : Rel d n) : pathV S E x = pathC S E x := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [pathV, pathC]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih _ (Finset.erase_ssubset (Finset.mem_sdiff.1 j.2).1)]

private lemma convV_eq (F : Finset (Torus d n)) (x : Rel d n) : convV F x = convC F x := by
  induction F using Finset.strongInduction with
  | H F ih =>
    rw [convV, convC]
    congr 1
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [ih _ (Finset.mem_ssubsets.1 (Finset.mem_filter.1 E.2).1), pathV_eq]

private lemma freeV_eq (S F : Finset (Torus d n)) (x : Rel d n) : freeV S F x = freeC S F x := by
  rw [freeV, freeC, convV_eq, pathV_eq]

/-- The node polynomial vanishes if a differentiated site is not read at all. -/
private lemma nodePoly_zero (lam : ℝ) (π : List (Fin 2) → Torus d n)
    (H C C' E : Finset (Torus d n))
    (G : (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → MvPolynomial (Fin 3) ℝ)
    (x : Torus d n) (hx : x ∈ C')
    (hG : ∀ (D : Node (b₀ + 1) → NodeDatum) (a a' : Torus d n → Bool), (∀ y, y ≠ x → a y = a' y) →
      G (runSeen π H (extD D) (hitV E a) b₀) = G (runSeen π H (extD D) (hitV E a') b₀)) :
    nodePoly lam b₀ π H C C' E G = 0 := by
  have hxs : x ∈ siteSet π (b₀ + 1) H C C' := Finset.mem_union_right _ hx
  unfold nodePoly
  rw [← Finset.insert_erase hxs, Finset.sum_powerset_insert (Finset.notMem_erase _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun A hA => ?_
  have hxA : x ∉ A := fun h => Finset.notMem_erase _ _ (Finset.mem_powerset.1 hA h)
  have h1 : (∏ y ∈ insert x ((siteSet π (b₀ + 1) H C C').erase x) \ C',
        bitWeight (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) (decide (y ∈ insert x A)))
      = ∏ y ∈ insert x ((siteSet π (b₀ + 1) H C C').erase x) \ C',
        bitWeight (MvPolynomial.X 0) (decide (y ∈ A)) := by
    refine Finset.prod_congr rfl fun y hy => ?_
    have hyx : y ≠ x := fun e => (Finset.mem_sdiff.1 hy).2 (e ▸ hx)
    simp [hyx]
  have h2 : (∏ y ∈ C', if y ∈ insert x A then (1 : MvPolynomial (Fin 3) ℝ) else -1)
      = -∏ y ∈ C', if y ∈ A then (1 : MvPolynomial (Fin 3) ℝ) else -1 := by
    rw [← Finset.mul_prod_erase C' _ hx, ← Finset.mul_prod_erase C' _ hx,
      ite_eq_left (Finset.mem_insert_self x A), ite_eq_right hxA, one_mul, neg_one_mul, neg_neg]
    refine Finset.prod_congr rfl fun y hy => ?_
    simp [(Finset.mem_erase.1 hy).1]
  have h3 : ∀ D : Node (b₀ + 1) → NodeDatum,
      G (runSeen π H (extD D) (hitV E fun y => decide (y ∈ insert x A)) b₀)
        = G (runSeen π H (extD D) (hitV E fun y => decide (y ∈ A)) b₀) :=
    fun D => hG D _ _ fun y hy => by simp [hy]
  rw [h1, h2]
  simp only [h3]
  ring

/-- The run does not see the start bit of a site which no address maps to. -/
private lemma run_off (π : List (Fin 2) → Torus d n) (H E : Finset (Torus d n))
    (D : List (Fin 2) → NodeDatum) (a a' : Torus d n → Bool) (x : Torus d n)
    (hπ : ∀ w : List (Fin 2), w.length ≤ b₀ → π w ≠ x) (h : ∀ y, y ≠ x → a y = a' y)
    (k : Fin (b₀ + 1)) :
    (runSeen π H D (hitV E a) b₀ k).2 = (runSeen π H D (hitV E a') b₀ k).2 ∧
      ∀ y, y ≠ x → (runSeen π H D (hitV E a) b₀ k).1 y = (runSeen π H D (hitV E a') b₀ k).1 y := by
  have key := runLevels_congr π π H D (hitV E a') (hitV E a) {y | y ≠ x} b₀
    (fun w hw => ⟨rfl, hπ w hw⟩)
    (fun y hy => by simp only [hitV, h y hy]) k (Nat.lt_succ_iff.1 k.2)
  exact ⟨congrArg (List.map π) key.1, key.2⟩

private lemma nodePoly_G1 (lam : ℝ) (π : List (Fin 2) → Torus d n)
    (H C C' E F : Finset (Torus d n)) (j x : Torus d n) (hx : x ∈ C') (hC : x ∉ C)
    (hπ : ∀ w : List (Fin 2), w.length ≤ b₀ → π w ≠ x) :
    nodePoly lam b₀ π H C C' E (gG1 b₀ F C E j) = 0 := by
  refine nodePoly_zero lam π H C C' E _ x hx fun D a a' h => ?_
  have r := run_off π H E (extD D) a a' x hπ h
  unfold gG1
  refine if_congr Iff.rfl (congrArg₂ (· * ·) ?_ ?_) rfl
  · exact Finset.prod_congr rfl fun i _ => by simp only [fun k => (r k).1]
  · refine Finset.prod_congr rfl fun y hy => ?_
    have hyx : y ≠ x := fun e => hC (e ▸ hy)
    unfold occW
    rw [(r (Fin.last b₀)).2 y hyx]

private lemma nodePoly_G2 (lam : ℝ) (π : List (Fin 2) → Torus d n)
    (H C' E F : Finset (Torus d n)) (j x : Torus d n) (hx : x ∈ C')
    (hπ : ∀ w : List (Fin 2), w.length ≤ b₀ → π w ≠ x) :
    nodePoly lam b₀ π H ∅ C' E (gG2 b₀ F E j) = 0 := by
  refine nodePoly_zero lam π H ∅ C' E _ x hx fun D a a' h => ?_
  have r := run_off π H E (extD D) a a' x hπ h
  unfold gG2
  simp only [fun k => (r k).1]

/-- Outside the addresses of the release, `H` and `C` the coefficient of `(F', C')` is zero. -/
private lemma sites_of_ne {lam : ℝ} {π : List (Fin 2) → Torus d n} {H C F' C' : Finset (Torus d n)}
    {G : Finset (Torus d n) →
      (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → MvPolynomial (Fin 3) ℝ}
    {W : Finset (Torus d n)}
    (hW : ∀ w : List (Fin 2), w.length ≤ b₀ → π w ∈ W) (hCW : C ⊆ W)
    (hz : ∀ E x, x ∈ C' → x ∉ C → (∀ w : List (Fin 2), w.length ≤ b₀ → π w ≠ x) →
      nodePoly lam b₀ π H C C' E (G E) = 0)
    (h : ∑ E ∈ F'.powerset, MvPolynomial.C ((-1 : ℝ) ^ (F'.card - E.card)) *
      nodePoly lam b₀ π H C C' E (G E) ≠ 0) : C' ⊆ W := by
  intro x hx
  by_contra hxW
  refine h (Finset.sum_eq_zero fun E _ => ?_)
  rw [hz E x hx (fun hc => hxW (hCW hc)) fun w hw e => hxW (e ▸ hW w hw), mul_zero]

/-- A release which can be produced is well formed and built from the sites which it reaches. -/
private lemma nextW_support (lam : ℝ) (σ : Steps d (b₀ + 1)) (t t' : Term d n)
    (h : nextW lam tstep b₀ σ t t' ≠ 0) : t' ∈ candV tstep b₀ σ t ∧ Wf t' := by
  set Z := t.1 ∪ t.2.1 ∪ t.2.2 with hZ
  set W := Z ∪ Z.biUnion fun j => Finset.univ.image fun w : Node (b₀ + 1) =>
    addrSite tstep σ j w.1 with hWdef
  have h1Z : t.1 ⊆ Z := Finset.subset_union_left.trans Finset.subset_union_left
  have h3Z : t.2.2 ⊆ Z := Finset.subset_union_right
  have hZW : Z ⊆ W := Finset.subset_union_left
  have addr : ∀ j ∈ Z, ∀ w : List (Fin 2), w.length ≤ b₀ → addrSite tstep σ j w ∈ W :=
    fun j hj w hw => Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨j, hj, Finset.mem_image.2 ⟨⟨w, hw.trans b₀.le_succ⟩, Finset.mem_univ _, rfl⟩⟩)
  have fin : t'.1 ⊆ W → t'.2.1 ⊆ t'.1 → Disjoint t'.2.2 t'.1 → t'.2.2 ⊆ W →
      t' ∈ candV tstep b₀ σ t ∧ Wf t' := by
    intro a b c e
    refine ⟨?_, b, c⟩
    change t' ∈ W.powerset ×ˢ W.powerset ×ˢ W.powerset
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨a, b.trans a, e⟩
  unfold nextW at h
  split at h
  · obtain ⟨j, hj, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    unfold nodeK1 at hk
    split at hk
    case isFalse => exact absurd rfl hk
    case isTrue c =>
      have hjZ := h3Z hj
      refine fin ?_ c.2.1 c.2.2 (sites_of_ne (addr j hjZ) (h3Z.trans hZW)
        (fun E x hx hC hπ => nodePoly_G1 lam _ _ _ _ _ _ _ x hx hC hπ) hk)
      rw [c.1]
      exact Finset.insert_subset (hZW hjZ) (h1Z.trans hZW)
  · obtain ⟨x, hx, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hk' := right_ne_zero_of_mul hk
    simp only [Finset.mem_product, Finset.mem_powerset] at hx
    have hUZ : t.1 ∪ t.2.1 ⊆ Z := Finset.subset_union_left
    unfold nodeK2 at hk'
    split at hk'
    case isFalse => exact absurd rfl hk'
    case isTrue c =>
      refine fin ?_ c.2.1 c.2.2 (sites_of_ne (addr _ (hUZ hx.2.2)) (Finset.empty_subset _)
        (fun E y hy _ hπ => nodePoly_G2 lam _ _ _ _ _ _ y hy hπ) hk')
      rw [c.1]
      exact hx.1.trans (hUZ.trans hZW)

private lemma stepAvg_sum {ι : Type} (s : Finset ι) (f : ι → Steps d b₀ → ℝ) :
    ∑ i ∈ s, stepAvg (f i) = stepAvg fun σ => ∑ i ∈ s, f i σ := by
  unfold stepAvg
  rw [← Finset.sum_div, Finset.sum_comm]

private lemma stepAvg_mul (c : ℝ) (f : Steps d b₀ → ℝ) :
    c * stepAvg f = stepAvg fun σ => c * f σ := by
  unfold stepAvg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- One release step is the direction average of `nextW`. -/
private lemma next_eq (coef : CoefStmt) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) (t t' : Term d n) (ht : Wf t) :
    Next lam r p b₀ t t' = stepAvg fun σ : Steps d (b₀ + 1) =>
      ev (nextW lam tstep b₀ σ t t') r p 0 := by
  obtain ⟨c1, c2⟩ := coef b₀ d n lam r p hd hlam hr hp
  unfold Next nextW
  split
  · have e : ∀ j ∈ t.2.2, K1 lam r p b₀ t j t' = stepAvg fun σ : Steps d (b₀ + 1) =>
        ev (nodeK1 lam b₀ (addrSite tstep σ j) t j t') r p 0 :=
      fun j hj => c1 t j t' (Finset.disjoint_left.1 ht.2 hj)
    rw [Finset.sum_congr rfl e, stepAvg_sum, div_eq_inv_mul, stepAvg_mul]
    congr 1
    funext σ
    simp only [ev, map_mul, map_sum, MvPolynomial.eval_C]
  · set U := (t.1 ∪ t.2.1).powerset ×ˢ (t.1 ∪ t.2.1).powerset ×ˢ (t.1 ∪ t.2.1) with hU
    have hU1 : t.1 ∪ t.2.1 = t.1 := Finset.union_eq_left.2 ht.1
    have supp : ∀ x : Rel d n, x ∉ U → freeC t.1 t.2.1 x = 0 := by
      intro x hx
      by_contra h
      obtain ⟨K, -, hK⟩ := FreeStmt_holds t.1.card
      have s := (hK d n t.1 t.2.1 ht.1 le_rfl).1 x h
      apply hx
      simp only [hU, hU1, Finset.mem_product, Finset.mem_powerset]
      exact ⟨s.1, s.2.1.trans s.1, s.1 s.2.2.1⟩
    rw [← Finset.sum_subset (Finset.subset_univ U) fun x _ hx => by rw [supp x hx, zero_mul]]
    simp only [c2, stepAvg_mul]
    rw [stepAvg_sum]
    congr 1
    funext σ
    simp only [ev, map_sum, map_mul, MvPolynomial.eval_C, freeV_eq]

/-- Only well-formed terms have a nonzero polynomial. -/
private lemma phiW_wf (lam : ℝ) (v : Torus d n) (k : ℕ) (σ : Fin k → Steps d (b₀ + 1))
    (t : Term d n) (h : phiW lam tstep b₀ v k σ t ≠ 0) : Wf t := by
  cases k with
  | zero =>
    have e : ((∅, ∅, {v}) : Term d n) = t := by
      by_contra ne
      exact h (Finsupp.single_eq_of_ne' ne)
    subst e
    exact ⟨subset_rfl, Finset.disjoint_empty_right _⟩
  | succ k =>
    rw [phiW, Finsupp.sum_apply] at h
    obtain ⟨s, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    dsimp only at h
    rw [Finsupp.finsetSum_apply] at h
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have e : u = t := by
      by_contra ne
      exact hu (Finsupp.single_eq_of_ne' ne)
    subst e
    rw [Finsupp.single_eq_same] at hu
    exact (nextW_support lam _ s u (right_ne_zero_of_mul hu)).2

private lemma phiW_succ (lam : ℝ) (v : Torus d n) (k : ℕ) (σ : Fin (k + 1) → Steps d (b₀ + 1))
    (t' : Term d n) :
    phiW lam tstep b₀ v (k + 1) σ t' = ∑ t : Term d n,
      phiW lam tstep b₀ v k (Fin.init σ) t * nextW lam tstep b₀ (σ (Fin.last k)) t t' := by
  rw [phiW, Finsupp.sum_apply, Finsupp.sum_fintype]
  swap
  · intro i
    simp
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i hc
    by_cases h0 : phiW lam tstep b₀ v k (Fin.init σ) t = 0
    · rw [h0, zero_mul]
    · by_cases h1 : nextW lam tstep b₀ (σ (Fin.last k)) t t' = 0
      · rw [h1, mul_zero]
      · exact absurd (nextW_support lam _ t t' h1).1 hc

/-- **`Phi` is the average of `phiW` over independent choices of directions.** -/
theorem HistPiece_holds : HistPiece := by
  intro coef b₀ d n lam r p hd hlam hr hp v k
  induction k with
  | zero =>
    intro t
    have : Nonempty (Fin 0 → Steps d (b₀ + 1)) := ⟨finZeroElim⟩
    simp only [Phi, phiW, Fintype.card_unique, Finset.univ_unique, Finset.sum_singleton,
      Nat.cast_one, div_one, Finsupp.single_apply, eq_comm (a := t)]
    split <;> simp [ev]
  | succ k ih =>
    intro t'
    set A := Fin k → Steps d (b₀ + 1)
    have one : ∀ t : Term d n, Phi lam r p b₀ v k t * Next lam r p b₀ t t'
        = (∑ σ : A, ev (phiW lam tstep b₀ v k σ t) r p 0) / Fintype.card A *
          stepAvg fun τ : Steps d (b₀ + 1) => ev (nextW lam tstep b₀ τ t t') r p 0 := by
      intro t
      rw [ih t]
      by_cases ht : Wf t
      · rw [next_eq coef hd hlam hr hp t t' ht]
      · have z : ∀ σ : A, ev (phiW lam tstep b₀ v k σ t) r p 0 = 0 := by
          intro σ
          have : phiW lam tstep b₀ v k σ t = 0 := by
            by_contra h
            exact ht (phiW_wf lam v k σ t h)
          simp [this, ev]
        simp only [z, Finset.sum_const_zero, zero_div, zero_mul]
    have split : ∑ σ : Fin (k + 1) → Steps d (b₀ + 1), ev (phiW lam tstep b₀ v (k + 1) σ t') r p 0
        = ∑ t : Term d n, (∑ σ : A, ev (phiW lam tstep b₀ v k σ t) r p 0) *
            ∑ τ : Steps d (b₀ + 1), ev (nextW lam tstep b₀ τ t t') r p 0 := by
      rw [← (Fin.snocEquiv fun _ : Fin (k + 1) => Steps d (b₀ + 1)).sum_comp,
        Fintype.sum_prod_type]
      have e1 : ∀ (τ : Steps d (b₀ + 1)) (σ : A),
          Fin.init ((Fin.snocEquiv fun _ : Fin (k + 1) => Steps d (b₀ + 1)) (τ, σ)) = σ :=
        fun _ _ => Fin.init_snoc ..
      have e2 : ∀ (τ : Steps d (b₀ + 1)) (σ : A),
          (Fin.snocEquiv fun _ : Fin (k + 1) => Steps d (b₀ + 1)) (τ, σ) (Fin.last k) = τ :=
        fun _ _ => Fin.snoc_last (α := fun _ => Steps d (b₀ + 1)) ..
      simp only [phiW_succ, e1, e2, ev, map_sum, map_mul, Finset.sum_mul_sum]
      symm
      rw [Finset.sum_congr rfl fun t _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm
    have card : Fintype.card (Fin (k + 1) → Steps d (b₀ + 1))
        = Fintype.card (Steps d (b₀ + 1)) * Fintype.card A := by
      simp only [A, Fintype.card_fun, Fintype.card_fin, pow_succ']
    change ∑ t : Term d n, Phi lam r p b₀ v k t * Next lam r p b₀ t t' = _
    rw [split, card, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [one t, stepAvg, div_mul_div_comm, Nat.cast_mul, mul_comm (Fintype.card A : ℝ)]

end ArwHighDim.Seeded.Lower.LowerCut
