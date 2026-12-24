/-
`CoefStmt` (o.323-331): the coefficients of one release are direction averages of the explicit
polynomials of the tree run.

`integral_sites` sums over the initial bits at the sites which are read, `integral_nodes` over the
data of the addresses. `node_mean` is the divided difference: at a site of `C'` the weight of the
bit times the centred bit is `r (1 - r)` times a sign. `coef_term` joins it with `HeldReadStmt`.
-/
import HighDimSeeded.Lower.Proofs.Shared.HeldSigned
import HighDimSeeded.Lower.Proofs.Shared.RunTree
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw
import HighDimSeeded.Lower.Proofs.FixedFresh
import HighDimSeeded.Lower.Proofs.HeldRead
import HighDimSeeded.Lower.Proofs.RunLocal
import HighDimSeeded.Lower.Proofs.Shift

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n b b₀ : ℕ} {lam r p : ℝ}

/-- A function of finitely many of the independent bits has as mean the sum over their values. -/
private lemma integral_sites {V : Type} [Fintype V] [DecidableEq V]
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (S : Finset V) (f : (V → Bool) → ℝ)
    (hf : ∀ a a' : V → Bool, (∀ x ∈ S, a x = a' x) → f a = f a') :
    ∫ a, f a ∂(Measure.pi fun _ : V => coin01 r)
      = ∑ A ∈ S.powerset,
          (∏ x ∈ S, if x ∈ A then r else 1 - r) * f fun x => decide (x ∈ A) := by
  set cyl : Finset V → Set (V → Bool) := fun A => {a | ∀ x ∈ S, a x ∈ ({decide (x ∈ A)} : Set Bool)}
    with hcyl
  have hsum : ∀ a, f a
      = ∑ A ∈ S.powerset, (cyl A).indicator (fun _ => f fun x => decide (x ∈ A)) a := by
    intro a
    have hmem : a ∈ cyl (S.filter fun x => a x = true) := by
      intro x hx
      cases h : a x <;> simp [hx, h]
    rw [Finset.sum_eq_single (S.filter fun x => a x = true)]
    · rw [Set.indicator_of_mem hmem]
      exact hf _ _ hmem
    · intro A hA hne
      refine Set.indicator_of_notMem (fun h => hne ?_) _
      ext x
      rw [Finset.mem_filter]
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · have hxS := Finset.mem_powerset.1 hA hx
        exact ⟨hxS, by simpa [hx] using h x hxS⟩
      · simpa [hx.2] using h x hx.1
    · exact fun h => (h (Finset.mem_powerset.2 (Finset.filter_subset _ _))).elim
  rw [integral_congr_ae (ae_of_all _ hsum), integral_finsetSum _ fun _ _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integral_indicator_const _ (MeasurableSet.of_discrete), smul_eq_mul]
  simp only [hcyl]
  rw [TreeLaw.pi_real_forall]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun x _ => ?_) rfl
  rw [TreeLaw.coin01_real hr]
  simp

/-- The mean over the data of the addresses, with the weights of `nodeWt`. -/
private lemma integral_nodes (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (g : (Node b → NodeDatum) → ℝ) :
    ∫ D, g D ∂(Measure.pi fun _ : Node b => TreeLaw.nodeLaw lam p)
      = ∑ D, ev (nodeWt lam D) r p 0 * g D := by
  have := TreeLaw.isProbabilityMeasure_nodeLaw (p := p) hlam
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [smul_eq_mul]
  refine congrArg₂ (· * ·) ?_ rfl
  have h1 : ∀ w, (TreeLaw.nodeLaw lam p).real {D w}
      = (if (D w).1 then sOf lam else 1 - sOf lam) * ∏ i, if (D w).2 i then p else 1 - p := by
    intro w
    have e : ({D w} : Set NodeDatum) = {(D w).1} ×ˢ {(D w).2} := by
      rw [Set.singleton_prod_singleton]
    rw [e, TreeLaw.nodeLaw, measureReal_prod_prod, TreeLaw.coin_real (TreeLaw.sOf_mem_Icc hlam)]
    refine congrArg₂ (· * ·) rfl ?_
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => TreeLaw.coin01_real hp _
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, h1]
  simp only [ev, nodeWt, bitWeight, map_prod, map_mul, apply_ite (MvPolynomial.eval _), map_sub,
    map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The mean over the tree of a function of the run times the centred bits of `C'`, divided by
`(r (1 - r)) ^ #C'`, is the value of `nodePoly`. The function reads the pending sites and the states
on `C`. -/
private lemma node_mean (hlam : 0 < lam) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (π : List (Fin 2) → Torus d n) (H C C' E : Finset (Torus d n))
    (G : (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → MvPolynomial (Fin 3) ℝ)
    (g : (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → ℝ)
    (hG : ∀ R, ev (G R) r p 0 = g R)
    (hg : ∀ R R', (∀ k, (R k).2 = (R' k).2) → (∀ k, ∀ x ∈ C, (R k).1 x = (R' k).1 x) →
      g R = g R') :
    (∫ z, g (runSeen π H (extD z.2) (hitV E z.1) b₀) *
          ∏ x ∈ C', ((if z.1 x then 1 else 0) - r) ∂treeBits d n (b₀ + 1) lam r p)
        / (r * (1 - r)) ^ C'.card
      = ev (nodePoly lam b₀ π H C C' E G) r p 0 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have := TreeLaw.isProbabilityMeasure_nodeLaw (p := p) hlam
  have : IsProbabilityMeasure (bitLaw d n r) := by
    unfold bitLaw
    infer_instance
  set S := siteSet π (b₀ + 1) H C C' with hS
  have hC' : C' ⊆ S := fun x hx => Finset.mem_union_right _ hx
  have hC : C ⊆ S := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hπ : ∀ w : List (Fin 2), w.length ≤ b₀ + 1 → π w = π w ∧ π w ∈ (↑S : Set (Torus d n)) :=
    fun w hw => ⟨rfl, Finset.mem_coe.2 <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_left _ <| Finset.mem_image.2 ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩⟩
  have hloc : ∀ a a' : Torus d n → Bool, (∀ x ∈ S, a x = a' x) → ∀ D,
      g (runSeen π H D (hitV E a) b₀) = g (runSeen π H D (hitV E a') b₀) := by
    intro a a' h D
    have key := fun k : Fin (b₀ + 1) => runLevels_congr π π H D (hitV E a') (hitV E a)
      (↑S) (b₀ + 1) hπ (fun x hx => by unfold hitV; rw [h x hx]) k.val (by omega)
    refine hg _ _ (fun k => ?_) (fun k x hx => ?_)
    · exact congrArg (List.map π) (key k).1
    · exact (key k).2 x (hC hx)
  unfold treeBits
  rw [integral_prod _ Integrable.of_finite, bitLaw, integral_sites hr' S]
  swap
  · intro a a' h
    refine integral_congr_ae (ae_of_all _ fun D => ?_)
    dsimp only
    rw [hloc a a' h]
    exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun x hx => by simp only [h x (hC' hx)])
  have hev : ev (nodePoly lam b₀ π H C C' E G) r p 0
      = ∑ A ∈ S.powerset, (∏ x ∈ S \ C', if x ∈ A then r else 1 - r) *
          (∏ x ∈ C', if x ∈ A then (1 : ℝ) else -1) *
          ∑ D : Node (b₀ + 1) → NodeDatum, ev (nodeWt lam D) r p 0 *
            g (runSeen π H (extD D) (hitV E fun x => decide (x ∈ A)) b₀) := by
    simp only [← hG]
    simp only [ev, nodePoly, ← hS, bitWeight, map_sum, map_mul, map_prod,
      apply_ite (MvPolynomial.eval _), map_sub, map_one, map_neg, MvPolynomial.eval_X,
      Matrix.cons_val_zero, decide_eq_true_eq]
  rw [hev, Finset.sum_div]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hr0 : (r * (1 - r)) ^ C'.card ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hr.1.ne' (sub_ne_zero.2 hr.2.ne'))
  have hc : (∏ x ∈ C', if x ∈ A then r else 1 - r) *
        (∏ x ∈ C', ((if decide (x ∈ A) then (1 : ℝ) else 0) - r))
      = (r * (1 - r)) ^ C'.card * ∏ x ∈ C', if x ∈ A then (1 : ℝ) else -1 := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx]
      ring
  dsimp only
  rw [integral_nodes (r := r) hlam hp, ← Finset.prod_sdiff hC', div_eq_iff hr0]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun D _ => ?_
  linear_combination ((∏ x ∈ S \ C', if x ∈ A then r else 1 - r) *
    (ev (nodeWt lam D) r p 0 *
      g (runSeen π H (extD D) (hitV E fun x => decide (x ∈ A)) b₀))) * hc

/-- One term of the coefficient: the mean over the environment is the direction average of the
node polynomials. -/
private lemma coef_term (held : HeldReadStmt) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (H C C' E : Finset (Torus d n)) (j : Torus d n) (hj : j ∉ H) (hE : E ⊆ insert j H)
    (G : (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → MvPolynomial (Fin 3) ℝ)
    (g : (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → ℝ)
    (hG : ∀ R, ev (G R) r p 0 = g R)
    (hg : ∀ R R', (∀ k, (R k).2 = (R' k).2) → (∀ k, ∀ x ∈ C, (R k).1 x = (R' k).1 x) →
      g R = g R')
    (hg1 : ∀ R, |g R| ≤ 1) (hg0 : j ∉ E → ∀ R, g R = 0) :
    (∫ κ, g (relSeen b₀ κ H E j) * ∏ x ∈ C', ((if κ.1.1 x then 1 else 0) - r)
          ∂lawT d n lam r p) / (r * (1 - r)) ^ C'.card
      = stepAvg fun σ : Steps d (b₀ + 1) =>
          ev (nodePoly lam b₀ (addrSite tstep σ j) H C C' E G) r p 0 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have node := fun σ : Steps d (b₀ + 1) => node_mean (b₀ := b₀) hlam hr
    (Set.Ico_subset_Icc_self hp) (addrSite tstep σ j) H C C' E G g hG hg
  unfold stepAvg
  simp only [← node]
  rw [← Finset.sum_div, div_right_comm]
  refine congrArg (· / (r * (1 - r)) ^ C'.card) ?_
  by_cases hjE : j ∈ E
  · refine integral_relSeen held b₀ hd hlam hr' hp hj hjE hE
      (fun a w => g w * ∏ x ∈ C', ((if a x then 1 else 0) - r)) fun a w => ?_
    rw [abs_mul, Finset.abs_prod]
    refine (mul_le_mul (hg1 w) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun x _ => ?_)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    rw [abs_le]
    split <;> constructor <;> linarith [hr'.1, hr'.2]
  · simp [hg0 hjE]

/-- `CoefStmt`, from the reading of the release on the tree (o.323-331). -/
theorem CoefPiece_holds : CoefPiece := by
  intro held b₀ d n lam r p hd hlam hr hp
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  constructor
  · intro t j t' hj
    unfold K1 nodeK1
    split_ifs with h
    swap
    · simp [stepAvg, ev]
    have hE : ∀ E ∈ t'.2.1.powerset, E ⊆ insert j t.1 := fun E hE =>
      (Finset.mem_powerset.1 hE).trans (h.1 ▸ h.2.1)
    have term := fun E (hEm : E ∈ t'.2.1.powerset) => coef_term (b₀ := b₀) (n := n) held hd hlam
      hr hp t.1 t.2.2 t'.2.2 E j hj (hE E hEm) (gG1 b₀ t.2.1 t.2.2 E j)
      (fun R => if j ∈ E then G1Read r t.2.1 t.2.2 E R else 0)
      (fun R => by
        unfold ev gG1 G1Read
        by_cases hjE : j ∈ E
        · simp only [ite_eq_left hjE, map_mul, map_prod, map_sub, apply_ite (MvPolynomial.eval _),
            map_one, map_zero, MvPolynomial.eval_X, Matrix.cons_val_zero]
        · simp only [ite_eq_right hjE, map_zero])
      (fun R R' h2 h1 => by
        refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
        unfold G1Read
        refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun x hx => by
          unfold occW; rw [h1 (Fin.last b₀) x hx])
        simp only [h2])
      (fun R => by
        split_ifs
        · exact abs_G1Read_le hr' _ _ _ _
        · simp)
      (fun hjE R => ite_eq_right hjE)
    have e : coefM lam r p (G1 r b₀ t.1 t.2.1 t.2.2 j) t'.2.1 t'.2.2
        = ∑ E ∈ t'.2.1.powerset, (-1 : ℝ) ^ (t'.2.1.card - E.card) *
            stepAvg fun σ : Steps d (b₀ + 1) => ev (nodePoly lam b₀ (addrSite tstep σ j) t.1
              t.2.2 t'.2.2 E (gG1 b₀ t.2.1 t.2.2 E j)) r p 0 := by
      unfold coefM
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun E hEm => ?_
      rw [mul_div_assoc, ← term E hEm]
      refine congrArg _ (congrArg (· / _) (integral_congr_ae (ae_of_all _ fun κ => ?_)))
      dsimp only
      rw [G1_eq_read]
    rw [e]
    simp only [stepAvg, ev, map_sum, map_mul, MvPolynomial.eval_C, mul_div_assoc', Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div]
  · intro t j t'
    unfold K2 nodeK2
    split_ifs with h
    swap
    · simp [stepAvg, ev]
    have hE : ∀ E ∈ t'.2.1.powerset, E ⊆ insert j (t.1.erase j) := fun E hE =>
      ((Finset.mem_powerset.1 hE).trans (h.1 ▸ h.2.1)).trans (Finset.insert_erase_subset _ _)
    set g : Finset (Torus d n) → (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → ℝ :=
      fun E R => if j ∈ E then
        (∏ i ∈ t.2.1, if i ∈ E ∨ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧ i ∈ (R k).2 then (1 : ℝ) else 0)
          - ∏ i ∈ t.2.1, if i ∈ E then (1 : ℝ) else 0
      else 0 with hgdef
    have h01 : ∀ (P : Torus d n → Prop) [DecidablePred P],
        (∏ i ∈ t.2.1, if P i then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := fun P _ =>
      ⟨Finset.prod_nonneg fun _ _ => by split <;> norm_num,
        Finset.prod_le_one₀ (fun _ _ => by split <;> norm_num) fun _ _ => by split <;> norm_num⟩
    have term := fun E (hEm : E ∈ t'.2.1.powerset) => coef_term (b₀ := b₀) (n := n) held hd hlam
      hr hp (t.1.erase j) ∅ t'.2.2 E j (Finset.notMem_erase _ _) (hE E hEm) (gG2 b₀ t.2.1 E j)
      (g E)
      (fun R => by
        simp only [ev, gG2, hgdef]
        by_cases hjE : j ∈ E
        · simp only [ite_eq_left hjE, map_sub, map_prod, apply_ite (MvPolynomial.eval _), map_one,
            map_zero]
        · simp only [ite_eq_right hjE, map_zero])
      (fun R R' h2 _ => by simp only [hgdef, h2])
      (fun R => by
        simp only [hgdef]
        split_ifs with hjE
        swap
        · simp
        rw [abs_le]
        constructor
        · linarith [(h01 (fun i => i ∈ E ∨ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧ i ∈ (R k).2)).1,
            (h01 (fun i => i ∈ E)).2]
        · linarith [(h01 (fun i => i ∈ E ∨ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧ i ∈ (R k).2)).2,
            (h01 (fun i => i ∈ E)).1])
      (fun hjE R => ite_eq_right hjE)
    have hread : ∀ (E : Finset (Torus d n)) (κ : KEnvV (Torus d n) d),
        G2 b₀ (t.1.erase j) t.2.1 j E κ = g E (relSeen b₀ κ (t.1.erase j) E j) := by
      intro E κ
      simp only [G2, hgdef]
      refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
      refine congrArg₂ (· - ·) (Finset.prod_congr rfl fun i _ => ?_) rfl
      refine ite_congr (propext (or_congr_right ?_)) (fun _ => rfl) (fun _ => rfl)
      exact ⟨fun ⟨k, hk, hi⟩ => ⟨⟨k, by omega⟩, hk, hi⟩, fun ⟨k, hk, hi⟩ => ⟨k.val, hk, hi⟩⟩
    have e : coefM lam r p (G2 b₀ (t.1.erase j) t.2.1 j) t'.2.1 t'.2.2
        = ∑ E ∈ t'.2.1.powerset, (-1 : ℝ) ^ (t'.2.1.card - E.card) *
            stepAvg fun σ : Steps d (b₀ + 1) => ev (nodePoly lam b₀ (addrSite tstep σ j)
              (t.1.erase j) ∅ t'.2.2 E (gG2 b₀ t.2.1 E j)) r p 0 := by
      unfold coefM
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun E hEm => ?_
      rw [mul_div_assoc, ← term E hEm]
      refine congrArg _ (congrArg (· / _) (integral_congr_ae (ae_of_all _ fun κ => ?_)))
      dsimp only
      rw [hread]
    rw [e]
    simp only [stepAvg, ev, map_sum, map_mul, MvPolynomial.eval_C, mul_div_assoc', Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div]

theorem CoefStmt_holds : CoefStmt := CoefPiece_holds
  (heldReadStmt_of ShiftStmt_holds FixedFreshStmt_holds RunLocalStmt_holds)

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.CoefStmt_holds
