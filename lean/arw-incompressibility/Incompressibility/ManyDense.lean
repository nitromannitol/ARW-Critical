/-
Specified copies of a cube all show a local event with probability at most a product: the shells of
the copies are deleted, after which the copies and the rest do not see each other.
-/
import Incompressibility.ManyDenseLemmas

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

open ManyDenseAux

variable {d : ℕ}

/-- Under the wired law of a set in which the copies do not see the rest, the copies are
independent. -/
private lemma blocks (hblock : BlockProduct) (hlim : LimitFacts) {lam : ℝ} (hd : 1 ≤ d)
    (hlam : 0 < lam) (hF : Family d (wired d lam)) {L M : ℕ} {E : Set (Site d → Bool)}
    (hE : LocalTo (cube d L) E) (I T : Finset (Site d)) (hT : ∀ j ∈ I, tcube L M j ⊆ T)
    (hsep : ∀ j ∈ I, ∀ x ∈ tcube L M j, ∀ y ∈ T, y ∉ tcube L M j → x ≠ y ∧ ¬ Adj x y) :
    wiredPr lam T (allEv L M E I) = wiredPr lam (cube d L) E ^ I.card := by
  set e : Fin I.card → Site d := fun i => (I.equivFin.symm i).1 with he
  have heI : ∀ i, e i ∈ I := fun i => (I.equivFin.symm i).2
  have hall : ∀ P : Site d → Prop, (∀ i, P (e i)) ↔ ∀ j ∈ I, P j := by
    refine fun P => ⟨fun h j hj => ?_, fun h i => h _ (heI i)⟩
    simpa [he] using h (I.equivFin ⟨j, hj⟩)
  set A : Fin (I.card + 1) → Finset (Site d) :=
    Fin.cons (α := fun _ => Finset (Site d)) (T \ I.biUnion (tcube L M))
      (fun i => tcube L M (e i)) with hA
  have hA0 : A 0 = T \ I.biUnion (tcube L M) := rfl
  have hAs : ∀ i : Fin I.card, A i.succ = tcube L M (e i) := fun i => rfl
  have hbu : Finset.univ.biUnion A = T := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      cases k using Fin.cases with
      | zero => exact (Finset.mem_sdiff.1 (hA0 ▸ hk)).1
      | succ i => exact hT _ (heI i) (hAs i ▸ hk)
    · intro hx
      by_cases h : x ∈ I.biUnion (tcube L M)
      · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 h
        refine ⟨(I.equivFin ⟨j, hj⟩).succ, ?_⟩
        rw [hAs]
        simpa [he] using hxj
      · exact ⟨0, hA0 ▸ Finset.mem_sdiff.2 ⟨hx, h⟩⟩
  have hrest : ∀ i x y, x ∈ A (Fin.succ i) → y ∈ A 0 → x ≠ y ∧ ¬ Adj x y := by
    intro i x y hx hy
    rw [hAs] at hx
    rw [hA0, Finset.mem_sdiff] at hy
    exact hsep _ (heI i) x hx y hy.1
      fun h => hy.2 (Finset.mem_biUnion.2 ⟨_, heI i, h⟩)
  have hadj : ∀ x y : Site d, Adj x y → Adj y x := fun x y h => by
    unfold Adj at h ⊢
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => by omega
  have hna : ∀ k l, k ≠ l → ∀ x ∈ A k, ∀ y ∈ A l, x ≠ y ∧ ¬ Adj x y := by
    intro k l hkl x hx y hy
    cases k using Fin.cases with
    | zero =>
      cases l using Fin.cases with
      | zero => exact absurd rfl hkl
      | succ i =>
        have h := hrest i y x hy hx
        exact ⟨h.1.symm, fun ha => h.2 (hadj _ _ ha)⟩
    | succ i =>
      cases l using Fin.cases with
      | zero => exact hrest i x y hx hy
      | succ i' =>
        rw [hAs] at hx hy
        refine hsep _ (heI i) x hx y (hT _ (heI i') hy) fun h => hkl ?_
        have := tcube_disj h hy
        rw [I.equivFin.symm.injective (Subtype.ext this)]
  set g : (i : Fin I.card) → (A i.succ → Bool) → ℝ := fun i y =>
    if (fun z => zeroExt (A i.succ) y (z + place L M (e i))) ∈ E then 1 else 0 with hg
  set f : (k : Fin (I.card + 1)) → (A k → Bool) → ℝ :=
    Fin.cons (α := fun k => (A k → Bool) → ℝ) (wired d lam (A 0))
      (fun i y => wired d lam (A i.succ) y * g i y) with hf
  have hprod := hblock.1 d lam hd hlam _ A hna fun x => ∏ i, g i (x i.succ)
  have hsum : ∀ x : (k : Fin (I.card + 1)) → (A k → Bool),
      (∏ k, wired d lam (A k) (x k)) * ∏ i, g i (x i.succ) = ∏ k, f k (x k) := by
    intro x
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun k => f k (x k)), mul_assoc,
      ← Finset.prod_mul_distrib]
    rfl
  rw [Finset.sum_congr rfl fun x _ => hsum x, ← Fintype.prod_sum, Fin.prod_univ_succ] at hprod
  have h0 : ∑ y, f 0 y = 1 := hF.sum_one _
  have h1 : ∀ i : Fin I.card, ∑ y, f i.succ y = wiredPr lam (cube d L) E := by
    intro i
    rw [← one_copy hlim hd hlam L M E (e i), ← hAs i, wiredPr, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    change wired d lam (A i.succ) y * g i y = _
    simp only [hg, mul_ite, mul_one, mul_zero]
    exact if_congr Iff.rfl rfl rfl
  rw [h0, one_mul, Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hprod
  rw [← hprod, ← hbu, wiredPr, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hiff : zeroExt (Finset.univ.biUnion A) y ∈ allEv L M E I ↔
      ∀ i : Fin I.card, (fun z => zeroExt (A i.succ)
        (fun a => y ⟨a.1, Finset.mem_biUnion.2 ⟨i.succ, Finset.mem_univ _, a.2⟩⟩)
        (z + place L M (e i))) ∈ E := by
    refine (hall fun j => (fun z => zeroExt (Finset.univ.biUnion A) y (z + place L M j)) ∈ E
      ).symm.trans (forall_congr' fun i => ?_)
    have hV : tcube L M (e i) ⊆ Finset.univ.biUnion A := hbu.symm ▸ hT _ (heI i)
    exact copy_congr hE hV (hAs i).ge _ _ fun z hz => rfl
  simp only [hg, Finset.prod_boole, Finset.mem_univ, true_implies, mul_ite, mul_one, mul_zero]
  exact if_congr hiff rfl rfl

theorem ManyDense_holds : WiredStack → LimitFacts → BlockProduct → ShellFacts → CornerCost →
    Th.DetRatio → PackBound → ManyDense := by
  intro hW hlim hblock hshell hcorner hdet hpack d lam hd hlam
  have : NeZero d := ⟨by omega⟩
  have hF : Family d (wired d lam) := family_wired (by omega) hlam
  obtain ⟨Cs, hS⟩ := hshell d hd
  obtain ⟨Cp, hCp, hpack⟩ := hpack d (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hlog : 0 ≤ Real.log (2 * (d : ℝ)) := Real.log_nonneg (by linarith)
  set K : ℝ := 2 * d * Cp + Cs * Real.log (2 * d) with hK
  have hK1 : 2 * d * Cp ≤ K := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) Cs) hlog; linarith
  have hK2 : (Cs : ℝ) * Real.log (2 * d) ≤ K := by
    have : 0 ≤ 2 * (d : ℝ) * Cp := by positivity
    linarith
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK1
  refine ⟨K, hK0, fun L M E hL hE I hI hne => ?_⟩
  obtain ⟨h1, hinj, hpeel, hsep⟩ := hS L M hL I hI
  set T := cube d M \ I.biUnion (shell L M) with hT
  set C := cube d M \ I.image (corner L M) with hC
  have hTU : T ⊆ cube d M := Finset.sdiff_subset
  have htT : ∀ j ∈ I, tcube L M j ⊆ T := fun j hj => (h1 j hj).1
  set w := wiredPr lam (cube d L) E with hw
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun _ _ => hF.nonneg _ _
  change wiredPr lam (cube d M) (allEv L M E I) ≤ _
  refine (del_event hlam hW hE hTU htT).trans ?_
  rw [blocks hblock hlim (by omega) hlam hF hE I T htT hsep, ← hw, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hw0 _)
  have hsplit : (1 - walk d T).det / (1 - walk d (cube d M)).det
      = (1 - walk d C).det / (1 - walk d (cube d M)).det *
        ((1 - walk d T).det / (1 - walk d C).det) := by
    rw [mul_comm, div_mul_div_cancel₀ (Restrict.det_ne_zero C)]
  have hc := ratio_corner hcorner hpack I hne (corner L M) hinj
    fun j hj => (h1 j hj).2.1 (h1 j hj).2.2.1
  have hr := ratio_rest hdet I (cube d M) (shell L M) (corner L M) (Cs * L ^ (d - 1))
    (fun j hj => (h1 j hj).2.2.1) (fun j hj => (h1 j hj).2.2.2) hpeel
  have hr0 : 0 ≤ (1 - walk d T).det / (1 - walk d C).det := by
    refine zero_le_one.trans (ratio_ge_one hlam hW hF ?_)
    refine Finset.sdiff_subset_sdiff subset_rfl fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_biUnion.2 ⟨j, hj, (h1 j hj).2.2.1⟩
  rw [hsplit]
  have h2d : (0 : ℝ) ≤ 2 * d := mul_nonneg zero_le_two (Nat.cast_nonneg d)
  have hroot : (0 : ℝ) ≤ (I.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx : 0 ≤ 2 * (d : ℝ) * (Cp * (M : ℝ) / (I.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :=
    mul_nonneg h2d (div_nonneg (mul_nonneg hCp.le (Nat.cast_nonneg M)) hroot)
  refine (mul_le_mul hc hr hr0 (pow_nonneg hx _)).trans ?_
  have he : (2 * (d : ℝ)) ^ (I.card * (Cs * L ^ (d - 1)))
      ≤ Real.exp (K * (L : ℝ) ^ (d - 1)) ^ I.card := by
    rw [mul_comm I.card, pow_mul]
    refine pow_le_pow_left₀ (pow_nonneg h2d _) ?_ _
    rw [← Real.exp_log (show (0 : ℝ) < 2 * d by linarith), ← Real.exp_nat_mul,
      Real.exp_le_exp]
    push_cast
    have := mul_le_mul_of_nonneg_right hK2 (pow_nonneg (Nat.cast_nonneg (α := ℝ) L) (d - 1))
    linarith
  have hb : 2 * (d : ℝ) * (Cp * (M : ℝ) / (I.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
      ≤ K * (M : ℝ) / (I.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [mul_div_assoc', ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg M)) hroot
  rw [mul_pow (K * (M : ℝ) / _)]
  exact mul_le_mul (pow_le_pow_left₀ hx hb _) he (pow_nonneg h2d _)
    (pow_nonneg (hx.trans hb) _)

end ArwIncompressibility
