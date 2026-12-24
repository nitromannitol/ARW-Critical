/-
Cut of the row `TreeStepStmt` (o.332-343).
  `CouplingStmt`  the truncated release at `j`, with `S` held, read on a tree of directions,
                  and the measurability of `G1`
  `KBoundStmt`    interpolation: after the term with no hit is removed, a coefficient needs a
                  hit on an old site
  `GraftStmt`     grafting at the hit keeps the tree domination, at the cost `τ`
  `FreeStmt`      (in `Rules`)
`CouplingPiece` takes `HeldReadStmt` (`Pieces3`). `treeStepStmt_of_cut` proves `TreeStepStmt`.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Rules
import HighDimSeeded.Lower.Pieces3

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

section
variable {d n b : ℕ}

/-- The site of the address `v` in the tree of directions rooted at `j`. -/
def nodeSite (j : Torus d n) (σ : Steps d b) (v : Node b) : Torus d n :=
  v.1.inits.tail.foldl (fun x w => if h : w.length ≤ b then tstep x (σ ⟨w, h⟩) else x) j

/-- All proposed sites, the root included. -/
noncomputable def nodeSites (j : Torus d n) (σ : Steps d b) : Finset (Torus d n) :=
  Finset.univ.image (nodeSite j σ)

/-- A proposal of positive depth lands on an old site. -/
def Hit (F C : Finset (Torus d n)) (j : Torus d n) (σ : Steps d b) : Prop :=
  ∃ v : Node b, v.1 ≠ [] ∧ nodeSite j σ v ∈ F ∪ C

/-- The labels which the release of `j` from `(S, F, C)` can produce on the tree `σ`. -/
def Lab (S F C : Finset (Torus d n)) (j : Torus d n) (σ : Steps d b) (t' : Term d n) : Prop :=
  t'.1 = insert j S ∧ t'.2.1 ⊆ insert j (F ∪ nodeSites j σ) ∧ t'.2.2 ⊆ C ∪ nodeSites j σ

open scoped Classical in
noncomputable def hitInd (S F C : Finset (Torus d n)) (j : Torus d n) (σ : Steps d b)
    (t' : Term d n) : ℝ :=
  if Hit F C j σ ∧ Lab S F C j σ t' then 1 else 0

/-- The average over uniform directions. -/
noncomputable def stepAvg (f : Steps d b → ℝ) : ℝ := (∑ σ, f σ) / Fintype.card (Steps d b)

/-- All releases built from the support of `t`. -/
noncomputable def Big (b₀ : ℕ) (t t' : Term d n) : ℝ :=
  ∑ S ∈ (t.1 ∪ t.2.2).powerset, ∑ F ∈ (t.1 ∪ t.2.2).powerset, ∑ C ∈ (t.1 ∪ t.2.2).powerset,
    ∑ j ∈ t.1 ∪ t.2.2, stepAvg (d := d) (b := b₀) fun σ => hitInd S F C j σ t'

open scoped Classical in
/-- All relabellings within the support of `t`. -/
noncomputable def Relab (t t' : Term d n) : ℝ :=
  if t'.1 ⊆ t.1 ∪ t.2.2 ∧ t'.2.1 ⊆ t.1 ∪ t.2.2 ∧ t'.2.2 ⊆ t.1 ∪ t.2.2 then 1 else 0

end

/-! ## Pieces -/

/-- o.323-331: given the directions, the bits and retentions are integrated out. `h` carries the
factors at the proposed sites; all other factors are untouched. -/
def CouplingStmt : Prop :=
  ∀ (b₀ d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (S F C : Finset (Torus d n)) (j : Torus d n), F ⊆ S → Disjoint C S → j ∉ S →
      (∀ E : Finset (Torus d n), Measurable (G1 r b₀ S F C j E)) ∧
      ∃ h : Steps d b₀ → Finset (Torus d n) → (Torus d n → Bool) → ℝ,
        (∀ σ E a, |h σ E a| ≤ 1) ∧
        (∀ σ E E' a a', (∀ x ∈ nodeSites j σ, (x ∈ E ↔ x ∈ E') ∧ a x = a' x) →
          h σ E a = h σ E' a') ∧
        (∀ σ E a, ¬Hit F C j σ → h σ E a = if j ∈ C then sOf lam - r else 1) ∧
        ∀ E : Finset (Torus d n), E ⊆ insert j S → ∀ C' : Finset (Torus d n),
          ∫ κ, G1 r b₀ S F C j E κ * ∏ x ∈ C', ((if κ.1.1 x then 1 else 0) - r) ∂lawT d n lam r p
            = stepAvg fun σ => ∫ a, (if j ∈ E then (1 : ℝ) else 0) *
                (∏ i ∈ F \ nodeSites j σ, if i ∈ E then (1 : ℝ) else 0) *
                (∏ x ∈ C \ nodeSites j σ, ((if a x then 1 else 0) - r)) * h σ E a *
                ∏ x ∈ C', ((if a x then 1 else 0) - r) ∂bitLaw d n r

def CouplingPiece : Prop := HeldReadStmt → CouplingStmt

/-- o.335-337. The constant depends on the depth only. -/
def KBoundStmt : Prop :=
  CouplingStmt → ∀ b₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam →
    r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (S F C : Finset (Torus d n)) (j : Torus d n) (t' : Term d n),
      F ⊆ S → Disjoint C S → j ∉ S →
      (j ∈ C →
        |K1 lam r p b₀ (S, F, C) j t' -
            (if t' = (insert j S, insert j F, C.erase j) then sOf lam - r else 0)|
          ≤ K * stepAvg (d := d) (b := b₀) fun σ => hitInd S F C j σ t') ∧
      |K2 lam r p b₀ (insert j S, F, ∅) j t'|
        ≤ K * stepAvg (d := d) (b := b₀) fun σ => hitInd S F ∅ j σ t'

/-- o.337-341: mark the hit, graft the subtree below it onto the old target, and draw the rest
independently. -/
def GraftStmt : Prop :=
  ∀ (b₀ : ℕ) (Ts : List Shape), ∃ (Ts' : List Shape) (K : ℝ),
    ∀ (d n : ℕ), 0 < d → 1 ≤ n → ∀ (v : Torus d n) (C : ℝ) (Φ : Term d n → ℝ),
      0 ≤ C → Dom C Ts v Φ →
        Dom (K * C * tauOf d) Ts' v (fun t' => ∑ t : Term d n, |Φ t| * Big b₀ t t') ∧
        Dom (K * C) Ts' v (fun t' => ∑ t : Term d n, |Φ t| * Relab t t')

/-! ## Assembly -/

private lemma stepAvg_nonneg {d b : ℕ} {f : Steps d b → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ stepAvg f :=
  div_nonneg (Finset.sum_nonneg fun σ _ => h σ) (Nat.cast_nonneg _)

private lemma hitInd_nonneg {d n b : ℕ} (S F C : Finset (Torus d n)) (j : Torus d n)
    (σ : Steps d b) (t' : Term d n) : 0 ≤ hitInd S F C j σ t' := by
  unfold hitInd
  split <;> norm_num

private lemma le_Big {d n : ℕ} (b₀ : ℕ) (t t' : Term d n) (S F C : Finset (Torus d n))
    (j : Torus d n) (hS : S ⊆ t.1 ∪ t.2.2) (hF : F ⊆ t.1 ∪ t.2.2) (hC : C ⊆ t.1 ∪ t.2.2)
    (hj : j ∈ t.1 ∪ t.2.2) :
    stepAvg (d := d) (b := b₀) (fun σ => hitInd S F C j σ t') ≤ Big b₀ t t' := by
  have h0 : ∀ (S F C : Finset (Torus d n)) (j : Torus d n),
      0 ≤ stepAvg (d := d) (b := b₀) (fun σ => hitInd S F C j σ t') :=
    fun S F C j => stepAvg_nonneg fun σ => hitInd_nonneg _ _ _ _ _ _
  unfold Big
  refine le_trans ?_ (Finset.single_le_sum (fun S _ => Finset.sum_nonneg fun F _ =>
    Finset.sum_nonneg fun C _ => Finset.sum_nonneg fun j _ => h0 S F C j)
    (Finset.mem_powerset.2 hS))
  refine le_trans ?_ (Finset.single_le_sum (fun F _ => Finset.sum_nonneg fun C _ =>
    Finset.sum_nonneg fun j _ => h0 S F C j) (Finset.mem_powerset.2 hF))
  refine le_trans ?_ (Finset.single_le_sum (fun C _ => Finset.sum_nonneg fun j _ => h0 S F C j)
    (Finset.mem_powerset.2 hC))
  exact Finset.single_le_sum (fun j _ => h0 S F C j) hj

theorem treeStepStmt_of_cut (held : HeldReadStmt) (free : FreeStmt) (couple : CouplingPiece)
    (kbound : KBoundStmt) (graft : GraftStmt) : TreeStepStmt := by
  have coupling := couple held
  intro lam hlam b₀ C Ts
  obtain ⟨Kk, kk, hk⟩ := kbound coupling b₀
  set M := (Ts.map fun T => T.k + 1).sum with hM
  obtain ⟨Kf, kf, hf⟩ := free M
  obtain ⟨Ts', Kg, hg⟩ := graft b₀ Ts
  set G := max Kg 0 with hG
  have hG0 : 0 ≤ G := le_max_right _ _
  set C0 := max C 0 with hC0
  have hC00 : 0 ≤ C0 := le_max_right _ _
  obtain ⟨d₁, h₁⟩ := shift_mem hlam
  refine ⟨G * C0 * (2 + Kk + Kf * Kk), Ts', fun p₀ hp₀ => ⟨d₁, fun d hd => ?_⟩⟩
  obtain ⟨hd1, hr⟩ := h₁ d hd
  refine ⟨1, fun n hn z p hz hp v Φ hwf hdom => ?_⟩
  dsimp only
  set r := sOf lam + z * tauOf d with hrdef
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := hr z hz
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have hτ0 : 0 ≤ tauOf d := by
    unfold tauOf
    positivity
  constructor
  · intro t' ht'
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht'
    have hN : Next lam r p b₀ t t' ≠ 0 := right_ne_zero_of_mul ht
    unfold Next at hN
    split at hN
    · have h2 : (∑ j ∈ t.2.2, K1 lam r p b₀ t j t') ≠ 0 := by
        intro h
        rw [h, zero_div] at hN
        exact hN rfl
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      unfold K1 at hj
      split at hj
      · rename_i hc
        exact ⟨hc.2.1, hc.2.2⟩
      · exact absurd rfl hj
    · obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
      have hK := right_ne_zero_of_mul hx
      unfold K2 at hK
      split at hK
      · rename_i hc
        exact ⟨hc.2.1, hc.2.2⟩
      · exact absurd rfl hK
  -- the domination
  set D : Term d n → ℝ := fun t' => (Ts'.map fun T =>
    ((Finset.univ.filter fun e : Fin T.k → Fin d × Bool => T.term v e = t').card : ℝ) /
      (2 * d : ℝ) ^ T.k).sum with hD
  have hdom0 : Dom C0 Ts v Φ := by
    intro t
    refine (hdom t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hD0 : ∀ t', 0 ≤ D t' := by
    intro t'
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
    positivity
  obtain ⟨hgB, hgR⟩ := hg d n hd1 hn v C0 Φ hC00 hdom0
  have hcard : ∀ t, Φ t ≠ 0 → t.1.card ≤ M := by
    intro t ht
    have h1 : (Ts.map fun T =>
        ((Finset.univ.filter fun e : Fin T.k → Fin d × Bool => T.term v e = t).card : ℝ) /
          (2 * d : ℝ) ^ T.k).sum ≠ 0 := by
      intro h
      have := hdom t
      rw [h, mul_zero] at this
      exact ht (abs_nonpos_iff.1 this)
    obtain ⟨x, hx, hx0⟩ := List.exists_mem_ne_zero_of_sum_ne_zero h1
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
    have h2 : (Finset.univ.filter fun e : Fin T.k → Fin d × Bool => T.term v e = t).Nonempty := by
      rw [← Finset.card_ne_zero]
      intro h
      apply hx0
      rw [h]
      simp
    obtain ⟨e, he⟩ := h2
    have h3 : (T.term v e).1 = t.1 := by rw [(Finset.mem_filter.1 he).2]
    have h4 : t.1.card ≤ T.k + 1 := by
      rw [← h3]
      unfold Shape.term
      refine Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_)
      rw [Fintype.card_fin]
    exact h4.trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hT))
  have hB0 : ∀ t t' : Term d n, 0 ≤ Big b₀ t t' := fun t t' =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => stepAvg_nonneg fun σ => hitInd_nonneg _ _ _ _ _ _
  have hR0 : ∀ t t' : Term d n, 0 ≤ Relab t t' := by
    intro t t'
    unfold Relab
    split <;> norm_num
  have key : ∀ t t' : Term d n, Φ t ≠ 0 → |Next lam r p b₀ t t'|
      ≤ 2 * tauOf d * Relab t t' + (Kk + Kf * Kk) * Big b₀ t t' := by
    intro t t' ht
    have hW := hwf t ht
    have hSM := hcard t ht
    obtain ⟨S, F, Cc⟩ := t
    dsimp only at hSM
    have hFS : F ⊆ S := hW.1
    have hCS : Disjoint Cc S := hW.2
    have hsr : |sOf lam - r| ≤ 2 * tauOf d := by
      have : sOf lam - r = -(z * tauOf d) := by rw [hrdef]; ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg hτ0]
      exact mul_le_mul_of_nonneg_right hz hτ0
    set X := 2 * tauOf d * Relab (S, F, Cc) t' + (Kk + Kf * Kk) * Big b₀ (S, F, Cc) t' with hX
    have hX0 : 0 ≤ X := add_nonneg (mul_nonneg (by positivity) (hR0 _ _))
      (mul_nonneg (add_nonneg kk (mul_nonneg kf kk)) (hB0 _ _))
    have hSU : S ⊆ S ∪ Cc := Finset.subset_union_left
    have hCU : Cc ⊆ S ∪ Cc := Finset.subset_union_right
    unfold Next
    dsimp only
    split
    · rename_i hC
      have hc : (0 : ℝ) < Cc.card := by exact_mod_cast hC.card_pos
      have h1 : ∀ j ∈ Cc, |K1 lam r p b₀ (S, F, Cc) j t'| ≤ X := by
        intro j hj
        have hjS : j ∉ S := Finset.disjoint_left.1 hCS hj
        have h2 := (hk d n lam r p hd1 hlam hr01 hp' S F Cc j t' hFS hCS hjS).1 hj
        have h3 : |if t' = (insert j S, insert j F, Cc.erase j) then sOf lam - r else 0|
            ≤ 2 * tauOf d * Relab (S, F, Cc) t' := by
          split
          · rename_i h
            have : Relab (S, F, Cc) t' = 1 := by
              unfold Relab
              rw [ite_eq_left]
              subst h
              dsimp only
              exact ⟨Finset.insert_subset (hCU hj) hSU,
                Finset.insert_subset (hCU hj) (hFS.trans hSU),
                (Finset.erase_subset _ _).trans hCU⟩
            rw [this, mul_one]
            exact hsr
          · rw [abs_zero]
            exact mul_nonneg (by positivity) (hR0 _ _)
        have h4 := h2.trans (mul_le_mul_of_nonneg_left
          (le_Big b₀ (S, F, Cc) t' S F Cc j hSU (hFS.trans hSU) hCU (hCU hj)) kk)
        have h5 : |K1 lam r p b₀ (S, F, Cc) j t'|
            ≤ 2 * tauOf d * Relab (S, F, Cc) t' + Kk * Big b₀ (S, F, Cc) t' := by
          have := abs_sub_abs_le_abs_sub (K1 lam r p b₀ (S, F, Cc) j t')
            (if t' = (insert j S, insert j F, Cc.erase j) then sOf lam - r else 0)
          linarith
        refine h5.trans ?_
        rw [hX]
        have : 0 ≤ Kf * Kk * Big b₀ (S, F, Cc) t' := mul_nonneg (mul_nonneg kf kk) (hB0 _ _)
        linarith
      rw [abs_div, Nat.abs_cast, div_le_iff₀ hc]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans (le_of_eq ?_))
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · obtain ⟨hsupp, hsum⟩ := hf d n S F hFS hSM
      have h1 : ∀ x : Rel d n, |freeC S F x * K2 lam r p b₀ (x.1, x.2.1, ∅) x.2.2 t'|
          ≤ |freeC S F x| * (Kk * Big b₀ (S, F, Cc) t') := by
        intro x
        by_cases hx : freeC S F x = 0
        · rw [hx]
          simp
        obtain ⟨hx1, hx2, hx3, hx4⟩ := hsupp x hx
        obtain ⟨Y, E, j⟩ := x
        dsimp only at hx1 hx2 hx3 hx4 ⊢
        have hjY : j ∉ Y.erase j := Finset.notMem_erase _ _
        have hEY : E ⊆ Y.erase j := fun i hi =>
          Finset.mem_erase.2 ⟨fun h => hx4 (h ▸ hi), hx2 hi⟩
        have h2 := (hk d n lam r p hd1 hlam hr01 hp' (Y.erase j) E ∅ j t' hEY
          (Finset.disjoint_empty_left _) hjY).2
        rw [Finset.insert_erase hx3] at h2
        have hYU : Y ⊆ S ∪ Cc := hx1.trans hSU
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
          (le_Big b₀ (S, F, Cc) t' _ E ∅ j ((Finset.erase_subset _ _).trans hYU)
            (hx2.trans hYU) (Finset.empty_subset _) (hYU hx3)) kk)) (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h1 x).trans ?_)
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right hsum (mul_nonneg kk (hB0 _ _))).trans ?_
      rw [hX]
      have a1 : 0 ≤ 2 * tauOf d * Relab (S, F, Cc) t' := mul_nonneg (by positivity) (hR0 _ _)
      have a2 : 0 ≤ Kk * Big b₀ (S, F, Cc) t' := mul_nonneg kk (hB0 _ _)
      linarith
  intro t'
  have h1 : |∑ t : Term d n, Φ t * Next lam r p b₀ t t'|
      ≤ 2 * tauOf d * (∑ t : Term d n, |Φ t| * Relab t t')
        + (Kk + Kf * Kk) * ∑ t : Term d n, |Φ t| * Big b₀ t t' := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases ht : Φ t = 0
    · rw [ht]
      simp
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (key t t' ht) (abs_nonneg _)).trans (le_of_eq ?_)
    ring
  have h2 : (∑ t : Term d n, |Φ t| * Relab t t') ≤ G * C0 * D t' := by
    refine (le_abs_self _).trans ((hgR t').trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hC00) (hD0 t')
  have h3 : (∑ t : Term d n, |Φ t| * Big b₀ t t') ≤ G * C0 * tauOf d * D t' := by
    refine (le_abs_self _).trans ((hgB t').trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hC00) hτ0) (hD0 t')
  refine h1.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
    (mul_le_mul_of_nonneg_left h3 (add_nonneg kk (mul_nonneg kf kk)))).trans (le_of_eq ?_)
  simp only [hD]
  ring

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.treeStepStmt_of_cut
