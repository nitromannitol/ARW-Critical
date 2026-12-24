/-
Common part of the second cuts of the upper half of bundle U2 (`TiltMixStmt`, `ManyToOneStmt`):
explorations of states which keep their directions, and the lumping piece `OLumpStmt`: summed over
classes, the oriented mean offspring is `matAt`, children of states are states, and some state has
a pending jump.

Compiled as the module `HighDimSeeded.Cuts.Oriented`.
-/
import HighDimSeeded.UpperPieces

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal Matrix

namespace ArwHighDim.Seeded

noncomputable instance (d h : ℕ) : DecidableEq (OState d h) := Classical.decEq _

/-! ## Definitions -/

/-- The number of pending jumps out of the last generation of an oriented state. -/
def oW {d h : ℕ} (t : OState d h) : ℝ :=
  ((∑ k : Fin (2 ^ h - 1), if gen k.val = h - 1 then
      (t k).elim 0 (fun n => n.2.2.2.2.1.toNat + n.2.2.2.2.2.toNat) else 0 : ℕ) : ℝ)

/-- The vertex `k` is a child which its parent has. -/
def oPending {d : ℕ} (F : OForest d) (k : ℕ) : Bool :=
  (F (parent k)).elim false (fun n => if childNo k = 0 then n.2.2.2.2.1 else n.2.2.2.2.2)

/-- The weight of a direction, a fresh bit and a proposed old bit. -/
noncomputable def oWeight (d : ℕ) (lam r : ℝ) (c : (Fin d × Bool) × Bool × Bool) : ℝ :=
  (1 / (2 * d) : ℝ) * (if c.2.1 then sOf lam else 1 - sOf lam) * (if c.2.2 then r else 1 - r)

/-- The exploration with a given rule `add` for processing a vertex. -/
noncomputable def gExplore {d : ℕ}
    (add : OForest d → ℕ → (Fin d × Bool) × Bool × Bool → OForest d) (lam r : ℝ)
    (Φ : OForest d → ℝ) : List ℕ → OForest d → ℝ
  | [], F => Φ F
  | k :: ks, F =>
    if oPending F k then ∑ c, oWeight d lam r c * gExplore add lam r Φ ks (add F k c)
    else gExplore add lam r Φ ks F

open scoped Classical in
/-- The value of `g` summed over the two child states of a forest. -/
noncomputable def oKids {d h : ℕ} (g : OState d h → ℝ) (F : OForest d) : ℝ :=
  ∑ w : Fin 2, if (F (w.val + 1)).isSome = true then g (fun j => F (subIx w.val j.val)) else 0

/-! ## The lumping piece -/

/-- Lumping. Summed over classes the oriented mean offspring of a state is `matAt`; children of
states are states; and some state has a pending jump. Induction along the list of vertices, the
oriented forest being the image of the class forest under an injective signed map of the axes. -/
def OLumpStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h → ∀ d : ℕ, 2 ^ (h + 1) ≤ d → ∀ r : ℝ,
    (∀ (f : State h → ℝ) (t : OState d h) (hc : IsState (oCanon t)),
      (oMat d h lam r).mulVec (oV f) t = (matAt lam h r 1 (tauOf d)).mulVec f ⟨oCanon t, hc⟩) ∧
    (∀ t t' : OState d h, IsState (oCanon t) → oMat d h lam r t t' ≠ 0 → IsState (oCanon t')) ∧
    ∃ t : OState d h, IsState (oCanon t) ∧ 0 < oW t

/-! ## Elementary facts on explorations -/

lemma oExplore_eq_gExplore {d : ℕ} (lam r : ℝ) (Φ : OForest d → ℝ) :
    ∀ ks F, oExplore lam r Φ ks F = gExplore oAdd lam r Φ ks F := by
  intro ks
  induction ks with
  | nil => intro F; rfl
  | cons k ks ih =>
      intro F
      simp only [oExplore, gExplore, ih]
      rfl

section

variable {d : ℕ} {add : OForest d → ℕ → (Fin d × Bool) × Bool × Bool → OForest d} {lam r : ℝ}

lemma sOf_pos' (hlam : 0 < lam) : 0 < sOf lam := by
  unfold sOf; positivity

lemma sOf_lt_one' (hlam : 0 < lam) : sOf lam < 1 := by
  unfold sOf
  rw [div_lt_one (by linarith)]; linarith

lemma oWeight_nonneg (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (c : (Fin d × Bool) × Bool × Bool) : 0 ≤ oWeight d lam r c := by
  have h1 := (sOf_pos' hlam).le
  have h2 : 0 ≤ 1 - sOf lam := by linarith [sOf_lt_one' hlam]
  have h3 : 0 ≤ 1 - r := by linarith [hr.2]
  have h4 := hr.1
  unfold oWeight
  refine mul_nonneg (mul_nonneg (by positivity) ?_) ?_
  · split <;> assumption
  · split <;> assumption

lemma oWeight_sum (hd : 1 ≤ d) : ∑ c, oWeight d lam r c = 1 := by
  have hd' : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    exact this.ne'
  simp only [oWeight, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma gExplore_mono (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) {Φ Ψ : OForest d → ℝ}
    (hΦ : ∀ F, Φ F ≤ Ψ F) : ∀ ks F, gExplore add lam r Φ ks F ≤ gExplore add lam r Ψ ks F := by
  intro ks
  induction ks with
  | nil => intro F; exact hΦ F
  | cons k ks ih =>
      intro F
      simp only [gExplore]
      split
      · exact Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (ih _) (oWeight_nonneg hlam hr c)
      · exact ih F

lemma gExplore_const (hd : 1 ≤ d) (a : ℝ) :
    ∀ ks F, gExplore add lam r (fun _ => a) ks F = a := by
  intro ks
  induction ks with
  | nil => intro F; rfl
  | cons k ks ih =>
      intro F
      simp only [gExplore, ih]
      split
      · rw [← Finset.sum_mul, oWeight_sum hd, one_mul]
      · rfl

lemma gExplore_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (Φ : ι → OForest d → ℝ) :
    ∀ ks F, gExplore add lam r (fun F => ∑ i ∈ s, Φ i F * a i) ks F
      = ∑ i ∈ s, gExplore add lam r (Φ i) ks F * a i := by
  intro ks
  induction ks with
  | nil => intro F; rfl
  | cons k ks ih =>
      intro F
      simp only [gExplore, ih]
      split
      · simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      · rfl

end

open scoped Classical in
lemma oKids_eq_sum {d h : ℕ} (g : OState d h → ℝ) (F : OForest d) :
    oKids g F = ∑ t' : OState d h, (∑ w : Fin 2,
      if (F (w.val + 1)).isSome = true ∧ (fun j => F (subIx w.val j.val)) = t' then (1 : ℝ)
      else 0) * g t' := by
  simp only [oKids, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  split
  · simp
  · simp

lemma abs_oKids_le {d h : ℕ} {g : OState d h → ℝ} {B : ℝ} (hg : ∀ t, |g t| ≤ B) (F : OForest d) :
    |oKids g F| ≤ 2 * B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hg fun _ => none)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => B) fun w _ => ?_) (by simp)
  split
  · exact hg _
  · simpa using hB

open scoped Classical in
lemma oMat_mulVec {d h : ℕ} (lam r : ℝ) (g : OState d h → ℝ) (t : OState d h) :
    (oMat d h lam r).mulVec g t
      = gExplore oAdd lam r (oKids g) (List.range' (2 ^ h - 1) (2 ^ h)) (oForest t) := by
  have e : (oKids g : OForest d → ℝ) = fun F => ∑ t' : OState d h, (∑ w : Fin 2,
      if (F (w.val + 1)).isSome = true ∧ (fun j => F (subIx w.val j.val)) = t' then (1 : ℝ)
      else 0) * g t' := funext (oKids_eq_sum g)
  rw [e, gExplore_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [← oExplore_eq_gExplore]
  show oMat d h lam r t t' * g t' = _
  unfold oMat
  congr 2
  funext F
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> rfl

lemma abs_gExplore_kids_le {d h : ℕ}
    {add : OForest d → ℕ → (Fin d × Bool) × Bool × Bool → OForest d} {lam r : ℝ}
    (hlam : 0 < lam) (hd : 1 ≤ d) (hr : r ∈ Set.Icc (0 : ℝ) 1) {g : OState d h → ℝ} {B : ℝ}
    (hg : ∀ t, |g t| ≤ B) (ks : List ℕ) (F : OForest d) :
    |gExplore add lam r (oKids g) ks F| ≤ 2 * B := by
  have hb := fun F => abs_le.1 (abs_oKids_le hg F)
  rw [abs_le]
  constructor
  · have := gExplore_mono (add := add) hlam hr (Φ := fun _ => -(2 * B)) (Ψ := oKids g)
      (fun F => (hb F).1) ks F
    rwa [gExplore_const hd] at this
  · have := gExplore_mono (add := add) hlam hr (Ψ := fun _ => 2 * B) (Φ := oKids g)
      (fun F => (hb F).2) ks F
    rwa [gExplore_const hd] at this

lemma oMat_nonneg {d h : ℕ} {lam r : ℝ} (hlam : 0 < lam) (hd : 1 ≤ d)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (t t' : OState d h) : 0 ≤ oMat d h lam r t t' := by
  classical
  unfold oMat
  rw [oExplore_eq_gExplore]
  refine le_trans (le_of_eq (gExplore_const (add := oAdd) (lam := lam) (r := r) hd 0
    (List.range' (2 ^ h - 1) (2 ^ h)) (oForest t)).symm) (gExplore_mono hlam hr (fun F => ?_) _ _)
  exact Finset.sum_nonneg fun w _ => by split <;> norm_num

/-! ## Widths -/

lemma stateWidth_oCanon {d h : ℕ} (t : OState d h) (hc : IsState (oCanon t)) :
    stateWidth ⟨oCanon t, hc⟩ = oW t := by
  unfold stateWidth oW
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · have hk : oForest t k.val = t k := by simp [oForest, k.isLt]
    simp only [oCanon]
    cases t k with
    | none => simp
    | some n =>
        simp only [Option.map_some, Option.elim_some]
        split <;> simp [Node.kid]
  · rfl

lemma stateWidth_le {h : ℕ} (s : State h) : stateWidth s ≤ 2 ^ (h + 1) := by
  unfold stateWidth
  refine le_trans (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun k _ => ?_) ?_
  · split
    · cases s.1 k with
      | none => simp
      | some n =>
          have : ∀ b : Bool, (b.toNat : ℝ) ≤ 1 := fun b => by cases b <;> simp
          simp only [Option.elim_some]
          linarith [this (n.kid 0), this (n.kid 1)]
    · norm_num
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((2 ^ h - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ h := by
      exact_mod_cast Nat.sub_le (2 ^ h) 1
    rw [pow_succ]
    linarith

end ArwHighDim.Seeded
