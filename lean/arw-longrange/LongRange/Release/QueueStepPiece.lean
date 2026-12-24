/-
One address of `seqRun` is one delivery of `val` (`QueueStepPiece`, lines 183, 213 and 215 of the
text), after the mean over the held bits and the inclusion and exclusion over the sites with no
delivery.

The coin of the delivery at the site `y` is the held bit at `y`. After the delivery the held bit at
`y` is not read, so the coin may be drawn when it is first read. A term of inclusion and exclusion
which holds `y` is zero on both sides.
-/
import LongRange.StageBReleaseQueue

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- At a site which is not held, the delivery writes the new bit. -/
private lemma heldState_trNext_free {H : Finset V} {y : V} (hy : y ∉ H) (z : V → Bool)
    (σ : TrSt V) (k : ℕ) (b c r₁ r₂ : Bool) :
    heldState H z (trNext H y k b c r₁ r₂ σ) = Function.update (heldState H z σ) y b := by
  funext i
  by_cases h : i = y
  · subst h
    simp [heldState, trNext, hy]
  · simp [heldState, trNext, hy, Function.update_of_ne h]

omit [Fintype V] in
/-- At a held site, the delivery leaves the bit one. -/
private lemma heldState_trNext_held {H : Finset V} {y : V} (hy : y ∈ H) (z : V → Bool)
    (σ : TrSt V) (k : ℕ) (b c r₁ r₂ : Bool) :
    heldState H z (trNext H y k b c r₁ r₂ σ) = Function.update (heldState H z σ) y true := by
  funext i
  by_cases h : i = y
  · subst h
    simp [heldState, trNext, hy]
  · simp [heldState, trNext, hy, Function.update_of_ne h]

omit [Fintype V] in
/-- After a delivery to `y` the held bit of `y` is not read. -/
private lemma heldState_coin (H : Finset V) (z : V → Bool) (σ : TrSt V) (y : V) (k : ℕ)
    (b c c' r₁ r₂ : Bool) :
    heldState H (Function.update z y c') (trNext H y k b c r₁ r₂ σ)
      = heldState H z (trNext H y k b c r₁ r₂ σ) := by
  funext i
  by_cases h : i = y
  · subst h
    by_cases hy : i ∈ H <;> simp [heldState, trNext, hy]
  · simp [heldState, Function.update_of_ne h]

omit [Fintype V] in
/-- After a delivery to a site of `E` the term `E` has sign zero. -/
private lemma exSign_trNext (H E : Finset V) (σ : TrSt V) (y : V) (k : ℕ) (b c r₁ r₂ : Bool) :
    exSign (trNext H y k b c r₁ r₂ σ).flag E = if y ∈ E then 0 else exSign σ.flag E := by
  unfold exSign
  split_ifs with h
  · rw [Finset.prod_eq_zero h (by simp [trNext]), mul_zero]
  · congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have : i ≠ y := fun e => h (e ▸ hi)
    simp [trNext, Function.update_of_ne this]

/-- One delivery of `val`, with the two marks and the coin of the delivery written out. -/
private lemma delivSum_eq (hM : MarksBinom) (P : V → V → ℝ) (s p : ℝ) (hs : s ≠ 0) (D : ℕ)
    (H E : Finset V) (g : (V → Bool) → ℝ) (n : ℕ) (z : V → Bool) (σ : TrSt V)
    (y : V) (k : ℕ) (q : List (V × ℕ)) (m : ℕ) :
    delivSum P s p D H E g n (heldState H z σ) y q m =
      if y ∈ E then 0 else
        ∑ b : Bool, ∑ r₁ : Bool, ∑ r₂ : Bool, bw s b * bw p r₁ * bw p r₂ *
          StepOne.val P s p D (wKill s H E) (fun b _ => g b) n
            (heldState H z (trNext H y k b (z y) r₁ r₂ σ))
            (q ++ List.replicate (keptCount (trEmit H y b (z y) σ) r₁ r₂) (y, m)) := by
  split_ifs with hyE
  · unfold delivSum
    simp [wKill, hyE]
  -- the sum over `i` is the sum over the two marks
  have marks : ∀ (a : V → Bool) (t : ℕ), t ≤ 2 →
      ∑ i ∈ Finset.range 3, ((t.choose i : ℕ) : ℝ) * p ^ i * (1 - p) ^ (t - i) *
          StepOne.val P s p D (wKill s H E) (fun b _ => g b) n a (q ++ List.replicate i (y, m))
        = ∑ r₁ : Bool, ∑ r₂ : Bool, bw p r₁ * bw p r₂ *
          StepOne.val P s p D (wKill s H E) (fun b _ => g b) n a
            (q ++ List.replicate (keptCount t r₁ r₂) (y, m)) :=
    fun a t ht => hM p t ht fun i =>
      StepOne.val P s p D (wKill s H E) (fun b _ => g b) n a (q ++ List.replicate i (y, m))
  have split : delivSum P s p D H E g n (heldState H z σ) y q m =
      ∑ b : Bool, bw s b * wKill s H E y b *
        ∑ i ∈ Finset.range 3,
          (((1 + (heldState H z σ y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
            (1 - p) ^ (1 + (heldState H z σ y).toNat - b.toNat - i) *
            StepOne.val P s p D (wKill s H E) (fun b _ => g b) n
              (Function.update (heldState H z σ) y b) (q ++ List.replicate i (y, m)) := by
    unfold delivSum
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [split]
  by_cases hy : y ∈ H
  · have w : ∀ b : Bool, wKill s H E y b = if b then s⁻¹ else 0 := fun b => by
      simp [wKill, hyE, StepOne.wHeld, hy]
    have t : ∀ b : Bool, trEmit H y b (z y) σ = (heldState H z σ y).toNat := fun b => by
      simp only [trEmit, heldState, ite_eq_left hy]
      cases σ.flag y <;> simp
    have le : (heldState H z σ y).toNat ≤ 2 := by
      cases heldState H z σ y <;> simp
    have one : bw s true * s⁻¹ = 1 := by
      simp [bw, hs]
    have two : bw s true + bw s false = 1 := by
      simp [bw]
    simp only [w, t, heldState_trNext_held hy]
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, mul_zero, zero_mul, add_zero,
      Bool.toNat_true, Nat.add_sub_cancel_left, one, one_mul]
    rw [marks _ _ le]
    simp only [Fintype.sum_bool]
    linear_combination (-(bw p true * bw p true *
        StepOne.val P s p D (wKill s H E) (fun b _ => g b) n
          (Function.update (heldState H z σ) y true)
          (q ++ List.replicate (keptCount (heldState H z σ y).toNat true true) (y, m))
      + bw p true * bw p false *
        StepOne.val P s p D (wKill s H E) (fun b _ => g b) n
          (Function.update (heldState H z σ) y true)
          (q ++ List.replicate (keptCount (heldState H z σ y).toNat true false) (y, m))
      + (bw p false * bw p true *
        StepOne.val P s p D (wKill s H E) (fun b _ => g b) n
          (Function.update (heldState H z σ) y true)
          (q ++ List.replicate (keptCount (heldState H z σ y).toNat false true) (y, m))
      + bw p false * bw p false *
        StepOne.val P s p D (wKill s H E) (fun b _ => g b) n
          (Function.update (heldState H z σ) y true)
          (q ++ List.replicate (keptCount (heldState H z σ y).toNat false false) (y, m))))) * two
  · refine Finset.sum_congr rfl fun b _ => ?_
    have w : wKill s H E y b = 1 := by
      simp [wKill, hyE, StepOne.wHeld, hy]
    have a : heldState H z σ y = σ.bit y := by
      simp [heldState, hy]
    have t : trEmit H y b (z y) σ = 1 + (heldState H z σ y).toNat - b.toNat := by
      rw [a]
      simp [trEmit, hy]
    have le : 1 + (heldState H z σ y).toNat - b.toNat ≤ 2 := by
      cases heldState H z σ y <;> cases b <;> simp
    rw [w, mul_one, marks _ _ le, t]
    simp only [heldState_trNext_free hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring

/-- **One delivery** (lines 183, 213 and 215), from the tools. -/
theorem QueueStepPiece_holds : QueueStepPiece := by
  intro ht V _ _ P s p r D H F g n k σ src y hs hF hk hocc
  obtain ⟨hDraw, hMarks, _, _, hGrow, _⟩ := ht
  -- the mean over the marks after the coin `c`, with held bits `z`
  set T : Bool → (V → Bool) → Finset V → ℝ := fun c z E =>
    ∑ b : Bool, ∑ r₁ : Bool, ∑ r₂ : Bool, bw s b * bw p r₁ * bw p r₂ *
      StepOne.val P s p D (wKill s H E) (fun b _ => g b) n
        (heldState H z (trNext H y k b c r₁ r₂ σ))
        (queueTail k σ src ++
          List.replicate (keptCount (trEmit H y b c σ) r₁ r₂) (y, Nat.log2 k + 2)) with hT
  set G : Bool → (V → Bool) → ℝ := fun c z =>
    ∑ E ∈ F.powerset, exSign σ.flag E * (if y ∈ E then 0 else T c z E) with hG
  have coin : ∀ (c : Bool) (z : V → Bool) (c' : Bool), G c (Function.update z y c') = G c z := by
    intro c z c'
    simp only [hG, hT, heldState_coin]
  have left : ∑ z : V → Bool, patWeight r z * ∑ E ∈ F.powerset, exSign σ.flag E *
        delivSum P s p D H E g n (heldState H z σ) y (queueTail k σ src) (Nat.log2 k + 2)
      = ∑ z : V → Bool, (∏ i, bw r (z i)) * G (z y) z := by
    refine Finset.sum_congr rfl fun z _ => ?_
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun E _ => ?_)
    rw [delivSum_eq hMarks P s p hs D H E g n z σ y k]
  have one : ∑ c : Bool, bw r c = 1 := by
    simp [bw]
  rw [left, hDraw V Bool (bw r) one y G coin]
  have queue : ∀ b c r₁ r₂ : Bool,
      queueOf (k + 1) (trNext H y k b c r₁ r₂ σ) (setSrc src k y)
        = queueTail k σ src ++
          List.replicate (keptCount (trEmit H y b c σ) r₁ r₂) (y, Nat.log2 k + 2) :=
    fun b c r₁ r₂ => hGrow V H k σ src y b c r₁ r₂ hk hocc
  have pat : ∀ z : V → Bool, patWeight r z = ∏ i, bw r (z i) := fun z => rfl
  unfold trStep valExcl
  simp only [queue, exSign_trNext, pat, hG, hT, Fintype.sum_bool, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun E _ => ?_
  split_ifs <;> ring

end Release
end StageB
end ArwLongrange
