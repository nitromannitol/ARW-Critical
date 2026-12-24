/-
`TreeQueuePiece` from the tools and one delivery (`TreeQueueAsmPiece`, lines 183, 213 and 215 of
the text): an induction along the addresses, then `relTrunc` as the first coin and the first mark.
-/
import LongRange.StageBReleaseQueue
import LongRange.StepOne.ValStable

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

/-- With nothing left to deliver, `val` reads the end value. -/
private lemma val_nil (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (w : V → Bool → ℝ)
    (g : (V → Bool) → List (V × ℕ) → ℝ) (n : ℕ) (a : V → Bool) :
    StepOne.val P s p D w g n a [] = g a [] := by
  cases n <;> simp [StepOne.val]

/-- One delivery from the head of the queue. -/
private lemma val_head (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (H E : Finset V) (g : (V → Bool) → ℝ)
    (n : ℕ) (a : V → Bool) (x : V) (m : ℕ) (q : List (V × ℕ)) (hm : m ≤ D) :
    StepOne.val P s p D (wKill s H E) (fun b _ => g b) (n + 1) a ((x, m) :: q) =
      ∑ y, P x y * delivSum P s p D H E g n a y q (m + 1) := by
  have h1 : ((x, m) :: q).find? (fun e => decide (e.2 ≤ D)) = some (x, m) :=
    List.find?_cons_of_pos (by simpa using hm)
  have h2 : ((x, m) :: q).eraseP (fun e => decide (e.2 ≤ D)) = q :=
    List.eraseP_cons_of_pos (by simpa using hm)
  simp only [StepOne.val, h1, h2, delivSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => ?_
  unfold bw
  ring

private lemma sum_patWeight (r : ℝ) : ∑ z : V → Bool, patWeight r z = 1 := by
  unfold patWeight
  rw [← Fintype.prod_sum fun (_ : V) (b : Bool) => if b then r else 1 - r]
  simp

/-- The induction along the addresses. -/
private lemma queueRun (ht : QueueToolsPiece) (hs : QueueStep) (P : V → V → ℝ) (s p r : ℝ)
    (D : ℕ) (H F C : Finset V) (s0 : s ≠ 0) (hF : F ⊆ H) (hC : Disjoint H C) (n k : ℕ)
    (src : ℕ → V) (σ : TrSt V) (hk : 1 ≤ k) (hn : n + k = 2 ^ D) (hσ : OccBelow k σ) :
    seqRun P s p r H (endProd r F C) n k src σ
      = valExcl P s p r D H F (bitsProd r C) n (queueOf k σ src) σ := by
  obtain ⟨-, -, hHead, hSkip, -, hNext, -, hFuel, hSign⟩ := ht
  induction n generalizing k src σ with
  | zero =>
    have bits : ∀ z : V → Bool,
        bitsProd r C (heldState H z σ) = ∏ c ∈ C, ((if σ.bit c then (1 : ℝ) else 0) - r) := by
      intro z
      refine Finset.prod_congr rfl fun c hc => ?_
      have : c ∉ H := Finset.disjoint_right.1 hC hc
      simp [heldState, this]
    simp only [seqRun, endProd, valExcl, StepOne.val, bits]
    simp only [← Finset.sum_mul, hSign V F σ.flag]
    rw [sum_patWeight, one_mul]
  | succ n ih =>
    have hk2 : k < 2 ^ D := by omega
    by_cases hocc : k ∈ σ.occ
    · have depth : Nat.log2 k + 1 ≤ D := (Nat.log2_lt (by omega)).2 hk2
      have l : seqRun P s p r H (endProd r F C) (n + 1) k src σ
          = ∑ y, P (src k) y * trStep s p r H y k
              (seqRun P s p r H (endProd r F C) n (k + 1) (setSrc src k y)) σ := by
        simp only [seqRun, ite_eq_left hocc, setSrc]
      have run : ∀ y, trStep s p r H y k
            (seqRun P s p r H (endProd r F C) n (k + 1) (setSrc src k y)) σ
          = ∑ z : V → Bool, patWeight r z * ∑ E ∈ F.powerset, exSign σ.flag E *
              delivSum P s p D H E (bitsProd r C) n (heldState H z σ) y (queueTail k σ src)
                (Nat.log2 k + 2) := by
        intro y
        rw [hs V P s p r D H F (bitsProd r C) n k σ src y s0 hF hk hσ]
        unfold trStep
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
        rw [ih (k + 1) (setSrc src k y) _ (by omega) (by omega)
          (hNext V H k σ y b z r₁ r₂ hk hσ)]
      have rhs : valExcl P s p r D H F (bitsProd r C) (n + 1) (queueOf k σ src) σ
          = ∑ y, P (src k) y * ∑ z : V → Bool, patWeight r z * ∑ E ∈ F.powerset,
              exSign σ.flag E * delivSum P s p D H E (bitsProd r C) n (heldState H z σ) y
                (queueTail k σ src) (Nat.log2 k + 2) := by
        unfold valExcl
        simp only [hHead V k σ src hk hocc, val_head P s p D H _ _ n _ _ _ _ depth,
          Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun y _ => by ring
      rw [l, rhs]
      exact Finset.sum_congr rfl fun y _ => by rw [run y]
    · have hσ' : OccBelow (k + 1) σ := fun a ha => by
        have := hσ a ha
        omega
      have l : seqRun P s p r H (endProd r F C) (n + 1) k src σ
          = seqRun P s p r H (endProd r F C) n (k + 1) src σ := by
        simp only [seqRun, ite_eq_right hocc]
      have q := hSkip V k σ src hk hocc hσ
      have fuel : StepOne.fuel D (queueOf k σ src) ≤ n := by
        have := hFuel V D (k + 1) σ src (by omega) (by omega)
        rw [q] at this
        omega
      rw [l, ih (k + 1) src σ (by omega) (by omega) hσ', q]
      unfold valExcl
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun E _ => ?_
      congr 1
      rw [StepOne.ValStable_holds V P s p D _ _ (n + 1) _ _ (by omega),
        StepOne.ValStable_holds V P s p D _ _ n _ _ fuel]

/-- `relTrunc` is the first coin and the first mark. -/
private lemma queueStart (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (H F : Finset V) (j : V)
    (g : (V → Bool) → ℝ) (x : V → Bool) (hF : F ⊆ H) (hj : j ∉ H) :
    phiRel P s p r D H F j g x
      = trStart s p j x
          (fun σ => valExcl P s p r D H F g (2 ^ D - 1) (queueOf 1 σ fun _ => j) σ) := by
  set τ : Bool → Bool → TrSt V := fun b r₁ =>
    ⟨Function.update x j b, Function.update x j true, if !b && r₁ then {1} else ∅⟩ with hτ
  have sign : ∀ E ∈ F.powerset, ∀ b r₁, exSign (τ b r₁).flag E = exSign x E := by
    intro E hE b r₁
    unfold exSign
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have : i ≠ j := fun e => hj (e ▸ hF (Finset.mem_powerset.1 hE hi))
    simp only [hτ, Function.update_of_ne this]
  have state : ∀ (z : V → Bool) b r₁,
      heldState H z (τ b r₁) = Function.update (heldBits H x z) j b := by
    intro z b r₁
    funext i
    by_cases h : i = j
    · subst h
      simp [heldState, hτ, hj]
    · simp [heldState, heldBits, hτ, Function.update_of_ne h]
  have queue : ∀ b r₁, queueOf 1 (τ b r₁) (fun _ => j)
      = if !b && r₁ then [(j, 1)] else [] := by
    intro b r₁
    have log : Nat.log2 1 = 0 := by decide
    cases b <;> cases r₁ <;> simp [queueOf, hτ, List.range'_one, log]
  have first : ∀ (z : V → Bool) (E : Finset V),
      relTrunc P s p D H E j g (heldBits H x z)
        = ∑ b : Bool, ∑ r₁ : Bool, bw s b * bw p r₁ *
            StepOne.val P s p D (wKill s H E) (fun b _ => g b) (2 ^ D - 1)
              (heldState H z (τ b r₁)) (queueOf 1 (τ b r₁) fun _ => j) := by
    intro z E
    simp only [Fintype.sum_bool, state, queue, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ite_true, ite_false, val_nil]
    unfold relTrunc bw
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  have l : phiRel P s p r D H F j g x
      = ∑ z : V → Bool, patWeight r z * ∑ E ∈ F.powerset,
          exSign x E * relTrunc P s p D H E j g (heldBits H x z) := rfl
  have rr : trStart s p j x
        (fun σ => valExcl P s p r D H F g (2 ^ D - 1) (queueOf 1 σ fun _ => j) σ)
      = ∑ b : Bool, ∑ r₁ : Bool, bw s b * bw p r₁ *
          ∑ z : V → Bool, patWeight r z * ∑ E ∈ F.powerset, exSign x E *
            StepOne.val P s p D (wKill s H E) (fun b _ => g b) (2 ^ D - 1)
              (heldState H z (τ b r₁)) (queueOf 1 (τ b r₁) fun _ => j) := by
    unfold trStart valExcl
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r₁ _ => ?_
    refine congrArg (bw s b * bw p r₁ * ·) (Finset.sum_congr rfl fun z _ => ?_)
    refine congrArg (patWeight r z * ·) (Finset.sum_congr rfl fun E hE => ?_)
    rw [← sign E hE b r₁]
  rw [l, rr]
  simp only [first, Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun E _ => by ring

/-- **`TreeQueuePiece` from the tools and one delivery** (lines 183, 213 and 215). -/
theorem TreeQueueAsmPiece_holds : TreeQueueAsmPiece := by
  intro ht hs V _ _ P s p r D H F C j s0 hF hj hC x
  rw [queueStart P s p r D H F j (bitsProd r C) x hF hj]
  have := Nat.one_le_two_pow (n := D)
  unfold seqVal trStart
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r₁ _ => ?_
  rw [queueRun ht hs P s p r D H F C s0 hF hC (2 ^ D - 1) 1 (fun _ => j) _ le_rfl (by omega)]
  intro a ha
  dsimp only at ha
  split_ifs at ha
  · rw [Finset.mem_singleton] at ha
    omega
  · simp at ha

end Release
end StageB
end ArwLongrange
