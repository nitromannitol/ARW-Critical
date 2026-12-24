/-
`FirstPathPiece` (lines 224-227 of the text): without a late hit the value of the first release
along given positions is the leading one. The first bit of the released site either stays, or the
site sends one particle to the first position. After that only the addresses `2` and `3` can
return in time, and each of them does so only if it is occupied.
-/
import LongRange.Release.TreeCalcPiece

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The centred bit of `j` after the release. -/
private def cbit (r : ℝ) (j : V) (σ : TrSt V) : ℝ := (if σ.bit j then (1 : ℝ) else 0) - r

omit [Fintype V] [DecidableEq V] in
private lemma endProd_single (r : ℝ) (j : V) : endProd r ∅ {j} = cbit r j := by
  funext σ
  simp [endProd, cbit]

omit [Fintype V] in
/-- With no occupied address the run does nothing. -/
private lemma run_noOcc (s p r : ℝ) (X : ℕ → V) (g : TrSt V → ℝ) (n k : ℕ) (σ : TrSt V)
    (h : σ.occ = ∅) : treeRun s p r ∅ X g n k σ = g σ := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [treeRun, h, ih]

/-- Addresses which do not visit `j` leave its bit. -/
private lemma run_fresh (ht : TreeCalcPiece) (s p r : ℝ) (X : ℕ → V) (j : V) (n k : ℕ)
    (h : ∀ l ∈ Finset.Ico k (k + n), X l ≠ j) :
    treeRun s p r ∅ X (cbit r j) n k = cbit r j := by
  funext σ
  obtain ⟨hconst, -, -, -, hfac, -⟩ := ht
  have := hfac V s p r ∅ X j (fun b _ => (if b then (1 : ℝ) else 0) - r) (fun _ => 1) n k σ h
  change treeRun s p r ∅ X (fun τ => (if τ.bit j then (1 : ℝ) else 0) - r) n k σ =
    (if σ.bit j then (1 : ℝ) else 0) - r
  simpa only [mul_one, hconst V s p r ∅ X 1 n k σ] using this

omit [Fintype V] in
private lemma run_one (s p r : ℝ) (X : ℕ → V) (g : TrSt V → ℝ) (k : ℕ) (σ : TrSt V) :
    treeRun s p r ∅ X g 1 k σ =
      if k ∈ σ.occ then trStep s p r ∅ (X k) k g σ else g σ := rfl

omit [Fintype V] in
/-- A delivery to `j` draws a fresh bit. -/
private lemma step_visit (s p r : ℝ) (j : V) (k : ℕ) (σ : TrSt V) :
    trStep s p r ∅ j k (cbit r j) σ = s - r := by
  simp [trStep, trNext, cbit, bw]
  ring

omit [Fintype V] in
private lemma step_const (s p r : ℝ) (y : V) (k : ℕ) (c : ℝ) (σ : TrSt V) :
    trStep s p r ∅ y k (fun _ => c) σ = c := by
  simp [trStep, bw]
  ring

/-- The addresses `2` and `3` when only `2` returns. -/
private lemma run_two (ht : TreeCalcPiece) (s p r : ℝ) (X : ℕ → V) (j : V) (h2 : X 2 = j)
    (h3 : X 3 ≠ j) (τ : TrSt V) (hτ : τ.bit j = false) :
    treeRun s p r ∅ X (cbit r j) 2 2 τ = if 2 ∈ τ.occ then s - r else -r := by
  have hin : treeRun s p r ∅ X (cbit r j) 1 3 = cbit r j :=
    run_fresh ht s p r X j 1 3 fun l hl => by
      obtain rfl : l = 3 := by simp only [Finset.mem_Ico] at hl; omega
      exact h3
  have hin' : (fun σ => treeRun s p r ∅ X (cbit r j) 1 (2 + 1) σ) = cbit r j := hin
  rw [ht.2.2.2.1 V s p r ∅ X (cbit r j) 1 1 2 τ, hin', run_one, h2, step_visit]
  simp [cbit, hτ]

/-- The addresses `2` and `3` when only `3` returns. -/
private lemma run_three (ht : TreeCalcPiece) (s p r : ℝ) (X : ℕ → V) (j : V) (h2 : X 2 ≠ j)
    (h3 : X 3 = j) (τ : TrSt V) (hτ : τ.bit j = false) :
    treeRun s p r ∅ X (cbit r j) 2 2 τ = if 3 ∈ τ.occ then s - r else -r := by
  have hin : ∀ σ : TrSt V, treeRun s p r ∅ X (cbit r j) 1 3 σ =
      if 3 ∈ σ.occ then s - r else cbit r j σ := fun σ => by
    rw [run_one, h3, step_visit]
  have hbase : cbit r j τ = -r := by simp [cbit, hτ]
  rw [ht.2.2.2.1 V s p r ∅ X (cbit r j) 1 1 2 τ]
  simp only [Nat.reduceAdd]
  rw [run_one]
  split_ifs with hocc h h
  all_goals
    first
    | (refine Eq.trans ?_ (step_const s p r (X 2) 2 (s - r) τ)
       unfold trStep
       simp only [hin]
       refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ =>
         Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
       rw [ite_eq_left (by simp [trNext, h])])
    | (refine Eq.trans ?_ (step_const s p r (X 2) 2 (-r) τ)
       unfold trStep
       simp only [hin]
       refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ =>
         Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
       have h' : 3 ∉ (trNext ∅ (X 2) 2 b z r₁ r₂ τ).occ := by
         simp only [trNext, Finset.mem_union, not_or]
         refine ⟨⟨h, ?_⟩, ?_⟩ <;> split_ifs <;> simp
       rw [ite_eq_right h', ← hbase]
       simp [cbit, trNext, Function.update_of_ne h2.symm])
    | (rw [hin, ite_eq_left h])
    | (rw [hin, ite_eq_right h, hbase])

/-- The state after a kept jump of the released site. -/
private def startSt (j : V) (x : V → Bool) (b r₁ : Bool) : TrSt V :=
  ⟨Function.update x j b, Function.update x j true, if !b && r₁ then {1} else ∅⟩

omit [Fintype V] in
/-- The first three addresses, when the last two of them give `G`. -/
private lemma run_first (s p r : ℝ) (X : ℕ → V) (j : V) (h1 : X 1 ≠ j) (x : V → Bool)
    (G : TrSt V → ℝ)
    (hG : ∀ τ : TrSt V, τ.bit j = false → treeRun s p r ∅ X (cbit r j) 2 2 τ = G τ) :
    treeRun s p r ∅ X (cbit r j) 3 1 (startSt j x false true) =
      trStep s p r ∅ (X 1) 1 G (startSt j x false true) := by
  have h : treeRun s p r ∅ X (cbit r j) 3 1 (startSt j x false true) =
      trStep s p r ∅ (X 1) 1 (treeRun s p r ∅ X (cbit r j) 2 2) (startSt j x false true) := by
    rw [treeRun, ite_eq_left (by simp [startSt])]
  rw [h]
  unfold trStep
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  rw [hG _ (by simp [trNext, startSt, Function.update_of_ne h1.symm])]

omit [Fintype V] in
/-- The probability that address `2`, or address `3`, is occupied. -/
private lemma step_occ (s p r : ℝ) (j : V) (x : V → Bool) (y : V) (hy : y ≠ j) :
    trStep s p r ∅ y 1 (fun τ => if 2 ∈ τ.occ then s - r else -r) (startSt j x false true) =
        -r + s * (p * ((1 - s) + s * if x y then 1 else 0)) ∧
      trStep s p r ∅ y 1 (fun τ => if 3 ∈ τ.occ then s - r else -r) (startSt j x false true) =
        -r + s * (p * ((1 - s) * if x y then 1 else 0)) := by
  constructor <;>
  · cases h : x y <;>
    · simp [trStep, trNext, trEmit, startSt, Function.update_of_ne hy, h, bw]
      ring

/-- `FirstPathPiece` from the facts on the tree mean. -/
theorem firstPath_of_treeCalc (ht : TreeCalcPiece) : FirstPathPiece := by
  intro V _ _ s p r D hD X j h1 hlate x
  unfold LateHit at hlate
  rw [not_or] at hlate
  obtain ⟨hboth, hafter⟩ := hlate
  push Not at hafter
  have h4 : 4 ≤ 2 ^ D := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
  have htail : ∀ σ, treeRun s p r ∅ X (cbit r j) (2 ^ D - 1) 1 σ =
      treeRun s p r ∅ X (cbit r j) 3 1 σ := fun σ => by
    have hin : treeRun s p r ∅ X (cbit r j) (2 ^ D - 4) (1 + 3) = cbit r j :=
      run_fresh ht s p r X j _ _ fun l hl => hafter l (by
        simp only [Finset.mem_Ico] at hl ⊢
        omega)
    rw [show 2 ^ D - 1 = 3 + (2 ^ D - 4) by omega,
      ht.2.2.2.1 V s p r ∅ X (cbit r j) 3 (2 ^ D - 4) 1 σ, hin]
  have hstart : treeVal s p r D ∅ X j x (endProd r ∅ {j}) =
      s - r + (1 - s) * p *
        (treeRun s p r ∅ X (cbit r j) 3 1 (startSt j x false true) + r) := by
    have hbit : ∀ b r₁, (b && true) = b → (!b && r₁) = false →
        treeRun s p r ∅ X (cbit r j) 3 1 (startSt j x b r₁) = (if b then 1 else 0) - r := by
      intro b r₁ _ h
      rw [run_noOcc _ _ _ _ _ _ _ _ (by simp [startSt, h])]
      simp [cbit, startSt]
    have hdef : treeVal s p r D ∅ X j x (endProd r ∅ {j}) =
        ∑ b : Bool, ∑ r₁ : Bool, bw s b * bw p r₁ *
          treeRun s p r ∅ X (cbit r j) 3 1 (startSt j x b r₁) := by
      rw [endProd_single]
      unfold treeVal trStart
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r₁ _ => ?_
      rw [← htail]
      rfl
    rw [hdef]
    simp only [Fintype.sum_bool]
    rw [hbit true true rfl rfl, hbit true false rfl rfl, hbit false false rfl rfl]
    simp [bw]
    ring
  rw [hstart]
  unfold mPath
  by_cases h2 : X 2 = j
  · have h3 : X 3 ≠ j := fun h3 => hboth ⟨h2, h3⟩
    rw [run_first s p r X j h1 x _ (run_two ht s p r X j h2 h3), (step_occ s p r j x _ h1).1,
      ite_eq_left h2, ite_eq_right h3]
    ring
  · by_cases h3 : X 3 = j
    · rw [run_first s p r X j h1 x _ (run_three ht s p r X j h2 h3), (step_occ s p r j x _ h1).2,
        ite_eq_right h2, ite_eq_left h3]
      ring
    · have hn : ∀ τ : TrSt V, τ.bit j = false →
          treeRun s p r ∅ X (cbit r j) 2 2 τ = -r := fun τ hτ => by
        rw [run_fresh ht s p r X j 2 2 fun l hl => by
          simp only [Finset.mem_Ico] at hl
          obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
          exacts [h2, h3]]
        simp [cbit, hτ]
      rw [run_first s p r X j h1 x (fun _ => -r) hn, step_const, ite_eq_right h2, ite_eq_right h3]
      ring

theorem FirstPathPiece_holds : FirstPathPiece := firstPath_of_treeCalc TreeCalcPiece_holds

end Release
end StageB
end ArwLongrange
