/-
The recursion on the line and the line formula for every time.
-/
module

public import DimRed.Later.FormulaStep
public import DimRed.Later.Compare

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem lineRec_holds : FoldNeighbor → LineRec := by
  intro hfold N t
  set M : ℤ := (sideHalf N : ℤ) with hM
  have hcube : ∀ i : ℤ, 1 ≤ i → i ≤ M →
      inCube 1 N (fun _ => M + 1 - i) := by
    intro i h1 h2 k
    have : loCoord N ≤ 1 := by simp only [loCoord]; omega
    have h3 : hiCoord N = M := rfl
    rw [h3]
    change loCoord N ≤ M + 1 - i ∧ M + 1 - i ≤ M
    constructor <;> omega
  constructor
  · have hout : ¬ inCube 1 N (fun _ => M + 1 - 0) := by
      intro h
      have h3 : hiCoord N = M := rfl
      have := (h 0).2
      rw [h3] at this
      change M + 1 - 0 ≤ M at this
      omega
    unfold lineOdo
    cases t with
    | zero => rfl
    | succ t => rw [odoUnif_eq_zero_of_not (d := 1) hout]
  · intro i hi1 hiM
    have hx := hcube i hi1 hiM
    unfold LineStepAt
    have hstep : lineOdo N (t + 1) i
        = lineOdo N t i + (if 2 * lineOdo N t i
            ≤ nbrSum (odoUnif 1 N t) (fun _ => M + 1 - i) then 1 else 0) := by
      unfold lineOdo
      rw [← hM, odoUnif_succ_of (d := 1) hx]
      simp
    have hup : (fun _ => M + 1 - i : Site 1) + unit 0 = fun _ => M + 1 - (i - 1) := by
      funext k
      rw [Subsingleton.elim k 0]
      simp [unit]; ring
    have hdown : (fun _ => M + 1 - i : Site 1) - unit 0 = fun _ => M + 1 - (i + 1) := by
      funext k
      rw [Subsingleton.elim k 0]
      simp [unit]; ring
    have hsum : nbrSum (odoUnif 1 N t) (fun _ => M + 1 - i)
        = lineOdo N t (i - 1)
          + (if i = M then farValue N (lineOdo N t) else lineOdo N t (i + 1)) := by
      unfold DimRed.nbrSum
      rw [Fin.sum_univ_one, hup]
      congr 1
      by_cases h : i = M
      · rw [ite_eq_left h]
        have h1 : (fun _ => M + 1 - i : Site 1) 0 = 1 := by simp only; omega
        have hf := hfold 1 N (2 * ((1 : ℕ) : ℤ)) t (fun _ => M + 1 - i) 0 h1
        unfold odoUnif
        rw [hf]
        unfold farValue lineOdo odoUnif
        rw [← hM]
        by_cases hN : Even N
        · rw [ite_eq_left hN, ite_eq_left hN, h]
        · rw [ite_eq_right hN, ite_eq_right hN, hup, h]
      · rw [ite_eq_right h, hdown]
        rfl
    rw [hstep, hsum]

theorem lineDynamic_holds :
    LineRec → FormulaStepInner → FormulaStepOuter → FormulaStepStable → LineDynamic := by
  intro hrec hinner houter hstable N t
  have hzero : ∀ s : ℕ, 0 < sideHalf N → lineFormula (sideHalf N) s 0 = 0 := by
    intro s hM
    by_cases hs : (sideHalf N) ^ 2 ≤ s
    · rw [lineFormula_stable hs, linP_zero]
    · rw [lineFormula_inner (by omega) le_rfl (by positivity)]
      have h1 : (Nat.sqrt s : ℤ) ^ 2 ≤ (s : ℤ) := by exact_mod_cast Nat.sqrt_le' s
      have h2 : (s : ℤ) < ((Nat.sqrt s : ℤ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' s
      have e : ((Nat.sqrt s : ℤ) + 1) ^ 2
          = (Nat.sqrt s : ℤ) ^ 2 + 2 * (Nat.sqrt s : ℤ) + 1 := by ring
      unfold innerVal
      rw [linP_zero]
      omega
  induction t with
  | zero =>
    intro i hi1 hiM
    have h0 : lineOdo N 0 i = 0 := rfl
    have hM : 0 < sideHalf N := by omega
    have hpos : 0 < (sideHalf N) ^ 2 := by positivity
    rw [h0, lineFormula_outer hpos (by rw [Nat.sqrt_zero]; push_cast; omega)]
    push_cast
    omega
  | succ t ih =>
    intro i hi1 hiM
    have hM : 0 < sideHalf N := by omega
    have hagree : ∀ a : ℤ, 0 ≤ a → a ≤ (sideHalf N : ℤ) →
        lineOdo N t a = lineFormula (sideHalf N) t a := by
      intro a ha0 haM
      rcases lt_or_eq_of_le ha0 with h | h
      · exact ih a h haM
      · rw [← h, hzero t hM, (hrec N t).1]
    have h1 := (hrec N t).2 i hi1 hiM
    have h2 : LineStepAt N (lineFormula (sideHalf N) t)
        (lineFormula (sideHalf N) (t + 1)) i := by
      rcases le_or_gt ((sideHalf N) ^ 2) t with h | h
      · exact hstable N t i h hi1 hiM
      · rcases le_or_gt i (Nat.sqrt t : ℤ) with hj | hj
        · exact hinner N t i h hi1 hiM hj
        · exact houter N t i h hi1 hiM hj
    have hfar : farValue N (lineOdo N t) = farValue N (lineFormula (sideHalf N) t) := by
      unfold farValue
      rw [hagree _ (by positivity) le_rfl, hagree _ (by omega) (by omega)]
    have hcond : (if i = (sideHalf N : ℤ) then farValue N (lineOdo N t)
          else lineOdo N t (i + 1))
        = (if i = (sideHalf N : ℤ) then farValue N (lineFormula (sideHalf N) t)
          else lineFormula (sideHalf N) t (i + 1)) := by
      split_ifs with h
      · exact hfar
      · exact hagree _ (by omega) (by omega)
    unfold LineStepAt at h1 h2
    rw [h1, h2, hagree i (by omega) hiM, hagree (i - 1) (by omega) (by omega), hcond]

end DimRed.Later
