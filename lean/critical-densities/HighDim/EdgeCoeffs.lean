/-
Two sites are joined by an oriented edge in each direction and carry activated random walk with
sleep rate `lam`. A particle jumps along the edge leaving its site with probability `y` and is
otherwise lost to the sink. Let `s = lam / (1 + lam)`. The alternating sum, over the subsets of
the two edges, of the Taylor coefficients in `y` of the mean final number of sleepers is
`2 s (1 - s)` in degree two and `-2 s^2 (1 - s)^2` in degree three.
-/
import HighDim.Pieces
import HighDim.Shared

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-! ### Harmonic functions of the chain -/

/-- A nonnegative matrix whose rows sum to at most one half has powers tending to zero. -/
private lemma ec_pow (P : Matrix (Fin 2) (Fin 2) ℝ) (hnn : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j ≤ 1 / 2) : Tendsto (fun n : ℕ => P ^ n) atTop (𝓝 0) := by
  have key : ∀ n : ℕ, (∀ i j, 0 ≤ (P ^ n) i j) ∧ ∀ i, ∑ j, (P ^ n) i j ≤ (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i j => ?_, fun i => ?_⟩
      · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      · rw [pow_zero, pow_zero]; simp [Matrix.one_apply]
    | succ n ih =>
      refine ⟨fun i j => ?_, fun i => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 i k) (hnn k j)
      · simp only [pow_succ, Matrix.mul_apply]
        rw [Finset.sum_comm]
        calc ∑ k, ∑ j, (P ^ n) i k * P k j = ∑ k, (P ^ n) i k * ∑ j, P k j := by
              simp only [Finset.mul_sum]
          _ ≤ ∑ k, (P ^ n) i k * (1 / 2) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow k) (ih.1 i k)
          _ = (∑ k, (P ^ n) i k) * (1 / 2) := by rw [Finset.sum_mul]
          _ ≤ (1 / 2) ^ n * (1 / 2) := mul_le_mul_of_nonneg_right (ih.2 i) (by norm_num)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    (fun n => (key n).1 i j)
    (fun n => (Finset.single_le_sum (fun k _ => (key n).1 i k) (Finset.mem_univ j)).trans
      ((key n).2 i))

/-- A function of the state which one step of the chain leaves unchanged on the states of mass at
most `m`, and which counts the sleepers on stable states, is the mean final number of sleepers
from every state of mass at most `m`. -/
private lemma ec_mean {V : Type} [Fintype V] [DecidableEq V] {N : ArwMonotonicity.Data V}
    (hN : Admissible N) (g : Conf V → ℝ) (m : ℕ) (hstep : ∀ ζ, mass ζ ≤ m → step N g ζ = g ζ)
    (hst : ∀ ζ, Stable ζ → g ζ = occ (pattern ζ)) (η : Conf V) (hη : mass η ≤ m) :
    ∑ x, lawFrom N η x * (occ x : ℝ) = g η := by
  have hfix : ∀ n, ∀ ζ, mass ζ ≤ m → (step N)^[n] g ζ = g ζ := by
    intro n
    induction n with
    | zero => intro ζ _; rfl
    | succ n ih =>
      intro ζ hζ
      show (step N)^[n] (step N g) ζ = g ζ
      exact (le_antisymm
        (iterate_mono_on hN (f := step N g) (g := g) (fun ξ hξ => (hstep ξ hξ).le) n ζ hζ)
        (iterate_mono_on hN (f := g) (g := step N g) (fun ξ hξ => (hstep ξ hξ).ge) n ζ hζ)).trans
        (ih ζ hζ)
  obtain ⟨K, -, hK⟩ := exists_bound g m
  have hF : ∀ ζ : Conf V, ∑ x, (occ x : ℝ) * patInd x ζ =
      if Stable ζ then (occ (pattern ζ) : ℝ) else 0 := by
    intro ζ
    by_cases h : Stable ζ
    · rw [ite_eq_left h, Finset.sum_eq_single (pattern ζ)]
      · simp [patInd, h]
      · intro x _ hx
        simp [patInd, Ne.symm hx]
      · intro hx
        exact absurd (Finset.mem_univ _) hx
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun x _ => by simp [patInd, h]
  have hlo : ∀ ζ, mass ζ ≤ m → ∑ x, (occ x : ℝ) * patInd x ζ + K * stableInd ζ + -K ≤ g ζ := by
    intro ζ hζ
    have hb := hK ζ hζ
    rw [hF]
    by_cases h : Stable ζ
    · simp only [stableInd, ite_eq_left h]
      rw [hst ζ h]
      linarith
    · simp only [stableInd, ite_eq_right h]
      linarith [neg_abs_le (g ζ)]
  have hhi : ∀ ζ, mass ζ ≤ m → g ζ ≤ ∑ x, (occ x : ℝ) * patInd x ζ + -K * stableInd ζ + K := by
    intro ζ hζ
    have hb := hK ζ hζ
    rw [hF]
    by_cases h : Stable ζ
    · simp only [stableInd, ite_eq_left h]
      rw [hst ζ h]
      linarith
    · simp only [stableInd, ite_eq_right h]
      linarith [le_abs_self (g ζ)]
  have hL : ∀ n : ℕ, ∑ x, (occ x : ℝ) * (step N)^[n] (patInd x) η +
      K * (step N)^[n] stableInd η + -K ≤ g η := fun n => by
    have h := iterate_mono_on hN
      (f := fun ξ => ∑ x, (occ x : ℝ) * patInd x ξ + K * stableInd ξ + -K) (g := g) hlo n η hη
    simp only [iterate_add, iterate_smul, iterate_const hN, iterate_sum _ _ _ _ hN] at h
    rwa [hfix n η hη] at h
  have hU : ∀ n : ℕ, g η ≤ ∑ x, (occ x : ℝ) * (step N)^[n] (patInd x) η +
      -K * (step N)^[n] stableInd η + K := fun n => by
    have h := iterate_mono_on hN (f := g)
      (g := fun ξ => ∑ x, (occ x : ℝ) * patInd x ξ + -K * stableInd ξ + K) hhi n η hη
    simp only [iterate_add, iterate_smul, iterate_const hN, iterate_sum _ _ _ _ hN] at h
    rwa [hfix n η hη] at h
  have hT : Tendsto (fun n => ∑ x, (occ x : ℝ) * (step N)^[n] (patInd x) η) atTop
      (𝓝 (∑ x, (occ x : ℝ) * lawFrom N η x)) :=
    tendsto_finsetSum _ fun x _ => (tendsto_lawFrom hN η x).const_mul _
  have hS := tendsto_stable hN η
  have h1 := le_of_tendsto' ((hT.add (hS.const_mul K)).add_const (-K)) hL
  have h2 := ge_of_tendsto' ((hT.add (hS.const_mul (-K))).add_const K) hU
  rw [Finset.sum_congr rfl fun x _ => mul_comm (lawFrom N η x) (occ x : ℝ)]
  linarith

/-- One step of the chain leaves a function unchanged at a state if every site carrying an
active particle leaves it unchanged. -/
private lemma ec_step {V : Type} [Fintype V] [DecidableEq V] {N : ArwMonotonicity.Data V}
    (hN : Admissible N) (g : Conf V → ℝ) (ζ : Conf V)
    (h : ∀ i, 0 < actives (ζ i) → topple N i g ζ = g ζ) : step N g ζ = g ζ := by
  by_cases hs : Stable ζ
  · exact step_of_stable hs g
  · rw [step_of_unstable hs g]
    calc ∑ i, ringProb N ζ i * topple N i g ζ = ∑ i, ringProb N ζ i * g ζ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : actives (ζ i) = 0
          · rw [ringProb_eq_zero hi, zero_mul, zero_mul]
          · rw [h i (Nat.pos_of_ne_zero hi)]
      _ = g ζ := by rw [← Finset.sum_mul, sum_ringProb hN hs, one_mul]

/-! ### The chain on two sites -/

/-- The values of the mean number of sleepers at the end on the states of mass at most two:
a sleeper is `none`, and `some k` is a site with `k` active particles. -/
private noncomputable def ecV (A0 A1 B0 B1 C D0 D1 : ℝ) : Option ℕ → Option ℕ → ℝ
  | none, none => 2
  | none, some 0 => 1
  | some 0, none => 1
  | some 0, some 0 => 0
  | some 1, some 0 => A0
  | some 0, some 1 => A1
  | some 2, some 0 => B0
  | some 0, some 2 => B1
  | some 1, some 1 => C
  | some 1, none => D0
  | none, some 1 => D1
  | _, _ => 0

private lemma ec_opt (a : Option ℕ) (h : ArwMonotonicity.count a ≤ 2) :
    a = none ∨ a = some 0 ∨ a = some 1 ∨ a = some 2 := by
  rcases a with _ | k
  · exact Or.inl rfl
  · simp only [ArwMonotonicity.count] at h
    interval_cases k <;> simp

private lemma ec_opt0 (a : Option ℕ) (h : actives a = 0) : a = none ∨ a = some 0 := by
  rcases a with _ | k
  · exact Or.inl rfl
  · right
    simp only [actives, Option.getD_some] at h
    rw [h]

private lemma ec_sleep1 : sleepTry (some 1) = none := rfl

private lemma ec_sleep2 : sleepTry (some 2) = some 2 := rfl

private lemma ec_topple0 (N : ArwMonotonicity.Data (Fin 2)) (f : Option ℕ → Option ℕ → ℝ)
    (ζ : Conf (Fin 2)) :
    topple N 0 (fun ξ => f (ξ 0) (ξ 1)) ζ = sleepProb N 0 * f (sleepTry (ζ 0)) (ζ 1) +
      (1 - sleepProb N 0) * (N.P 0 0 * f (arrive (some (actives (ζ 0) - 1))) (ζ 1) +
        N.P 0 1 * f (some (actives (ζ 0) - 1)) (arrive (ζ 1)) +
        (1 - (N.P 0 0 + N.P 0 1)) * f (some (actives (ζ 0) - 1)) (ζ 1)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold topple attempt jump leave
  simp only [Fin.sum_univ_two, Function.update_self, Function.update_of_ne h10,
    Function.update_of_ne h10.symm]

private lemma ec_topple1 (N : ArwMonotonicity.Data (Fin 2)) (f : Option ℕ → Option ℕ → ℝ)
    (ζ : Conf (Fin 2)) :
    topple N 1 (fun ξ => f (ξ 0) (ξ 1)) ζ = sleepProb N 1 * f (ζ 0) (sleepTry (ζ 1)) +
      (1 - sleepProb N 1) * (N.P 1 0 * f (arrive (ζ 0)) (some (actives (ζ 1) - 1)) +
        N.P 1 1 * f (ζ 0) (arrive (some (actives (ζ 1) - 1))) +
        (1 - (N.P 1 0 + N.P 1 1)) * f (ζ 0) (some (actives (ζ 1) - 1))) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold topple attempt jump leave
  simp only [Fin.sum_univ_two, Function.update_self, Function.update_of_ne h10,
    Function.update_of_ne h10.symm]

private lemma ec_harm0 {N : ArwMonotonicity.Data (Fin 2)} {s p A0 A1 B0 B1 C D0 D1 : ℝ}
    (hs : sleepProb N 0 = s) (h00 : N.P 0 0 = 0) (h01 : N.P 0 1 = p)
    (eA : s + (1 - s) * (p * A1) = A0) (eB : s * B0 + (1 - s) * (p * C + (1 - p) * A0) = B0)
    (eC : s * D1 + (1 - s) * (p * B1 + (1 - p) * A1) = C)
    (eD : s * 2 + (1 - s) * (p * B1 + (1 - p)) = D0) (ζ : Conf (Fin 2))
    (hm : ArwMonotonicity.count (ζ 0) + ArwMonotonicity.count (ζ 1) ≤ 2)
    (hi : 0 < actives (ζ 0)) :
    topple N 0 (fun ξ => ecV A0 A1 B0 B1 C D0 D1 (ξ 0) (ξ 1)) ζ =
      ecV A0 A1 B0 B1 C D0 D1 (ζ 0) (ζ 1) := by
  rw [ec_topple0 N (ecV A0 A1 B0 B1 C D0 D1) ζ, hs, h00, h01]
  revert hm hi
  generalize ζ 0 = a
  generalize ζ 1 = b
  intro hm hi
  rcases ec_opt a (by omega) with rfl | rfl | rfl | rfl <;>
    rcases ec_opt b (by omega) with rfl | rfl | rfl | rfl <;>
    simp [actives, ArwMonotonicity.count] at hi hm
  all_goals simp only [ec_sleep1, ec_sleep2, arrive, actives, Option.getD_some, Nat.reduceSub,
    Nat.reduceAdd, ecV]
  all_goals first
    | linear_combination eA
    | linear_combination eB
    | linear_combination eC
    | linear_combination eD

private lemma ec_harm1 {N : ArwMonotonicity.Data (Fin 2)} {s q A0 A1 B0 B1 C D0 D1 : ℝ}
    (hs : sleepProb N 1 = s) (h11 : N.P 1 1 = 0) (h10 : N.P 1 0 = q)
    (eA : s + (1 - s) * (q * A0) = A1) (eB : s * B1 + (1 - s) * (q * C + (1 - q) * A1) = B1)
    (eC : s * D0 + (1 - s) * (q * B0 + (1 - q) * A0) = C)
    (eD : s * 2 + (1 - s) * (q * B0 + (1 - q)) = D1) (ζ : Conf (Fin 2))
    (hm : ArwMonotonicity.count (ζ 0) + ArwMonotonicity.count (ζ 1) ≤ 2)
    (hi : 0 < actives (ζ 1)) :
    topple N 1 (fun ξ => ecV A0 A1 B0 B1 C D0 D1 (ξ 0) (ξ 1)) ζ =
      ecV A0 A1 B0 B1 C D0 D1 (ζ 0) (ζ 1) := by
  rw [ec_topple1 N (ecV A0 A1 B0 B1 C D0 D1) ζ, hs, h10, h11]
  revert hm hi
  generalize ζ 0 = a
  generalize ζ 1 = b
  intro hm hi
  rcases ec_opt a (by omega) with rfl | rfl | rfl | rfl <;>
    rcases ec_opt b (by omega) with rfl | rfl | rfl | rfl <;>
    simp [actives, ArwMonotonicity.count] at hi hm
  all_goals simp only [ec_sleep1, ec_sleep2, arrive, actives, Option.getD_some, Nat.reduceSub,
    Nat.reduceAdd, ecV]
  all_goals first
    | linear_combination eA
    | linear_combination eB
    | linear_combination eC
    | linear_combination eD

/-- If the values on the states of mass at most two solve the equations of one step of the
chain, the mean final number of sleepers from one active particle at each site is `C`. -/
private lemma ec_twoN {N : ArwMonotonicity.Data (Fin 2)} (hN : Admissible N) {s p q : ℝ}
    (hs0 : sleepProb N 0 = s) (hs1 : sleepProb N 1 = s) (h00 : N.P 0 0 = 0) (h01 : N.P 0 1 = p)
    (h10 : N.P 1 0 = q) (h11 : N.P 1 1 = 0) (A0 A1 B0 B1 C D0 D1 : ℝ)
    (eA0 : s + (1 - s) * (p * A1) = A0) (eA1 : s + (1 - s) * (q * A0) = A1)
    (eB0 : s * B0 + (1 - s) * (p * C + (1 - p) * A0) = B0)
    (eB1 : s * B1 + (1 - s) * (q * C + (1 - q) * A1) = B1)
    (eC0 : s * D1 + (1 - s) * (p * B1 + (1 - p) * A1) = C)
    (eC1 : s * D0 + (1 - s) * (q * B0 + (1 - q) * A0) = C)
    (eD0 : s * 2 + (1 - s) * (p * B1 + (1 - p)) = D0)
    (eD1 : s * 2 + (1 - s) * (q * B0 + (1 - q)) = D1) :
    ∑ x, lawFrom N (fun _ => some 1) x * (occ x : ℝ) = C := by
  have hharm : ∀ ζ : Conf (Fin 2), mass ζ ≤ 2 →
      step N (fun ξ => ecV A0 A1 B0 B1 C D0 D1 (ξ 0) (ξ 1)) ζ =
        ecV A0 A1 B0 B1 C D0 D1 (ζ 0) (ζ 1) := by
    intro ζ hζ
    have hm : ArwMonotonicity.count (ζ 0) + ArwMonotonicity.count (ζ 1) ≤ 2 := by
      simpa only [mass, Fin.sum_univ_two] using hζ
    refine ec_step hN _ ζ ?_
    exact Fin.forall_fin_two.mpr ⟨ec_harm0 hs0 h00 h01 eA0 eB0 eC0 eD0 ζ hm,
      ec_harm1 hs1 h11 h10 eA1 eB1 eC1 eD1 ζ hm⟩
  have hst : ∀ ζ : Conf (Fin 2), Stable ζ →
      ecV A0 A1 B0 B1 C D0 D1 (ζ 0) (ζ 1) = (occ (pattern ζ) : ℝ) := by
    intro ζ h
    have hc : occ (pattern ζ) =
        (if ζ 0 = none then 1 else 0) + (if ζ 1 = none then 1 else 0) := by
      unfold occ
      rw [Finset.card_filter, Fin.sum_univ_two]
      simp [pattern]
    rcases ec_opt0 _ (h 0) with h0 | h0 <;> rcases ec_opt0 _ (h 1) with h1 | h1 <;>
      norm_num [hc, h0, h1, ecV]
  have hmass : mass (fun _ : Fin 2 => some 1) ≤ 2 := by simp [mass, ArwMonotonicity.count]
  exact (ec_mean hN (fun ξ => ecV A0 A1 B0 B1 C D0 D1 (ξ 0) (ξ 1)) 2 hharm hst _ hmass).trans
    (by simp [ecV])

/-- The same statement for the chain with step matrix `P` and sleep rate `lam` at both sites. -/
private lemma ec_two {lam s p q : ℝ} (hlam : 0 < lam) (hs : lam / (1 + lam) = s)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (h00 : P 0 0 = 0) (h01 : P 0 1 = p) (h10 : P 1 0 = q)
    (h11 : P 1 1 = 0) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (A0 A1 B0 B1 C D0 D1 : ℝ)
    (eA0 : s + (1 - s) * (p * A1) = A0) (eA1 : s + (1 - s) * (q * A0) = A1)
    (eB0 : s * B0 + (1 - s) * (p * C + (1 - p) * A0) = B0)
    (eB1 : s * B1 + (1 - s) * (q * C + (1 - q) * A1) = B1)
    (eC0 : s * D1 + (1 - s) * (p * B1 + (1 - p) * A1) = C)
    (eC1 : s * D0 + (1 - s) * (q * B0 + (1 - q) * A0) = C)
    (eD0 : s * 2 + (1 - s) * (p * B1 + (1 - p)) = D0)
    (eD1 : s * 2 + (1 - s) * (q * B0 + (1 - q)) = D1) : meanW lam P = C := by
  have hnn : ∀ i j, 0 ≤ P i j := Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨h00.symm.le, by rw [h01]; exact hp0⟩,
      Fin.forall_fin_two.mpr ⟨by rw [h10]; exact hq0, h11.symm.le⟩⟩
  have hrow : ∀ i, ∑ j, P i j ≤ 1 / 2 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp only [Fin.sum_univ_two] <;> linarith
  have hN : Admissible (⟨P, fun _ => lam⟩ : ArwMonotonicity.Data (Fin 2)) :=
    { nonneg := hnn
      row_le_one := fun i => (hrow i).trans (by norm_num)
      zero_diag := Fin.forall_fin_two.mpr ⟨h00, h11⟩
      transient := ec_pow P hnn hrow
      lam_pos := fun _ => hlam }
  have hsl : ∀ i, sleepProb (⟨P, fun _ => lam⟩ : ArwMonotonicity.Data (Fin 2)) i = s :=
    fun _ => hs
  exact ec_twoN hN (hsl 0) (hsl 1) h00 h01 h10 h11 A0 A1 B0 B1 C D0 D1
    eA0 eA1 eB0 eB1 eC0 eC1 eD0 eD1

private lemma ec_ind (E' : Finset (Fin 2 × Fin 2)) (y : ℝ) (i j : Fin 2) :
    ind E' y i j = if (i, j) ∈ E' then y else 0 := rfl

/-- With at most one of the two edges, every particle sleeps where it starts or after one jump
onto an empty site, so the mean number of sleepers is `2 s`. -/
private lemma ec_const {lam s : ℝ} (hlam : 0 < lam) (hs : lam / (1 + lam) = s)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (h00 : P 0 0 = 0) (h11 : P 1 1 = 0) (hp0 : 0 ≤ P 0 1)
    (hp1 : P 0 1 ≤ 1 / 2) (hq0 : 0 ≤ P 1 0) (hq1 : P 1 0 ≤ 1 / 2)
    (hpq : P 0 1 = 0 ∨ P 1 0 = 0) : meanW lam P = 2 * s := by
  rcases hpq with h | h
  · exact ec_two hlam hs P h00 h rfl h11 le_rfl (by norm_num) hq0 hq1 s
      (s + (1 - s) * (P 1 0 * s)) s
      (P 1 0 * (2 * s) + (1 - P 1 0) * (s + (1 - s) * (P 1 0 * s))) (2 * s) (1 + s)
      (2 * s + (1 - s) * (P 1 0 * s + (1 - P 1 0)))
      (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  · exact ec_two hlam hs P h00 rfl h h11 hp0 hp1 le_rfl (by norm_num)
      (s + (1 - s) * (P 0 1 * s)) s
      (P 0 1 * (2 * s) + (1 - P 0 1) * (s + (1 - s) * (P 0 1 * s))) s (2 * s)
      (2 * s + (1 - s) * (P 0 1 * s + (1 - P 0 1))) (1 + s)
      (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma ec_sub {lam s : ℝ} (hlam : 0 < lam) (hs : lam / (1 + lam) = s)
    {E' : Finset (Fin 2 × Fin 2)} (hsub : E' ⊆ {(0, 1), (1, 0)}) (hne : E' ≠ {(0, 1), (1, 0)})
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) : meanW lam (ind E' y) = 2 * s := by
  have h00 : ((0 : Fin 2), (0 : Fin 2)) ∉ E' := fun h => by simpa using hsub h
  have h11 : ((1 : Fin 2), (1 : Fin 2)) ∉ E' := fun h => by simpa using hsub h
  have hb : ∀ i j, 0 ≤ ind E' y i j ∧ ind E' y i j ≤ 1 / 2 := fun i j => by
    rw [ec_ind]
    split_ifs
    · exact hy
    · norm_num
  have hor : ind E' y 0 1 = 0 ∨ ind E' y 1 0 = 0 := by
    simp only [ec_ind]
    by_cases h1 : ((0 : Fin 2), (1 : Fin 2)) ∈ E'
    · by_cases h2 : ((1 : Fin 2), (0 : Fin 2)) ∈ E'
      · refine absurd (Finset.Subset.antisymm hsub fun e he => ?_) hne
        rw [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact h1
        · exact h2
      · exact Or.inr (ite_eq_right h2)
    · exact Or.inl (ite_eq_right h1)
  exact ec_const hlam hs _ (by rw [ec_ind, ite_eq_right h00])
    (by rw [ec_ind, ite_eq_right h11])
    (hb 0 1).1 (hb 0 1).2 (hb 1 0).1 (hb 1 0).2 hor

/-! ### Taylor coefficients -/

private lemma cf_cdw {f : ℝ → ℝ} (hf : ContDiffAt ℝ 3 f 0) {n : ℕ} (hn : n ≤ 3) :
    ContDiffWithinAt ℝ n f (Set.Ici 0) 0 :=
  hf.contDiffWithinAt.of_le (by exact_mod_cast hn)

/-- The Taylor coefficients at `0` from the right only depend on the function near `0`. -/
private lemma cf_congr {f g : ℝ → ℝ} (h : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), f y = g y) (n : ℕ) :
    coef f n = coef g n := by
  have hfg : f =ᶠ[𝓝[Set.Ici 0] 0] g := by
    filter_upwards [Icc_mem_nhdsGE (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy using h y hy
  unfold coef
  rw [hfg.iteratedDerivWithin_eq (h 0 ⟨le_rfl, by norm_num⟩)]

private lemma cf_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 3 f 0) (hg : ContDiffAt ℝ 3 g 0) {n : ℕ}
    (hn : n ≤ 3) : coef (fun y => f y + g y) n = coef f n + coef g n := by
  unfold coef
  rw [iteratedDerivWithin_fun_add Set.self_mem_Ici (uniqueDiffOn_Ici 0) (cf_cdw hf hn)
    (cf_cdw hg hn), add_div]

private lemma cf_cmul (c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    coef (fun y => c * f y) n = c * coef f n := by
  unfold coef
  rw [iteratedDerivWithin_const_mul_field, mul_div_assoc]

private lemma cf_const (c : ℝ) {n : ℕ} (hn : 0 < n) : coef (fun _ => c) n = 0 := by
  unfold coef
  rw [iteratedDerivWithin_const, ite_eq_right hn.ne', zero_div]

/-- Multiplying by the variable shifts the Taylor coefficients by one. -/
private lemma cf_X {f : ℝ → ℝ} (hf : ContDiffAt ℝ 3 f 0) (n : ℕ) (hn : n + 1 ≤ 3) :
    coef (fun y => y * f y) (n + 1) = coef f n := by
  have hx : (0 : ℝ) ∈ Set.Ici 0 := Set.self_mem_Ici
  have hu := uniqueDiffOn_Ici (0 : ℝ)
  have h1 : iteratedDerivWithin 1 (fun y : ℝ => y) (Set.Ici 0) 0 = 1 := by
    rw [iteratedDerivWithin_fun_id hx hu]
    simp
  unfold coef
  rw [show (fun y => y * f y) = (fun y : ℝ => y) * f from rfl,
    iteratedDerivWithin_mul hx hu (cf_cdw contDiffAt_fun_id hn) (cf_cdw hf hn),
    Finset.sum_eq_single 1]
  · rw [h1, Nat.choose_one_right, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_one]
    exact mul_div_mul_left _ _ (by positivity)
  · intro i _ hi
    rw [iteratedDerivWithin_fun_id hx hu]
    simp [hi]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-! ### The mean number of sleepers with both edges -/

private noncomputable def ecA (s y : ℝ) : ℝ := s / (1 - (1 - s) * y)

private noncomputable def ecN (s y : ℝ) : ℝ :=
  y * (2 * s ^ 2 + s * (1 - s) * (1 - y)) * (1 - (1 - s) * y) + s * (1 - y) * (1 + (1 - s) * y)

private noncomputable def ecB (s y : ℝ) : ℝ :=
  ecN s y / (1 - (1 - s ^ 2) * y ^ 2) / (1 - (1 - s) * y)

private noncomputable def ecD (s y : ℝ) : ℝ := 1 + s + (1 - s) * (y * (-1 + ecB s y))

private noncomputable def ecC (s y : ℝ) : ℝ :=
  s * ecD s y + (1 - s) * ecA s y + (1 - s) * (y * (ecB s y + -1 * ecA s y))

private lemma ec_cA (s : ℝ) : ContDiffAt ℝ 3 (ecA s) 0 := by
  show ContDiffAt ℝ 3 (fun y => s / (1 - (1 - s) * y)) 0
  fun_prop (disch := norm_num)

private lemma ec_cB (s : ℝ) : ContDiffAt ℝ 3 (ecB s) 0 := by
  show ContDiffAt ℝ 3 (fun y => ecN s y / (1 - (1 - s ^ 2) * y ^ 2) / (1 - (1 - s) * y)) 0
  simp only [ecN]
  fun_prop (disch := norm_num)

private lemma ec_den {s y : ℝ} (hs0 : 0 < s) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    1 - (1 - s ^ 2) * y ^ 2 ≠ 0 ∧ 1 - (1 - s) * y ≠ 0 := by
  obtain ⟨hy0, hy1⟩ := hy
  have h1 : 0 < 1 - (1 - s ^ 2) * y ^ 2 := by
    nlinarith [mul_nonneg hy0 (by linarith : (0 : ℝ) ≤ 1 / 2 - y),
      mul_nonneg (sq_nonneg s) (sq_nonneg y)]
  have h2 : 0 < 1 - (1 - s) * y := by nlinarith [mul_nonneg hs0.le hy0]
  exact ⟨h1.ne', h2.ne'⟩

private lemma ec_eA {s y : ℝ} (hs0 : 0 < s) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    s + (1 - s) * (y * ecA s y) = ecA s y := by
  have h := mul_inv_cancel₀ (ec_den hs0 hy).2
  simp only [ecA]
  linear_combination (-s) * h

private lemma ec_eB {s y : ℝ} (hs0 : 0 < s) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ecB s y = ecA s y + y * (ecC s y + -1 * ecA s y) := by
  have h1 := mul_inv_cancel₀ (ec_den hs0 hy).1
  have h2 := mul_inv_cancel₀ (ec_den hs0 hy).2
  have hN : ecN s y = s * (1 - y * s - (1 - s) * y ^ 2) +
      (y * s * (1 + s) - s * (1 - s) * y ^ 2) * (1 - (1 - s) * y) := by
    simp only [ecN]
    ring
  simp only [ecC, ecD, ecB, ecA]
  linear_combination (ecN s y * (1 - (1 - s) * y)⁻¹) * h1 +
    (y * s * (1 + s) - s * (1 - s) * y ^ 2) * h2 + (1 - (1 - s) * y)⁻¹ * hN

/-- With both edges and jump probability `y`, the mean final number of sleepers is `ecC s y`. -/
private lemma ec_full {lam s : ℝ} (hlam : 0 < lam) (hs : lam / (1 + lam) = s) (hs0 : 0 < s)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    meanW lam (ind ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) y) = ecC s y := by
  have hA := ec_eA hs0 hy
  have hB := ec_eB hs0 hy
  exact ec_two hlam hs (ind ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) y)
    (by simp [ec_ind]) (by simp [ec_ind]) (by simp [ec_ind])
    (by simp [ec_ind]) hy.1 hy.2 hy.1 hy.2 (ecA s y) (ecA s y) (ecB s y) (ecB s y) (ecC s y)
    (ecD s y) (ecD s y) hA hA (by linear_combination (s - 1) * hB)
    (by linear_combination (s - 1) * hB) (by rw [ecC]; ring) (by rw [ecC]; ring)
    (by rw [ecD]; ring) (by rw [ecD]; ring)

/-- The Taylor coefficients of degrees two and three of `ecC s`, computed from the recursions
which the functional equations give for the coefficients of the four functions. -/
private lemma ec_coeffs {s : ℝ} (hs0 : 0 < s) :
    coef (ecC s) 2 = 2 * s * (1 - s) ∧ coef (ecC s) 3 = -2 * s ^ 2 * (1 - s) ^ 2 := by
  have hA := ec_cA s
  have hB := ec_cB s
  have hmA : ContDiffAt ℝ 3 (fun y => -1 * ecA s y) 0 := contDiffAt_const.mul hA
  have hmB : ContDiffAt ℝ 3 (fun y => -1 + ecB s y) 0 := contDiffAt_const.add hB
  have hBA : ContDiffAt ℝ 3 (fun y => ecB s y + -1 * ecA s y) 0 := hB.add hmA
  have hD : ContDiffAt ℝ 3 (ecD s) 0 :=
    show ContDiffAt ℝ 3 (fun y => 1 + s + (1 - s) * (y * (-1 + ecB s y))) 0 from
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_fun_id.mul hmB))
  have hsD : ContDiffAt ℝ 3 (fun y => s * ecD s y) 0 := contDiffAt_const.mul hD
  have hsA : ContDiffAt ℝ 3 (fun y => (1 - s) * ecA s y) 0 := contDiffAt_const.mul hA
  have hsDA : ContDiffAt ℝ 3 (fun y => s * ecD s y + (1 - s) * ecA s y) 0 := hsD.add hsA
  have hXBA : ContDiffAt ℝ 3 (fun y => (1 - s) * (y * (ecB s y + -1 * ecA s y))) 0 :=
    contDiffAt_const.mul (contDiffAt_fun_id.mul hBA)
  have hC : ContDiffAt ℝ 3 (ecC s) 0 :=
    show ContDiffAt ℝ 3 (fun y => s * ecD s y + (1 - s) * ecA s y +
      (1 - s) * (y * (ecB s y + -1 * ecA s y))) 0 from hsDA.add hXBA
  have hCA : ContDiffAt ℝ 3 (fun y => ecC s y + -1 * ecA s y) 0 := hC.add hmA
  have hX : ContDiffAt ℝ 3 (fun y => y * (ecC s y + -1 * ecA s y)) 0 :=
    contDiffAt_fun_id.mul hCA
  have rA : ∀ k, k + 1 ≤ 3 → coef (ecA s) (k + 1) = (1 - s) * coef (ecA s) k := fun k hk => by
    rw [cf_congr (fun y hy => (ec_eA hs0 hy).symm) (k + 1),
      coef_const_add, ite_eq_right (by omega : k + 1 ≠ 0), zero_add,
      cf_cmul (1 - s) (fun y => y * ecA s y) (k + 1),
      cf_X hA k hk]
  have rB : ∀ k, k + 1 ≤ 3 → coef (ecB s) (k + 1) =
      coef (ecA s) (k + 1) + (coef (ecC s) k + -1 * coef (ecA s) k) := fun k hk => by
    rw [cf_congr (fun y hy => ec_eB hs0 hy) (k + 1), cf_add hA hX hk, cf_X hCA k hk,
      cf_add hC hmA (n := k) (by omega), cf_cmul (-1) (ecA s) k]
  have rD : ∀ k, k + 1 ≤ 3 → coef (ecD s) (k + 1) = (1 - s) * coef (fun y => -1 + ecB s y) k :=
    fun k hk => by
      show coef (fun y => 1 + s + (1 - s) * (y * (-1 + ecB s y))) (k + 1) = _
      rw [coef_const_add, ite_eq_right (by omega : k + 1 ≠ 0), zero_add,
        cf_cmul (1 - s) (fun y => y * (-1 + ecB s y)) (k + 1), cf_X hmB k hk]
  have rC : ∀ k, k + 1 ≤ 3 → coef (ecC s) (k + 1) = s * coef (ecD s) (k + 1) +
      (1 - s) * coef (ecA s) (k + 1) + (1 - s) * (coef (ecB s) k + -1 * coef (ecA s) k) :=
    fun k hk => by
      show coef (fun y => s * ecD s y + (1 - s) * ecA s y +
        (1 - s) * (y * (ecB s y + -1 * ecA s y))) (k + 1) = _
      rw [cf_add hsDA hXBA hk, cf_add hsD hsA hk, cf_cmul s (ecD s) (k + 1),
        cf_cmul (1 - s) (ecA s) (k + 1),
        cf_cmul (1 - s) (fun y => y * (ecB s y + -1 * ecA s y)) (k + 1), cf_X hBA k hk,
        cf_add hB hmA (n := k) (by omega), cf_cmul (-1) (ecA s) k]
  have eA0 : ecA s 0 = s := by simp [ecA]
  have eB0 : ecB s 0 = s := by simp [ecB, ecN]
  have eD0 : ecD s 0 = 1 + s := by simp [ecD]
  have c0 : coef (ecC s) 0 = 2 * s := by
    rw [coef_zero, ecC, eD0, eA0]
    ring
  have a0 : coef (ecA s) 0 = s := by rw [coef_zero, eA0]
  have b0 : coef (ecB s) 0 = s := by rw [coef_zero, eB0]
  have a1 : coef (ecA s) 1 = (1 - s) * s := (rA 0 (by norm_num)).trans (by rw [a0])
  have a2 : coef (ecA s) 2 = (1 - s) ^ 2 * s := (rA 1 (by norm_num)).trans (by rw [a1]; ring)
  have a3 : coef (ecA s) 3 = (1 - s) ^ 3 * s := (rA 2 (by norm_num)).trans (by rw [a2]; ring)
  have b1 : coef (ecB s) 1 = (1 - s) * s + s :=
    (rB 0 (by norm_num)).trans (by simp only [Nat.reduceAdd, a1, c0, a0]; ring)
  have d1 : coef (ecD s) 1 = (1 - s) * (-1 + s) :=
    (rD 0 (by norm_num)).trans (by simp only [coef_zero, eB0])
  have c1 : coef (ecC s) 1 = 0 :=
    (rC 0 (by norm_num)).trans (by simp only [Nat.reduceAdd, d1, a1, b0, a0]; ring)
  have b2 : coef (ecB s) 2 = (1 - s) ^ 2 * s - (1 - s) * s :=
    (rB 1 (by norm_num)).trans (by simp only [Nat.reduceAdd, a2, c1, a1]; ring)
  have d2 : coef (ecD s) 2 = (1 - s) * ((1 - s) * s + s) :=
    (rD 1 (by norm_num)).trans (by
      rw [coef_const_add, ite_eq_right (by norm_num : (1 : ℕ) ≠ 0), zero_add, b1])
  have d3 : coef (ecD s) 3 = (1 - s) * ((1 - s) ^ 2 * s - (1 - s) * s) :=
    (rD 2 (by norm_num)).trans (by
      rw [coef_const_add, ite_eq_right (by norm_num : (2 : ℕ) ≠ 0), zero_add, b2])
  exact ⟨(rC 1 (by norm_num)).trans (by simp only [Nat.reduceAdd, d2, a2, b1, a1]; ring),
    (rC 2 (by norm_num)).trans (by simp only [Nat.reduceAdd, d3, a3, b2, a2]; ring)⟩

/-! ### Inclusion and exclusion over the two edges -/

private lemma ec_kappa (lam : ℝ) (n : ℕ)
    (h : ∀ E' ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)).powerset,
      E' ≠ {(0, 1), (1, 0)} → coef (fun y => meanW lam (ind E' y)) n = 0) :
    kappa lam n ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) =
      coef (fun y => meanW lam (ind ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) y)) n := by
  unfold ArwHighDim.kappa
  rw [Finset.sum_eq_single ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)), Nat.sub_self, pow_zero,
    one_mul]
  · intro E' hE' hne
    rw [h E' hE' hne, mul_zero]
  · intro hn
    exact absurd (Finset.mem_powerset_self _) hn

/-- For the two opposite edges between two sites, the coefficients of degrees two and three in
the expansion of the mean number of sleepers are `2 s (1 - s)` and `-2 s^2 (1 - s)^2`. -/
theorem EdgeCoeffs_holds : EdgeCoeffs := by
  intro lam hlam
  dsimp only
  generalize hs : lam / (1 + lam) = s
  have hs0 : 0 < s := by
    rw [← hs]
    exact div_pos hlam (by linarith)
  have hk : ∀ n, 0 < n →
      kappa lam n ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) = coef (ecC s) n :=
    fun n hn => (ec_kappa lam n fun E' hE' hne => (cf_congr (fun y hy =>
      ec_sub hlam hs (Finset.mem_powerset.mp hE') hne hy) n).trans (cf_const _ hn)).trans
      (cf_congr (fun y hy => ec_full hlam hs hs0 hy) n)
  obtain ⟨c2, c3⟩ := ec_coeffs hs0
  exact ⟨(hk 2 (by norm_num)).trans c2, (hk 3 (by norm_num)).trans c3⟩

end ArwHighDim
