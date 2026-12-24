/-
The transition numbers from `x` ancestors of the branching process with offspring generating
function `z ↦ 1/(2-z)` are negative binomial. So they satisfy a Vandermonde identity, which passes
to all iterates: the states reached from `y + 1` ancestors are the sums of those reached from `y`
ancestors and from one.
-/
import PairedD1.Parity.Departures

open MeasureTheory
open scoped ENNReal NNReal

namespace ArwPaired.IterateConv

open Parity

lemma offspring_eq (x y : ℕ) :
    offspring x y = (Nat.multichoose x y : ℝ≥0) / 2 ^ (x + y) := by
  unfold offspring
  split_ifs with hx hy
  · subst hx hy
    simp
  · subst hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy
    simp [Nat.multichoose_zero_succ]
  · rw [Nat.multichoose_eq]

lemma offspring_coe (x y : ℕ) :
    (offspring x y : ℝ≥0∞) = ENNReal.ofReal ((Nat.multichoose x y : ℝ) / 2 ^ (x + y)) := by
  rw [offspring_eq, ← ENNReal.ofReal_coe_nnreal]
  push_cast
  rfl

private lemma multichoose_add (i j n : ℕ) :
    Nat.multichoose (i + j) n =
      ∑ p ∈ Finset.antidiagonal n, Nat.multichoose i p.1 * Nat.multichoose j p.2 := by
  induction i generalizing n with
  | zero =>
    rw [zero_add, Finset.sum_eq_single (0, n)]
    · simp
    · rintro ⟨a, b⟩ hp hne
      rw [Finset.mem_antidiagonal] at hp
      cases a with
      | zero =>
        have hb : b = n := by simpa using hp
        subst hb
        exact absurd rfl hne
      | succ a => simp [Nat.multichoose_zero_succ]
    · simp
  | succ i ih =>
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Nat.succ_add, Nat.multichoose_succ_succ, ih (n + 1),
        show i + j + 1 = i + 1 + j by omega, ihn,
        Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
      simp only [Nat.multichoose_succ_succ, add_mul, Finset.sum_add_distrib,
        Nat.multichoose_zero_right]
      ring

private lemma offspring_add (i j n : ℕ) :
    (offspring (i + j) n : ℝ≥0∞) =
      ∑ p ∈ Finset.antidiagonal n, (offspring i p.1 : ℝ≥0∞) * offspring j p.2 := by
  have h : offspring (i + j) n =
      ∑ p ∈ Finset.antidiagonal n, offspring i p.1 * offspring j p.2 := by
    simp only [offspring_eq]
    rw [multichoose_add, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [div_mul_div_comm, ← pow_add, Nat.cast_mul]
    congr 2
    omega
  rw [h]
  push_cast
  rfl

private lemma tsum_antidiagonal (F : ℕ × ℕ → ℝ≥0∞) :
    ∑' n, ∑ p ∈ Finset.antidiagonal n, F p = ∑' p, F p := by
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [← Finset.tsum_subtype (Finset.antidiagonal n) F]
  rfl

lemma iter_succ (l x n : ℕ) :
    offspringIter (l + 1) x n = ∑' z, offspringIter l x z * offspring z n := rfl

lemma iter_one (x n : ℕ) : offspringIter 1 x n = offspring x n := by
  rw [iter_succ, tsum_eq_single x]
  · simp [offspringIter]
  · intro z hz
    simp [offspringIter, Ne.symm hz]

lemma iter_zero (l n : ℕ) : offspringIter l 0 n = if n = 0 then 1 else 0 := by
  induction l generalizing n with
  | zero => simp [offspringIter, eq_comm]
  | succ l ih =>
    rw [iter_succ, tsum_eq_single 0]
    · rw [ih, ite_eq_left rfl, one_mul, offspring_zero]
      split_ifs <;> simp
    · intro z hz
      simp [ih, hz]

lemma iter_conv (l y n : ℕ) :
    offspringIter l (y + 1) n =
      ∑ p ∈ Finset.antidiagonal n, offspringIter l y p.1 * offspringIter l 1 p.2 := by
  induction l generalizing y n with
  | zero =>
    simp only [offspringIter]
    split_ifs with h
    · rw [Finset.sum_eq_single (y, 1)]
      · simp
      · rintro ⟨a, b⟩ hp hne
        rw [Finset.mem_antidiagonal] at hp
        split_ifs with h1 h2
        · exact absurd (by rw [h1, h2]) hne
        all_goals simp
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.2 h) hmem
    · refine (Finset.sum_eq_zero fun p hp => ?_).symm
      rw [Finset.mem_antidiagonal] at hp
      split_ifs with h1 h2
      · omega
      all_goals simp
  | succ l ih =>
    have hL : offspringIter (l + 1) (y + 1) n =
        ∑' i, ∑' j, offspringIter l y i * offspringIter l 1 j * offspring (i + j) n := by
      rw [iter_succ, ← ENNReal.tsum_prod, ← tsum_antidiagonal]
      refine tsum_congr fun z => ?_
      rw [ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [hp]
    have hR : ∀ q : ℕ × ℕ, offspringIter (l + 1) y q.1 * offspringIter (l + 1) 1 q.2 =
        ∑' i, ∑' j, offspringIter l y i * offspringIter l 1 j *
          ((offspring i q.1 : ℝ≥0∞) * offspring j q.2) := by
      intro q
      rw [iter_succ, iter_succ, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun i => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      ring
    rw [hL, Finset.sum_congr rfl fun q _ => hR q,
      ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine tsum_congr fun i => ?_
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine tsum_congr fun j => ?_
    rw [offspring_add, Finset.mul_sum]

end ArwPaired.IterateConv
