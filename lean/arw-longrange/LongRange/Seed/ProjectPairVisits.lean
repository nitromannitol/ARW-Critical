import LongRange.StageBSeedParts
import LongRange.Tree.OperatorPiece
import LongRange.Tree.OrderPiece
import LongRange.Tree.RankPiece
import LongRange.Tree.RankMeanCore
import LongRange.Tree.RankExact
import LongRange.Tree.RankReal
import LongRange.Tree.RealOps

/-!
# Visits of two subtrees, seen by a product (lines 150-153)
-/

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB
namespace ProjectPair

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {P : G → ℝ} {δ s : ℝ} {r p : 𝕜}

/-- Two families of visits, neither above the other, seen by a product. -/
lemma freshVisits_prod (q : ℕ → Prop) [DecidablePred q] (l : List ℕ)
    {f g : (ℕ → TCell G) → 𝕜} (hf : ∀ m ∈ l, ¬ q m → Indep f m) (hg : ∀ m ∈ l, q m → Indep g m)
    (hfar : ∀ m ∈ l, ∀ n ∈ l, q m → ¬ q n → (∀ k, n / 2 ^ k ≠ m) ∧ ∀ k, m / 2 ^ k ≠ n) :
    freshVisits P s r p l (fun t => f t * g t) = fun t =>
      freshVisits P s r p (l.filter fun m => q m) f t
        * freshVisits P s r p (l.filter fun m => ¬ q m) g t := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have mul : ∀ (a : 𝕜) (v : TCell G → 𝕜),
      freshMean P s r p (fun c => a * v c) = a * freshMean P s r p v := by
    intro a v
    simp only [freshMean, cellVal_mul, ← tsum_mul_left, mul_left_comm]
  induction l with
  | nil => rfl
  | cons m l ih =>
    have ih' := ih (fun n hn => hf n (List.mem_cons_of_mem _ hn))
      (fun n hn => hg n (List.mem_cons_of_mem _ hn))
      (fun a ha b hb => hfar a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    have hm : m ∈ m :: l := List.mem_cons_self
    funext t
    change freshVisit P s r p m (freshVisits P s r p l (fun t => f t * g t)) t = _
    rw [ih']
    by_cases hq : q m
    · rw [List.filter_cons_of_pos (by simpa using hq),
        List.filter_cons_of_neg (by simpa using hq)]
      have hG : Indep (freshVisits P s r p (l.filter fun m => ¬ q m) g) m := by
        refine indep_freshVisits _ (hg m hm hq) fun n hn => ?_
        rw [List.mem_filter, decide_eq_true_eq] at hn
        have := (hfar m hm n (List.mem_cons_of_mem _ hn.1) hq hn.2).1
        exact ⟨by simpa using this 0, fun k => this (k + 1)⟩
      simp only [freshVisits, freshVisit]
      split_ifs
      · simp only [hG t, mul_comm _ (freshVisits P s r p _ g t), mul]
      · rfl
    · rw [List.filter_cons_of_neg (by simpa using hq),
        List.filter_cons_of_pos (by simpa using hq)]
      have hF : Indep (freshVisits P s r p (l.filter fun m => q m) f) m := by
        refine indep_freshVisits _ (hf m hm hq) fun n hn => ?_
        rw [List.mem_filter, decide_eq_true_eq] at hn
        have := (hfar n (List.mem_cons_of_mem _ hn.1) m hm hn.2 hq).1
        have h2 := (hfar n (List.mem_cons_of_mem _ hn.1) m hm hn.2 hq).2
        exact ⟨fun e => h2 0 (by simp [e]), fun k e => h2 (k + 1) e⟩
      simp only [freshVisits, freshVisit]
      split_ifs
      · simp only [hF t, mul]
      · rfl

omit [DecidableEq G] in
lemma childState_eq (T : ℕ → TCell G) (j : Fin 2) :
    childState h T j = fun i : Fin (2 ^ h) => RankExact.sub (2 + j) T i := by
  funext i
  have e : RankExact.sh (2 + j) i = i + (1 + (j : ℕ)) * 2 ^ Nat.log2 i := by
    rw [RankExact.sh, show 2 + (j : ℕ) - 1 = 1 + j by omega]
  unfold childState RankExact.sub
  split_ifs with h0 h1
  · rfl
  · have : (i : ℕ) + (1 + (j : ℕ)) * 2 ^ Nat.log2 i = 2 + j := by
      rw [← e, h1, RankExact.sh_one _ (by omega)]
    simp only [this]
  · simp only [e]

/-- A vertex below the other child of the root is not seen by the subtree of `v`. -/
lemma sub_other (T : ℕ → TCell G) (v m : ℕ) (hv : 2 ≤ v) (hv3 : v ≤ 3) (hm : 4 ≤ m)
    (hq : m / 2 ^ (Nat.log2 m - 1) ≠ v) (c : TCell G) :
    RankExact.sub v (Function.update T m c) = RankExact.sub v T := by
  have _ := ‹DecidableEq G›
  have lv : Nat.log2 v = 1 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
  funext i
  by_cases i0 : i = 0
  · rw [i0, RankExact.sub_zero, RankExact.sub_zero]
  by_cases i1 : i = 1
  · rw [i1, RankExact.sub_one, RankExact.sub_one, Function.update_of_ne (by omega)]
  have h2 : 2 ≤ i := by omega
  rw [RankExact.sub_two v i h2, RankExact.sub_two v i h2, Function.update_of_ne]
  intro e
  apply hq
  have h3 : Nat.log2 (RankExact.sh v i) - 1 = Nat.log2 i := by
    rw [RankExact.log_sh v i (by omega) (by omega), lv]
    omega
  have h4 : i / 2 ^ Nat.log2 i = 1 := by
    refine Nat.div_eq_of_lt_le (by simpa using Nat.log2_self_le i0) ?_
    have := Nat.lt_log2_self (n := i)
    rw [pow_succ] at this
    omega
  rw [← e, h3, RankExact.sh_div v i _ le_rfl, h4, RankExact.sh_one v (by omega)]

lemma rootAvg_mul_right (s : ℝ) (r p a : 𝕜) (g : Bool → Fin 3 → 𝕜) :
    rootAvg s r p (fun b k => g b k * a) = rootAvg s r p g * a := by
  simp only [rootAvg, oldSum, emitSum, add_mul, Finset.sum_mul, mul_assoc]

end ProjectPair
end StageB
end ArwLongrange
