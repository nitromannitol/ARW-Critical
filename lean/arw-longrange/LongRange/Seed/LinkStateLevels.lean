/-
The levels of the tree with retention and of the two subtrees at the root (l.105 and l.146).
-/
import LongRange.StageBSeedLink
import LongRange.Seed.LinkStateSplit
import LongRange.Tree.TreeStatePiece

open ArwLongrange.TreeVisits

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {s r p z a : ℝ}

/-! ### The functions of the tree with retention -/

/-- The function of `treeMean`, before it is taken from one. -/
noncomputable def linkPhi (h : ℕ) (z a : ℝ) (n : ℕ) (T : ℕ → TCell G) : ℝ :=
  Real.exp (-(z * ∑ j ∈ Finset.range n, (lvl T (h + j) : ℝ))) * (1 - a) ^ lvl T n

/-- Its mean over the depths from `h` on. -/
noncomputable def linkMean (P : G → ℝ) (s r p : ℝ) (h : ℕ) (z a : ℝ) (n : ℕ)
    (T : ℕ → TCell G) : ℝ :=
  visitsW (lastBitBack h) P s r p (linkBelow h n) (linkPhi h z a n) T

lemma link_lvl_zero (T : ℕ → TCell G) : lvl T 0 = 1 := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  rw [lvl, show Finset.Ico (2 ^ 0) (2 ^ (0 + 1)) = {1} from rfl, Finset.filter_singleton,
    ite_eq_left (present_one T), Finset.card_singleton]

lemma link_lvl_succ (T : ℕ → TCell G) (m : ℕ) :
    lvl T (m + 1) = (if 0 < ((T 1).kids : ℕ) then lvl (subtree 2 T) m else 0)
      + (if 1 < ((T 1).kids : ℕ) then lvl (subtree 3 T) m else 0) := by
  have key : ∀ c < 2, ∑ i ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
      (if Present T (sub (2 + c) i) then 1 else 0)
        = if c < ((T 1).kids : ℕ) then lvl (subtree (2 + c) T) m else 0 := by
    intro c hc
    have hp : Present T (2 + c) ↔ c < ((T 1).kids : ℕ) := by
      rw [show 2 + c = 2 * 1 + c by omega, present_child T le_rfl hc,
        and_iff_right (present_one T)]
    have e : ∀ i ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
        (if Present T (sub (2 + c) i) then 1 else 0)
          = if c < ((T 1).kids : ℕ) then (if Present (subtree (2 + c) T) i then 1 else 0)
            else 0 := by
      intro i hi
      have hi1 : 1 ≤ i := Nat.one_le_two_pow.trans (Finset.mem_Ico.1 hi).1
      simp only [present_sub T (by omega : 1 ≤ 2 + c) i hi1, hp, ite_and]
    rw [Finset.sum_congr rfl e, lvl, Finset.card_filter]
    split_ifs <;> simp
  rw [lvl, Finset.card_filter, sum_blocks m 1,
    show Finset.Ico (2 ^ 1) (2 ^ (1 + 1)) = {2, 3} from rfl,
    Finset.sum_pair (by omega)]
  exact congrArg₂ (· + ·) (key 0 (by omega)) (key 1 (by omega))

lemma linkPhi_succ (n : ℕ) (T : ℕ → TCell G) :
    linkPhi h z a (n + 1) T = Real.exp (-(z * lvl T h))
      * ((if 0 < ((T 1).kids : ℕ) then linkPhi h z a n (subtree 2 T) else 1)
        * (if 1 < ((T 1).kids : ℕ) then linkPhi h z a n (subtree 3 T) else 1)) := by
  unfold linkPhi
  rw [Finset.sum_range_succ']
  simp only [← add_assoc, add_zero, link_lvl_succ]
  split_ifs
  all_goals simp only [Nat.cast_add, Nat.cast_zero, Finset.sum_add_distrib, Finset.sum_const_zero,
    add_zero, zero_add, pow_add, pow_zero, mul_add, neg_add, Real.exp_add, mul_one, one_mul]
  all_goals ring

omit [AddCommGroup G] [DecidableEq G] in
lemma isBdd_linkPhi (hz : 0 ≤ z) (ha : a ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    IsBdd (linkPhi (G := G) h z a n) := by
  refine ⟨1, fun T => ?_⟩
  have h0 : 0 ≤ 1 - a := by linarith [ha.2]
  rw [linkPhi, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg h0 _))]
  refine (mul_le_mul (b := 1) (d := 1) (Real.exp_le_one_iff.2 ?_)
    (pow_le_one₀ h0 (by linarith [ha.1])) (pow_nonneg h0 _) zero_le_one).trans_eq (one_mul 1)
  exact neg_nonpos.2 (mul_nonneg hz (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))

lemma link_compl (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) (l : List ℕ)
    {g : (ℕ → TCell G) → ℝ} (hg : IsBdd g) (t : ℕ → TCell G) :
    visitsW (lastBitBack h) P s r p l (fun T => 1 - g T) t
      = 1 - visitsW (lastBitBack h) P s r p l g t := by
  have h1g : IsBdd fun T => 1 - g T := by
    obtain ⟨B, hB⟩ := hg
    exact ⟨1 + B, fun T => (norm_sub_le _ _).trans (by simpa using hB T)⟩
  have e := visitsW_add (L := lastBitBack h) (s := s) (r := r) (p := p) hP0 hP l h1g hg t
  simp only [sub_add_cancel, visitsW_const hP] at e
  linarith

lemma link_frontier (h1 : 1 ≤ h) (t : TState G h) : frontier t = lvl t.tree h := by
  have _ := ‹DecidableEq G›
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  rw [lvl, Finset.card_filter, sum_depth_succ n, frontier, add_tsub_cancel_right]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi1 : 1 ≤ i := Nat.one_le_two_pow.trans (Finset.mem_Ico.1 hi).1
  have := (t.tree i).kids.isLt
  simp only [Fin.sum_univ_two, present_child _ hi1 (Fin.isLt _)]
  by_cases hp : Present t.tree i <;> simp [hp]
  split_ifs <;> omega

lemma link_childState (h1 : 1 ≤ h) (R : ℕ → TCell G)
    (hR : ∀ i, 2 ^ (h + 1) ≤ i → R i = blank) (c : Fin 2) :
    (childState h R c).tree = subtree (2 + (c : ℕ)) R := by
  have e1 : childState h (subtree 1 R) c = childState h R c := by
    funext i
    unfold childState
    dsimp only
    split_ifs with hi0 hi1
    all_goals
      try rfl
    all_goals
      have : 2 ≤ (i : ℕ) + (1 + (c : ℕ)) * 2 ^ Nat.log2 (i : ℕ) := by
        have := Nat.mul_le_mul (show 1 ≤ 1 + (c : ℕ) by omega)
          (Nat.one_le_two_pow (n := Nat.log2 (i : ℕ)))
        omega
      rw [subtree_two _ _ this]
      simp [sub]
  funext i
  unfold TState.tree
  split_ifs with hi
  · have := congrFun (childState_subtree (h := h) (v := 1) le_rfl R c) ⟨i, hi⟩
    rwa [e1] at this
  · have h2 : 2 ≤ i := le_trans (by simpa using Nat.pow_le_pow_right (n := 2) (by omega) h1)
      (not_lt.1 hi)
    rw [subtree_two _ _ h2, hR]
    refine le_trans ?_ (mul_le_sub (by omega) (by omega))
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) ((Nat.le_log2 (by omega)).2 (not_lt.1 hi)))

lemma link_back (l : List ℕ) (hl : ∀ m ∈ l, m < 2 ^ (h + 1)) (g : (ℕ → TCell G) → ℝ) :
    visitsW (lastBitBack h) P s r p l g = visitsW lastBit P s r p l g := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    have hm : m / 2 ^ h < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
      exact hl m (by simp)
    have e : ∀ (t : ℕ → TCell G) (x : G), lastBitBack h t m x = lastBit t m x := by
      intro t x
      unfold lastBitBack lastBit
      rw [max_eq_left (by omega : m / 2 ^ h ≤ 1)]
      congr 2
      funext j
      refine decide_eq_decide.2 ⟨fun b => ⟨b.1, b.2.1⟩, fun b => ⟨b.1, b.2, ?_⟩⟩
      have hj : j ≠ 0 := Nat.one_le_iff_ne_zero.1 b.1.1
      unfold Under
      rw [show Nat.log2 1 = 0 by decide, Nat.sub_zero]
      refine Nat.div_eq_of_lt_le ?_ ?_
      · simpa using Nat.log2_self_le hj
      · rw [mul_comm, ← pow_succ]
        exact Nat.lt_log2_self
    have ih := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    funext t
    simp only [visitsW, visitW, ih, e]

end StageB
end ArwLongrange
