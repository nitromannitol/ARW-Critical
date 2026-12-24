/-
The iterates of `eq:q` from a constant are means over the tree with retention (l.105 and l.146).
-/
import LongRange.Seed.LinkStateLevels

open ArwLongrange.TreeVisits

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {s r p z a : ℝ}

/-! ### The induction -/

/-- One step of the iteration. -/
lemma link_step (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) (h1 : 1 ≤ h) (hz : 0 ≤ z)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (t : TState G h) :
    stepZ P s r p z (fun u => 1 - linkMean P s r p h z a n u.tree) t
      = 1 - linkMean P s r p h z a (n + 1) t.tree := by
  set g : TState G h → ℝ := fun u => linkMean P s r p h z a n u.tree with hg
  set F : Fin 2 → (ℕ → TCell G) → ℝ := fun c T =>
    if (c : ℕ) < ((T 1).kids : ℕ) then g (childState h T c) else 1 with hF
  set B := List.range' (2 ^ h) (2 ^ h) with hB
  have hBlt : ∀ m ∈ B, m < 2 ^ (h + 1) := fun m hm => by
    rw [hB, List.mem_range'_1, ← two_mul, ← pow_succ'] at hm
    exact hm.2
  have bg : ∃ C, ∀ u, ‖g u‖ ≤ C := by
    obtain ⟨C, hC⟩ := isBdd_visitsW (L := lastBitBack h) (s := s) (r := r) (p := p) hP0 hP
      (isBdd_linkPhi (G := G) (h := h) hz ha n) (linkBelow h n)
    exact ⟨C, fun u => hC _⟩
  obtain ⟨C, hC⟩ := bg
  have bF : ∀ c, IsBdd (F c) := fun c =>
    isBdd_ite (g₁ := fun T => g (childState h T c)) ⟨C, fun _ => hC _⟩ ⟨1, fun _ => by simp⟩
  have bprod : IsBdd fun T => F 0 T * F 1 T := by
    obtain ⟨B0, h0⟩ := bF 0
    obtain ⟨B1, h1'⟩ := bF 1
    refine ⟨B0 * B1, fun T => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (h0 _) (h1' _) (norm_nonneg _) ((norm_nonneg _).trans (h0 T))
  set V := visitsW lastBit P s r p B (fun T => F 0 T * F 1 T) t.tree with hV
  have hmean : meanOp P s r p (fun u => 1 - g u) t
      - pairOp P s r p (fun u => 1 - g u) (fun u => 1 - g u) t = 1 - V := by
    set Q : (ℕ → TCell G) → ℝ := fun T => if ((T 1).kids : ℕ) = 2 then
      (1 - g (childState h T 0)) * (1 - g (childState h T 1)) else 0 with hQ
    have bQ : IsBdd Q := by
      refine isBdd_ite (g₂ := fun _ => (0 : ℝ)) ⟨(1 + C) * (1 + C), fun T => ?_⟩ isBdd_zero
      have b1 : ∀ u, ‖1 - g u‖ ≤ 1 + C := fun u =>
        (norm_sub_le _ _).trans (by simpa using hC u)
      rw [norm_mul]
      exact mul_le_mul (b1 _) (b1 _) (norm_nonneg _) ((norm_nonneg _).trans (b1 (childState h T 0)))
    have b1p : IsBdd fun T => 1 - F 0 T * F 1 T := by
      obtain ⟨D, hD⟩ := bprod
      exact ⟨1 + D, fun T => (norm_sub_le _ _).trans (by simpa using hD T)⟩
    have e : childSum h (fun u => 1 - g u) = fun T => Q T + (1 - F 0 T * F 1 T) := by
      funext T
      have hk := (T 1).kids.isLt
      simp only [childSum, Fin.sum_univ_two, hQ, hF, Fin.val_zero, Fin.val_one]
      obtain hk0 | hk1 | hk2 : ((T 1).kids : ℕ) = 0 ∨ ((T 1).kids : ℕ) = 1
        ∨ ((T 1).kids : ℕ) = 2 := by omega
      · simp [hk0]
      · simp [hk1]
      · simp [hk2]
        ring
    have hpair : pairOp P s r p (fun u => 1 - g u) (fun u => 1 - g u) t
        = visitsW lastBit P s r p B Q t.tree := by
      rw [pairOp, visits_eq]
    have ec : visitsW lastBit P s r p B (fun T => 1 - F 0 T * F 1 T) t.tree = 1 - V := by
      rw [hV, ← link_back (h := h) B hBlt (fun T => 1 - F 0 T * F 1 T),
        ← link_back (h := h) B hBlt (fun T => F 0 T * F 1 T)]
      exact link_compl hP0 hP B bprod t.tree
    rw [meanOp_eq, hpair, e, ← hB, visitsW_add hP0 hP B bQ b1p, ec]
    ring
  have hsucc : linkMean P s r p h z a (n + 1) t.tree
      = Real.exp (-(z * lvl t.tree h)) * V := by
    have hlist : linkBelow h (n + 1) = B ++ linkDeeper h n := by
      have e1 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
      have e2 : 2 ^ h ≤ 2 ^ (h + n) := Nat.pow_le_pow_right (by omega) (by omega)
      have e3 : 2 ^ (h + n + 1) = 2 ^ (h + n) + 2 ^ (h + n) := by rw [pow_succ]; omega
      have e4 : 0 < 2 ^ h := by positivity
      rw [linkBelow, linkDeeper, hB, e1, List.range'_append_1, ← add_assoc]
      congr 1
      omega
    rw [linkMean, hlist, visitsW_append, link_back B hBlt, hV]
    have inner : ∀ R : ℕ → TCell G, (∀ i ∉ B, R i = t.tree i) →
        visitsW (lastBitBack h) P s r p (linkDeeper h n) (linkPhi h z a (n + 1)) R
          = Real.exp (-(z * lvl t.tree h)) * (F 0 R * F 1 R) := by
      intro R hR
      have hblank : ∀ i, 2 ^ (h + 1) ≤ i → R i = blank := fun i hi => by
        have : 2 ^ h ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [hR i fun hc => absurd (hBlt i hc) (by omega), TState.tree,
          dite_eq_right (by omega)]
      have hlvl : ∀ T : ℕ → TCell G, (∀ u < 2 ^ h, T u = t.tree u) → lvl T h = lvl t.tree h :=
        fun T e => depthCount_congr e
      have hdeep : ∀ T : ℕ → TCell G, (∀ i ∉ linkDeeper h n, T i = R i) →
          linkPhi h z a (n + 1) T = Real.exp (-(z * lvl t.tree h))
            * ((if 0 < ((R 1).kids : ℕ) then linkPhi h z a n (subtree 2 T) else 1)
              * (if 1 < ((R 1).kids : ℕ) then linkPhi h z a n (subtree 3 T) else 1)) := by
        intro T hT
        have low : ∀ u < 2 ^ (h + 1), T u = R u := fun u hu => hT u fun hc => by
          rw [linkDeeper, List.mem_range'_1] at hc
          omega
        have h4 : 2 ≤ 2 ^ (h + 1) := by
          simpa using Nat.pow_le_pow_right (n := 2) (i := 1) (j := h + 1) (by omega) (by omega)
        have hpow : 2 ^ h < 2 ^ (h + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [linkPhi_succ, low 1 (by omega), hlvl T fun u hu => ?_]
        rw [low u (by omega), hR u fun hc => ?_]
        rw [hB, List.mem_range'_1] at hc
        omega
      rw [visitsW_congr _ R hdeep, visitsW_factor _ (fun _ _ _ _ => rfl)]
      congr 1
      have hp : ∀ c < 2, c < ((R 1).kids : ℕ) → Present R (2 + c) := fun c hc hk => by
        rw [show 2 + c = 2 * 1 + c by omega, present_child R le_rfl hc]
        exact ⟨present_one R, hk⟩
      have hg' : ∀ c : Fin 2, g (childState h R c)
          = visitsW (lastBitBack h) P s r p (linkBelow h n) (linkPhi h z a n) (subtree (2 + (c : ℕ)) R) := by
        intro c
        rw [hg]
        dsimp only
        rw [link_childState h1 R hblank, linkMean]
      have hk := (R 1).kids.isLt
      obtain hk0 | hk1 | hk2 : ((R 1).kids : ℕ) = 0 ∨ ((R 1).kids : ℕ) = 1
        ∨ ((R 1).kids : ℕ) = 2 := by omega
      · simp [hF, hk0, visitsW_const hP]
      · simp only [hF, hk1, Fin.val_zero, Fin.val_one, zero_lt_one, lt_irrefl, ite_true,
          ite_false, mul_one, hg', add_zero]
        exact link_one_branch hP0 hP h1 n (isBdd_linkPhi hz ha n) R (hp 0 (by omega) (by omega))
      · simp only [hF, hk2, Fin.val_zero, Fin.val_one, zero_lt_two, one_lt_two, ite_true, hg',
          add_zero]
        exact link_two_branches hP0 hP h1 n (isBdd_linkPhi hz ha n) (isBdd_linkPhi hz ha n) R
          (hp 0 (by omega) (by omega)) (hp 1 (by omega) (by omega))
    rw [visitsW_congr B t.tree inner, visitsW_factor _ (fun _ _ _ _ => rfl)]
  rw [stepZ, hmean, hsucc, link_frontier h1]
  ring

lemma link_iterate (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) (h1 : 1 ≤ h) (hz : 0 ≤ z)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (stepZ (h := h) P s r p z)^[n] (fun _ => a) = fun u => 1 - linkMean P s r p h z a n u.tree := by
  induction n with
  | zero =>
    funext t
    have e : linkBelow h 0 = [] := by simp [linkBelow]
    simp [linkMean, e, visitsW, linkPhi, link_lvl_zero]
  | succ n ih =>
    funext t
    rw [Function.iterate_succ_apply', ih]
    exact link_step hP0 hP h1 hz ha n t

/-! ### The root -/

theorem LinkStatePiece_holds : LinkStatePiece := by
  intro G _ _ P δ hP h h1 s r p z a _ _ _ hz ha n
  obtain ⟨hP0, hP, -⟩ := hP
  rw [link_iterate hP0 hP h1 hz ha, nuZero, rootMean, treeMean]
  congr 1
  funext o _
  congr 1
  funext b k
  have h2 : 2 ≤ 2 ^ h := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) h1
  have hle : 2 ^ h ≤ 2 ^ (h + n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlist : List.range' 2 (2 ^ (h + n) - 2) = List.range' 2 (2 ^ h - 2) ++ linkBelow h n := by
    have e := List.range'_append_1 (s := 2) (m := 2 ^ h - 2) (n := 2 ^ (h + n) - 2 ^ h)
    rw [Nat.add_sub_cancel' h2] at e
    rw [linkBelow, e]
    congr 1
    omega
  have hlow : ∀ m ∈ List.range' 2 (2 ^ h - 2), m < 2 ^ h := fun m hm => by
    rw [List.mem_range'_1] at hm
    omega
  rw [visitsBack_eq, visits_eq, hlist, visitsW_append,
    link_back _ fun m hm => (hlow m hm).trans_le (Nat.pow_le_pow_right (by omega) (by omega))]
  refine visitsW_congr _ _ fun T hT => ?_
  have htree : TState.tree (G := G) (h := h) (fun i => T i) = T := by
    funext i
    unfold TState.tree
    split_ifs with hi
    · rfl
    · rw [hT i fun hc => hi (hlow i hc), Function.update_of_ne (by omega)]
  change 1 - linkMean P s r p h z a n (TState.tree (h := h) fun i => T i)
    = visitsW (lastBitBack h) P s r p (linkBelow h n) (fun u => 1 - linkPhi h z a n u) T
  rw [htree, link_compl hP0 hP _ (isBdd_linkPhi hz ha n), linkMean]

end StageB
end ArwLongrange
