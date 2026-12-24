/-
Line 110: up to a multiple of `δ`, `ν (M f) = b ν f`, `M W = b W` and `ν W = b ^ h`. Without
looking back the three are identities, since the tree of visits is then a branching tree with `b`
children in the mean.
-/
import LongRange.Tree.RankMeanCore

namespace ArwLongrange
namespace StageB

open RankMean

variable {G : Type} [AddCommGroup G] [DecidableEq G] {𝕜 : Type} [RCLike 𝕜] {h : ℕ}
variable {P : G → ℝ} {δ s : ℝ} {r p : 𝕜}

omit [DecidableEq G] in
lemma norm_Wfun (t : TState G h) : ‖(Wfun t : 𝕜)‖ ≤ (2 : ℝ) ^ (h + 1) := by
  have h1 : frontier t ≤ 2 ^ (h + 1) := by
    refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans ?_
    · have := (t.tree i).kids.isLt
      split_ifs <;> omega
    · rw [Nat.card_Ico, smul_eq_mul, pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [Wfun, RCLike.norm_natCast]
  exact_mod_cast h1

omit [DecidableEq G] in
/-- The mean number at depth `h` without looking back. -/
lemma fresh_frontier (hP : IsStepLaw P δ) (H : Small s r p) (hh : 1 ≤ h) :
    freshNu P s r p (Wfun (G := G) (h := h)) = (p * (1 - (s : 𝕜) + r)) ^ h := by
  induction h, hh using Nat.le_induction with
  | base =>
    rw [pow_one, ← rootAvg_kids]
    refine congrArg _ (funext₂ fun b k => ?_)
    have : frontier (h := 1) (fun i => rootState (G := G) b k i) = k := by
      rw [frontier, show Finset.Ico (2 ^ (1 - 1)) (2 ^ 1) = {1} from rfl, Finset.sum_singleton,
        ite_eq_left (present_one _)]
      simp [TState.tree, rootState]
    exact congrArg (Nat.cast : ℕ → 𝕜) this
  | succ h hh ih =>
    have e : (fun T : ℕ → TCell G => Wfun (𝕜 := 𝕜) (h := h + 1) fun i => T i)
        = fun T => ∑ j : Fin 2,
            if (j : ℕ) < ((T 1).kids : ℕ) then Wfun (childState h T j) else 0 := by
      funext T
      have h1 : frontier (h := h + 1) (fun i => T i)
          = ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then frontier (childState h T j) else 0 := by
        rw [← level_children T h hh, frontier, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := (Finset.mem_Ico.1 hm).2
        have htree : ∀ a ≤ m, TState.tree (h := h + 1) (fun i => T i) a = T a := fun a ha => by
          rw [TState.tree, dite_eq_left (ha.trans_lt hm')]
        have := present_congr (t := TState.tree (h := h + 1) fun i => T i) (t' := T) (n := m)
          fun a ha => htree a ha.le
        simp only [this, htree m le_rfl]
      simp only [Wfun, h1, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    have hW : Bdd ((2 : ℝ) ^ (h + 1)) (Wfun (𝕜 := 𝕜) (G := G) (h := h)) := fun t =>
      norm_Wfun t
    rw [pow_succ', ← ih, ← fresh_root hP H hh _ hW, freshNu, e]

/-! ## The mean operator -/

omit [DecidableEq G] in
/-- `M` without looking back is `b` times `W` on `W`. -/
private lemma fresh_column (hP : IsStepLaw P δ) (H : Small s r p) (hh : 1 ≤ h)
    (t : TState G h) :
    freshVisits P s r p (List.range' (2 ^ h) (2 ^ h))
        (fun T => ∑ j : Fin 2,
          if (j : ℕ) < ((T 1).kids : ℕ) then Wfun (childState h T j) else 0) t.tree
      = p * (1 - (s : 𝕜) + r) * Wfun t := by
  set g : ℕ → (ℕ → TCell G) → 𝕜 := fun m T => if Present T m then ((T m).kids : ℕ) else 0
  have e : (fun T : ℕ → TCell G => ∑ j : Fin 2,
        if (j : ℕ) < ((T 1).kids : ℕ) then Wfun (𝕜 := 𝕜) (childState h T j) else 0)
      = fun T => ∑ m ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)), g m T := by
    funext T
    have := congrArg (Nat.cast : ℕ → 𝕜) (level_children T h hh)
    simpa only [Wfun, g, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using this.symm
  have hg : ∀ m T, ‖g m T‖ ≤ 2 := by
    intro m T
    simp only [g]
    split_ifs
    · rw [RCLike.norm_natCast]
      exact_mod_cast Nat.le_of_lt_succ (T m).kids.isLt
    · simp
  have h1 : ∀ m ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)),
      freshVisits P s r p (List.range' (2 ^ h) (2 ^ h)) (g m) t.tree
        = p * (1 - (s : 𝕜) + r) * ((if Present t.tree m then 1 else 0 : ℕ) : 𝕜) := by
    intro m hm
    rw [Finset.mem_Ico, pow_succ, mul_two] at hm
    have hanc : ∀ k, m / 2 ^ (k + 1) < 2 ^ h := fun k => by
      refine Nat.div_lt_of_lt_mul ?_
      have := Nat.mul_le_mul_right (2 ^ h)
        (show 2 ≤ 2 ^ (k + 1) from Nat.one_lt_two_pow (Nat.succ_ne_zero k))
      omega
    have hfil : (List.range' (2 ^ h) (2 ^ h)).filter (fun n => n = m) = [m] := by
      rw [List.filter_eq, List.count_eq_one_of_mem List.nodup_range' (List.mem_range'_1.2 hm)]
      rfl
    rw [freshVisits_filter hP (fun n => n = m), hfil]
    · simp only [freshVisits, freshVisit]
      split_ifs with hpm
      · rw [Nat.cast_one, mul_one, ← rootAvg_kids]
        refine freshMean_of_new hP fun x b k => ?_
        have : Present (Function.update t.tree m ⟨x, b, true, k⟩) m :=
          (present_update _ fun i => ((hanc i).trans_le hm.1).ne).2 hpm
        simp only [g, ite_eq_left this, Function.update_self]
      · rw [Nat.cast_zero, mul_zero]
        exact ite_eq_right hpm
    · intro n hn hne T c
      have hn1 := (List.mem_range'_1.1 hn).1
      have : Present (Function.update T n c) m ↔ Present T m :=
        present_update _ fun i => ((hanc i).trans_le hn1).ne
      simp only [g, this, Function.update_of_ne (Ne.symm hne)]
    · rintro n _ rfl k hk
      exact absurd (List.mem_range'_1.1 hk).1 (not_le.2 (hanc k))
  rw [e, freshVisits_sum hP H _ _ hg]
  dsimp only
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Nat.cast_sum, count_level _ h hh]
  rfl

theorem RankMeanPiece_holds : RankMeanPiece := by
  intro h hh lam hlam
  set n := 2 ^ (h + 1) with hn
  set E : ℝ := n * n * (2 * 4320 ^ n) with hE
  set C : ℝ := 4320 * E * (4320 ^ n * 2) + 4320 * (4320 ^ n * (E * 2)) + 6 * (4320 * E)
    + E * (2 * n) + 4320 * (E * n) with hC
  have hE0 : 0 < E := by
    have : (0 : ℝ) < n := by exact_mod_cast Nat.two_pow_pos (h + 1)
    positivity
  have hC0 : 0 < C := by positivity
  refine ⟨1, 1, C, one_pos, one_pos, hC0, fun G _ _ P δ hP _ r p hrp => ?_⟩
  set s := sOf lam with hs
  have hδ : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have H : Small s r p := by
    obtain ⟨h1, x, hx, h2⟩ := hrp
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hs, sOf]
      exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    refine ⟨hs01, ?_, ?_⟩
    · have h3 : ‖(s : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hs01.1]
        exact hs01.2
      have := norm_le_norm_add_norm_sub' r (s : ℂ)
      linarith
    · have h3 : ‖(x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1])]
        exact hx.2
      have := norm_le_norm_add_norm_sub' p (x : ℂ)
      linarith
  have hb : bOf lam r p = p * (1 - (RCLike.ofReal s : ℂ) + r) := by
    simp only [bOf, uOf, ← hs, RCLike.ofReal_sub, RCLike.ofReal_one]
  have hb6 : ‖bOf lam r p‖ ≤ 6 := by
    have h1 : ‖1 - (RCLike.ofReal s : ℂ) + r‖ ≤ 3 := by
      have h2 : ‖1 - (RCLike.ofReal s : ℂ)‖ ≤ 1 := by
        rw [← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal,
          abs_of_nonneg (by linarith [H.1.2])]
        linarith [H.1.1]
      exact (norm_add_le _ _).trans (by linarith [H.2.1])
    rw [hb, norm_mul]
    exact (mul_le_mul H.2.2 h1 (norm_nonneg _) zero_le_two).trans_eq (by norm_num)
  have hlen : ∀ l : List ℕ, l.length ≤ n → (∀ m ∈ l, m ≤ n) →
      ∀ (g : (ℕ → TCell G) → ℂ) (B : ℝ), (∀ t, ‖g t‖ ≤ B) → ∀ t,
        ‖visits P s r p l g t - freshVisits P s r p l g t‖ ≤ E * δ * B := by
    intro l hl hm g B hg t
    have hB : 0 ≤ B := (norm_nonneg _).trans (hg t)
    refine (visits_sub_fresh hP H n l hm hg t).trans ?_
    calc (l.length : ℝ) * n * δ * (2 * (4320 ^ l.length * B))
        ≤ n * n * δ * (2 * (4320 ^ n * B)) := by
          gcongr
          norm_num
      _ = E * δ * B := by rw [hE]; ring
  have hpow : ∀ l : List ℕ, l.length ≤ n → ∀ B : ℝ, 0 ≤ B →
      (4320 : ℝ) ^ l.length * B ≤ 4320 ^ n * B := fun l hl B hB =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hB
  have hrange : ∀ a k : ℕ, k ≤ n → a + k ≤ n →
      (List.range' a k).length ≤ n ∧ ∀ m ∈ List.range' a k, m ≤ n := fun a k hk hak =>
    ⟨by simpa using hk, fun m hm => by rw [List.mem_range'_1] at hm; omega⟩
  have h2h : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
  have hn2 : n = 2 ^ h + 2 ^ h := by rw [hn, pow_succ, mul_two]
  have hlow := hrange 2 (2 ^ h - 2) (by omega) (by omega)
  have htop := hrange (2 ^ h) (2 ^ h) (by omega) (by omega)
  -- `ν` against `ν` without looking back
  have hnu : ∀ (f : TState G h → ℂ) (B : ℝ), Bdd B f →
      ‖nu P s r p f - freshNu P s r p f‖ ≤ 4320 * (E * δ * B) := by
    intro f B hf
    have := fun b k => hlen _ hlow.1 hlow.2 (fun T => f fun i => T i) B (fun _ => hf _)
      (rootState b k)
    have e : nu P s r p f - freshNu P s r p f = rootAvg s r p fun b k =>
        visits P s r p (List.range' 2 (2 ^ h - 2)) (fun T => f fun i => T i) (rootState b k)
          - freshVisits P s r p (List.range' 2 (2 ^ h - 2)) (fun T => f fun i => T i)
            (rootState b k) :=
      (cellVal_sub s r p none (fun c : TCell G => visits P s r p (List.range' 2 (2 ^ h - 2))
        (fun T => f fun i => T i) (rootState c.bit c.kids)) (fun c => freshVisits P s r p
        (List.range' 2 (2 ^ h - 2)) (fun T => f fun i => T i) (rootState c.bit c.kids)) (0 : G)).symm
    rw [e]
    exact norm_rootAvg H this
  refine ⟨fun f B hf => ?_, fun t => ?_, ?_⟩
  · have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
    set g : (ℕ → TCell G) → ℂ := fun T =>
      ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0 with hg
    have hgB : ∀ T, ‖g T‖ ≤ 2 * B := by
      intro T
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun j _ => ?_).trans_eq
        (by simp))
      split_ifs
      exacts [hf _, by simpa using hB]
    set F : TState G h → ℂ := fun t =>
      freshVisits P s r p (List.range' (2 ^ h) (2 ^ h)) g t.tree with hF
    have hMB : Bdd (4320 ^ n * (2 * B)) (meanOp P s r p f) := fun t =>
      (norm_visits hP H _ hgB _).trans (hpow _ htop.1 _ (by positivity))
    have hFB : Bdd (4320 ^ n * (2 * B)) F := fun t =>
      (norm_freshVisits hP H _ hgB _).trans (hpow _ htop.1 _ (by positivity))
    have hMF : ∀ t, ‖meanOp P s r p f t - F t‖ ≤ E * δ * (2 * B) := fun t =>
      hlen _ htop.1 htop.2 g _ hgB _
    have h2 : ‖freshNu P s r p (meanOp P s r p f) - freshNu P s r p F‖
        ≤ 4320 * (4320 ^ n * (E * δ * (2 * B))) := by
      have hd := fun b k => show ‖freshVisits P s r p (List.range' 2 (2 ^ h - 2))
            (fun T => meanOp P s r p f (fun i => T i)) (rootState b k)
          - freshVisits P s r p (List.range' 2 (2 ^ h - 2)) (fun T => F fun i => T i)
            (rootState (G := G) b k)‖ ≤ 4320 ^ n * (E * δ * (2 * B)) by
        have hsub := freshVisits_sub hP H (List.range' 2 (2 ^ h - 2))
          (g := fun T => meanOp P s r p f fun i => T i) (g' := fun T => F fun i => T i)
          (fun _ => hMB _) (fun _ => hFB _)
        rw [← congrFun hsub]
        exact (norm_freshVisits hP H _ (fun _ => hMF _) _).trans
          (hpow _ hlow.1 _ (by positivity))
      have e : freshNu P s r p (meanOp P s r p f) - freshNu P s r p F = rootAvg s r p fun b k =>
          freshVisits P s r p (List.range' 2 (2 ^ h - 2))
              (fun T => meanOp P s r p f fun i => T i) (rootState b k)
            - freshVisits P s r p (List.range' 2 (2 ^ h - 2)) (fun T => F fun i => T i)
              (rootState b k) :=
        (cellVal_sub s r p none (fun c : TCell G => freshVisits P s r p
          (List.range' 2 (2 ^ h - 2)) (fun T => meanOp P s r p f fun i => T i)
          (rootState c.bit c.kids)) (fun c => freshVisits P s r p (List.range' 2 (2 ^ h - 2))
          (fun T => F fun i => T i) (rootState c.bit c.kids)) (0 : G)).symm
      rw [e]
      exact norm_rootAvg H hd
    have h3 : freshNu P s r p F = bOf lam r p * freshNu P s r p f := by
      have hl : List.range' 2 (2 ^ (h + 1) - 2)
          = List.range' 2 (2 ^ h - 2) ++ List.range' (2 ^ h) (2 ^ h) := by
        have := List.range'_append_1 (s := 2) (m := 2 ^ h - 2) (n := 2 ^ h)
        rw [show 2 + (2 ^ h - 2) = 2 ^ h by omega] at this
        rw [this]
        congr 1
        omega
      rw [hb, ← fresh_root hP H hh f hf, freshNu, hl]
      refine congrArg _ (funext₂ fun b k => ?_)
      rw [freshVisits_append]
      refine freshVisits_congr _ _ fun T hT => ?_
      refine congrArg (freshVisits P s r p (List.range' (2 ^ h) (2 ^ h)) g)
        (funext (g := T) fun i => ?_)
      rw [TState.tree]
      split_ifs with hi
      · rfl
      have h1 : i ∉ List.range' 2 (2 ^ h - 2) := by
        rw [List.mem_range'_1]
        omega
      rw [hT i h1, rootState, Function.update_of_ne (by omega)]
    have hsum : nu P s r p (meanOp P s r p f) - bOf lam r p * nu P s r p f
        = (nu P s r p (meanOp P s r p f) - freshNu P s r p (meanOp P s r p f))
          + (freshNu P s r p (meanOp P s r p f) - freshNu P s r p F)
          - bOf lam r p * (nu P s r p f - freshNu P s r p f) := by
      rw [h3]
      ring
    have h4 : ‖bOf lam r p * (nu P s r p f - freshNu P s r p f)‖ ≤ 6 * (4320 * (E * δ * B)) := by
      rw [norm_mul]
      exact mul_le_mul hb6 (hnu f B hf) (norm_nonneg _) (by norm_num)
    rw [hsum]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (hnu _ _ hMB) h2)) h4).trans ?_)
    have : 0 ≤ (E * (2 * n) + 4320 * (E * n)) * (δ * B) := by positivity
    rw [hC]
    linear_combination this
  · have hW : Bdd (n : ℝ) (Wfun (𝕜 := ℂ) (G := G) (h := h)) := fun t => by
      simpa [hn] using norm_Wfun (𝕜 := ℂ) t
    have hgB : ∀ T : ℕ → TCell G, ‖∑ j : Fin 2,
        if (j : ℕ) < ((T 1).kids : ℕ) then Wfun (𝕜 := ℂ) (childState h T j) else 0‖
          ≤ 2 * (n : ℝ) := by
      intro T
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (n : ℝ) fun j _ => ?_).trans_eq
        (by simp))
      split_ifs
      exacts [hW _, by simp]
    rw [hb, ← fresh_column hP H hh t]
    refine (hlen _ htop.1 htop.2 _ _ hgB _).trans ?_
    have : 0 ≤ (C - E * (2 * n)) * δ := by
      refine mul_nonneg ?_ hδ
      have : 0 ≤ 4320 * E * (4320 ^ n * 2) + 4320 * (4320 ^ n * (E * 2)) + 6 * (4320 * E)
          + 4320 * (E * n) := by positivity
      rw [hC]
      linarith
    linear_combination this
  · have hW : Bdd (n : ℝ) (Wfun (𝕜 := ℂ) (G := G) (h := h)) := fun t => by
      simpa [hn] using norm_Wfun (𝕜 := ℂ) t
    rw [hb, ← fresh_frontier hP H hh]
    refine (hnu _ _ hW).trans ?_
    have : 0 ≤ (C - 4320 * (E * n)) * δ := by
      refine mul_nonneg ?_ hδ
      have : 0 ≤ 4320 * E * (4320 ^ n * 2) + 4320 * (4320 ^ n * (E * 2)) + 6 * (4320 * E)
          + E * (2 * n) := by positivity
      rw [hC]
      linarith
    linear_combination this

end StageB
end ArwLongrange
