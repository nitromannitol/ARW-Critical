/-
Lines 107-112, first identity. With fresh visits `M ^ h = W ν` holds exactly; `h` applications of
`M` and one of `ν` differ from the fresh ones by a multiple of `δ`.
-/
import LongRange.Tree.Fresh

namespace ArwLongrange
namespace StageB
namespace RankPower

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s : ℝ} {r p : ℂ}

/-- `M` without looking back. -/
noncomputable def freshOp (P : G → ℝ) (s : ℝ) (r p : ℂ) (f : TState G h → ℂ) (t : TState G h) : ℂ :=
  freshVisits P s r p (List.range' (2 ^ h) (2 ^ h))
    (fun T => ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0) t.tree

/-- `ν` without looking back. -/
noncomputable def freshNu (P : G → ℝ) (s : ℝ) (r p : ℂ) (f : TState G h → ℂ) : ℂ :=
  rootAvg s r p fun b k => freshVisits P s r p (List.range' 2 (2 ^ h - 2))
    (fun T => f fun i => T i) (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)

omit [DecidableEq G] in
private lemma norm_kids {f : TState G h → ℂ} {B : ℝ} (hf : ∀ t, ‖f t‖ ≤ B) (T : ℕ → TCell G) :
    ‖∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0‖ ≤ 2 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun j _ => ?_).trans_eq
    (by simp))
  split_ifs
  exacts [hf _, by simpa using hB]

omit [DecidableEq G] in
private lemma freshOp_sub (hP : IsStepLaw P δ) (H : Small s r p) {g g' : TState G h → ℂ}
    {B B' : ℝ} (hg : ∀ t, ‖g t‖ ≤ B) (hg' : ∀ t, ‖g' t‖ ≤ B') (t : TState G h) :
    freshOp P s r p g t - freshOp P s r p g' t = freshOp P s r p (fun x => g x - g' x) t := by
  unfold freshOp
  have e : (fun T : ℕ → TCell G => ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then
        g (childState h T j) - g' (childState h T j) else 0)
      = fun T => (∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then g (childState h T j) else 0)
        - ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then g' (childState h T j) else 0 := by
    funext T
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [e, freshVisits_sub hP H _ (norm_kids hg) (norm_kids hg')]

/-- `M ^ h = W ν` up to `O(δ)`, from the identity for the fresh visits. -/
theorem of_fresh
    (hex : ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ →
      ∀ (s : ℝ) (r p : ℂ), Small s r p → ∀ h : ℕ, 1 ≤ h → ∀ (f : TState G h → ℂ) (B : ℝ),
        Bdd B f → ∀ t, (freshOp P s r p)^[h] f t = (frontier t : ℂ) * freshNu P s r p f) :
    RankPowerPiece := by
  intro h hh lam hlam
  set n := 2 ^ (h + 1) with hn
  set E : ℝ := n * n * (2 * 4320 ^ n) with hE
  set A : ℝ := 2 * 4320 ^ n with hA
  have hE0 : 0 ≤ E := by positivity
  have hA0 : 0 ≤ A := by positivity
  have h2h : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
  have hn2 : n = 2 ^ h + 2 ^ h := by rw [hn, pow_succ, mul_two]
  -- one application of `M` against the fresh one, `k` times
  have iter : ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Type) [AddCommGroup G] [DecidableEq G]
      (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → ∀ (s : ℝ) (r p : ℂ), Small s r p →
      (∀ (l : List ℕ), l.length ≤ n → (∀ m ∈ l, m ≤ n) → ∀ (g : (ℕ → TCell G) → ℂ) (B : ℝ),
        (∀ t, ‖g t‖ ≤ B) → ∀ t,
          ‖visits P s r p l g t - freshVisits P s r p l g t‖ ≤ E * δ * B) →
      ∀ (f : TState G h → ℂ) (B : ℝ), Bdd B f →
        Bdd (A ^ k * B) ((meanOp P s r p)^[k] f) ∧ Bdd (A ^ k * B) ((freshOp P s r p)^[k] f) ∧
        Bdd (D * δ * B) fun t => (meanOp P s r p)^[k] f t - (freshOp P s r p)^[k] f t := by
    have htl : (List.range' (2 ^ h) (2 ^ h)).length ≤ n := by
      rw [List.length_range']
      omega
    have htm : ∀ m ∈ List.range' (2 ^ h) (2 ^ h), m ≤ n := fun m hm => by
      rw [List.mem_range'_1] at hm
      omega
    have hpow : ∀ B : ℝ, 0 ≤ B →
        (4320 : ℝ) ^ (List.range' (2 ^ h) (2 ^ h)).length * B ≤ 4320 ^ n * B := fun B hB =>
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) htl) hB
    intro k
    induction k with
    | zero =>
      refine ⟨0, le_rfl, fun G _ _ P δ _ s r p _ _ f B hf => ?_⟩
      refine ⟨fun t => by simpa using hf t, fun t => by simpa using hf t, fun t => by simp⟩
    | succ k ih =>
      obtain ⟨D, hD, ih⟩ := ih
      refine ⟨2 * E * A ^ k + A * D, by positivity, fun G _ _ P δ hP s r p H hlen f B hf => ?_⟩
      have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
      have hδ : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
      obtain ⟨hM, hF, hMF⟩ := ih G P δ hP s r p H hlen f B hf
      simp only [Function.iterate_succ_apply']
      set g := (meanOp P s r p)^[k] f
      set g' := (freshOp P s r p)^[k] f
      have eA : A * (A ^ k * B) = 4320 ^ n * (2 * (A ^ k * B)) := by rw [hA]; ring
      refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
      · rw [pow_succ', mul_assoc, eA]
        exact (norm_visits hP H _ (norm_kids hM) _).trans
          (hpow _ (mul_nonneg zero_le_two (by positivity)))
      · rw [pow_succ', mul_assoc, eA]
        exact (norm_freshVisits hP H _ (norm_kids hF) _).trans
          (hpow _ (mul_nonneg zero_le_two (by positivity)))
      · have h1 : ‖meanOp P s r p g t - freshOp P s r p g t‖ ≤ E * δ * (2 * (A ^ k * B)) :=
          hlen _ htl htm _ _ (norm_kids hM) _
        have h2 : ‖freshOp P s r p g t - freshOp P s r p g' t‖ ≤ A * (D * δ * B) := by
          rw [freshOp_sub hP H hM hF]
          refine ((norm_freshVisits hP H _ (norm_kids hMF) _).trans
            (hpow _ (mul_nonneg zero_le_two (by positivity)))).trans_eq ?_
          rw [hA]
          ring
        refine (norm_sub_le_norm_sub_add_norm_sub _ (freshOp P s r p g t) _).trans
          ((add_le_add h1 h2).trans_eq ?_)
        ring
  obtain ⟨D, hD, iter⟩ := iter h
  refine ⟨1, 1, D + n * (4320 * E) + 1, one_pos, one_pos, by positivity,
    fun G _ _ P δ hP _ r p hrp f B hf t => ?_⟩
  set s := sOf lam with hs
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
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
  have hnu : ‖nu P s r p f - freshNu P s r p f‖ ≤ 4320 * (E * δ * B) := by
    have hl : (List.range' 2 (2 ^ h - 2)).length ≤ n := by
      rw [List.length_range']
      omega
    have hm : ∀ m ∈ List.range' 2 (2 ^ h - 2), m ≤ n := fun m hm => by
      rw [List.mem_range'_1] at hm
      omega
    have := fun b k => hlen _ hl hm (fun T => f fun i => T i) B (fun _ => hf _)
      (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)
    have e : nu P s r p f - freshNu P s r p f = rootAvg s r p fun b k =>
        visits P s r p (List.range' 2 (2 ^ h - 2)) (fun T => f fun i => T i)
            (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)
          - freshVisits P s r p (List.range' 2 (2 ^ h - 2)) (fun T => f fun i => T i)
            (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩) :=
      (cellVal_sub s r p none
        (fun c : TCell G => visits P s r p (List.range' 2 (2 ^ h - 2)) (fun T => f fun i => T i)
          (Function.update (fun _ => blank) 1 ⟨0, c.bit, true, c.kids⟩))
        (fun c => freshVisits P s r p (List.range' 2 (2 ^ h - 2)) (fun T => f fun i => T i)
          (Function.update (fun _ => blank) 1 ⟨0, c.bit, true, c.kids⟩)) (0 : G)).symm
    rw [e]
    exact norm_rootAvg H this
  have hW : ‖(Wfun t : ℂ)‖ ≤ (n : ℝ) := by
    have h1 : frontier t ≤ n := by
      refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans ?_
      · have := (t.tree i).kids.isLt
        split_ifs <;> omega
      · rw [Nat.card_Ico, smul_eq_mul, hn, pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [Wfun, RCLike.norm_natCast]
    exact_mod_cast h1
  have h1 : ‖(meanOp P s r p)^[h] f t - (freshOp P s r p)^[h] f t‖ ≤ D * δ * B :=
    (iter G P δ hP s r p H hlen f B hf).2.2 t
  rw [hex G P δ hP s r p H h hh f B hf t] at h1
  have e : (meanOp P s r p)^[h] f t - Wfun t * nu P s r p f
      = ((meanOp P s r p)^[h] f t - (frontier t : ℂ) * freshNu P s r p f)
        - Wfun t * (nu P s r p f - freshNu P s r p f) := by
    rw [Wfun]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h2 : ‖Wfun t * (nu P s r p f - freshNu P s r p f)‖ ≤ (n : ℝ) * (4320 * (E * δ * B)) := by
    rw [norm_mul]
    exact mul_le_mul hW hnu (norm_nonneg _) (Nat.cast_nonneg _)
  refine (add_le_add h1 h2).trans ?_
  have : 0 ≤ δ * B := mul_nonneg hδ hB
  linear_combination this

end RankPower
end StageB
end ArwLongrange
