/-
The law of the tree built from independent marks is given by the nested means `visitsBack`; hence
`depthMean` and `newDepthMean` are means over finitely many marks.
-/
import LongRange.Ident.Marks

namespace ArwLongrange.Ident

open ArwLongrange ArwLongrange.TreeVisits

variable {G : Type} [AddCommGroup G] [DecidableEq G] {P : G → ℝ} {s r p : ℝ} {h : ℕ}

/-! ## The nested means are means over the marks -/

/-- The average of `g` over the tree with the root only. -/
noncomputable def rootAvg (s r p : ℝ) (g : (ℕ → TCell G) → ℝ) : ℝ :=
  oldSum r none fun a _ => emitSum s p a fun b k =>
    g (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)

private lemma visitsBack_snoc (m : ℕ) (g : (ℕ → TCell G) → ℝ) (l : List ℕ) :
    visitsBack P s r p h (l ++ [m]) g
      = visitsBack P s r p h l (visitBack P s r p h m g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, visitsBack, ih]

private lemma tsum_stepT (hW : IsLaw (markWt P s r p)) {g : (ℕ → TCell G) → ℝ}
    (hg : IsBdd g) (T : ℕ → TCell G) (m : ℕ) :
    ∑' μ, markWt P s r p μ * g (stepT h T m μ) = visitBack P s r p h m g T := by
  obtain ⟨B, hB⟩ := hg
  have hs : Summable fun μ => markWt P s r p μ * g (stepT h T m μ) := by
    refine Summable.of_norm_bounded (hW.2.summable.mul_right B) fun μ => ?_
    rw [norm_mul, Real.norm_of_nonneg (hW.1 μ)]
    exact mul_le_mul_of_nonneg_left (hB _) (hW.1 μ)
  unfold visitBack
  split_ifs with hp
  · rw [tsum_mark hs]
    refine tsum_congr fun x => ?_
    rw [RCLike.ofReal_real_eq_id, id_eq]
    congr 1
    simp only [stepT, ite_eq_left hp]
    exact sum_mark_bits x _ fun b nw k => g (Function.update T m ⟨x, b, nw, k⟩)
  · simp only [stepT, ite_eq_right hp, tsum_mul_right, hW.2.tsum_eq, one_mul]

/-- **The law of the tree with lookback `h`.** -/
theorem grow_law (hP : IsLaw P) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {K n : ℕ} (hn : 2 ≤ n) (hK : n ≤ K) {g : (ℕ → TCell G) → ℝ}
    (hg : IsBdd g) :
    pmean (markWt P s r p) blankMark K (fun ω => g (grow h ω n))
      = rootAvg s r p (visitsBack P s r p h (List.range' 2 (n - 2)) g) := by
  have hW := isLaw_markWt hP hs hr hp
  induction n, hn using Nat.le_induction generalizing g with
  | base =>
    obtain ⟨B, hB⟩ := hg
    change pmean (markWt P s r p) blankMark K (fun ω => g (rootT (ω 1))) = rootAvg s r p g
    have hs1 : Summable fun μ => markWt P s r p μ * g (rootT μ) := by
      refine Summable.of_norm_bounded (hW.2.summable.mul_right B) fun μ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hW.1 μ)]
      exact mul_le_mul_of_nonneg_left (hB _) (hW.1 μ)
    rw [pmean_eval hW (f := fun μ => g (rootT μ)) ⟨B, fun μ => hB _⟩ (by omega : 1 < K),
      tsum_mark hs1]
    have e : ∀ x : G, (∑ o : Bool, ∑ n : Bool, ∑ k₁ : Bool, ∑ k₂ : Bool,
        bern r o * bern s n * bern p k₁ * bern p k₂ * g (rootT ⟨x, o, n, k₁, k₂⟩))
          = rootAvg s r p g := fun x =>
      sum_mark_bits x none fun b _ k => g (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)
    simp only [e, tsum_mul_right, hP.2.tsum_eq, one_mul]
  | succ n hn ih =>
    obtain ⟨B, hB⟩ := hg
    have hg' : IsBdd (visitBack P s r p h n g) := by
      refine ⟨B, fun T => ?_⟩
      rw [← tsum_stepT hW ⟨B, hB⟩]
      refine (tsum_of_norm_bounded (hW.2.mul_right B) fun μ => ?_).trans_eq (one_mul B)
      rw [norm_mul, Real.norm_of_nonneg (hW.1 μ)]
      exact mul_le_mul_of_nonneg_left (hB _) (hW.1 μ)
    have e : List.range' 2 (n + 1 - 2) = List.range' 2 (n - 2) ++ [n] := by
      rw [show n + 1 - 2 = (n - 2) + 1 by omega, List.range'_1_concat,
        show 2 + (n - 2) = n by omega]
    rw [e, visitsBack_snoc, ← ih (by omega) hg',
      pmean_mix hW (fun i a b => if i = n then b else a) (fun i a => ite_self a)
        (fun i a b => by split_ifs <;> rfl) (fun i a b => by split_ifs <;> ring)
        (g := fun ω => g (grow h ω (n + 1))) ⟨B, fun ω => hB _⟩]
    congr 1
    funext a
    have step : ∀ b : ℕ → TMark G,
        grow h (fun i => if i = n then b i else a i) (n + 1) = stepT h (grow h a n) n (b n) := by
      intro b
      rw [grow_succ hn, grow_congr n (ω' := a) fun i hi => ite_eq_right (by omega), ite_eq_left rfl]
    simp only [step]
    rw [pmean_eval hW (f := fun μ => g (stepT h (grow h a n) n μ)) ⟨B, fun μ => hB _⟩
      (by omega : n < K), tsum_stepT hW ⟨B, hB⟩]

private lemma isBdd_card {α : Type*} (S : Finset ℕ) (Q : α → ℕ → Prop)
    [∀ a, DecidablePred (Q a)] : IsBdd fun a => (((S.filter (Q a)).card : ℕ) : ℝ) :=
  ⟨S.card, fun a => by
    rw [Real.norm_natCast]
    exact_mod_cast Finset.card_filter_le _ _⟩

lemma present_grow (ω : ℕ → TMark G) {i n n' : ℕ} (hi : i < n) (hn : n ≤ n') :
    Present (grow h ω n') i ↔ Present (grow h ω n) i :=
  present_congr fun u hu => grow_stable ω (by omega) hn

/-- The mean number of vertices at depth `m` is a mean over the marks. -/
theorem depthMean_eq (hP : IsLaw P) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {K m : ℕ} (hK : 2 ^ (m + 1) ≤ K) :
    depthMean P s r p h m = pmean (markWt P s r p) blankMark K fun ω =>
      (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Present (grow h ω K))).card : ℝ) := by
  have h2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
  have e : ∀ ω : ℕ → TMark G,
      (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Present (grow h ω K))
        = (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Present (grow h ω (2 ^ (m + 1)))) :=
    fun ω => Finset.filter_congr fun i hi =>
      present_grow ω (Finset.mem_Ico.1 hi).2 hK
  simp only [e]
  exact (grow_law hP hs hr hp h2 hK (g := fun T =>
    (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Present T)).card : ℝ))
    (isBdd_card _ _)).symm

/-- The mean number of new vertices at depth `m` is a mean over the marks. -/
theorem newDepthMean_eq (hP : IsLaw P) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) {K m : ℕ}
    (hK : 2 ^ (m + 1) ≤ K) :
    StageB.newDepthMean P s r p h m = pmean (markWt P s r p) blankMark K fun ω =>
      (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        fun i => Present (grow h ω K) i ∧ (grow h ω K i).new = true).card : ℝ) := by
  have h2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
  have e : ∀ ω : ℕ → TMark G,
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
          fun i => Present (grow h ω K) i ∧ (grow h ω K i).new = true)
        = (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
          fun i => Present (grow h ω (2 ^ (m + 1))) i ∧ (grow h ω (2 ^ (m + 1)) i).new = true := by
    intro ω
    refine Finset.filter_congr fun i hi => ?_
    have hi2 := (Finset.mem_Ico.1 hi).2
    rw [present_grow ω hi2 hK, grow_stable ω hi2 hK]
  simp only [e]
  exact (grow_law hP hs hr hp h2 hK (g := fun T =>
    (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
      fun i => Present T i ∧ (T i).new = true).card : ℝ)) (isBdd_card _ _)).symm

end ArwLongrange.Ident
