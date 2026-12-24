/-
The tree from independent marks (lines 103-105 and 294 of the text): every vertex has its own
step, old bit, new bit and two retention bits, and the tree with lookback `h` is a function of
these marks. The means `depthMean` and `newDepthMean` are means over finitely many marks.
-/
import LongRange.StageBIdent
import LongRange.Ident.Mean

namespace ArwLongrange.Ident

open ArwLongrange ArwLongrange.TreeVisits

variable {G : Type}

/-! ## Marks and the tree -/

/-- The mark of a vertex: the step from its parent, the old bit, the new bit, and whether each of
its two jumps is retained. -/
structure TMark (G : Type) where
  step : G
  old : Bool
  new : Bool
  keep₁ : Bool
  keep₂ : Bool

/-- The mark of the numbers which are not drawn. -/
def blankMark [Zero G] : TMark G := ⟨0, false, false, false, false⟩

/-- The law of a mark. -/
noncomputable def markWt (P : G → ℝ) (s r p : ℝ) (μ : TMark G) : ℝ :=
  P μ.step * (bern r μ.old * bern s μ.new * bern p μ.keep₁ * bern p μ.keep₂)

/-- The number of retained jumps among the first `n`. -/
def kept (μ : TMark G) (n : ℕ) : Fin 3 :=
  ⟨(if 0 < n ∧ μ.keep₁ = true then 1 else 0) + (if 1 < n ∧ μ.keep₂ = true then 1 else 0),
    by split_ifs <;> omega⟩

private def markEquiv : TMark G ≃ G × Bool × Bool × Bool × Bool where
  toFun μ := (μ.step, μ.old, μ.new, μ.keep₁, μ.keep₂)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma bern_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : 0 ≤ bern q b := by
  cases b
  · exact sub_nonneg.2 hq.2
  · exact hq.1

private lemma sum_bern (q : ℝ) : ∑ b : Bool, bern q b = 1 := by
  simp [bern]

variable {P : G → ℝ} {s r p : ℝ}

lemma tsum_mark {f : TMark G → ℝ} (hs : Summable fun μ => markWt P s r p μ * f μ) :
    ∑' μ, markWt P s r p μ * f μ
      = ∑' x, P x * ∑ o : Bool, ∑ n : Bool, ∑ k₁ : Bool, ∑ k₂ : Bool,
          bern r o * bern s n * bern p k₁ * bern p k₂ * f ⟨x, o, n, k₁, k₂⟩ := by
  have hs' : Summable fun q => markWt P s r p (markEquiv.symm q) * f (markEquiv.symm q) :=
    markEquiv.symm.summable_iff.2 hs
  rw [← markEquiv.symm.tsum_eq]
  rw [hs'.tsum_prod' fun x => Summable.of_finite]
  refine tsum_congr fun x => ?_
  simp only [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum, markEquiv, markWt,
    Equiv.coe_fn_symm_mk, mul_assoc]

lemma isLaw_markWt (hP : IsLaw P) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : IsLaw (markWt P s r p) := by
  have h4 : ∀ b : Bool × Bool × Bool × Bool,
      0 ≤ bern r b.1 * bern s b.2.1 * bern p b.2.2.1 * bern p b.2.2.2 := fun b =>
    mul_nonneg (mul_nonneg (mul_nonneg (bern_nonneg hr _) (bern_nonneg hs _))
      (bern_nonneg hp _)) (bern_nonneg hp _)
  refine ⟨fun μ => mul_nonneg (hP.1 _) (h4 (μ.old, μ.new, μ.keep₁, μ.keep₂)), ?_⟩
  have hsum : Summable (markWt P s r p) := by
    refine markEquiv.symm.summable_iff.1 ?_
    exact hP.2.summable.mul_of_nonneg
      (Summable.of_finite (f := fun b : Bool × Bool × Bool × Bool =>
        bern r b.1 * bern s b.2.1 * bern p b.2.2.1 * bern p b.2.2.2)) hP.1 h4
  have h1 := tsum_mark (P := P) (s := s) (r := r) (p := p) (f := fun _ => 1)
    (by simpa only [mul_one] using hsum)
  have h2 : ∑ o : Bool, ∑ n : Bool, ∑ k₁ : Bool, ∑ k₂ : Bool,
      bern r o * bern s n * bern p k₁ * bern p k₂ = 1 := by
    simp only [← Finset.mul_sum, sum_bern, mul_one]
  simp only [mul_one, h2, hP.2.tsum_eq] at h1
  exact h1 ▸ hsum.hasSum

/-- The two retention bits give the binomial law. -/
lemma sum_kept (x : G) (o n : Bool) {m : ℕ} (hm : m ≤ 2) (F : Fin 3 → ℝ) :
    ∑ k₁ : Bool, ∑ k₂ : Bool, bern p k₁ * bern p k₂ * F (kept ⟨x, o, n, k₁, k₂⟩ m)
      = ∑ k : Fin 3, binw p m k * F k := by
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  all_goals
    simp [kept, bern, binw, Fin.sum_univ_three]
    try ring

/-- The four bits of a mark give the average of one visit which reads the bit `o`, or draws it. -/
lemma sum_mark_bits (x : G) (o : Option Bool) (F : Bool → Bool → Fin 3 → ℝ) :
    (∑ a : Bool, ∑ b : Bool, ∑ k₁ : Bool, ∑ k₂ : Bool,
        bern r a * bern s b * bern p k₁ * bern p k₂
          * F b o.isNone (kept ⟨x, a, b, k₁, k₂⟩ (1 + (o.getD a).toNat - b.toNat)))
      = oldSum r o fun a nw => emitSum s p a fun b k => F b nw k := by
  have inner : ∀ (a b : Bool) (m : ℕ), m ≤ 2 →
      (∑ k₁ : Bool, ∑ k₂ : Bool, bern r a * bern s b * bern p k₁ * bern p k₂
          * F b o.isNone (kept ⟨x, a, b, k₁, k₂⟩ m))
        = bern r a * (bern s b * ∑ k : Fin 3, binw p m k * F b o.isNone k) := by
    intro a b m hm
    rw [← sum_kept x a b hm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ => by ring
  have le : ∀ a b : Bool, 1 + a.toNat - b.toNat ≤ 2 := by decide
  simp only [inner _ _ _ (le _ _), ← Finset.mul_sum]
  cases o with
  | none =>
    simp only [Option.getD_none, Option.isNone_none, oldSum, emitSum, RCLike.ofReal_real_eq_id,
      id_eq, mul_assoc, ← Finset.mul_sum]
    rw [Fintype.sum_bool]
    rfl
  | some a =>
    simp only [Option.getD_some, Option.isNone_some, oldSum, emitSum, RCLike.ofReal_real_eq_id,
      id_eq]
    rw [← Finset.sum_mul, sum_bern, one_mul]
    simp only [mul_assoc, ← Finset.mul_sum]

variable [AddCommGroup G] [DecidableEq G]

/-- The tree with the root only. -/
def rootT (μ : TMark G) : ℕ → TCell G :=
  Function.update (fun _ => blank) 1
    ⟨0, μ.new, true, kept μ (1 + μ.old.toNat - μ.new.toNat)⟩

/-- The visit to vertex `m` with the mark `μ`, if the vertex is there. -/
def stepT (h : ℕ) (T : ℕ → TCell G) (m : ℕ) (μ : TMark G) : ℕ → TCell G :=
  if Present T m then
    let o := lastBitBack h T m (posOf T (m / 2) + μ.step)
    Function.update T m
      ⟨μ.step, μ.new, o.isNone, kept μ (1 + (o.getD μ.old).toNat - μ.new.toNat)⟩
  else T

/-- The tree with lookback `h` after the visits to the numbers below `n`. -/
def grow (h : ℕ) (ω : ℕ → TMark G) : ℕ → ℕ → TCell G
  | 0 => fun _ => blank
  | 1 => fun _ => blank
  | 2 => rootT (ω 1)
  | m + 3 => stepT h (grow h ω (m + 2)) (m + 2) (ω (m + 2))

variable {h : ℕ}

lemma grow_succ {m : ℕ} (hm : 2 ≤ m) (ω : ℕ → TMark G) :
    grow h ω (m + 1) = stepT h (grow h ω m) m (ω m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rfl

lemma grow_congr {ω ω' : ℕ → TMark G} : ∀ n, (∀ i < n, ω i = ω' i) → grow h ω n = grow h ω' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro e
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rfl
      · change rootT (ω 1) = rootT (ω' 1)
        rw [e 1 (by omega)]
    · rw [grow_succ hn, grow_succ hn, ih fun i hi => e i (by omega), e n (by omega)]

private lemma stepT_ne (T : ℕ → TCell G) {m i : ℕ} (μ : TMark G) (hi : i ≠ m) :
    stepT h T m μ i = T i := by
  unfold stepT
  split_ifs
  · exact Function.update_of_ne hi _ _
  · rfl

/-- A record does not change after its visit. -/
lemma grow_stable (ω : ℕ → TMark G) {i n n' : ℕ} (hi : i < n) (hn : n ≤ n') :
    grow h ω n' i = grow h ω n i := by
  induction n', hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih]
    rcases lt_or_ge k 2 with h2 | h2
    · interval_cases k
      · omega
      · obtain rfl : i = 0 := by omega
        rfl
    · rw [grow_succ h2, stepT_ne _ _ (by omega : i ≠ k)]

/-- Nothing is written at a number which has not been visited. -/
lemma grow_blank (ω : ℕ → TMark G) : ∀ n i, n ≤ i → 1 ≤ i → grow h ω n i = blank := by
  intro n
  induction n with
  | zero => intro i _ _; rfl
  | succ n ih =>
    intro i hi h1
    rcases lt_or_ge n 2 with h2 | h2
    · interval_cases n
      · rfl
      · change rootT (ω 1) i = blank
        exact Function.update_of_ne (by omega : i ≠ 1) _ _
    · rw [grow_succ h2, stepT_ne _ _ (by omega : i ≠ n), ih i (by omega) h1]

end ArwLongrange.Ident
