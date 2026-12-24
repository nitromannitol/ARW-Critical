/-
The mean of a function of finitely many independent marks of one law: the marks of the numbers
below `K`, as a weighted sum over `Fin K → M`. No measure theory.
-/
import LongRange.Tree.Visits

namespace ArwLongrange.Ident

open ArwLongrange ArwLongrange.TreeVisits

/-! ## The mean over finitely many independent marks -/

section Mean

variable {M : Type} {w : M → ℝ} {d : M} {K : ℕ}

/-- A probability on a type. -/
def IsLaw {α : Type*} (w : α → ℝ) : Prop := (∀ a, 0 ≤ w a) ∧ HasSum w 1

/-- The marks of the numbers below `K`, and `d` at all other numbers. -/
def pad (d : M) (ω : Fin K → M) : ℕ → M := fun i => if h : i < K then ω ⟨i, h⟩ else d

/-- The mean of `g` when the numbers below `K` have independent marks of law `w`. -/
noncomputable def pmean (w : M → ℝ) (d : M) (K : ℕ) (g : (ℕ → M) → ℝ) : ℝ :=
  ∑' ω : Fin K → M, (∏ i, w (ω i)) * g (pad d ω)

lemma isLaw_pi (hw : IsLaw w) : ∀ K : ℕ, IsLaw fun ω : Fin K → M => ∏ i, w (ω i) := by
  intro K
  refine ⟨fun ω => Finset.prod_nonneg fun i _ => hw.1 _, ?_⟩
  induction K with
  | zero =>
    have e : (fun ω : Fin 0 → M => ∏ i, w (ω i)) = fun _ => 1 := by
      funext ω
      exact Fin.prod_univ_zero _
    rw [e]
    exact hasSum_unique _
  | succ K ih =>
    have h0 : ∀ ω : Fin K → M, 0 ≤ ∏ i, w (ω i) := fun ω => Finset.prod_nonneg fun i _ => hw.1 _
    have hs : Summable fun q : M × (Fin K → M) => w q.1 * ∏ i, w (q.2 i) :=
      Summable.mul_of_nonneg (f := w) (g := fun ω : Fin K → M => ∏ i, w (ω i)) hw.2.summable
        ih.summable hw.1 h0
    have h : HasSum (fun q : M × (Fin K → M) => w q.1 * ∏ i, w (q.2 i)) 1 := by
      have e : (∑' q : M × (Fin K → M), w q.1 * ∏ i, w (q.2 i)) = 1 := by
        rw [hs.tsum_prod' fun a => hs.prod_factor a]
        dsimp only
        simp only [tsum_mul_left, ih.tsum_eq, mul_one, hw.2.tsum_eq]
      exact e ▸ hs.hasSum
    refine (Fin.snocEquiv fun _ : Fin (K + 1) => M).hasSum_iff.1 (h.congr_fun fun q => ?_)
    simp [Fin.snocEquiv, Fin.prod_univ_castSucc, mul_comm]

lemma summable_pmean (hw : IsLaw w) {g : (ℕ → M) → ℝ} (hg : IsBdd g) :
    Summable fun ω : Fin K → M => (∏ i, w (ω i)) * g (pad d ω) := by
  obtain ⟨B, hB⟩ := hg
  refine Summable.of_norm_bounded ((isLaw_pi hw K).2.summable.mul_right B) fun ω => ?_
  rw [norm_mul, Real.norm_of_nonneg ((isLaw_pi hw K).1 ω)]
  exact mul_le_mul_of_nonneg_left (hB _) ((isLaw_pi hw K).1 ω)

lemma pmean_const (hw : IsLaw w) (c : ℝ) : pmean w d K (fun _ => c) = c := by
  rw [pmean, tsum_mul_right, (isLaw_pi hw K).2.tsum_eq, one_mul]

lemma pmean_mono (hw : IsLaw w) {g g' : (ℕ → M) → ℝ} (hg : IsBdd g) (hg' : IsBdd g')
    (h : ∀ ω, g ω ≤ g' ω) : pmean w d K g ≤ pmean w d K g' :=
  (summable_pmean hw hg).tsum_le_tsum
    (fun ω => mul_le_mul_of_nonneg_left (h _) ((isLaw_pi hw K).1 ω)) (summable_pmean hw hg')

lemma pmean_sum (hw : IsLaw w) {ι : Type*} (S : Finset ι) {g : ι → (ℕ → M) → ℝ}
    (hg : ∀ v ∈ S, IsBdd (g v)) :
    pmean w d K (fun ω => ∑ v ∈ S, g v ω) = ∑ v ∈ S, pmean w d K (g v) := by
  simp only [pmean, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun v hv => summable_pmean hw (hg v hv)

lemma pmean_const_mul (c : ℝ) (g : (ℕ → M) → ℝ) :
    pmean w d K (fun ω => c * g ω) = c * pmean w d K g := by
  simp only [pmean, mul_left_comm _ c]
  exact tsum_mul_left

private lemma tsum_mix {Ω : Type*} {W g : Ω → ℝ} (hW : IsLaw W) (e : Equiv.Perm (Ω × Ω))
    (wt : ∀ q, W (e q).1 * W (e q).2 = W q.1 * W q.2) (hg : IsBdd g) :
    ∑' a, W a * g a = ∑' a, W a * ∑' b, W b * g (e (a, b)).1 := by
  obtain ⟨B, hB⟩ := hg
  have hs : Summable fun q : Ω × Ω => W q.1 * g q.1 * W q.2 := by
    refine Summable.of_norm_bounded
      ((hW.2.summable.mul_of_nonneg hW.2.summable hW.1 hW.1).mul_right B) fun q => ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hW.1 q.1), Real.norm_of_nonneg (hW.1 q.2),
      mul_right_comm]
    exact mul_le_mul_of_nonneg_left (hB _) (mul_nonneg (hW.1 _) (hW.1 _))
  have he : ∀ q, W (e q).1 * g (e q).1 * W (e q).2 = W q.1 * (W q.2 * g (e q).1) := fun q => by
    rw [mul_right_comm, wt, mul_assoc]
  have hes : Summable fun q : Ω × Ω => W q.1 * (W q.2 * g (e q).1) :=
    (e.summable_iff.2 hs).congr he
  have h1 : (∑' q : Ω × Ω, W q.1 * g q.1 * W q.2) = ∑' a, W a * g a := by
    rw [hs.tsum_prod' fun a => hs.prod_factor a]
    refine tsum_congr fun a => ?_
    dsimp only
    rw [tsum_mul_left, hW.2.tsum_eq, mul_one]
  have h2 : (∑' q : Ω × Ω, W q.1 * (W q.2 * g (e q).1))
      = ∑' a, W a * ∑' b, W b * g (e (a, b)).1 := by
    rw [hes.tsum_prod' fun a => hes.prod_factor a]
    refine tsum_congr fun a => ?_
    dsimp only
    rw [tsum_mul_left]
  rw [← h1, ← h2, ← e.tsum_eq fun q : Ω × Ω => W q.1 * g q.1 * W q.2]
  exact tsum_congr he

/-- **Redrawing some marks.** `mix i a b` takes some parts of the mark of `i` from `b` and the
others from `a`. The mean does not change if these parts are drawn again and averaged alone. -/
lemma pmean_mix (hw : IsLaw w) (mix : ℕ → M → M → M) (self : ∀ i a, mix i a a = a)
    (inv : ∀ i a b, mix i (mix i a b) (mix i b a) = a)
    (wt : ∀ i a b, w (mix i a b) * w (mix i b a) = w a * w b) {g : (ℕ → M) → ℝ} (hg : IsBdd g) :
    pmean w d K g
      = pmean w d K fun a => pmean w d K fun b => g fun i => mix i (a i) (b i) := by
  obtain ⟨B, hB⟩ := hg
  let mx : (Fin K → M) → (Fin K → M) → Fin K → M := fun a b i => mix i (a i) (b i)
  have he : Function.Involutive fun q : (Fin K → M) × (Fin K → M) => (mx q.1 q.2, mx q.2 q.1) :=
    fun q => Prod.ext (funext fun i => inv i (q.1 i) (q.2 i))
      (funext fun i => inv i (q.2 i) (q.1 i))
  have hpad : ∀ a b : Fin K → M, (fun i => mix i (pad d a i) (pad d b i)) = pad d (mx a b) := by
    intro a b
    funext i
    unfold pad
    split_ifs
    · rfl
    · exact self i d
  unfold pmean
  simp only [hpad]
  refine tsum_mix (isLaw_pi hw K) (he.toPerm _) (fun q => ?_) ⟨B, fun ω => hB _⟩
  change (∏ i : Fin K, w (mix i (q.1 i) (q.2 i))) * (∏ i : Fin K, w (mix i (q.2 i) (q.1 i))) = _
  simp only [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => wt i (q.1 i) (q.2 i)

lemma pmean_succ (hw : IsLaw w) {g : (ℕ → M) → ℝ} (hg : IsBdd g) :
    pmean w d (K + 1) g = pmean w d K fun ω => ∑' μ, w μ * g (Function.update ω K μ) := by
  set e : (Fin K → M) × M ≃ (Fin (K + 1) → M) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (K + 1) => M) with he
  have eq : ∀ q : (Fin K → M) × M, (∏ i, w (e q i)) * g (pad d (e q))
      = (∏ i, w (q.1 i)) * (w q.2 * g (Function.update (pad d q.1) K q.2)) := by
    intro q
    have h1 : (∏ i, w (e q i)) = (∏ i, w (q.1 i)) * w q.2 := by
      simp [he, Fin.snocEquiv, Fin.prod_univ_castSucc]
    have h2 : pad d (e q) = Function.update (pad d q.1) K q.2 := by
      have eq' : e q = Fin.snoc q.1 q.2 := by
        funext i
        simp [he, Fin.snocEquiv]
      funext i
      rw [eq']
      rcases lt_trichotomy i K with hi | rfl | hi
      · rw [Function.update_of_ne hi.ne, pad, dite_eq_left (Nat.lt_succ_of_lt hi), pad,
          dite_eq_left hi]
        exact Fin.snoc_castSucc (α := fun _ => M) q.2 q.1 ⟨i, hi⟩
      · rw [Function.update_self, pad, dite_eq_left (Nat.lt_succ_self i)]
        exact Fin.snoc_last (α := fun _ => M) q.2 q.1
      · rw [Function.update_of_ne hi.ne', pad, dite_eq_right (by omega), pad,
          dite_eq_right (by omega)]
    rw [h1, h2, mul_assoc]
  have hs := (e.summable_iff.2 (summable_pmean (d := d) (K := K + 1) hw hg)).congr eq
  unfold pmean
  rw [← e.tsum_eq]
  rw [tsum_congr eq, hs.tsum_prod' fun a => hs.prod_factor a]
  refine tsum_congr fun a => ?_
  dsimp only
  exact tsum_mul_left

lemma pmean_eval (hw : IsLaw w) {f : M → ℝ} (hf : IsBdd f) {a : ℕ} (ha : a < K) :
    pmean w d K (fun ω => f (ω a)) = ∑' μ, w μ * f μ := by
  induction K with
  | zero => omega
  | succ K ih =>
    obtain ⟨B, hB⟩ := hf
    rw [pmean_succ hw ⟨B, fun ω => hB _⟩]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
    · simp only [Function.update_of_ne h.ne, tsum_mul_right, hw.2.tsum_eq, one_mul]
      exact ih h
    · simp only [Function.update_self]
      exact pmean_const hw _

/-- The mark of `a` may be drawn again and averaged alone. -/
lemma pmean_split (hw : IsLaw w) {a : ℕ} (ha : a < K) {g : (ℕ → M) → ℝ} (hg : IsBdd g) :
    pmean w d K g = pmean w d K fun ω => ∑' μ, w μ * g (Function.update ω a μ) := by
  obtain ⟨B, hB⟩ := hg
  rw [pmean_mix hw (fun i x y => if i = a then y else x) (fun i x => ite_self x)
    (fun i x y => by split_ifs <;> rfl) (fun i x y => by split_ifs <;> ring) ⟨B, hB⟩]
  congr 1
  funext ω
  have e : ∀ b : ℕ → M, (fun i => if i = a then b i else ω i) = Function.update ω a (b a) := by
    intro b
    funext i
    rw [Function.update_apply]
    split_ifs with h
    · rw [h]
    · rfl
  simp only [e]
  exact pmean_eval hw (f := fun μ => g (Function.update ω a μ)) ⟨B, fun μ => hB _⟩ ha

end Mean

end ArwLongrange.Ident
