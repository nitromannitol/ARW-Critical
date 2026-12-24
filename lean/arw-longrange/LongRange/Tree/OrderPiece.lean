/-
Line 146 (the monotone map): at real parameters in `[0, 1]` the operators are positive and
`q ↦ M q - B(q, q)` is monotone from `[0, 1]` to `[0, 1]`. Positivity and linearity of the visits
give monotonicity; the rest is a statement about the zero, one or two children of the root.
The bounds on the visits are those of `TorusLimitCore`.
-/
import LongRange.Tree.TorusLimitCore

namespace ArwLongrange
namespace StageB
namespace OrderAux

open TorusLimit

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s r p B : ℝ}

lemma emitSum_nonneg (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (a : Bool)
    {g : Bool → Fin 3 → ℝ} (hg : ∀ b k, 0 ≤ g b k) : 0 ≤ emitSum s p a g := by
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg ?_ ?_) (hg b k)
  · cases b
    · exact sub_nonneg.2 hs.2
    · exact hs.1
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
      (pow_nonneg (sub_nonneg.2 hp.2) _)

lemma emitSum_sub (s p : ℝ) (a : Bool) (g g' : Bool → Fin 3 → ℝ) :
    (emitSum s p a fun b k => g b k - g' b k) = emitSum s p a g - emitSum s p a g' := by
  simp only [emitSum, mul_sub, Finset.sum_sub_distrib]

lemma oldSum_nonneg (hr : r ∈ Set.Icc (0 : ℝ) 1) (o : Option Bool) {g : Bool → Bool → ℝ}
    (hg : ∀ a n, 0 ≤ g a n) : 0 ≤ oldSum r o g := by
  cases o with
  | some a => exact hg a false
  | none => exact add_nonneg (mul_nonneg hr.1 (hg _ _)) (mul_nonneg (sub_nonneg.2 hr.2) (hg _ _))

lemma oldSum_sub (r : ℝ) (o : Option Bool) (g g' : Bool → Bool → ℝ) :
    (oldSum r o fun a n => g a n - g' a n) = oldSum r o g - oldSum r o g' := by
  cases o with
  | some a => rfl
  | none => simp only [oldSum]; ring

section Visits

variable (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
  (hp : p ∈ Set.Icc (0 : ℝ) 1)
include hP hs hr hp

lemma visits_nonneg (l : List ℕ) {g : (ℕ → TCell G) → ℝ} (hg : ∀ t, 0 ≤ g t)
    (t : ℕ → TCell G) : 0 ≤ visits P s r p l g t := by
  induction l generalizing t with
  | nil => exact hg t
  | cons m l ih =>
    simp only [visits, visit]
    split_ifs
    · exact tsum_nonneg fun x => mul_nonneg (hP.1 x) <| oldSum_nonneg hr _ fun a n =>
        emitSum_nonneg hs hp a fun b k => ih _
    · exact ih t

lemma visits_sub (l : List ℕ) {g g' : (ℕ → TCell G) → ℝ} (hg : ∀ t, ‖g t‖ ≤ B)
    (hg' : ∀ t, ‖g' t‖ ≤ B) (t : ℕ → TCell G) :
    visits P s r p l (fun u => g u - g' u) t = visits P s r p l g t - visits P s r p l g' t := by
  induction l generalizing t with
  | nil => rfl
  | cons m l ih =>
    simp only [visits, visit]
    split_ifs
    swap
    · exact ih t
    have hsum : ∀ f : (ℕ → TCell G) → ℝ, (∀ t, ‖f t‖ ≤ B) → Summable fun x => P x *
        oldSum r (lastBit t m (posOf t (m / 2) + x)) fun a n => emitSum s p a fun b k =>
          visits P s r p l f (Function.update t m ⟨x, b, n, k⟩) := fun f hf =>
      summable_step (𝕜 := ℝ) hP (B := B) fun x => norm_oldSum_le (𝕜 := ℝ) hr _ fun a n =>
        norm_emitSum_le (𝕜 := ℝ) hs hp a fun b k => norm_visits_le (𝕜 := ℝ) hP hs hr hp l hf _
    refine Eq.trans (tsum_congr fun x => ?_) ((hsum g hg).tsum_sub (hsum g' hg'))
    refine Eq.trans ?_ (mul_sub _ _ _)
    congr 1
    refine Eq.trans ?_ (oldSum_sub _ _ _ _)
    congr 1
    funext a n
    refine Eq.trans ?_ (emitSum_sub _ _ _ _ _)
    congr 1
    funext b k
    exact ih _

lemma visits_mono (l : List ℕ) {g g' : (ℕ → TCell G) → ℝ} (hg : ∀ t, ‖g t‖ ≤ B)
    (hg' : ∀ t, ‖g' t‖ ≤ B) (hle : ∀ t, g t ≤ g' t) (t : ℕ → TCell G) :
    visits P s r p l g t ≤ visits P s r p l g' t := by
  have := visits_nonneg hP hs hr hp l (g := fun u => g' u - g u)
    (fun u => sub_nonneg.2 (hle u)) t
  rw [visits_sub hP hs hr hp l hg' hg] at this
  linarith

lemma rootMean_mono (o : Option Bool) {f g : TState G h → ℝ} (hf : ∀ t, ‖f t‖ ≤ 1)
    (hg : ∀ t, ‖g t‖ ≤ 1) (h0 : ∀ t, 0 ≤ f t) (hle : ∀ t, f t ≤ g t) :
    0 ≤ rootMean P s r p o f ∧ rootMean P s r p o f ≤ rootMean P s r p o g := by
  refine ⟨oldSum_nonneg hr o fun a _ => emitSum_nonneg hs hp a fun b k =>
    visits_nonneg hP hs hr hp _ (fun _ => h0 _) _, sub_nonneg.1 ?_⟩
  unfold rootMean
  rw [← oldSum_sub]
  refine oldSum_nonneg hr o fun a _ => ?_
  rw [← emitSum_sub]
  refine emitSum_nonneg hs hp a fun b k => sub_nonneg.2 ?_
  exact visits_mono hP hs hr hp _ (fun _ => hf _) (fun _ => hg _) (fun _ => hle _) _

end Visits

/-- The product which `pairOp f f` averages. -/
def pairKid (f : TState G h → ℝ) (T : ℕ → TCell G) : ℝ :=
  if ((T 1).kids : ℕ) = 2 then f (childState h T 0) * f (childState h T 1) else 0

omit [DecidableEq G] in
lemma kids_order {f g : TState G h → ℝ} (h0 : ∀ t, 0 ≤ f t) (hle : ∀ t, f t ≤ g t)
    (h1 : ∀ t, g t ≤ 1) (T : ℕ → TCell G) :
    (0 ≤ kidSum f T ∧ kidSum f T ≤ kidSum g T) ∧ ‖pairKid f T‖ ≤ 1 ∧
      0 ≤ kidSum f T - pairKid f T ∧ kidSum f T - pairKid f T ≤ kidSum g T - pairKid g T ∧
      kidSum g T - pairKid g T ≤ 1 := by
  have a0 := h0 (childState h T 0)
  have a1 := hle (childState h T 0)
  have a2 := h1 (childState h T 0)
  have b0 := h0 (childState h T 1)
  have b1 := hle (childState h T 1)
  have b2 := h1 (childState h T 1)
  unfold kidSum pairKid
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  generalize (T 1).kids = k
  rw [Real.norm_eq_abs, abs_le]
  fin_cases k <;> norm_num
  · simp [a0, a1, a2]
  · refine ⟨⟨add_nonneg a0 b0, add_le_add a1 b1⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg a0 b0, mul_le_mul a2 (b1.trans b2) b0 zero_le_one,
        mul_nonneg (sub_nonneg.2 (a1.trans a2)) (sub_nonneg.2 (b1.trans b2)),
        mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 (b1.trans b2)),
        mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a2),
        mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2)]

end OrderAux

open OrderAux TorusLimit

theorem OrderPiece_holds : OrderPiece := by
  intro h _ G _ _ P δ hP s hs r hr p hp f g h0 hle h1
  have hf : ∀ t, ‖f t‖ ≤ 1 := fun t => by
    rw [Real.norm_of_nonneg (h0 t)]
    exact (hle t).trans (h1 t)
  have g0 : ∀ t, 0 ≤ g t := fun t => (h0 t).trans (hle t)
  have hg : ∀ t, ‖g t‖ ≤ 1 := fun t => by
    rw [Real.norm_of_nonneg (g0 t)]
    exact h1 t
  have K := kids_order h0 hle h1
  have Kg := kids_order g0 (fun t => le_rfl) h1
  have bk : ∀ f : TState G h → ℝ, (∀ t, ‖f t‖ ≤ 1) → ∀ u : ℕ → TCell G, ‖kidSum f u‖ ≤ 2 :=
    fun f hf u => (norm_kidSum_le (𝕜 := ℝ) hf u).trans_eq one_add_one_eq_two
  have bf : ∀ u, ‖pairKid f u‖ ≤ 2 := fun u => (K u).2.1.trans one_le_two
  have bg : ∀ u, ‖pairKid g u‖ ≤ 2 := fun u => (Kg u).2.1.trans one_le_two
  have bd : ∀ (f : TState G h → ℝ), (∀ t, ‖f t‖ ≤ 1) → (∀ u, ‖pairKid f u‖ ≤ 2) →
      ∀ u : ℕ → TCell G, ‖kidSum f u - pairKid f u‖ ≤ 4 := fun f hf hb u =>
    (norm_sub_le _ _).trans ((add_le_add (bk f hf u) (hb u)).trans_eq (by norm_num))
  have diff : ∀ (f : TState G h → ℝ), (∀ t, ‖f t‖ ≤ 1) → (∀ u, ‖pairKid f u‖ ≤ 2) → ∀ t,
      meanOp P s r p f t - pairOp P s r p f f t
        = visits P s r p (List.range' (2 ^ h) (2 ^ h)) (fun u => kidSum f u - pairKid f u)
          t.tree := fun f hf hb t =>
    (visits_sub hP hs hr hp _ (bk f hf) hb _).symm
  have nf := rootMean_mono (h := h) hP hs hr hp none hf hg h0 hle
  have zf := rootMean_mono (h := h) hP hs hr hp (some false) hf hg h0 hle
  refine ⟨fun t => ?_, fun t => ⟨?_, ?_⟩, nf.1, nf.2, zf.1, zf.2⟩
  · rw [diff f hf bf, diff g hg bg]
    refine ⟨visits_nonneg hP hs hr hp _ (fun u => (K u).2.2.1) _,
      visits_mono hP hs hr hp _ (bd f hf bf) (bd g hg bg) (fun u => (K u).2.2.2.1) _, ?_⟩
    refine (le_abs_self _).trans (norm_visits_le (𝕜 := ℝ) hP hs hr hp _ (fun u => ?_) _)
    rw [Real.norm_of_nonneg ((K u).2.2.1.trans (K u).2.2.2.1)]
    exact (K u).2.2.2.2
  · exact visits_nonneg hP hs hr hp _ (fun u => (K u).1.1) _
  · exact visits_mono hP hs hr hp _ (bk f hf) (bk g hg) (fun u => (K u).1.2) _

end StageB
end ArwLongrange
