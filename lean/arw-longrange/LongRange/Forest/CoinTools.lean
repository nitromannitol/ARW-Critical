/-
Tools for the forest with deferred deliveries: averages over one visit, trees which agree before a
number, the step of one number of the forest, and a potential which no number raises.
-/
import LongRange.StageBForest
import LongRange.Tree.Heap
import LongRange.Tree.Visits
import LongRange.Tree.OrderPiece

namespace ArwLongrange.Forest

namespace Coin

open ArwLongrange

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## Averages over one visit -/

lemma emitSum_le {s p : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (a : Bool)
    {g : Bool → Fin 3 → ℝ} {B : ℝ} (hg : ∀ b k, g b k ≤ B) : emitSum s p a g ≤ B := by
  have h := StageB.OrderAux.emitSum_nonneg hs hp a (g := fun b k => B - g b k)
    fun b k => sub_nonneg.2 (hg b k)
  rw [StageB.OrderAux.emitSum_sub, TreeVisits.emitSum_const] at h
  linarith

lemma oldSum_le {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (o : Option Bool) {g : Bool → Bool → ℝ}
    {B : ℝ} (hg : ∀ a n, g a n ≤ B) : oldSum r o g ≤ B := by
  have h := StageB.OrderAux.oldSum_nonneg hr o (g := fun a n => B - g a n)
    fun a n => sub_nonneg.2 (hg a n)
  rw [StageB.OrderAux.oldSum_sub, TreeVisits.oldSum_const] at h
  linarith

/-! ## Numbers below the current one -/

/-- The two trees have the same steps and the same vertices before number `t`. -/
def Agree (t : ℕ) (T₀ T : ℕ → TCell G) : Prop :=
  ∀ j < t, (T j).step = (T₀ j).step ∧ (Present T j ↔ Present T₀ j)

lemma agree_refl (t : ℕ) (T : ℕ → TCell G) : Agree t T T :=
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  fun _ _ => ⟨rfl, Iff.rfl⟩

lemma agree_update {t : ℕ} {T₀ T : ℕ → TCell G} (h : Agree t T₀ T) (c : TCell G) :
    Agree t T₀ (Function.update T t c) := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  intro j hj
  rw [Function.update_of_ne hj.ne]
  exact ⟨(h j hj).1, (TreeVisits.present_update T c (by omega)).trans (h j hj).2⟩

lemma present_half {T : ℕ → TCell G} {t : ℕ} (ht : 2 ≤ t) (h : Present T t) :
    Present T (t / 2) ∧ t % 2 < ((T (t / 2)).kids : ℕ) := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  have e : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
  have h' : Present T (2 * (t / 2) + t % 2) := by rwa [← e]
  exact (TreeVisits.present_child T (by omega : 1 ≤ t / 2) (Nat.mod_lt _ two_pos)).1 h'

lemma val_drop {k : Fin 3} {c : ℕ} (h : c < (k : ℕ)) : ((k - 1 : Fin 3) : ℕ) = (k : ℕ) - 1 := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp at h
  rw [Fin.val_sub_one_of_ne_zero hk]

lemma step_dropKid (T : ℕ → TCell G) (t j : ℕ) : (dropKid T t j).step = (T j).step := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  unfold dropKid
  rcases eq_or_ne j (t / 2) with rfl | h
  · rw [Function.update_self]
  · rw [Function.update_of_ne h]

lemma present_dropKid {T : ℕ → TCell G} {t j : ℕ} (ht : 2 ≤ t) (h : Present T t) (hj : j < t) :
    Present (dropKid T t) j ↔ Present T j := by
  obtain ⟨-, hk⟩ := present_half ht h
  unfold Present
  refine and_congr_right fun hj1 => forall₂_congr fun k hk' => ?_
  have hx : j / 2 ^ k / 2 = j / 2 ^ (k + 1) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  unfold dropKid
  rcases eq_or_ne (j / 2 ^ (k + 1)) (t / 2) with e | e
  · rw [e, Function.update_self]
    have hle : j / 2 ^ k ≤ j := Nat.div_le_self _ _
    have h2 : j / 2 ^ k % 2 < t % 2 ∨ j / 2 ^ k % 2 = 0 := by omega
    change j / 2 ^ k % 2 < (((T (t / 2)).kids - 1 : Fin 3) : ℕ) ↔ _
    rw [val_drop hk]
    omega
  · rw [Function.update_of_ne e]

lemma agree_dropKid {t : ℕ} {T₀ T : ℕ → TCell G} (ht : 2 ≤ t) (h : Agree t T₀ T)
    (hp : Present T t) : Agree t T₀ (dropKid T t) := fun j hj =>
  ⟨(step_dropKid T t j).trans (h j hj).1, (present_dropKid ht hp hj).trans (h j hj).2⟩

lemma posOf_agree {t j : ℕ} {T₀ T : ℕ → TCell G} (h : Agree t T₀ T) (hj : j < t) :
    posOf T j = posOf T₀ j :=
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  Finset.sum_congr rfl fun _k _ => (h _ (lt_of_le_of_lt (Nat.div_le_self _ _) hj)).1

/-! ## One number of the forest -/

variable {P : G → ℝ} {s r p : ℝ} {H : ℕ} {E : Finset G}

lemma deliver_mono (hP : ∀ x, 0 ≤ P x) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (pay : (ℕ → TCell G) → G → ℝ)
    (m : ℕ) {g g' : (ℕ → TCell G) → ℝ} (hg : ∀ T, g T ≤ g' T) :
    ∀ (k : ℕ) (T : ℕ → TCell G),
      deliver P s r p H E pay m g k T ≤ deliver P s r p H E pay m g' k T := by
  intro k
  induction k with
  | zero => exact hg
  | succ k ih =>
    intro T
    simp only [deliver]
    split_ifs with h
    · refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP x)
      split_ifs
      · exact add_le_add le_rfl (ih _)
      · unfold acc
        refine StageB.OrderAux.oldSum_sub r _ _ _ ▸ ?_ |> sub_nonneg.1
        refine StageB.OrderAux.oldSum_nonneg hr _ fun a n => ?_
        rw [← StageB.OrderAux.emitSum_sub]
        exact StageB.OrderAux.emitSum_nonneg hs hp a fun b k => sub_nonneg.2 (hg _)
    · exact hg T

open Classical in
/-- A final value which is at most `C₀` plus a function of the step at `t` costs, after the number
`t` with `k` tries, at most `k` averages of that function and of the payment. -/
lemma deliver_le (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (pay : (ℕ → TCell G) → G → ℝ)
    {t : ℕ} (ht : 2 ≤ t) (g : (ℕ → TCell G) → ℝ) (T₀ : ℕ → TCell G) (C₀ : ℝ) (π f : G → ℝ)
    (hπ : ∀ x, 0 ≤ π x) (hf : ∀ x, 0 ≤ f x)
    (hpay : ∀ T x, Agree t T₀ T → Present T t → pay T x ≤ π x)
    (hg : ∀ T, Agree t T₀ T → g T ≤ C₀ + if Present T t then f (T t).step else 0) :
    ∀ (k : ℕ) (T : ℕ → TCell G), Agree t T₀ T → ((T (t / 2)).kids : ℕ) ≤ k + t % 2 →
      deliver P s r p H E pay t g k T ≤ C₀ + k * ∑ x, P x * (π x + f x) := by
  have hM : 0 ≤ ∑ x, P x * (π x + f x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (add_nonneg (hπ x) (hf x))
  have hnot : ∀ (k : ℕ) (T : ℕ → TCell G), Agree t T₀ T → ¬ Present T t →
      g T ≤ C₀ + k * ∑ x, P x * (π x + f x) := by
    intro k T hT h
    have h1 := hg T hT
    rw [ite_eq_right h] at h1
    have h2 : (0 : ℝ) ≤ k * ∑ x, P x * (π x + f x) := mul_nonneg (Nat.cast_nonneg _) hM
    linarith
  intro k
  induction k with
  | zero =>
    intro T hT hk
    refine hnot 0 T hT fun h => ?_
    have := (present_half ht h).2
    omega
  | succ k ih =>
    intro T hT hk
    simp only [deliver]
    split_ifs with h
    swap
    · exact hnot (k + 1) T hT h
    set M := ∑ x, P x * (π x + f x) with hMdef
    have hkM : (0 : ℝ) ≤ k * M := mul_nonneg (Nat.cast_nonneg _) hM
    have hstep : ∀ x : G,
        (if Blocked H E T t (posOf T (t / 2) + x)
          then pay T x + deliver P s r p H E pay t g k (dropKid T t)
          else acc s r p H g T t x) ≤ (C₀ + k * M) + (π x + f x) := by
      intro x
      split_ifs
      · have h1 := hpay T x hT h
        have h2 := ih (dropKid T t) (agree_dropKid ht hT h) (by
          have hc := (present_half ht h).2
          have : ((dropKid T t (t / 2)).kids : ℕ) = ((T (t / 2)).kids : ℕ) - 1 := by
            unfold dropKid
            rw [Function.update_self]
            exact val_drop hc
          omega)
        have h3 := hf x
        linarith
      · unfold acc
        refine oldSum_le hr _ fun a n => emitSum_le hs hp a fun b c => ?_
        have h1 := hg _ (agree_update hT ⟨x, b, n, c⟩)
        have h2 : (if Present (Function.update T t ⟨x, b, n, c⟩) t
            then f (Function.update T t ⟨x, b, n, c⟩ t).step else 0) ≤ f x := by
          rw [Function.update_self]
          split_ifs
          exacts [le_rfl, hf x]
        have h3 := hπ x
        linarith
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) (hP x)).trans ?_
    have e : ∑ x, P x * ((C₀ + k * M) + (π x + f x)) = (C₀ + k * M) + M := by
      rw [Finset.sum_congr rfl fun x _ => mul_add (P x) (C₀ + k * M) (π x + f x),
        Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul]
    rw [e, Nat.cast_add, Nat.cast_one]
    linarith

lemma forest_mono (hP : ∀ x, 0 ≤ P x) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (pay : ℕ → (ℕ → TCell G) → G → ℝ) :
    ∀ (l : List ℕ) {g g' : (ℕ → TCell G) → ℝ}, (∀ T, g T ≤ g' T) → ∀ T,
      forest P s r p H E pay l g T ≤ forest P s r p H E pay l g' T := by
  intro l
  induction l with
  | nil => intro g g' h; exact h
  | cons m l ih =>
    intro g g' h T
    exact deliver_mono hP hs hr hp _ _ (ih h) _ _

/-- A potential which no number raises bounds the forest. -/
lemma forest_le (hP : ∀ x, 0 ≤ P x) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (pay : ℕ → (ℕ → TCell G) → G → ℝ) (V : ℕ → (ℕ → TCell G) → ℝ) :
    ∀ (n a : ℕ), (∀ t, a ≤ t → t < a + n → ∀ T,
        deliver P s r p H E (pay t) t (V (t + 1)) 2 T ≤ V t T) →
      ∀ T, forest P s r p H E pay (List.range' a n) (V (a + n)) T ≤ V a T := by
  intro n
  induction n with
  | zero => intro a _ T; exact le_rfl
  | succ n ih =>
    intro a h T
    rw [List.range'_succ]
    refine le_trans (deliver_mono hP hs hr hp _ _ (fun T' => ?_) _ _)
      (h a le_rfl (by omega) T)
    have := ih (a + 1) (fun t h1 h2 => h t (by omega) (by omega)) T'
    rwa [show a + 1 + n = a + (n + 1) by omega] at this

end Coin

end ArwLongrange.Forest
