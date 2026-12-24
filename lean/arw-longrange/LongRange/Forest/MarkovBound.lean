/-
For `MarkovPiece`: the value of an unfinished tree is bounded, and `treeMean` with the targets of
the root drawn at its visit.
-/
import LongRange.Forest.MarkovTree

set_option autoImplicit false

namespace ArwLongrange
namespace Forest

open StageB TreeVisits

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

variable {N : ℕ} {P : G → ℝ}

/-! ## The value of an unfinished tree is bounded -/

omit [DecidableEq G] in
lemma abs_listAvg_le (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1) (c : G) (n : ℕ) {f : List G → ℝ}
    {M : ℝ} (hf : ∀ l : List G, l.length = n → |f l| ≤ M) : |listAvg P c n f| ≤ M := by
  induction n generalizing f with
  | zero => exact hf [] rfl
  | succ n ih =>
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun y => P y * M) fun y _ => ?_).trans ?_
    · rw [abs_mul, abs_of_nonneg (hP y)]
      exact mul_le_mul_of_nonneg_left (ih fun l hl => hf _ (by simp [hl])) (hP y)
    · rw [← Finset.sum_mul, h1, one_mul]

lemma abs_emitSum_le {s p : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (a : Bool) {f : Bool → Fin 3 → ℝ} {M : ℝ} (hf : ∀ b k, |f b k| ≤ M) :
    |emitSum s p a f| ≤ M := by
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hp1 : 0 ≤ 1 - p := sub_nonneg.2 hp.2
  have hb : ∀ b, 0 ≤ bern s b := by
    intro b
    cases b
    exacts [hs1, hs.1]
  have hw : ∀ n k, 0 ≤ binw p n k := fun n k =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _)) (pow_nonneg hp1 _)
  have hsum : ∑ b : Bool, ∑ k : Fin 3, bern s b * binw p (1 + a.toNat - b.toNat) k = 1 := by
    cases a <;>
      (simp [Fin.sum_univ_three, bern, binw]; ring)
  unfold emitSum
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun b => ∑ k : Fin 3,
    bern s b * binw p (1 + a.toNat - b.toNat) k * M) fun b _ => ?_).trans ?_
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hb _) (hw _ _))]
    exact mul_le_mul_of_nonneg_left (hf _ _) (mul_nonneg (hb _) (hw _ _))
  · simp only [← Finset.sum_mul]
    rw [hsum, one_mul]

lemma abs_oldSum_le {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (o : Option Bool)
    {f : Bool → Bool → ℝ} {M : ℝ} (hf : ∀ a new, |f a new| ≤ M) : |oldSum r o f| ≤ M := by
  cases o with
  | some a => exact hf _ _
  | none =>
    have h1 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg h1]
    calc r * |f true true| + (1 - r) * |f false true| ≤ r * M + (1 - r) * M :=
          add_le_add (mul_le_mul_of_nonneg_left (hf _ _) hr.1)
            (mul_le_mul_of_nonneg_left (hf _ _) h1)
      _ = M := by ring

/-- With bounds for `g` and for one payment on the trees supported below `N`, the value with `len`
numbers to come is at most `B + 2 len C`. -/
lemma abs_vfut_le (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1) {s r p : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (H : ℕ) (E : Finset G) (pay : ℕ → (ℕ → TCell G) → G → ℝ) (root : G)
    (g : (ℕ → TCell G) → ℝ) {B C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ T : ℕ → TCell G, (∀ i, N ≤ i → T i = blank) → |g T| ≤ B)
    (hpay : ∀ (m : ℕ) (T : ℕ → TCell G) x, m < N → (∀ i, N ≤ i → T i = blank) → |pay m T x| ≤ C)
    (len m : ℕ) (hm : 2 ≤ m) (hN : m + len = N) (T : ℕ → TCell G) (td : ℕ → List G)
    (hT : ∀ i, N ≤ i → T i = blank) (htd : ∀ i, (td i).length ≤ 2) :
    |vfut P s r p H E pay root g (List.range' m len) T td| ≤ B + 2 * len * C := by
  induction len generalizing m T td with
  | zero => simpa [vfut] using hg T hT
  | succ len ih =>
    have hmN : m < N := by omega
    simp only [List.range'_succ, vfut]
    have hsupp : ∀ (T : ℕ → TCell G) (j : ℕ) (c : TCell G), j < N →
        (∀ i, N ≤ i → T i = blank) → ∀ i, N ≤ i → Function.update T j c i = blank := by
      intro T j c hj hT i hi
      rw [Function.update_of_ne (by omega)]
      exact hT i hi
    have hlen : ∀ (td : ℕ → List G) (j : ℕ) (l : List G), l.length ≤ 2 →
        (∀ i, (td i).length ≤ 2) → ∀ i, (Function.update td j l i).length ≤ 2 := by
      intro td j l hl htd i
      rcases eq_or_ne i j with rfl | hij
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hij]
        exact htd i
    have main : ∀ (l : List G) (T : ℕ → TCell G) (td : ℕ → List G), l.length ≤ 2 →
        (∀ i, N ≤ i → T i = blank) → (∀ i, (td i).length ≤ 2) →
        |tries P s r p H E pay root m
          (vfut P s r p H E pay root g (List.range' (m + 1) len)) l T td|
          ≤ B + 2 * len * C + l.length * C := by
      intro l
      induction l with
      | nil =>
        intro T td _ hT htd
        simpa [tries] using ih (m + 1) (by omega) (by omega) T td hT htd
      | cons z rest ihl =>
        intro T td hl hT htd
        have hrest : rest.length ≤ 2 := by
          simp only [List.length_cons] at hl
          omega
        have hmono : B + 2 * len * C ≤ B + 2 * len * C + (z :: rest).length * C :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hC)
        simp only [tries]
        split_ifs with hPm hB
        · refine (abs_add_le _ _).trans ?_
          have h := ihl (dropKid T m) (Function.update td (m / 2) rest) hrest
            (hsupp T _ _ (by omega) hT) (hlen td _ _ hrest htd)
          have h' := hpay m T (z - root - posOf T (m / 2)) hmN hT
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
        · refine le_trans ?_ hmono
          refine abs_oldSum_le hr _ fun a new => abs_emitSum_le hs hp _ fun b k =>
            abs_listAvg_le hP h1 _ _ fun l hl => ?_
          refine ih (m + 1) (by omega) (by omega) _ _ (hsupp T _ _ hmN hT)
            (hlen _ _ _ ?_ (hlen td _ _ hrest htd))
          have := k.isLt
          omega
        · exact (ih (m + 1) (by omega) (by omega) T td hT htd).trans hmono
    refine (main _ T td (htd _) hT htd).trans ?_
    have h2 : ((td (m / 2)).length : ℝ) ≤ 2 := by exact_mod_cast htd (m / 2)
    have := mul_le_mul_of_nonneg_right h2 hC
    push_cast
    linarith

/-! ## The tree of a new root -/

omit [DecidableEq G] in
lemma listAvg_congr (P : G → ℝ) (c : G) (n : ℕ) {f f' : List G → ℝ}
    (h : ∀ l : List G, l.length = n → f l = f' l) : listAvg P c n f = listAvg P c n f' := by
  induction n generalizing f f' with
  | zero => exact h [] rfl
  | succ n ih =>
    exact Finset.sum_congr rfl fun y _ => congrArg _ (ih fun l hl => h _ (by simp [hl]))

/-- `treeMean` with the targets of the root drawn at its visit. -/
theorem treeMean_eq (h1 : ∑ x, P x = 1) (s r p : ℝ) (H : ℕ) (E : Finset G)
    (pay : ℕ → (ℕ → TCell G) → G → ℝ) (root : G) (g : (ℕ → TCell G) → ℝ) :
    treeMean P s r p H E pay g = oldSum r none fun a _ => emitSum s p a fun b k =>
      listAvg P root k fun l => vfut P s r p H E pay root g
        (List.range' 2 (numBound H (Fintype.card G) - 2))
        (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)
        (Function.update (fun _ => []) 1 l) := by
  set N := numBound H (Fintype.card G) with hNdef
  have hN : 2 ≤ N := by
    rw [hNdef]
    exact Nat.le_self_pow (by omega) 2
  unfold treeMean
  rw [← hNdef]
  refine congrArg _ (funext₂ fun a new => congrArg _ (funext₂ fun b k => ?_))
  set T : ℕ → TCell G := Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩ with hT
  set n : ℕ → ℕ := Function.update (fun _ => 0) 1 (k : ℕ) with hn
  have hk : (k : ℕ) ≤ 2 := by
    have := k.isLt
    omega
  have hI : Enough n 2 T := by
    refine ⟨fun i => ?_, fun i hi => ?_, fun i hi hP => ?_⟩
    · rcases eq_or_ne i 1 with rfl | h
      · rwa [hn, Function.update_self]
      · rw [hn, Function.update_of_ne h]
        exact Nat.zero_le _
    · rw [hn, Function.update_of_ne (by omega)]
    · have : i = 1 := by
        have := hP.1
        omega
      subst this
      rw [hT, hn, Function.update_self, Function.update_self]
      exact Nat.le_add_right _ _
  set c : ℕ → G := fun i => root + posOf T i with hc
  have hc1 : c 1 = root := by simp only [hc, posOf_one, add_zero]
  have h0 : ∀ y : Fin N × Fin 2 → G, todoOf (fun _ => 0) c y = fun _ => [] := by
    intro y
    funext i
    simp [todoOf]
  rw [← avg_vfut (N := N) h1 s r p H E pay root g (N - 2) 2 le_rfl (by omega) n T hI, ← hc, hn,
    ← avg_newVertex h1 c (m := 1) (k := k) (by omega) hk rfl]
  simp only [h0, hc1]
  exact avg_const h1 _

end Forest
end ArwLongrange
