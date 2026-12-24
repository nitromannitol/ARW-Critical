/-
`LinkExplorePiece`: the number of processed words of each length, the linearity of the means over
the waiting steps and the retained children, and what happens after the depths below `N`.
-/
import LongRange.Seed.LinkExploreTracks

open MeasureTheory ArwMonotonicity ArwLongrange.TreeMark ArwLongrange.TreeVisits
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Link

variable {d h : ℕ} {K : Set (Site d)} {c : Site d → ℝ} {lam α r p : ℝ}

/-- The number of processed words of length `n`. -/
def cnt (done : List (Visit d)) (n : ℕ) : ℕ :=
  ((done.map Visit.addr).toFinset.filter fun w => w.length = n).card

/-! ## Linearity -/

lemma Av_const (hc : Weights c) (l : List (List (Fin 2) × Site d)) (a : ℝ) :
    Av c l (fun _ => a) = a := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [Av, ih]
    rw [tsum_mul_right, hc.sum.tsum_eq, one_mul]

lemma Av_smul (l : List (List (Fin 2) × Site d)) (a : ℝ)
    (f : List (List (Fin 2) × Site d) → ℝ) : Av c l (fun m => a * f m) = a * Av c l f := by
  induction l generalizing f with
  | nil => rfl
  | cons q l ih =>
    simp only [Av, ih, mul_left_comm (c _) a]
    exact tsum_mul_left

lemma Av_add (hc : Weights c) (l : List (List (Fin 2) × Site d))
    {f g : List (List (Fin 2) × Site d) → ℝ} {B B' : ℝ} (hf : ∀ m, |f m| ≤ B)
    (hg : ∀ m, |g m| ≤ B') : Av c l (fun m => f m + g m) = Av c l f + Av c l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons q l ih =>
    have e : ∀ z, Av c l (fun m => f ((q.1, q.2 + z) :: m) + g ((q.1, q.2 + z) :: m))
        = Av c l (fun m => f ((q.1, q.2 + z) :: m))
          + Av c l (fun m => g ((q.1, q.2 + z) :: m)) :=
      fun z => ih (fun m => hf _) fun m => hg _
    simp only [Av, e, mul_add]
    exact (summable_weighted hc fun z => abs_Av_le hc l fun m => hf _).tsum_add
      (summable_weighted hc fun z => abs_Av_le hc l fun m => hg _)

/-- The mean over the two bits of a mark. -/
lemma Av_bits (hc : Weights c) (l : List (List (Fin 2) × Site d)) (x y : Bool → ℝ)
    (f : Bool → Bool → List (List (Fin 2) × Site d) → ℝ) {B : Bool → Bool → ℝ}
    (hf : ∀ a b m, |f a b m| ≤ B a b) :
    Av c l (fun m => ∑ a, x a * ∑ b, y b * f a b m)
      = ∑ a, x a * ∑ b, y b * Av c l (f a b) := by
  have h1 : ∀ a b m, |y b * f a b m| ≤ |y b| * B a b := fun a b m => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf a b m) (abs_nonneg _)
  have h2 : ∀ a m, |y true * f a true m + y false * f a false m|
      ≤ |y true| * B a true + |y false| * B a false :=
    fun a m => (abs_add_le _ _).trans (add_le_add (h1 _ _ _) (h1 _ _ _))
  have h3 : ∀ a m, |x a * (y true * f a true m + y false * f a false m)|
      ≤ |x a| * (|y true| * B a true + |y false| * B a false) := fun a m => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h2 a m) (abs_nonneg _)
  simp only [Fintype.sum_bool]
  rw [Av_add hc l (h3 true) (h3 false), Av_smul, Av_smul,
    Av_add hc l (h1 true true) (h1 true false), Av_add hc l (h1 false true) (h1 false false),
    Av_smul, Av_smul, Av_smul, Av_smul]

lemma Av_keptSum (hc : Weights c) (l : List (List (Fin 2) × Site d)) (q : ℝ) (n : ℕ)
    (F : List ℕ → List (List (Fin 2) × Site d) → ℝ) {B : ℝ} (hF : ∀ k m, |F k m| ≤ B) :
    Av c l (fun m => keptSum q n fun k => F k m) = keptSum q n fun k => Av c l (F k) :=
  Av_sum hc _ _ F hF l

lemma abs_keptSum_le (q : ℝ) (n : ℕ) (f : List ℕ → ℝ) {B : ℝ} (hf : ∀ k, |f k| ≤ B) :
    |keptSum q n f| ≤ ((List.range n).sublists.map fun k =>
      |q ^ k.length * (1 - q) ^ (n - k.length)| * B).sum := by
  unfold keptSum
  induction (List.range n).sublists with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf a) (abs_nonneg _)

lemma keptSum_length {n : ℕ} (hn : n ≤ 2) (w : Fin 3 → ℝ) (f : List ℕ → ℝ)
    (hf : ∀ k : List ℕ, k.Sublist (List.range n) → ∀ j : Fin 3, k.length = j → f k = w j) :
    keptSum p n f = ∑ j : Fin 3, binw p n j * w j := by
  have s : ∀ k : List ℕ, k ∈ (List.range n).sublists → k.Sublist (List.range n) :=
    fun k hk => List.mem_sublists.1 hk
  interval_cases n
  · rw [keptSum_zero, hf [] (s _ (by decide)) 0 rfl]
    simp [Fin.sum_univ_three, binw]
  · rw [keptSum_one, hf [] (s _ (by decide)) 0 rfl, hf [0] (s _ (by decide)) 1 rfl]
    simp [Fin.sum_univ_three, binw]
  · rw [keptSum_two, hf [] (s _ (by decide)) 0 rfl, hf [0] (s _ (by decide)) 1 rfl,
      hf [1] (s _ (by decide)) 1 rfl, hf [0, 1] (s _ (by decide)) 2 rfl]
    simp [Fin.sum_univ_three, binw, Nat.choose]
    ring

/-- A mean of a function of the two bits of a mark. -/
lemma integral_mark_bits (g : Good d lam α r) (F : Bool → Bool → ℝ) :
    ∫ u, F u.1 u.2.1 ∂mu d lam α r = ∑ a, bern r a * ∑ b, bern (sOf lam) b * F a b := by
  have hB : ∀ u : Mark d, ‖F u.1 u.2.1‖ ≤ ∑ a, ∑ b, ‖F a b‖ := fun u =>
    (Finset.single_le_sum (f := fun b => ‖F u.1 b‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ u.2.1)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖F a b‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ u.1))
  rw [integral_mark g hB]
  dsimp only
  rw [tsum_mul_right, g.P1.tsum_eq, one_mul]

/-! ## After the depths below `N` -/

/-- When every waiting word has length at least `N`, the numbers at the depths below `N` stay. -/
lemma cnt_tail (N : ℕ) (F : (ℕ → ℕ) → ℝ)
    (hF : ∀ a a' : ℕ → ℕ, (∀ n < N, a n = a' n) → F a = F a')
    (ω : List (Fin 2) → Mark d) (S : ℕ) (σ : Exploration d) (hσ : ∀ q ∈ σ.2, N ≤ q.1.length) :
    F (cnt ((exploreKeep K h ω)^[S] σ).1) = F (cnt σ.1) := by
  induction S generalizing σ with
  | zero => rfl
  | succ S ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := σ
    · rw [exploreKeep_nil]
      exact ih _ (by simp)
    · have hw : N ≤ w.length := hσ (w, x) List.mem_cons_self
      rw [exploreKeep_cons, ih]
      · refine hF _ _ fun n hn => ?_
        simp only [cnt, List.map_cons, List.toFinset_cons]
        rw [Finset.filter_insert, ite_eq_right (by omega : ¬ w.length = n)]
      · intro q hq
        rcases List.mem_append.1 hq with hr | hk
        · exact hσ q (List.mem_cons_of_mem _ hr)
        · rw [length_keptKids hk]
          omega

/-- At the end the numbers of processed words are the numbers of vertices of the tree. -/
lemma cnt_doneT {t : ℕ → TCell (Site d)} {e : ℕ → List (Fin 2)} {N : ℕ}
    (hT : Tracks t e (2 ^ N)) {n : ℕ} (hn : n < N) : cnt (doneT t e (2 ^ N)) n = lvl t n := by
  set S := ((List.range' 1 (2 ^ N - 1)).filter fun j => decide (Present t j)).toFinset with hS
  have mem : ∀ j, j ∈ S ↔ j < 2 ^ N ∧ Present t j := by
    intro j
    simp only [hS, List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      have := h2.1
      exact ⟨by omega, h2⟩
  have himg : ((doneT t e (2 ^ N)).map Visit.addr).toFinset = S.image e := by
    ext w
    simp only [doneT, List.map_map, List.mem_toFinset, List.mem_map, List.mem_reverse,
      Finset.mem_image, hS, Function.comp_def]
  have inj : Set.InjOn e S := by
    intro i hi j hj hij
    rw [Finset.mem_coe, mem] at hi hj
    have hi2 : i < 2 * 2 ^ N := by omega
    have hj2 : j < 2 * 2 ^ N := by omega
    have h1 := (hT.pre i j hi.2 hj.2 hi2 hj2).1 (hij ▸ List.prefix_refl _)
    have h2 := (hT.pre j i hj.2 hi.2 hj2 hi2).1 (hij ▸ List.prefix_refl _)
    have h3 := h1.eq_of_length_le h2.length_le
    rw [← heap_addr hi.2.1, ← heap_addr hj.2.1, h3]
  unfold cnt lvl
  rw [himg, Finset.filter_image,
    Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  congr 1
  ext j
  rw [Finset.mem_filter, Finset.mem_filter, mem, Finset.mem_Ico]
  have hlen : j < 2 ^ N → Present t j → (e j).length = Nat.log2 j := fun h1 h2 => by
    rw [hT.len j h2 (by omega), length_addr h2.1]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [hlen h1 h2] at h3
    exact ⟨(Nat.log2_eq_iff (by have := h2.1; omega)).1 h3, h2⟩
  · rintro ⟨h1, h2⟩
    have hj : j < 2 ^ N := h1.2.trans_le (Nat.pow_le_pow_right two_pos hn)
    refine ⟨⟨hj, h2⟩, ?_⟩
    rw [hlen hj h2]
    exact (Nat.log2_eq_iff (by have := h2.1; omega)).2 h1

end Link
end StageB
end ArwLongrange
