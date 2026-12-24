/-
`WindowFromBlock`: the product inequality for one window of the sandpile, from the
product inequality for three blocks, two of them with the sure event.
-/
import PairedD1.Pile.Statements

open MeasureTheory ArwStacks ArwDensity ArwHyper ArwThermodynamic.Sandpile
open scoped Classical

namespace ArwPaired

namespace WindowAux

/-- The pattern on the sites `x, ..., x + m - 1` is a block of the pattern on `1, ..., n`. -/
lemma window_eq_block {n m a : ℕ} {x : ℤ} (hx : x = a + 1) (ham : a + m ≤ n)
    (y : seg 1 n → Bool) : window n x m y = block a m (fun i => y (segSite n i)) := by
  funext k
  have hk := k.2
  have hk' : a + k.1 < n := by omega
  have hmem : (fun _ => x + (k.1 : ℤ)) ∈ seg 1 n :=
    Finset.mem_map.2 ⟨x + (k.1 : ℤ), Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩
  have e : (⟨_, hmem⟩ : seg 1 n) = segSite n ⟨a + k.1, hk'⟩ := by
    refine Subtype.ext (funext fun _ => ?_)
    change x + (k.1 : ℤ) = 1 + ((a + k.1 : ℕ) : ℤ)
    push_cast
    omega
  unfold window block
  rw [dite_eq_left hmem, dite_eq_left hk', e]

/-- The probability of an event on a window is the probability of an event on the terminal pattern
of the line. -/
lemma probP_eq (hlaw : PileLaw) {n m a : ℕ} {x : ℤ} (hx : x = a + 1) (ham : a + m ≤ n)
    (hn : 1 ≤ n) (p : (seg 1 n → Bool) → ℝ) (hp : IsStationary p) (E : Set (Fin m → Bool)) :
    probP n p x m E = ((lineZ n).stat parityBits).real {z | block a m z ∈ E} := by
  rw [← hlaw n hn p hp]
  unfold probP
  refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
  rw [window_eq_block hx ham]
  rfl

/-- The first `m` letters of a pattern of `m` letters are the pattern. -/
lemma block_zero {m : ℕ} (z : Fin m → Bool) : block 0 m z = z := by
  funext k
  have hk : 0 + k.1 < m := by have := k.2; omega
  unfold block
  rw [dite_eq_left hk]
  exact congrArg z (Fin.ext (Nat.zero_add _))

/-- The same for a block whose length is only equal to `m`. -/
lemma stat_block_zero (M : Model) {k m : ℕ} (h : k = m) (E : Set (Fin m → Bool)) :
    ((lineZ k).stat (M.all (Fin k))).real {z | block 0 m z ∈ E}
      = ((lineZ m).stat (M.all (Fin m))).real E := by
  subst h
  simp only [block_zero, Set.ofPred_mem_eq]

lemma stat_le_one (M : Model) (k : ℕ) (A : Set (Fin k → Bool)) :
    ((lineZ k).stat (M.all (Fin k))).real A ≤ 1 := by
  have : IsProbabilityMeasure (M.all (Fin k)) := by unfold Model.all; infer_instance
  have : IsProbabilityMeasure (lineZ k).dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure ((lineZ k).law (M.all (Fin k))) := by unfold Net.law; infer_instance
  have : IsZeroOrProbabilityMeasure ((lineZ k).stat (M.all (Fin k))) := by
    unfold Net.stat Net.lawF
    infer_instance
  exact measureReal_le_one

end WindowAux

open WindowAux in
/-- The window bound follows from the product inequality with three blocks. -/
theorem WindowFromBlock_holds : WindowFromBlock := by
  intro hmodels hblock hlaw n m x hm hx hxm p hp q hq E
  obtain ⟨M, hM, -⟩ := hmodels.2.1 0 ⟨le_rfl, zero_le_one⟩
  have hall : ∀ k, M.all (Fin k) = parityBits := fun k => (hmodels.2.2 (Fin k) M).2 hM
  obtain ⟨a, ha⟩ : ∃ a : ℕ, x = a + 1 := ⟨(x - 1).toNat, by omega⟩
  have ham : a + m ≤ n := by omega
  have hn : 1 ≤ n := by omega
  set s : ℕ → ℕ := fun i => if i = 0 then 0 else if i = 1 then a else if i = 2 then a + m else n
    with hs
  have s0 : s 0 = 0 := rfl
  have s1 : s 1 = a := rfl
  have s2 : s 2 = a + m := rfl
  have s3 : s 3 = n := rfl
  have hstep : ∀ i < 3, s i ≤ s (i + 1) := by
    intro i hi
    interval_cases i
    · exact Nat.zero_le _
    · exact Nat.le_add_right _ _
    · exact ham
  have hmid : s 2 - s 1 = m := by rw [s2, s1]; omega
  set F : (i : ℕ) → Set (Fin (s (i + 1) - s i) → Bool) :=
    fun i => {z | i = 1 → block 0 m z ∈ E} with hF
  have h := hblock M 3 s s0 hstep F
  -- the event of the three blocks is the event of the middle one
  have hset : {z : Fin (s 3) → Bool | ∀ i < 3, block (s i) (s (i + 1) - s i) z ∈ F i}
      = {z : Fin n → Bool | block a m z ∈ E} := by
    have e : ∀ z : Fin n → Bool, block 0 m (block (s 1) (s 2 - s 1) z) = block a m z := by
      intro z
      funext k
      have hk := k.2
      have h1 : 0 + k.1 < s 2 - s 1 := by omega
      have h2 : a + k.1 < n := by omega
      have h3 : s 1 + (0 + k.1) < n := by omega
      unfold block
      rw [dite_eq_left h1, dite_eq_left h3, dite_eq_left h2]
      exact congrArg z (Fin.ext (by change s 1 + (0 + k.1) = a + k.1; omega))
    ext z
    change (∀ i < 3, i = 1 → block 0 m (block (s i) (s (i + 1) - s i) z) ∈ E) ↔ block a m z ∈ E
    constructor
    · intro hz
      rw [← e]
      exact hz 1 (by omega) rfl
    · rintro hz i - rfl
      rw [← e] at hz
      exact hz
  rw [probP_eq hlaw ha ham hn p hp, probP_eq hlaw (a := 0) (by simp) (by omega) hm q hq,
    ← hall, ← hall]
  simp only [block_zero, Set.ofPred_mem_eq]
  change ((lineZ (s 3)).stat (M.all (Fin (s 3)))).real {z : Fin (s 3) → Bool | block a m z ∈ E} ≤ _
  change _ = {z : Fin (s 3) → Bool | block a m z ∈ E} at hset
  rw [← hset]
  refine h.trans ?_
  have hmidF : ((lineZ (s 2 - s 1)).stat (M.all _)).real (F 1)
      = ((lineZ m).stat (M.all (Fin m))).real E := by
    have : F 1 = {z | block 0 m z ∈ E} := by
      ext z
      exact ⟨fun hz => hz rfl, fun hz _ => hz⟩
    rw [this]
    exact stat_block_zero M hmid E
  have hC : (∏ i ∈ Finset.range 3, (((s (i + 1) - s i : ℕ) : ℝ) + 1)) / ((s 3 : ℝ) + 1)
      = ((m : ℝ) + 1) * (x : ℝ) * ((n : ℝ) - (x : ℝ) - (m : ℝ) + 2) / ((n : ℝ) + 1) := by
    have h3 : s 3 - s 2 = n - (a + m) := by rw [s3, s2]
    have h1 : s 1 - s 0 = a := by rw [s1, s0, Nat.sub_zero]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [zero_add, Nat.reduceAdd]
    rw [h1, hmid, h3, s3]
    rw [Nat.cast_sub ham, ha]
    push_cast
    ring
  rw [hC]
  have hxr : (x : ℝ) = a + 1 := by exact_mod_cast ha
  have hamr : (a : ℝ) + m ≤ n := by exact_mod_cast ham
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (by rw [hxr]; positivity)) (by rw [hxr]; linarith)) (by positivity))
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, hmidF]
  refine le_trans (mul_le_of_le_one_right (mul_nonneg measureReal_nonneg measureReal_nonneg)
    (stat_le_one M _ _)) ?_
  exact mul_le_of_le_one_left measureReal_nonneg (stat_le_one M _ _)

end ArwPaired
