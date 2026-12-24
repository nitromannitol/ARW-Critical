import HighDimSeeded.TailPieces
import HighDim.LoopBound

/-! The point probabilities of the simple random walk. -/

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwHighDim.Seeded

open ArwHighDim.LoopAux

namespace PointBound

variable {d n : ℕ}

/-- The end point of a word of steps. -/
def S (a : Fin n → Fin d × Bool) : Site d := ∑ i, stp (a i)

lemma nbr_zero (t : Fin d × Bool) : nbr (0 : Site d) t = stp t := by
  obtain ⟨k, b⟩ := t
  funext i
  by_cases hi : i = k
  · subst hi; simp [nbr, stp, sg]
  · simp [nbr, stp, hi]

/-- The uniform law on the directions. -/
noncomputable def unif (d : ℕ) : Measure (Fin d × Bool) :=
  ((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e

lemma unif_singleton (t : Fin d × Bool) : unif d {t} = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [unif, Set.indicator_apply]

lemma unif_prob (hd : 0 < d) : IsProbabilityMeasure (unif d) := by
  constructor
  have h2 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * d ≠ 0)
  simp only [unif, Measure.coe_smul, Pi.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [mul_comm d 2]
  exact ENNReal.inv_mul_cancel h2 (ENNReal.natCast_ne_top _)

lemma stepLaw_eq_map (hd : 0 < d) : stepLaw d = (unif d).map stp := by
  have hm : Measurable (stp : Fin d × Bool → Site d) := measurable_of_countable _
  rw [stepLaw, ite_eq_left hd, unif, Measure.map_smul,
    Measure.map_finset_sum' hm.aemeasurable]
  simp only [Measure.map_dirac' hm, nbr_zero]
  exact hm.aemeasurable

/-- The probability is the number of words over the number of all words. -/
lemma prob_eq (hd : 0 < d) (n : ℕ) (x : Site d) :
    (Measure.pi fun _ : Fin n => stepLaw d).real {e | ∑ i, e i = x}
      = cnt d n 0 x / (2 * (d : ℝ)) ^ n := by
  classical
  have := unif_prob hd
  have hm : Measurable (stp : Fin d × Bool → Site d) := measurable_of_countable _
  have hpi : (Measure.pi fun _ : Fin n => stepLaw d)
      = (Measure.pi fun _ : Fin n => unif d).map (fun a i => stp (a i)) := by
    rw [stepLaw_eq_map hd]
    exact (Measure.pi_map_pi fun _ => hm.aemeasurable).symm
  have hset : MeasurableSet {e : Fin n → Site d | ∑ i, e i = x} :=
    (Set.to_countable _).measurableSet
  have hpre : (fun (a : Fin n → Fin d × Bool) i => stp (a i)) ⁻¹' {e | ∑ i, e i = x}
      = ((Finset.univ.filter fun a : Fin n → Fin d × Bool => S a = x : Finset _) : Set _) := by
    ext a
    rw [Finset.coe_filter]
    simp [S]
  have hsing (a : Fin n → Fin d × Bool) :
      (Measure.pi fun _ : Fin n => unif d).real {a} = ((2 * (d : ℝ)) ^ n)⁻¹ := by
    rw [measureReal_def, Measure.pi_singleton]
    simp only [unif_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [inv_pow]; push_cast; rfl
  rw [hpi, map_measureReal_apply (measurable_of_countable _) hset, hpre,
    ← sum_measureReal_singleton]
  simp only [hsing, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 1
  rw [cnt, Finset.sum_boole]
  simp only [zero_add, S]
  congr

lemma cnt_shift (n : ℕ) (u x : Site d) : cnt d n u x = cnt d n 0 (x - u) := by
  unfold cnt
  refine Finset.sum_congr rfl fun s _ => ?_
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  rw [zero_add, eq_sub_iff_add_eq']

/-- A bound for all points at one time holds, after scaling, at all later times. -/
lemma cnt_mono {m : ℕ} {B : ℝ} (h : ∀ x : Site d, cnt d m 0 x ≤ B * (2 * (d : ℝ)) ^ m)
    (h' : m ≤ n) (x : Site d) : cnt d n 0 x ≤ B * (2 * (d : ℝ)) ^ n := by
  induction n, h' using Nat.le_induction generalizing x with
  | base => exact h x
  | succ n _ ih =>
    rw [cnt_succ]
    refine (Finset.sum_le_sum fun t _ => ?_).trans
      (b := ∑ _t : Fin d × Bool, B * (2 * (d : ℝ)) ^ n) (le_of_eq ?_)
    · rw [cnt_shift]; exact ih _
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, pow_succ]
      push_cast; ring

/-- The word with all signs reversed. -/
def flp (d n : ℕ) : (Fin n → Fin d × Bool) ≃ (Fin n → Fin d × Bool) :=
  Function.Involutive.toPerm (fun a i => ((a i).1, !(a i).2)) fun a => by
    funext i; simp

lemma S_flp (a : Fin n → Fin d × Bool) : S (flp d n a) = -S a := by
  unfold S
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change stp ((a i).1, !(a i).2) = -stp (a i)
  unfold stp
  rw [← Pi.single_neg]
  congr 1
  cases (a i).2 <;> simp [sg]

lemma cnt_add (m k : ℕ) (x : Site d) :
    cnt d (m + k) 0 x = ∑ a : Fin m → Fin d × Bool, ∑ b : Fin k → Fin d × Bool,
      if S a + S b = x then 1 else 0 := by
  rw [cnt, ← (Fin.appendEquiv m k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  simp [Fin.appendEquiv, Fin.sum_univ_add, S]

/-- At an even time the most likely point is the origin. -/
lemma cnt_double_le (j : ℕ) (x : Site d) : cnt d (j + j) 0 x ≤ cnt d (j + j) 0 0 := by
  classical
  set c : Site d → ℝ := fun y => ∑ b : Fin j → Fin d × Bool, if S b = y then 1 else 0 with hc
  set I := Finset.univ.image (S : (Fin j → Fin d × Bool) → Site d) with hI
  set Y := I ∪ I.image (fun y => x - y) with hY
  have hmem (a : Fin j → Fin d × Bool) : S a ∈ Y :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hfib (g : Site d → ℝ) : ∑ a : Fin j → Fin d × Bool, g (S a) = ∑ y ∈ Y, c y * g y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := S) (t := Y) (fun a _ => hmem a)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hc]
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h]
    · rfl
  have hlhs : cnt d (j + j) 0 x = ∑ y ∈ Y, c y * c (x - y) := by
    rw [cnt_add, ← hfib fun y => c (x - y)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    rw [eq_sub_iff_add_eq']
  have hrhs : cnt d (j + j) 0 0 = ∑ y ∈ Y, c y * c y := by
    rw [cnt_add, ← hfib c]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc, ← (flp d j).sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    rw [S_flp, ← sub_eq_add_neg, sub_eq_zero, eq_comm]
  have hsymm : ∑ y ∈ Y, c (x - y) * c (x - y) = ∑ y ∈ Y, c y * c y := by
    have hinv : ∀ y ∈ Y, x - y ∈ Y := by
      intro y hy
      rcases Finset.mem_union.1 hy with h | h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
        rw [sub_sub_cancel]
        exact Finset.mem_union_left _ hz
    exact Finset.sum_nbij' (fun y => x - y) (fun y => x - y) hinv hinv
      (fun y _ => sub_sub_cancel _ _) (fun y _ => sub_sub_cancel _ _) (fun _ _ => rfl)
  rw [hlhs, hrhs]
  have h2 : ∑ y ∈ Y, 2 * (c y * c (x - y))
      ≤ ∑ y ∈ Y, (c y * c y + c (x - y) * c (x - y)) :=
    Finset.sum_le_sum fun y _ => by nlinarith [sq_nonneg (c y - c (x - y))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsymm] at h2
  linarith

lemma cnt_return_le (j : ℕ) (hd : 0 < d) :
    cnt d (2 * j) 0 0 ≤ (j : ℝ) ^ (2 * j) / (d : ℝ) ^ j * (2 * (d : ℝ)) ^ (2 * j) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((evenW d (2 * j)).card : ℝ) ≤ (d : ℝ) ^ j * (j : ℝ) ^ (2 * j) := by
    exact_mod_cast card_even_le j hd
  have h2 : ((balW (2 * j)).card : ℝ) ≤ (2 : ℝ) ^ (2 * j) := by
    have : (balW (2 * j)).card ≤ 2 ^ (2 * j) :=
      (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast this
  refine (cnt_le d (2 * j)).trans ((mul_le_mul h1 h2 (Nat.cast_nonneg _)
    (by positivity)).trans (le_of_eq ?_))
  rw [mul_pow, two_mul j, pow_add (d : ℝ)]
  field_simp

end PointBound

open PointBound in
theorem PointBoundStmt_holds : PointBoundStmt := by
  intro j
  refine ⟨(j : ℝ) ^ (2 * j) + 1, by positivity, fun d hd n hn x => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hbase : ∀ y : Site d, cnt d (2 * j) 0 y
      ≤ (j : ℝ) ^ (2 * j) / (d : ℝ) ^ j * (2 * (d : ℝ)) ^ (2 * j) := by
    intro y
    refine le_trans ?_ (cnt_return_le j hd)
    rw [two_mul]
    exact cnt_double_le j y
  rw [prob_eq hd, div_le_iff₀ (by positivity)]
  refine (cnt_mono hbase hn x).trans ?_
  gcongr
  linarith

end ArwHighDim.Seeded
