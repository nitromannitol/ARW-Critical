/-
A square of a bounded number of periods meets each class modulo `qℤ²` a bounded number of times, so the sum of
a nonnegative periodic function on it is at most a constant times the sum over one period.
-/
import FinalRotors.J4
import FinalRotors.G1a0

namespace FinalRotors

open LaplacianGrowth hiding Z2
open AlignedRotor Complex

namespace J4Cover

theorem toC_mulG (q z : Z2) : toC (mulG q z) = toC q * toC z := by
  apply Complex.ext <;> simp [toC, mulG, Complex.mul_re, Complex.mul_im]

theorem win_finite (M : ℝ) (q x : Z2) : (win M q x).Finite := by
  refine Set.Finite.subset (Set.finite_Icc (x - fun _ => ⌈M * ‖toC q‖⌉) (x + fun _ => ⌈M * ‖toC q‖⌉))
    fun y hy => ?_
  have h : ∀ i, -⌈M * ‖toC q‖⌉ ≤ y i - x i ∧ y i - x i ≤ ⌈M * ‖toC q‖⌉ := by
    intro i
    have hi := abs_le.1 ((hy i).trans (Int.le_ceil _))
    constructor
    · exact_mod_cast hi.1
    · exact_mod_cast hi.2
  constructor
  · intro i
    simp only [Pi.sub_apply]
    linarith [(h i).1]
  · intro i
    simp only [Pi.add_apply]
    linarith [(h i).2]

/-- Two points of the square in the same class differ by `q` times a bounded Gaussian integer. -/
theorem shift_bound {M : ℝ} {q x0 y y0 d : Z2} (hq : toC q ≠ 0) (hy : y ∈ win M q x0) (hy0 : y0 ∈ win M q x0)
    (h : y = y0 + mulG q d) (i : Fin 2) : |(d i : ℝ)| ≤ 4 * M := by
  have hd : ∀ j, |(y j : ℝ) - y0 j| ≤ 2 * (M * ‖toC q‖) := by
    intro j
    have h1 := abs_sub_le (y j : ℝ) (x0 j) (y0 j)
    rw [abs_sub_comm (x0 j : ℝ)] at h1
    linarith [hy j, hy0 j]
  have hn : ‖toC q‖ * ‖toC d‖ ≤ ‖toC q‖ * (4 * M) := by
    have e : toC q * toC d = toC y - toC y0 := by
      have hs : toC (y0 + mulG q d) = toC y0 + toC (mulG q d) := by
        apply Complex.ext <;> simp [toC]
      rw [h, hs, toC_mulG]
      ring
    rw [← norm_mul, e]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have a : |(toC y - toC y0).re| ≤ 2 * (M * ‖toC q‖) := hd 0
    have b : |(toC y - toC y0).im| ≤ 2 * (M * ‖toC q‖) := hd 1
    linarith
  have hd4 : ‖toC d‖ ≤ 4 * M := le_of_mul_le_mul_left hn (norm_pos_iff.2 hq)
  refine le_trans ?_ hd4
  fin_cases i
  · exact Complex.abs_re_le_norm (toC d)
  · exact Complex.abs_im_le_norm (toC d)

end J4Cover

open J4Cover in
theorem j4_cover_holds : j4_cover := by
  intro M
  set m : ℤ := ⌈4 * max M 0⌉ with hm
  set box : Finset Z2 := Finset.Icc (fun _ => -m) (fun _ => m) with hbox
  refine ⟨box.card, Nat.cast_nonneg _, fun q hq x0 f hf hper => ?_⟩
  have hqc : toC q ≠ 0 := norm_pos_iff.1 (by linarith)
  have hq0 : q ≠ 0 := by
    rintro rfl
    apply hqc
    apply Complex.ext <;> simp [toC]
  have hW := win_finite M q x0
  have hF := G1a0.fund_finite hq0
  rw [finsum_mem_eq_finite_toFinset_sum _ hW, finsum_mem_eq_finite_toFinset_sum _ hF]
  have hmaps : ∀ y ∈ hW.toFinset, G1a0.red q y ∈ hF.toFinset := fun y _ => by
    rw [Set.Finite.mem_toFinset]
    exact G1a0.red_mem hq0 y
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  set S := hW.toFinset.filter fun y => G1a0.red q y = r with hS
  have hval : ∀ y ∈ S, f y = f r := by
    intro y hy
    have h := hper (G1a0.red q y) ![G1a0.ra q y / G1a0.nq q, G1a0.rb q y / G1a0.nq q]
    rw [← G1a0.eq_red_add] at h
    rw [h, (Finset.mem_filter.1 hy).2]
  have hcard : S.card ≤ box.card := by
    rcases S.eq_empty_or_nonempty with he | ⟨y0, hy0⟩
    · simp [he]
    have hsub : S ⊆ box.image fun d => y0 + mulG q d := by
      intro y hy
      obtain ⟨hyW, hyr⟩ := Finset.mem_filter.1 hy
      obtain ⟨hyW0, hyr0⟩ := Finset.mem_filter.1 hy0
      rw [Set.Finite.mem_toFinset] at hyW hyW0
      set z : Z2 → Z2 := fun v => ![G1a0.ra q v / G1a0.nq q, G1a0.rb q v / G1a0.nq q] with hz
      have e : ∀ v, v = G1a0.red q v + mulG q (z v) := G1a0.eq_red_add q
      have hyd : y = y0 + mulG q (z y - z y0) := by
        have h1 := e y
        have h2 := e y0
        rw [hyr] at h1
        rw [hyr0] at h2
        rw [sub_eq_add_neg (z y), G1a0.mulG_add, G1a0.mulG_neg]
        conv_lhs => rw [h1]
        conv_rhs => arg 1; rw [h2]
        abel
      rw [Finset.mem_image]
      refine ⟨z y - z y0, ?_, hyd.symm⟩
      have hb : ∀ i, -m ≤ (z y - z y0) i ∧ (z y - z y0) i ≤ m := by
        intro i
        have h := shift_bound hqc hyW hyW0 hyd i
        have h' : |(((z y - z y0) i : ℤ) : ℝ)| ≤ (m : ℝ) :=
          h.trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans (Int.le_ceil _))
        rw [abs_le] at h'
        exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩
      rw [hbox, Finset.mem_Icc]
      exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf r)

end FinalRotors

#print axioms FinalRotors.j4_cover_holds
