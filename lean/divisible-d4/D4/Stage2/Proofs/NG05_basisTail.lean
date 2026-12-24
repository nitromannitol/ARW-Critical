/-
NG05: an orthonormal family of test functions, the first nonnegative, in which the rescaled
occupations have uniformly small tails (l.1612-1624).

Route.  The family is the Hilbert basis of `L²(ℝ⁴)` made of test functions
(`Shared/TestBasis.lean`).  The rescaled occupations form a totally bounded set of `L²(ℝ⁴)`:
translations are controlled by the discrete energy, cube averages approximate uniformly, and the
Gaussian tail confines everything to a box.  On a totally bounded set the tails of a Hilbert basis
tend to zero uniformly.
-/
import D4.Stage2.Proofs.Shared.TestBasis

open MeasureTheory Filter Set
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

/-! ### The cells -/

private def NG05_cell (N : ℝ) (y : Z4) : Set (Fin 4 → ℝ) :=
  Set.univ.pi fun i => Ico ((y i : ℝ) / N) (((y i : ℝ) + 1) / N)

private theorem NG05_mem_cell {N : ℝ} (hN : 0 < N) (y : Z4) (x : Fin 4 → ℝ) :
    x ∈ NG05_cell N y ↔ ∀ i, ⌊N * x i⌋ = y i := by
  simp only [NG05_cell, Set.mem_univ_pi, Set.mem_Ico, Int.floor_eq_iff]
  refine forall_congr' fun i => ?_
  rw [div_le_iff₀' hN, lt_div_iff₀' hN]

private theorem NG05_cell_meas (N : ℝ) (y : Z4) : MeasurableSet (NG05_cell N y) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem NG05_cell_vol {N : ℝ} (hN : 0 < N) (y : Z4) :
    volume (NG05_cell N y) = ENNReal.ofReal (N⁻¹ ^ 4) := by
  unfold NG05_cell
  rw [Real.volume_pi_Ico]
  have h : ∀ i : Fin 4, ((y i : ℝ) + 1) / N - (y i : ℝ) / N = N⁻¹ := by
    intro i; field_simp; ring
  simp only [h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (inv_nonneg.2 hN.le)]

private theorem NG05_cell_disj {N : ℝ} (hN : 0 < N) :
    Pairwise (Function.onFun Disjoint (NG05_cell N)) := by
  intro y z hyz
  refine Set.disjoint_left.2 fun x hy hz => hyz ?_
  funext i
  rw [← (NG05_mem_cell hN y x).1 hy i, ← (NG05_mem_cell hN z x).1 hz i]

private theorem NG05_split {N : ℝ} (hN : 0 < N) (F : (Fin 4 → ℝ) → ℝ≥0∞) :
    ∫⁻ x, F x = ∑' y : Z4, ∫⁻ x in NG05_cell N y, F x := by
  have h : (⋃ y : Z4, NG05_cell N y) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun i => ⌊N * x i⌋, ?_⟩
    exact (NG05_mem_cell hN _ x).2 fun _ => rfl
  rw [← lintegral_iUnion (NG05_cell_meas N) (NG05_cell_disj hN), h, Measure.restrict_univ]

private theorem NG05_step {N : ℝ} (hN : 0 < N) (φ : Z4 → ℝ≥0∞) :
    ∫⁻ x : Fin 4 → ℝ, φ (fun i => ⌊N * x i⌋)
      = (∑' y, φ y) * ENNReal.ofReal (N⁻¹ ^ 4) := by
  rw [NG05_split hN, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  have h : ∀ x ∈ NG05_cell N y, φ (fun i => ⌊N * x i⌋) = φ y := fun x hx => by
    rw [funext ((NG05_mem_cell hN y x).1 hx)]
  rw [setLIntegral_congr_fun (NG05_cell_meas N y) h, setLIntegral_const, NG05_cell_vol hN]

/-! ### The translation estimate -/

private noncomputable def NG05_G (N : ℝ) (g : Z4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  N ^ 2 * g (fun i => ⌊N * x i⌋)

private theorem NG05_G_meas (N : ℝ) (g : Z4 → ℝ) : Measurable (NG05_G N g) := by
  have h1 : Measurable fun x : Fin 4 → ℝ => (fun i => ⌊N * x i⌋ : Z4) :=
    Measurable.of_eval fun i =>
      Int.measurable_floor.comp (((measurable_pi_apply (X := fun _ : Fin 4 => ℝ) i)).const_mul N)
  exact ((measurable_of_countable g).comp h1).const_mul _

private theorem NG05_lattice (g : Z4 → ℝ) (j : Fin 4) (k : ℤ) :
    ∑' y : Z4, ENNReal.ofReal ((g (y + Pi.single j k) - g y) ^ 2)
      ≤ ENNReal.ofReal ((k : ℝ) ^ 2)
        * ∑' y : Z4, ENNReal.ofReal ((g (y + Pi.single j 1) - g y) ^ 2) := by
  set E := ∑' y : Z4, ENNReal.ofReal ((g (y + Pi.single j 1) - g y) ^ 2) with hE
  have hshift : ∀ v : Z4,
      ∑' y : Z4, ENNReal.ofReal ((g (y + v + Pi.single j 1) - g (y + v)) ^ 2) = E := fun v =>
    (Equiv.addRight v).tsum_eq fun y => ENNReal.ofReal ((g (y + Pi.single j 1) - g y) ^ 2)
  have hnat : ∀ n : ℕ, ∑' y : Z4, ENNReal.ofReal ((g (y + Pi.single j (n : ℤ)) - g y) ^ 2)
      ≤ ENNReal.ofReal ((n : ℝ) ^ 2) * E := by
    intro n
    have hpt : ∀ y : Z4, ENNReal.ofReal ((g (y + Pi.single j (n : ℤ)) - g y) ^ 2)
        ≤ ENNReal.ofReal n * ∑ i ∈ Finset.range n, ENNReal.ofReal
          ((g (y + Pi.single j (i : ℤ) + Pi.single j 1) - g (y + Pi.single j (i : ℤ))) ^ 2) := by
      intro y
      have hsum : ∑ i ∈ Finset.range n,
          (g (y + Pi.single j (i : ℤ) + Pi.single j 1) - g (y + Pi.single j (i : ℤ)))
            = g (y + Pi.single j (n : ℤ)) - g y := by
        have h1 : ∀ i : ℕ, y + Pi.single j (i : ℤ) + Pi.single j 1
            = y + Pi.single j (((i + 1 : ℕ)) : ℤ) := fun i => by
          rw [add_assoc, ← Pi.single_add, Nat.cast_add, Nat.cast_one]
        simp only [h1]
        refine (Finset.sum_range_sub (fun i : ℕ => g (y + Pi.single j (i : ℤ))) n).trans ?_
        simp
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← hsum]
      refine ENNReal.ofReal_le_ofReal ?_
      have := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i : ℕ =>
        g (y + Pi.single j (i : ℤ) + Pi.single j 1) - g (y + Pi.single j (i : ℤ)))
      simpa using this
    refine (ENNReal.tsum_le_tsum hpt).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp only [hshift]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), sq]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [Int.cast_natCast]
    exact hnat n
  · have h1 : ∑' y : Z4, ENNReal.ofReal ((g (y + Pi.single j (-(n : ℤ))) - g y) ^ 2)
        = ∑' y : Z4, ENNReal.ofReal ((g (y + Pi.single j (n : ℤ)) - g y) ^ 2) := by
      refine ((Equiv.addRight (Pi.single j (n : ℤ) : Z4)).tsum_eq fun y =>
        ENNReal.ofReal ((g (y + Pi.single j (-(n : ℤ))) - g y) ^ 2)).symm.trans ?_
      refine tsum_congr fun y => ?_
      simp only [Equiv.coe_addRight]
      rw [add_assoc, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero, sub_sq_comm]
    rw [h1, Int.cast_neg, Int.cast_natCast, neg_sq]
    exact hnat n

private theorem NG05_one {N : ℝ} (hN : 0 < N) (g : Z4 → ℝ) (j : Fin 4) (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((NG05_G N g (x + Pi.single j s) - NG05_G N g x) ^ 2)
      ≤ ENNReal.ofReal ((N * s) ^ 2 + |N * s|)
        * ∑' y : Z4, ENNReal.ofReal ((g (y + Pi.single j 1) - g y) ^ 2) := by
  set m : ℤ := ⌊N * s⌋ with hm
  set f : ℝ := Int.fract (N * s) with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have htm : N * s = m + f := (Int.floor_add_fract (N * s)).symm
  set d : ℤ → Z4 → ℝ := fun k y => g (y + Pi.single j k) - g y with hd
  have hcell : ∀ y : Z4,
      ∫⁻ x in NG05_cell N y,
          ENNReal.ofReal ((NG05_G N g (x + Pi.single j s) - NG05_G N g x) ^ 2)
        = ENNReal.ofReal (1 - f) * ENNReal.ofReal (d m y ^ 2)
          + ENNReal.ofReal f * ENNReal.ofReal (d (m + 1) y ^ 2) := by
    intro y
    set S : Set (Fin 4 → ℝ) := {x | x j < ((y j : ℝ) + (1 - f)) / N} with hS
    have hSm : MeasurableSet S := measurableSet_lt (measurable_pi_apply j) measurable_const
    have hval : ∀ x ∈ NG05_cell N y, ∀ k : ℤ, ⌊N * (x j + s)⌋ = y j + k →
        (NG05_G N g (x + Pi.single j s) - NG05_G N g x) ^ 2 = (N ^ 2) ^ 2 * d k y ^ 2 := by
      intro x hx k hk
      have h0 := (NG05_mem_cell hN y x).1 hx
      have h1 : (fun i => ⌊N * (x + Pi.single j s : Fin 4 → ℝ) i⌋ : Z4) = y + Pi.single j k := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [hk]
        · simp [hi, h0 i]
      have h2 : (fun i => ⌊N * x i⌋ : Z4) = y := funext h0
      simp only [NG05_G, h1, h2, hd]
      ring
    have hfl : ∀ x ∈ NG05_cell N y,
        (x ∈ S → ⌊N * (x j + s)⌋ = y j + m) ∧ (x ∉ S → ⌊N * (x j + s)⌋ = y j + (m + 1)) := by
      intro x hx
      have h0 := (NG05_mem_cell hN y x).1 hx j
      rw [Int.floor_eq_iff] at h0
      constructor
      · intro h
        have h' : N * x j < y j + (1 - f) := by
          have := (lt_div_iff₀' hN).1 h; linarith
        rw [Int.floor_eq_iff, mul_add, htm]
        push_cast
        constructor <;> linarith [h0.1, h0.2]
      · intro h
        have h' : (y j : ℝ) + (1 - f) ≤ N * x j := by
          have := (div_le_iff₀' hN).1 (not_lt.1 h); linarith
        rw [Int.floor_eq_iff, mul_add, htm]
        push_cast
        constructor <;> linarith [h0.1, h0.2]
    have hA : NG05_cell N y ∩ S = Set.univ.pi fun i => Ico ((y i : ℝ) / N)
        ((if i = j then (y j : ℝ) + (1 - f) else (y i : ℝ) + 1) / N) := by
      ext x
      simp only [NG05_cell, mem_inter_iff, Set.mem_univ_pi, mem_Ico, hS, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ i
        refine ⟨(h1 i).1, ?_⟩
        split_ifs with hi
        · subst hi; exact h2
        · exact (h1 i).2
      · intro h
        refine ⟨fun i => ⟨(h i).1, ?_⟩, by simpa using (h j).2⟩
        have h2 := (h i).2
        split_ifs at h2 with hi
        · subst hi
          exact h2.trans_le (by gcongr; linarith)
        · exact h2
    have hvolA : volume (NG05_cell N y ∩ S) = ENNReal.ofReal (N⁻¹ ^ 4 * (1 - f)) := by
      rw [hA, Real.volume_pi_Ico]
      have h1 : ∀ i : Fin 4, (if i = j then (y j : ℝ) + (1 - f) else (y i : ℝ) + 1) / N
          - (y i : ℝ) / N = N⁻¹ * (if i = j then 1 - f else 1) := by
        intro i
        split_ifs with hi
        · subst hi; field_simp; ring
        · field_simp; ring
      simp only [h1]
      rw [← ENNReal.ofReal_prod_of_nonneg, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Finset.prod_ite_eq' Finset.univ j fun _ => 1 - f,
        ite_eq_left (Finset.mem_univ j)]
      intro i _
      refine mul_nonneg (inv_nonneg.2 hN.le) ?_
      split_ifs <;> linarith
    have hvolB : volume (NG05_cell N y \ S) = ENNReal.ofReal (N⁻¹ ^ 4 * f) := by
      have h1 := measure_inter_add_sdiff (μ := volume) (NG05_cell N y) hSm
      rw [hvolA, NG05_cell_vol hN] at h1
      have h2 : ENNReal.ofReal (N⁻¹ ^ 4) = ENNReal.ofReal (N⁻¹ ^ 4 * (1 - f))
          + ENNReal.ofReal (N⁻¹ ^ 4 * f) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (by linarith))
          (mul_nonneg (by positivity) hf0)]
        congr 1; ring
      rw [h2] at h1
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 h1
    have hN4 : ∀ (u r : ℝ), 0 ≤ u → 0 ≤ r →
        ENNReal.ofReal ((N ^ 2) ^ 2 * u) * ENNReal.ofReal (N⁻¹ ^ 4 * r)
          = ENNReal.ofReal r * ENNReal.ofReal u := by
      intro u r hu hr
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hu), ← ENNReal.ofReal_mul hr]
      congr 1
      field_simp
    rw [← lintegral_inter_add_sdiff _ (NG05_cell N y) hSm]
    have hIA : ∀ x ∈ NG05_cell N y ∩ S,
        ENNReal.ofReal ((NG05_G N g (x + Pi.single j s) - NG05_G N g x) ^ 2)
          = ENNReal.ofReal ((N ^ 2) ^ 2 * d m y ^ 2) := fun x hx => by
      rw [hval x hx.1 m ((hfl x hx.1).1 hx.2)]
    have hIB : ∀ x ∈ NG05_cell N y \ S,
        ENNReal.ofReal ((NG05_G N g (x + Pi.single j s) - NG05_G N g x) ^ 2)
          = ENNReal.ofReal ((N ^ 2) ^ 2 * d (m + 1) y ^ 2) := fun x hx => by
      rw [hval x hx.1 (m + 1) ((hfl x hx.1).2 hx.2)]
    rw [setLIntegral_congr_fun ((NG05_cell_meas N y).inter hSm) hIA,
      setLIntegral_congr_fun ((NG05_cell_meas N y).diff hSm) hIB,
      setLIntegral_const, setLIntegral_const, hvolA, hvolB,
      hN4 _ _ (sq_nonneg _) (by linarith), hN4 _ _ (sq_nonneg _) hf0]
  set E := ∑' y : Z4, ENNReal.ofReal ((g (y + Pi.single j 1) - g y) ^ 2) with hE
  rw [NG05_split hN]
  simp only [hcell]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine (add_le_add (mul_le_mul_right (NG05_lattice g j m) _)
    (mul_le_mul_right (NG05_lattice g j (m + 1)) _)).trans ?_
  rw [← hE, ← mul_assoc, ← mul_assoc, ← add_mul,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hf0,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg hf0 (sq_nonneg _))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : (1 - f) * (m : ℝ) ^ 2 + f * ((m + 1 : ℤ) : ℝ) ^ 2 = (N * s) ^ 2 + f * (1 - f) := by
    rw [htm]; push_cast; ring
  have h2 : f * (1 - f) ≤ |N * s| := by
    rcases le_or_gt 0 (N * s) with h | h
    · rw [abs_of_nonneg h]
      have h3 : f ≤ N * s := by
        have : (0 : ℝ) ≤ m := by exact_mod_cast Int.floor_nonneg.2 h
        linarith
      nlinarith
    · rw [abs_of_neg h]
      have h3 : (m : ℝ) ≤ -1 := by
        have : m < 0 := Int.floor_lt.2 (by simpa using h)
        have : m ≤ -1 := by omega
        exact_mod_cast this
      have h4 : 1 - f ≤ -(N * s) := by linarith
      nlinarith
  linarith

private theorem NG05_translate {N C c : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C) {g : Z4 → ℝ}
    (hg : GradientClass N C c g) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : Fin 4 → ℝ)
    (hh : ∀ i, |h i| ≤ δ) :
    ∫⁻ x, ENNReal.ofReal ((NG05_G N g (x + h) - NG05_G N g x) ^ 2)
      ≤ ENNReal.ofReal (32 * C * δ) := by
  have hN0 : 0 < N := by linarith
  have hsq : ∀ (i : Fin 4) (y : Z4), (g (y + Pi.single i 1) - g y) ^ 2
      ≤ 2 * (C / N ^ 2) * (g (y + Pi.single i 1) + g y) := by
    intro i y
    have a1 := hg.nonneg (y + Pi.single i 1)
    have a2 := hg.le (y + Pi.single i 1)
    have b1 := hg.nonneg y
    have b2 := hg.le y
    nlinarith [mul_le_mul_of_nonneg_left a2 a1, mul_le_mul_of_nonneg_left b2 b1,
      mul_nonneg a1 b1]
  have hsum1 : ∀ i : Fin 4, Summable fun y : Z4 => (g (y + Pi.single i 1) - g y) ^ 2 := by
    intro i
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hsq i) (Summable.mul_left _ ?_)
    exact ((Equiv.addRight (Pi.single i 1 : Z4)).summable_iff.2 hg.summable).add hg.summable
  have hE : ∀ j : Fin 4, ∑' y : Z4, ENNReal.ofReal ((g (y + Pi.single j 1) - g y) ^ 2)
      ≤ ENNReal.ofReal (C / N ^ 2) := by
    intro j
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hsum1 j)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hg.energy)
    refine (hsum1 j).tsum_le_tsum (fun y => ?_) (summable_sum fun i _ => hsum1 i)
    exact Finset.single_le_sum (f := fun i : Fin 4 => (g (y + Pi.single i 1) - g y) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hone : ∀ j : Fin 4,
      ∫⁻ x, ENNReal.ofReal ((NG05_G N g (x + Pi.single j (h j)) - NG05_G N g x) ^ 2)
        ≤ ENNReal.ofReal (2 * C * δ) := by
    intro j
    refine (NG05_one hN0 g j (h j)).trans ((mul_le_mul_right (hE j) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |N * h j| ≤ N * δ := by
      rw [abs_mul, abs_of_pos hN0]; exact mul_le_mul_of_nonneg_left (hh j) hN0.le
    have h2 : (N * h j) ^ 2 ≤ (N * δ) ^ 2 := sq_le_sq.2 (h1.trans (le_abs_self _))
    calc ((N * h j) ^ 2 + |N * h j|) * (C / N ^ 2)
        ≤ ((N * δ) ^ 2 + N * δ) * (C / N ^ 2) := by gcongr
      _ = C * δ * δ + C * δ / N := by field_simp
      _ ≤ 2 * C * δ := by
        have h3 : C * δ / N ≤ C * δ := div_le_self (mul_nonneg hC hδ0) hN
        have h4 : C * δ * δ ≤ C * δ := mul_le_of_le_one_right (mul_nonneg hC hδ0) hδ1
        linarith
  set p : ℕ → Fin 4 → ℝ := fun k i => if i.val < k then h i else 0 with hp
  have hp0 : p 0 = 0 := by funext i; simp [hp]
  have hp4 : p 4 = h := by funext i; simp [hp, i.isLt]
  have hps : ∀ j : Fin 4, p (j.val + 1) = p j.val + Pi.single j (h j) := by
    intro j; funext i
    by_cases hi : i = j
    · subst hi; simp [hp]
    · have h1 : i.val ≠ j.val := fun e => hi (Fin.ext e)
      have h2 : (i.val < j.val + 1) = (i.val < j.val) := propext (by omega)
      simp [hp, hi, h2]
  have hpt : ∀ x, ENNReal.ofReal ((NG05_G N g (x + h) - NG05_G N g x) ^ 2)
      ≤ 4 * ∑ j : Fin 4, ENNReal.ofReal
        ((NG05_G N g (x + p j.val + Pi.single j (h j)) - NG05_G N g (x + p j.val)) ^ 2) := by
    intro x
    have hsum : ∑ j : Fin 4,
        (NG05_G N g (x + p j.val + Pi.single j (h j)) - NG05_G N g (x + p j.val))
          = NG05_G N g (x + h) - NG05_G N g x := by
      have h1 : ∀ j : Fin 4, x + p j.val + Pi.single j (h j) = x + p (j.val + 1) := fun j => by
        rw [hps j, add_assoc]
      simp only [h1]
      rw [Fin.sum_univ_eq_sum_range (fun k => NG05_G N g (x + p (k + 1)) - NG05_G N g (x + p k)),
        Finset.sum_range_sub (fun k => NG05_G N g (x + p k)), hp4, hp0, add_zero]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin 4 =>
      NG05_G N g (x + p j.val + Pi.single j (h j)) - NG05_G N g (x + p j.val))
    simpa using this
  have hm : ∀ j : Fin 4, Measurable fun x => ENNReal.ofReal
      ((NG05_G N g (x + p j.val + Pi.single j (h j)) - NG05_G N g (x + p j.val)) ^ 2) := by
    intro j
    exact ((((NG05_G_meas N g).comp ((measurable_id.add_const _).add_const _)).sub
      ((NG05_G_meas N g).comp (measurable_id.add_const _))).pow_const 2).ennreal_ofReal
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum _ fun j _ => hm j]
  have hj : ∀ j : Fin 4, ∫⁻ x, ENNReal.ofReal
      ((NG05_G N g (x + p j.val + Pi.single j (h j)) - NG05_G N g (x + p j.val)) ^ 2)
        ≤ ENNReal.ofReal (2 * C * δ) := by
    intro j
    have e := lintegral_add_right_eq_self (μ := (volume : Measure (Fin 4 → ℝ)))
      (fun z : Fin 4 → ℝ => ENNReal.ofReal
        ((NG05_G N g (z + Pi.single j (h j)) - NG05_G N g z) ^ 2)) (p j.val)
    exact e.trans_le (hone j)
  refine (mul_le_mul_right (Finset.sum_le_sum fun j _ => hj j) _).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    show (4 : ℝ≥0∞) * ((4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-! ### Total boundedness -/

private theorem NG05_bounds {N C c : ℝ} (hN : 1 ≤ N) {g : Z4 → ℝ} (hg : GradientClass N C c g)
    (x : Fin 4 → ℝ) : 0 ≤ NG05_G N g x ∧ NG05_G N g x ≤ C := by
  have hN0 : 0 < N := by linarith
  refine ⟨mul_nonneg (sq_nonneg _) (hg.nonneg _), ?_⟩
  have h := mul_le_mul_of_nonneg_left (hg.le (fun i => ⌊N * x i⌋)) (sq_nonneg N)
  rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hN0.ne')] at h

private theorem NG05_tail {N C c : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C) {g : Z4 → ℝ}
    (hg : GradientClass N C c g) (L : ℕ) (hL : 2 ≤ L) :
    ∫⁻ x in {x : Fin 4 → ℝ | ∃ i, x i < -(L : ℝ) ∨ (L : ℝ) ≤ x i},
        ENNReal.ofReal (NG05_G N g x ^ 2)
      ≤ ENNReal.ofReal (C ^ 2 * Real.exp (-(c * ((L : ℝ) - 2) ^ 2))) := by
  have hN0 : 0 < N := by linarith
  set R : ℝ := (L : ℝ) - 2 with hR
  have hR0 : 0 ≤ R := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  set φ : Z4 → ℝ := fun y => if R * N < ‖toE y‖ then g y else 0 with hφ
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => by
    simp only [hφ]; split_ifs
    exacts [hg.nonneg y, le_rfl]
  have hφs : Summable φ := Summable.of_nonneg_of_le hφ0
    (fun y => by
      simp only [hφ]; split_ifs
      exacts [le_rfl, hg.nonneg y]) hg.summable
  have hpt : ∀ x ∈ {x : Fin 4 → ℝ | ∃ i, x i < -(L : ℝ) ∨ (L : ℝ) ≤ x i},
      ENNReal.ofReal (NG05_G N g x ^ 2)
        ≤ ENNReal.ofReal (C * N ^ 2 * φ (fun i => ⌊N * x i⌋)) := by
    intro x hx
    obtain ⟨i, hi⟩ := hx
    have hfar : R * N < ‖toE (fun k => ⌊N * x k⌋)‖ := by
      have h1 : ‖((⌊N * x i⌋ : ℤ) : ℝ)‖ ≤ ‖toE (fun k => ⌊N * x k⌋)‖ :=
        PiLp.norm_apply_le (toE (fun k => ⌊N * x k⌋)) i
      rw [Real.norm_eq_abs] at h1
      refine lt_of_lt_of_le ?_ h1
      have h2 := Int.floor_le (N * x i)
      have h3 := Int.lt_floor_add_one (N * x i)
      rcases hi with hi | hi
      · have h4 : N * x i < N * (-(L : ℝ)) := mul_lt_mul_of_pos_left hi hN0
        refine lt_of_lt_of_le ?_ (neg_le_abs _)
        simp only [hR]; nlinarith
      · have h4 : N * (L : ℝ) ≤ N * x i := mul_le_mul_of_nonneg_left hi hN0.le
        refine lt_of_lt_of_le ?_ (le_abs_self _)
        simp only [hR]; nlinarith
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := NG05_bounds hN hg x
    have : φ (fun i => ⌊N * x i⌋) = g (fun i => ⌊N * x i⌋) := ite_eq_left hfar
    rw [this, sq]
    refine (mul_le_mul_of_nonneg_right hb.2 hb.1).trans (le_of_eq ?_)
    unfold NG05_G; ring
  refine (setLIntegral_mono' ?_ hpt).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  · have : {x : Fin 4 → ℝ | ∃ i, x i < -(L : ℝ) ∨ (L : ℝ) ≤ x i}
        = ⋃ i, ({x | x i < -(L : ℝ)} ∪ {x | (L : ℝ) ≤ x i}) := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_lt (measurable_pi_apply i) measurable_const).union
        (measurableSet_le measurable_const (measurable_pi_apply i))
  rw [NG05_step hN0 (fun y => ENNReal.ofReal (C * N ^ 2 * φ y)),
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun y => mul_nonneg (mul_nonneg hC (sq_nonneg _)) (hφ0 y)) (hφs.mul_left _),
    tsum_mul_left, ← ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (tsum_nonneg hφ0))]
  refine ENNReal.ofReal_le_ofReal ?_
  have ht := hg.tail R hR0
  calc C * N ^ 2 * (∑' y, φ y) * N⁻¹ ^ 4
      ≤ C * N ^ 2 * (C * N ^ 2 * Real.exp (-(c * R ^ 2))) * N⁻¹ ^ 4 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
          (mul_nonneg hC (sq_nonneg _))) (by positivity)
    _ = C ^ 2 * Real.exp (-(c * R ^ 2)) := by field_simp

private theorem NG05_near {N C c : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C) {g : Z4 → ℝ}
    (hg : GradientClass N C c g) (L n : ℕ) (hL : 2 ≤ L) (hn : 1 ≤ n) :
    ∃ a : Z4 → ℝ, (∀ y, a y ∈ Icc 0 C) ∧
      ∫⁻ x, ENNReal.ofReal ((NG05_G N g x
          - ∑ y ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Ico (-((L * n : ℕ) : ℤ)) (L * n : ℕ)),
              (NG05_cell n y).indicator (fun _ => a y) x) ^ 2)
        ≤ ENNReal.ofReal (C ^ 2 * Real.exp (-(c * ((L : ℝ) - 2) ^ 2)) + 512 * C / n) := by
  have hN0 : 0 < N := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set F := Fintype.piFinset (fun _ : Fin 4 => Finset.Ico (-((L * n : ℕ) : ℤ)) (L * n : ℕ)) with hF
  set G := NG05_G N g with hG
  have hGm : Measurable G := NG05_G_meas N g
  have hGb : ∀ x, 0 ≤ G x ∧ G x ≤ C := NG05_bounds hN hg
  have hvol : ∀ y : Z4, volume (NG05_cell n y) = ENNReal.ofReal ((n : ℝ)⁻¹ ^ 4) :=
    NG05_cell_vol hn0
  have hvolR : ∀ y : Z4, volume.real (NG05_cell n y) = (n : ℝ)⁻¹ ^ 4 := fun y => by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
  have hfin : ∀ y : Z4, volume (NG05_cell (n : ℝ) y) ≠ ⊤ := fun y => by
    rw [hvol]; exact ENNReal.ofReal_ne_top
  have hGi : ∀ y : Z4, IntegrableOn G (NG05_cell n y) := by
    intro y
    refine Measure.integrableOn_of_bounded (M := C) (hfin y) hGm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hGb x).1]; exact (hGb x).2
  set a : Z4 → ℝ := fun y => (n : ℝ) ^ 4 * ∫ w in NG05_cell n y, G w with ha
  have haI : ∀ y, a y ∈ Icc 0 C := by
    intro y
    have h1 : 0 ≤ ∫ w in NG05_cell n y, G w :=
      setIntegral_nonneg (NG05_cell_meas _ y) fun w _ => (hGb w).1
    have h2 : ∫ w in NG05_cell n y, G w ≤ C * (n : ℝ)⁻¹ ^ 4 := by
      have := setIntegral_mono_on (hGi y) (integrableOn_const (hfin y)) (NG05_cell_meas _ y)
        (fun w _ => (hGb w).2)
      rwa [setIntegral_const, hvolR, smul_eq_mul, mul_comm] at this
    refine ⟨mul_nonneg (by positivity) h1, ?_⟩
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    field_simp
  refine ⟨a, haI, ?_⟩
  set B : Set (Fin 4 → ℝ) := Set.univ.pi fun _ => Icc (-(n : ℝ)⁻¹) (n : ℝ)⁻¹ with hB
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hBvol : volume B = ENNReal.ofReal ((2 * (n : ℝ)⁻¹) ^ 4) := by
    rw [hB, volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity), ← two_mul]
  set D : (Fin 4 → ℝ) → ℝ≥0∞ := fun x => ∫⁻ h in B, ENNReal.ofReal ((G (x + h) - G x) ^ 2)
    with hD
  have hjoint : Measurable fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      ENNReal.ofReal ((G (q.1 + q.2) - G q.1) ^ 2) :=
    (((hGm.comp (measurable_fst.add measurable_snd)).sub (hGm.comp measurable_fst)).pow_const
      2).ennreal_ofReal
  have hDm : Measurable D := hjoint.lintegral_prod_right'
  have hcell : ∀ y : Z4, ∫⁻ x in NG05_cell n y, ENNReal.ofReal ((G x - a y) ^ 2)
      ≤ ENNReal.ofReal ((n : ℝ) ^ 4) * ∫⁻ x in NG05_cell n y, D x := by
    intro y
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (NG05_cell_meas _ y) fun x hx => ?_
    set μ : Measure (Fin 4 → ℝ) :=
      (ENNReal.ofReal ((n : ℝ) ^ 4)) • volume.restrict (NG05_cell n y) with hμ
    have hμp : IsProbabilityMeasure μ := by
      constructor
      rw [hμ, Measure.smul_apply, Measure.restrict_apply_univ, hvol, smul_eq_mul,
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hn0.ne', one_pow,
        ENNReal.ofReal_one]
    have hGμ : MemLp (fun w => G x - G w) 2 μ := by
      refine MemLp.of_bound (measurable_const.sub hGm).aestronglyMeasurable C
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have h1 := hGb x
      have h2 := hGb w
      constructor <;> linarith
    have hav : ∫ w, (G x - G w) ∂μ = G x - a y := by
      have h1 : Integrable G μ := by
        refine Integrable.of_bound hGm.aestronglyMeasurable C (Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hGb w).1]; exact (hGb w).2
      rw [integral_sub (integrable_const _) h1, integral_const, probReal_univ, one_smul]
      congr 1
      rw [hμ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hJ : (G x - a y) ^ 2 ≤ ∫ w, (G x - G w) ^ 2 ∂μ := by
      have h1 := ProbabilityTheory.variance_eq_sub hGμ
      have h2 := ProbabilityTheory.variance_nonneg (fun w => G x - G w) μ
      rw [h1, hav] at h2
      simp only [Pi.pow_apply] at h2
      linarith
    have h3 : ENNReal.ofReal ((G x - a y) ^ 2)
        ≤ ∫⁻ w, ENNReal.ofReal ((G x - G w) ^ 2) ∂μ := by
      refine (ENNReal.ofReal_le_ofReal hJ).trans (le_of_eq ?_)
      exact ofReal_integral_eq_lintegral_ofReal hGμ.integrable_sq
        (Eventually.of_forall fun w => sq_nonneg _)
    refine h3.trans ?_
    rw [hμ, lintegral_smul_measure, smul_eq_mul]
    refine mul_le_mul_right ?_ _
    have h4 : ∫⁻ w in NG05_cell n y, ENNReal.ofReal ((G x - G w) ^ 2)
        = ∫⁻ h, (NG05_cell (n : ℝ) y).indicator
            (fun w => ENNReal.ofReal ((G x - G w) ^ 2)) (x + h) := by
      rw [lintegral_add_left_eq_self (μ := volume) ((NG05_cell (n : ℝ) y).indicator
        (fun w => ENNReal.ofReal ((G x - G w) ^ 2))) x,
        lintegral_indicator (NG05_cell_meas _ y)]
    rw [h4, hD]
    simp only
    rw [← lintegral_indicator hBm]
    refine lintegral_mono fun h => ?_
    by_cases hxh : x + h ∈ NG05_cell (n : ℝ) y
    · have hhB : h ∈ B := by
        rw [hB, Set.mem_univ_pi]
        intro i
        have h1 := (Set.mem_univ_pi.1 hx) i
        have h2 := (Set.mem_univ_pi.1 hxh) i
        simp only [Pi.add_apply, mem_Ico] at h1 h2
        have h5 : ((y i : ℝ) + 1) / n = (y i : ℝ) / n + (n : ℝ)⁻¹ := by
          rw [add_div, one_div]
        rw [h5] at h1 h2
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [indicator_of_mem hxh, indicator_of_mem hhB, sub_sq_comm]
    · rw [indicator_of_notMem hxh]; exact zero_le
  have hDsum : ∑ y ∈ F, ∫⁻ x in NG05_cell n y, D x ≤ ∫⁻ x, D x := by
    rw [← lintegral_biUnion_finset
      (fun y _ z _ hyz => NG05_cell_disj hn0 hyz) (fun y _ => NG05_cell_meas _ y)]
    exact setLIntegral_le_lintegral _ _
  have hDint : ∫⁻ x, D x ≤ ENNReal.ofReal (32 * C * (n : ℝ)⁻¹)
      * ENNReal.ofReal ((2 * (n : ℝ)⁻¹) ^ 4) := by
    rw [hD]
    simp only
    rw [lintegral_lintegral_swap hjoint.aemeasurable, ← hBvol, ← setLIntegral_const]
    refine setLIntegral_mono' hBm fun h hh => ?_
    refine NG05_translate hN hC hg (by positivity) (inv_le_one_of_one_le₀ hn1) h fun i => ?_
    exact abs_le.2 ((Set.mem_univ_pi.1 hh) i)
  set Bx : Set (Fin 4 → ℝ) := {x | ∃ i, x i < -(L : ℝ) ∨ (L : ℝ) ≤ x i} with hBx
  have hBxm : MeasurableSet Bx := by
    have : Bx = ⋃ i, ({x : Fin 4 → ℝ | x i < -(L : ℝ)} ∪ {x | (L : ℝ) ≤ x i}) := by
      ext x; simp [hBx]
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_lt (measurable_pi_apply i) measurable_const).union
        (measurableSet_le measurable_const (measurable_pi_apply i))
  have hpt : ∀ x, ENNReal.ofReal ((G x - ∑ y ∈ F, (NG05_cell n y).indicator (fun _ => a y) x) ^ 2)
      ≤ Bx.indicator (fun x => ENNReal.ofReal (G x ^ 2)) x
        + ∑ y ∈ F, (NG05_cell (n : ℝ) y).indicator
            (fun x => ENNReal.ofReal ((G x - a y) ^ 2)) x := by
    intro x
    set z : Z4 := fun i => ⌊(n : ℝ) * x i⌋ with hz
    have hxz : x ∈ NG05_cell (n : ℝ) z := (NG05_mem_cell hn0 z x).2 fun _ => rfl
    have huniq : ∀ y, y ≠ z → x ∉ NG05_cell (n : ℝ) y := fun y hy h =>
      (NG05_cell_disj hn0 hy).le_bot ⟨h, hxz⟩
    by_cases hzF : z ∈ F
    · have h1 : ∑ y ∈ F, (NG05_cell n y).indicator (fun _ => a y) x = a z := by
        rw [Finset.sum_eq_single z (fun y _ hy => indicator_of_notMem (huniq y hy) _)
          (fun h => absurd hzF h), indicator_of_mem hxz]
      rw [h1]
      refine le_add_left ?_
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun y =>
        (NG05_cell (n : ℝ) y).indicator (fun x => ENNReal.ofReal ((G x - a y) ^ 2)) x)
        (fun _ _ => zero_le) hzF)
      exact (indicator_of_mem hxz (fun x => ENNReal.ofReal ((G x - a z) ^ 2))).symm
    · have h1 : ∑ y ∈ F, (NG05_cell n y).indicator (fun _ => a y) x = 0 :=
        Finset.sum_eq_zero fun y hy =>
          indicator_of_notMem (huniq y fun h => hzF (h ▸ hy)) _
      have h2 : x ∈ Bx := by
        by_contra hc
        refine hzF (Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_)
        have hc' : -(L : ℝ) ≤ x i ∧ x i < (L : ℝ) := by
          constructor
          · exact not_lt.1 fun h => hc ⟨i, Or.inl h⟩
          · exact not_le.1 fun h => hc ⟨i, Or.inr h⟩
        constructor
        · refine Int.le_floor.2 ?_
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left hc'.1 hn0.le]
        · refine Int.floor_lt.2 ?_
          push_cast
          nlinarith [mul_lt_mul_of_pos_left hc'.2 hn0]
      rw [h1, sub_zero, indicator_of_mem h2]
      exact le_add_right le_rfl
  have hm1 : Measurable (Bx.indicator fun x => ENNReal.ofReal (G x ^ 2)) :=
    ((hGm.pow_const 2).ennreal_ofReal).indicator hBxm
  have hm2 : ∀ y : Z4, Measurable ((NG05_cell (n : ℝ) y).indicator
      (fun x => ENNReal.ofReal ((G x - a y) ^ 2))) := fun y =>
    (((hGm.sub_const (a y)).pow_const 2).ennreal_ofReal).indicator (NG05_cell_meas _ y)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hm1, lintegral_finsetSum _ fun y _ => hm2 y, lintegral_indicator hBxm]
  simp only [lintegral_indicator (NG05_cell_meas _ _)]
  have hin : ∑ y ∈ F, ∫⁻ x in NG05_cell n y, ENNReal.ofReal ((G x - a y) ^ 2)
      ≤ ENNReal.ofReal (512 * C / n) := by
    refine (Finset.sum_le_sum fun y _ => hcell y).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_right (hDsum.trans hDint) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (NG05_tail hN hC hg L hL) hin

private theorem NG05_totallyBounded (C c : ℝ) (hc : 0 < c) :
    TotallyBounded {v : Lp ℝ 2 (volume : Measure (Fin 4 → ℝ)) |
      ∃ (N : ℝ) (g : Z4 → ℝ), 1 ≤ N ∧ GradientClass N C c g ∧
        (v : (Fin 4 → ℝ) → ℝ) =ᵐ[volume] NG05_G N g} := by
  rcases lt_or_ge C 0 with hC | hC
  · refine totallyBounded_empty.subset ?_
    rintro v ⟨N, g, hN, hg, -⟩
    have h1 := NG05_bounds hN hg 0
    exact absurd (h1.1.trans h1.2) (not_le.2 hC)
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set η : ℝ := (ε / 2) ^ 2 with hη
  have hη0 : 0 < η := by positivity
  have h1 : Tendsto (fun L : ℕ => C ^ 2 * Real.exp (-(c * ((L : ℝ) - 2) ^ 2))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun L : ℕ => c * ((L : ℝ) - 2) ^ 2) atTop atTop := by
      refine Tendsto.const_mul_atTop hc ?_
      refine (tendsto_pow_atTop two_ne_zero).comp ?_
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_natCast_atTop_atTop
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (C ^ 2)
    rwa [mul_zero] at h3
  obtain ⟨L, hL1, hL2⟩ := ((h1.eventually (gt_mem_nhds (half_pos hη0))).and
    (eventually_ge_atTop 2)).exists
  have h4 : Tendsto (fun n : ℕ => 512 * C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨n, hn1, hn2⟩ := ((h4.eventually (gt_mem_nhds (half_pos hη0))).and
    (eventually_ge_atTop 1)).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn2
  set F := Fintype.piFinset (fun _ : Fin 4 => Finset.Ico (-((L * n : ℕ) : ℤ)) (L * n : ℕ)) with hF
  have hfin : ∀ y : Z4, volume (NG05_cell (n : ℝ) y) ≠ ⊤ := fun y => by
    rw [NG05_cell_vol hn0]; exact ENNReal.ofReal_ne_top
  set χ : Z4 → Lp ℝ 2 (volume : Measure (Fin 4 → ℝ)) := fun y =>
    indicatorConstLp 2 (NG05_cell_meas (n : ℝ) y) (hfin y) (1 : ℝ) with hχ
  set Φ : (Z4 → ℝ) → Lp ℝ 2 (volume : Measure (Fin 4 → ℝ)) := fun a =>
    ∑ y ∈ F, a y • χ y with hΦ
  have hΦc : Continuous Φ := continuous_finsetSum _ fun y _ =>
    (continuous_apply y).smul continuous_const
  have hK : IsCompact (Φ '' Set.univ.pi fun _ : Z4 => Icc 0 C) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image hΦc
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht, ?_⟩
  rintro v ⟨N, g, hN, hg, hv⟩
  obtain ⟨a, haI, hbound⟩ := NG05_near hN hC hg L n hL2 hn2
  have hΦa : (Φ a : (Fin 4 → ℝ) → ℝ) =ᵐ[volume]
      fun x => ∑ y ∈ F, (NG05_cell (n : ℝ) y).indicator (fun _ => a y) x := by
    have h5 : ∀ y ∈ F, ((a y • χ y : Lp ℝ 2 (volume : Measure (Fin 4 → ℝ))) : (Fin 4 → ℝ) → ℝ)
        =ᵐ[volume] (NG05_cell (n : ℝ) y).indicator (fun _ => a y) := by
      intro y _
      filter_upwards [Lp.coeFn_smul (a y) (χ y), indicatorConstLp_coeFn (p := 2)
        (hs := NG05_cell_meas (n : ℝ) y) (hμs := hfin y) (c := (1 : ℝ))] with x h6 h7
      rw [h6, Pi.smul_apply, show (χ y : (Fin 4 → ℝ) → ℝ) x = _ from h7]
      by_cases hx : x ∈ NG05_cell (n : ℝ) y <;> simp [hx]
    have h8 := (eventually_all_finset F).2 h5
    filter_upwards [Lp.coeFn_finsetSum F (fun y => a y • χ y), h8] with x h9 h10
    rw [hΦ]
    simp only
    rw [h9, Finset.sum_apply]
    exact Finset.sum_congr rfl h10
  have hdist : dist v (Φ a) < ε / 2 := by
    have h11 : ‖v - Φ a‖ ^ 2 ≤ C ^ 2 * Real.exp (-(c * ((L : ℝ) - 2) ^ 2)) + 512 * C / n := by
      have h12 : ENNReal.ofReal (‖v - Φ a‖ ^ 2)
          = ∫⁻ x, ENNReal.ofReal ((NG05_G N g x
            - ∑ y ∈ F, (NG05_cell (n : ℝ) y).indicator (fun _ => a y) x) ^ 2) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def,
          ofReal_integral_eq_lintegral_ofReal (L2.integrable_inner _ _)
            (Eventually.of_forall fun x => real_inner_self_nonneg)]
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub v (Φ a), hv, hΦa] with x h13 h14 h15
        rw [real_inner_self_eq_norm_sq, h13, Pi.sub_apply, h14, h15, Real.norm_eq_abs, sq_abs]
      rw [← h12] at hbound
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound
    rw [dist_eq_norm]
    have h16 : ‖v - Φ a‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [← hη]; linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h16
  have hmem : Φ a ∈ Φ '' Set.univ.pi fun _ : Z4 => Icc 0 C :=
    mem_image_of_mem _ fun y _ => haI y
  obtain ⟨w, hw, hwa⟩ := mem_iUnion₂.1 (hcov hmem)
  refine mem_iUnion₂.2 ⟨w, hw, ?_⟩
  rw [Metric.mem_ball] at hwa ⊢
  have := dist_triangle v (Φ a) w
  linarith

/-! ### Tails of a Hilbert basis on a totally bounded set -/

private theorem NG05_uniform {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) {S : Set H} (hS : TotallyBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ v ∈ S, ‖v‖ ^ 2 - ∑ i ∈ Finset.range m, inner ℝ (e i) v ^ 2 ≤ ε := by
  set T : ℕ → H → H := fun m v => v - ∑ i ∈ Finset.range m, inner ℝ (e i) v • e i with hT
  have hsq : ∀ m v, ‖T m v‖ ^ 2 = ‖v‖ ^ 2 - ∑ i ∈ Finset.range m, inner ℝ (e i) v ^ 2 := by
    intro m v
    have h1 : inner ℝ v (∑ i ∈ Finset.range m, inner ℝ (e i) v • e i)
        = ∑ i ∈ Finset.range m, inner ℝ (e i) v ^ 2 := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right, real_inner_comm, sq]
    have h2 : ‖∑ i ∈ Finset.range m, inner ℝ (e i) v • e i‖ ^ 2
        = ∑ i ∈ Finset.range m, inner ℝ (e i) v ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, e.orthonormal.inner_sum]
      simp [sq]
    simp only [hT]
    rw [norm_sub_sq_real, h1, h2]
    ring
  have hle : ∀ m v, ‖T m v‖ ≤ ‖v‖ := by
    intro m v
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hsq]
    have : 0 ≤ ∑ i ∈ Finset.range m, inner ℝ (e i) v ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hsub : ∀ m v w, T m v = T m w + T m (v - w) := by
    intro m v w
    simp only [hT, inner_sub_right, sub_smul, Finset.sum_sub_distrib]
    abel
  have hlim : ∀ w : H, Tendsto (fun m => ‖T m w‖) atTop (𝓝 0) := by
    intro w
    have h1 := (e.hasSum_inner_mul_inner w w).tendsto_sum_nat
    have h2 : Tendsto (fun m => ‖T m w‖ ^ 2) atTop (𝓝 0) := by
      have h3 := (tendsto_const_nhds (x := ‖w‖ ^ 2)).sub h1
      rw [real_inner_self_eq_norm_sq, sub_self] at h3
      refine h3.congr fun m => ?_
      rw [hsq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (e i) w, sq]
    have h4 := h2.sqrt
    rw [Real.sqrt_zero] at h4
    exact h4.congr fun m => Real.sqrt_sq (norm_nonneg _)
  set r : ℝ := Real.sqrt ε / 2 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hS r hr0
  have h5 : ∀ᶠ m in atTop, ∀ w ∈ t, ‖T m w‖ < r :=
    (eventually_all_finite ht).2 fun w _ => (hlim w).eventually (gt_mem_nhds hr0)
  obtain ⟨m, hm⟩ := h5.exists
  refine ⟨m, fun v hv => ?_⟩
  obtain ⟨w, hw, hvw⟩ := mem_iUnion₂.1 (hcov hv)
  rw [Metric.mem_ball, dist_eq_norm] at hvw
  have h6 : ‖T m v‖ ≤ Real.sqrt ε := by
    rw [hsub m v w]
    refine (norm_add_le _ _).trans ?_
    have h7 := hm w hw
    have h8 := (hle m (v - w)).trans hvw.le
    have h9 : r + r = Real.sqrt ε := by rw [hr]; ring
    linarith
  rw [← hsq]
  refine (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans (le_of_eq ?_)
  exact Real.sq_sqrt hε.le

/-! ### The statement -/

theorem NG05_basisTail_holds : NG05_basisTail := by
  obtain ⟨a, htest, hnn, e, hea⟩ := TestBasis_exists (U := (Set.univ : Set E4)) isOpen_univ
    univ_nonempty
  refine ⟨a, htest, ?_, hnn, ?_⟩
  · intro i k
    have h := TestBasis_orthonormal e hea i k
    rwa [Measure.restrict_univ] at h
  · intro C c hc ε hε
    have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 4 → ℝ))
        (volume.restrict (Set.univ : Set E4)) volume := by
      rw [Measure.restrict_univ]
      exact PiLp.volume_preserving_ofLp (Fin 4)
    set J := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ hmp with hJ
    have htb := (NG05_totallyBounded C c hc).image J.isometry.uniformContinuous
    obtain ⟨m, hm⟩ := NG05_uniform e htb hε
    refine ⟨m, fun N hN g hg => ?_⟩
    have hN0 : 0 < N := by linarith
    have hGm : AEStronglyMeasurable (NG05_G N g) volume :=
      (NG05_G_meas N g).aestronglyMeasurable
    have hGsq : ∫⁻ x, ENNReal.ofReal (NG05_G N g x ^ 2) ≠ ⊤ := by
      have hb : ∀ x, ENNReal.ofReal (NG05_G N g x ^ 2)
          ≤ ENNReal.ofReal (C * N ^ 2 * g (fun i => ⌊N * x i⌋)) := by
        intro x
        have h := NG05_bounds hN hg x
        refine ENNReal.ofReal_le_ofReal ?_
        rw [sq]
        refine (mul_le_mul_of_nonneg_right h.2 h.1).trans (le_of_eq ?_)
        unfold NG05_G; ring
      have hC : 0 ≤ C := (NG05_bounds hN hg 0).1.trans (NG05_bounds hN hg 0).2
      refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
      rw [NG05_step hN0 (fun y => ENNReal.ofReal (C * N ^ 2 * g y)),
        ← ENNReal.ofReal_tsum_of_nonneg
          (fun y => mul_nonneg (mul_nonneg hC (sq_nonneg _)) (hg.nonneg y))
          (hg.summable.mul_left _)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hG2 : MemLp (NG05_G N g) 2 volume := by
      refine (memLp_two_iff_integrable_sq hGm).2 ⟨(hGm.pow 2), ?_⟩
      refine (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)).2 ?_
      exact hGsq.lt_top
    set u := hG2.toLp _ with hu
    have huG : (u : (Fin 4 → ℝ) → ℝ) =ᵐ[volume] NG05_G N g := hG2.coeFn_toLp
    have hv : (J u : E4 → ℝ) =ᵐ[volume.restrict Set.univ] fun z => N ^ 2 * embed N g z := by
      have h1 : (J u : E4 → ℝ) =ᵐ[volume.restrict Set.univ] (u : (Fin 4 → ℝ) → ℝ) ∘ WithLp.ofLp :=
        Lp.coeFn_compMeasurePreserving u hmp
      exact h1.trans (hmp.quasiMeasurePreserving.ae_eq_comp huG)
    have h2 := hm (J u) (mem_image_of_mem _ ⟨N, g, hN, hg, huG⟩)
    have h3 : ‖J u‖ ^ 2 = ∫ z : E4, (N ^ 2 * embed N g z) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def,
        ← setIntegral_univ (f := fun z => (N ^ 2 * embed N g z) ^ 2)]
      refine integral_congr_ae ?_
      filter_upwards [hv] with z hz
      rw [real_inner_self_eq_norm_sq, hz, Real.norm_eq_abs, sq_abs]
    have h4 : ∀ i, inner ℝ (e i) (J u) = ∫ z : E4, N ^ 2 * embed N g z * a i z := by
      intro i
      rw [L2.inner_def, ← setIntegral_univ (f := fun z => N ^ 2 * embed N g z * a i z)]
      refine integral_congr_ae ?_
      filter_upwards [hv, hea i] with z hz hi
      rw [hz, hi]
      rfl
    rw [h3] at h2
    simpa only [h4] using h2

end D4

#print axioms D4.NG05_basisTail_holds
