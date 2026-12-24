/-
The maximum of a function along the walk, and the moments of a variable with an exponential
tail.  These are the helpers `mx` and `moment` of R06_removeBarrier under public names.
-/
import D4.Proofs.Shared.SvalRec
import LatticeProb.Graph.WalkAverage

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace D4

lemma MaxMoment_walkProb (x : Z4) :
    IsProbabilityMeasure (Sandpile.walkLaw 4 x) :=
  LatticeProb.siteWalkLaw_isProbabilityMeasure 4 x

/-- The sites within `j` of `x` in every coordinate. -/
def MaxMoment_box (x : Z4) (j : ℕ) : Finset Z4 :=
  Fintype.piFinset fun m => Finset.Icc (x m - j) (x m + j)

lemma MaxMoment_walk_box (x : Z4) (j : ℕ) :
    ∀ᵐ X ∂(Sandpile.walkLaw 4 x), ∀ i ≤ j, X i ∈ MaxMoment_box x j := by
  have h : ∀ᵐ X ∂(Sandpile.walkLaw 4 x),
      X 0 = x ∧ ∀ k, (LatticeProb.lattice 4).Adj (X k) (X (k + 1)) :=
    LatticeProb.ae_adj_siteWalkLaw x
  filter_upwards [h] with X hX i hi
  have hd : ∀ i : ℕ, ∀ m : Fin 4, |X i m - x m| ≤ (i : ℤ) := by
    intro i m
    induction i with
    | zero => simp [hX.1]
    | succ k ih =>
      have hu : ∀ n : Fin 4, |(LatticeProb.unit n : Z4) m| ≤ 1 := by
        intro n
        unfold LatticeProb.unit
        rw [Pi.single_apply]
        split_ifs <;> simp
      have hs : |X (k + 1) m - X k m| ≤ 1 := by
        obtain ⟨n, hn | hn⟩ := hX.2 k
        · rw [hn, Pi.add_apply, add_sub_cancel_left]
          exact hu n
        · rw [hn, Pi.add_apply, abs_sub_comm, add_sub_cancel_left]
          exact hu n
      have h3 := abs_sub_le (X (k + 1) m) (X k m) (x m)
      push_cast
      omega
  unfold MaxMoment_box
  rw [Fintype.mem_piFinset]
  intro m
  have h1 := abs_le.1 ((hd i m).trans (Int.ofNat_le.2 hi))
  rw [Finset.mem_Icc]
  omega

/-- The maximum of `f` along the walk up to time `j`. -/
noncomputable def MaxMoment_mx (j : ℕ) (f : Z4 → ℝ) (X : ℕ → Z4) : ℝ :=
  (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one fun i => f (X i)

lemma MaxMoment_le_mx {j i : ℕ} (hi : i ≤ j) (f : Z4 → ℝ) (X : ℕ → Z4) :
    f (X i) ≤ MaxMoment_mx j f X :=
  Finset.le_sup' (fun i => f (X i)) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

lemma MaxMoment_mx_le {j : ℕ} {f : Z4 → ℝ} {X : ℕ → Z4} {c : ℝ}
    (h : ∀ i ≤ j, f (X i) ≤ c) : MaxMoment_mx j f X ≤ c :=
  Finset.sup'_le _ _ fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.1 hi))

lemma MaxMoment_meas_sup {α : Type*} [MeasurableSpace α] (j : ℕ)
    (F : ℕ → α → ℝ) (hF : ∀ i, Measurable (F i)) :
    Measurable fun p =>
      (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one fun i => F i p := by
  have h := Finset.measurable_range_sup' (f := F) (n := j) fun k _ => hF k
  have e : (fun p => (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one fun i => F i p)
      = (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one F := by
    funext p
    rw [Finset.sup'_apply]
  rw [e]
  exact h

lemma MaxMoment_mx_meas (j : ℕ) (f : Z4 → ℝ) :
    Measurable (MaxMoment_mx j f) :=
  MaxMoment_meas_sup j _ fun i =>
    (measurable_of_countable f).comp (measurable_pi_apply i)

lemma MaxMoment_lt_mx {j : ℕ} {f : Z4 → ℝ} {X : ℕ → Z4} {c : ℝ}
    (h : c < MaxMoment_mx j f X) : ∃ i ≤ j, c < f (X i) := by
  unfold MaxMoment_mx at h
  obtain ⟨i, hi, h1⟩ := (Finset.lt_sup'_iff _).1 h
  exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.1 hi), h1⟩

lemma MaxMoment_mx_meas2 {Ω : Type*} [MeasurableSpace Ω] (j : ℕ)
    (g : Z4 → Ω → ℝ) (hg : ∀ y, Measurable (g y)) :
    Measurable fun p : (ℕ → Z4) × Ω => MaxMoment_mx j (fun y => g y p.2) p.1 := by
  refine MaxMoment_meas_sup j
    (fun i (p : (ℕ → Z4) × Ω) => g (p.1 i) p.2) fun i => ?_
  have h1 : Measurable fun q : Ω × Z4 => g q.2 q.1 :=
    measurable_from_prod_countable_left fun y => hg y
  exact h1.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))

lemma MaxMoment_abs_le {x y : Z4} {j : ℕ}
    (hy : y ∈ MaxMoment_box x j) (f : Z4 → ℝ) :
    |f y| ≤ ∑ z ∈ MaxMoment_box x j, |f z| :=
  Finset.single_le_sum (f := fun z => |f z|) (fun _ _ => abs_nonneg _) hy

lemma MaxMoment_mx_int (x : Z4) (j : ℕ) (f : Z4 → ℝ) :
    Integrable (MaxMoment_mx j f) (Sandpile.walkLaw 4 x) := by
  have := MaxMoment_walkProb x
  refine Integrable.mono' (integrable_const (∑ z ∈ MaxMoment_box x j, |f z|))
    (MaxMoment_mx_meas j f).aestronglyMeasurable ?_
  filter_upwards [MaxMoment_walk_box x j] with X hX
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · refine le_trans ?_ (MaxMoment_le_mx (Nat.zero_le j) f X)
    exact neg_le_of_abs_le (MaxMoment_abs_le (hX 0 (Nat.zero_le j)) f)
  · exact MaxMoment_mx_le fun i hi =>
      (le_abs_self _).trans (MaxMoment_abs_le (hX i hi) f)

/-- An exponential tail above `1` bounds every moment. -/
lemma MaxMoment_moment (C c : ℝ) (hc : 0 < c) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (f : α → ℝ), (∀ p, 0 ≤ f p) →
      (∀ B : ℝ, 1 ≤ B → μ {p | B < f p} ≤ ENNReal.ofReal (C * Real.exp (-c * B))) →
      Measurable f → ∫⁻ p, ENNReal.ofReal (f p ^ m) ∂μ ≤ ENNReal.ofReal K := by
  set C' := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  set a : ℕ → ℝ := fun n => ((n : ℝ) + 2) ^ m * (C' * Real.exp (-c * ((n : ℝ) + 1))) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have has : Summable a := by
    have h1 := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul m hc)
    refine (h1.mul_left (C' * Real.exp c)).congr fun n => ?_
    have e : Real.exp (-c * ((n : ℝ) + 1)) = Real.exp c * Real.exp (-c * ((n + 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    simp only [ha]
    rw [e]
    push_cast
    ring
  refine ⟨2 ^ m + ∑' n, a n, add_nonneg (by positivity) (tsum_nonneg ha0), ?_⟩
  intro α _ μ _ f hf0 htail hfm
  set S : ℕ → Set α := fun n => {p | (n : ℝ) + 1 < f p} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_lt measurable_const hfm
  have hpt : ∀ p, ENNReal.ofReal (f p ^ m) ≤ ENNReal.ofReal (2 ^ m)
      + ∑' n, (S n).indicator (fun _ => ENNReal.ofReal (((n : ℝ) + 2) ^ m)) p := by
    intro p
    rcases le_or_gt (f p) 2 with h2 | h2
    · exact le_add_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf0 p) h2 m))
    · have h3 : 3 ≤ ⌈f p⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h2)
      set n := ⌈f p⌉₊ - 2 with hn
      have hcast : (n : ℝ) + 2 = (⌈f p⌉₊ : ℝ) := by
        exact_mod_cast (show n + 2 = ⌈f p⌉₊ by omega)
      have h4 : (⌈f p⌉₊ : ℝ) < f p + 1 := Nat.ceil_lt_add_one (hf0 p)
      have h5 : p ∈ S n := show (n : ℝ) + 1 < f p by linarith
      refine le_add_left (le_trans ?_ (ENNReal.le_tsum n))
      rw [Set.indicator_of_mem h5]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf0 p) ?_ m)
      rw [hcast]
      exact Nat.le_ceil _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun n => (measurable_const.indicator (hSm n)).aemeasurable,
    ENNReal.ofReal_add (by positivity) (tsum_nonneg ha0), ENNReal.ofReal_tsum_of_nonneg ha0 has]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun n => ?_)
  rw [lintegral_indicator_const (hSm n)]
  have h1 : μ (S n) ≤ ENNReal.ofReal (C' * Real.exp (-c * ((n : ℝ) + 1))) := by
    refine (htail _ (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  refine (mul_le_mul' le_rfl h1).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]

/-- The maximum up to time `j` depends on the first `j` positions only. -/
lemma MaxMoment_mx_dep (j : ℕ) (f : Z4 → ℝ) {X Y : ℕ → Z4} (h : ∀ i ≤ j, X i = Y i) :
    MaxMoment_mx j f X = MaxMoment_mx j f Y :=
  Finset.sup'_congr _ rfl fun i hi => by
    rw [h i (Nat.le_of_lt_succ (Finset.mem_range.1 hi))]

end D4
