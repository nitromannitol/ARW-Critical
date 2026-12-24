/-
A finite net for the values at the cut points of concave paths with bounded slope.

Let `d i` be the increment of the path over the `i`-th cut interval. These increments are
nonincreasing and bounded by `l K ^ (2/3)`. We round `d i` from below on a grid of mesh `1 / q`,
which gives a monotone integer sequence of small range. The accumulated rounding error is a
nondecreasing sequence of size at most `K / q`; we round it from below on a grid of mesh `η`.
Both monotone sequences are coded by the places where they pass each level, so the net has
at most `(K + 2) ^ (2 c + L)` elements, with `c` and `L` of order `K ^ (5/6)`. With `q` of order
`K ^ (1/6)` this is `exp (o(K))`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Fin

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-- A sequence that is nondecreasing on the first `n` indices, with values at most `L`, is
determined there by the first index at which it exceeds each level `k < L`. -/
private lemma mono_code (n L : ℕ) (f : ℕ → ℕ) (hf : ∀ i j, i ≤ j → j < n → f i ≤ f j)
    (hL : ∀ j < n, f j ≤ L) :
    ∃ C : Fin L → Fin (n + 1),
      ∀ j < n, f j = (Finset.univ.filter fun k => (C k : ℕ) ≤ j).card := by
  have hex : ∀ k : ℕ, ∃ j, n ≤ j ∨ k < f j := fun _ => ⟨n, Or.inl le_rfl⟩
  refine ⟨fun k => ⟨Nat.find (hex k), Nat.lt_succ_of_le (Nat.find_min' _ (Or.inl le_rfl))⟩,
    fun j hj => ?_⟩
  have key : ∀ k : Fin L, Nat.find (hex k) ≤ j ↔ (k : ℕ) < f j := by
    intro k
    constructor
    · intro h
      rcases Nat.find_spec (hex k) with h1 | h1
      · omega
      · exact lt_of_lt_of_le h1 (hf _ _ h hj)
    · intro h
      exact Nat.find_min' _ (Or.inr h)
  show f j = (Finset.univ.filter fun k : Fin L => Nat.find (hex k) ≤ j).card
  rw [Finset.filter_congr (fun k _ => key k), Fin.card_filter_val_lt, min_eq_right (hL j hj)]

/-- A function with antitone derivative on `[0, L]` grows on a subinterval at least at the slope
of its right end and at most at the slope of its left end. -/
private lemma slope_bounds {p p' : ℝ → ℝ} {L a b : ℝ}
    (hd : ∀ s ∈ Icc 0 L, HasDerivWithinAt p (p' s) (Icc 0 L) s) (ha : AntitoneOn p' (Icc 0 L))
    (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    (b - a) * p' b ≤ p b - p a ∧ p b - p a ≤ (b - a) * p' a := by
  have hsub : Icc a b ⊆ Icc 0 L := Icc_subset_Icc h0 hb
  have hA : a ∈ Icc 0 L := ⟨h0, hab.trans hb⟩
  have hB : b ∈ Icc 0 L := ⟨h0.trans hab, hb⟩
  have hcont : ∀ c : ℝ, ContinuousOn (fun s => p s - s * c) (Icc a b) := fun c s hs =>
    ((hd s (hsub hs)).continuousWithinAt.mono hsub).sub
      (hasDerivAt_mul_const (x := s) c).continuousAt.continuousWithinAt
  have hder : ∀ c : ℝ, ∀ x ∈ interior (Icc a b),
      HasDerivWithinAt (fun s => p s - s * c) (p' x - c) (interior (Icc a b)) x := by
    intro c x hx
    exact ((hd x (hsub (interior_subset hx))).mono (interior_subset.trans hsub)).sub
      (hasDerivAt_mul_const c).hasDerivWithinAt
  have hx_mem : ∀ x ∈ interior (Icc a b), x ∈ Icc 0 L ∧ a ≤ x ∧ x ≤ b := by
    intro x hx
    have hx' := interior_subset hx
    exact ⟨hsub hx', hx'.1, hx'.2⟩
  have h1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (hcont (p' b)) (hder (p' b))
    (fun x hx => by
      obtain ⟨hx0, _, hxb⟩ := hx_mem x hx
      exact sub_nonneg.2 (ha hx0 hB hxb))
  have h2 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (hcont (p' a)) (hder (p' a))
    (fun x hx => by
      obtain ⟨hx0, hax, _⟩ := hx_mem x hx
      exact sub_nonpos.2 (ha hA hx0 hax))
  have e1 := h1 (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have e2 := h2 (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only at e1 e2
  constructor <;> linarith

/-- The vector coded by two monotone codes: the first gives the rounded increments on the grid
of mesh `1 / q`, the second the rounded accumulated error on the grid of mesh `η`. -/
private noncomputable def decode (q η : ℝ) (c : ℕ) {K L1 L2 : ℕ} (C1 : Fin L1 → Fin (K + 1))
    (C2 : Fin L2 → Fin (K + 2)) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range j,
      (((2 * c - (Finset.univ.filter fun k => (C1 k : ℕ) ≤ i).card : ℕ) : ℝ) - c)) / q +
    η * ((Finset.univ.filter fun k => (C2 k : ℕ) ≤ j).card : ℝ)

/-- Every concave path with slope at most `M` and value `0` at `0` is approximated within `η` at
the cut points `l j` by a decoded vector. -/
private lemma approx {l η q M : ℝ} {K c L2 : ℕ} (hl : 0 < l) (hη : 0 < η) (hq : 0 < q)
    (hc : l * M * q ≤ c) (hL2 : (K : ℝ) / (q * η) < L2 + 1) {p p' : ℝ → ℝ}
    (hd : ∀ s ∈ Icc 0 (l * K), HasDerivWithinAt p (p' s) (Icc 0 (l * K)) s)
    (ha : AntitoneOn p' (Icc 0 (l * K))) (hb : ∀ s ∈ Icc 0 (l * K), |p' s| ≤ M) (h0 : p 0 = 0) :
    ∃ (C1 : Fin (2 * c) → Fin (K + 1)) (C2 : Fin L2 → Fin (K + 2)),
      ∀ j < K + 1, |p (l * j) - decode q η c C1 C2 j| ≤ η := by
  have hmem : ∀ i ≤ K, l * (i : ℝ) ∈ Icc 0 (l * K) := fun i hi =>
    ⟨by positivity, mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hl.le⟩
  set d : ℕ → ℝ := fun i => p (l * ((i + 1 : ℕ) : ℝ)) - p (l * (i : ℝ))
  -- The increments lie between the slopes at the two ends of their interval.
  have hstep : ∀ i < K, l * p' (l * ((i + 1 : ℕ) : ℝ)) ≤ d i ∧ d i ≤ l * p' (l * i) := by
    intro i hi
    have h := slope_bounds hd ha (hmem i hi.le).1
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ i) hl.le) (hmem (i + 1) hi).2
    have hl' : l * ((i + 1 : ℕ) : ℝ) - l * i = l := by push_cast; ring
    rw [hl'] at h
    exact h
  have hbd : ∀ s ∈ Icc 0 (l * K), -M ≤ p' s ∧ p' s ≤ M := fun s hs => abs_le.1 (hb s hs)
  have hd_bd : ∀ i < K, -(l * M) ≤ d i ∧ d i ≤ l * M := by
    intro i hi
    have h1 := hstep i hi
    have h2 := mul_le_mul_of_nonneg_left (hbd _ (hmem (i + 1) hi)).1 hl.le
    have h3 := mul_le_mul_of_nonneg_left (hbd _ (hmem i hi.le)).2 hl.le
    constructor <;> linarith
  -- The increments are nonincreasing.
  have hd_anti : ∀ i j, i ≤ j → j < K → d j ≤ d i := by
    intro i j hij hj
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h3 : p' (l * j) ≤ p' (l * ((i + 1 : ℕ) : ℝ)) :=
        ha (hmem (i + 1) (by omega)) (hmem j hj.le)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hlt) hl.le)
      have h4 := mul_le_mul_of_nonneg_left h3 hl.le
      linarith [(hstep j hj).2, (hstep i (hlt.trans hj)).1]
  -- The rounded and shifted increments.
  set m : ℕ → ℕ := fun i => ⌊d i * q + c⌋₊
  have hm_arg : ∀ i < K, 0 ≤ d i * q + c ∧ d i * q + c ≤ 2 * c := by
    intro i hi
    have h1 := mul_le_mul_of_nonneg_right (hd_bd i hi).1 hq.le
    have h2 := mul_le_mul_of_nonneg_right (hd_bd i hi).2 hq.le
    constructor <;> linarith
  have hm_le : ∀ i < K, m i ≤ 2 * c := by
    intro i hi
    have h2 : (m i : ℝ) ≤ 2 * c := (Nat.floor_le (hm_arg i hi).1).trans (hm_arg i hi).2
    exact_mod_cast h2
  obtain ⟨C1, hC1⟩ := mono_code K (2 * c) (fun i => 2 * c - m i)
    (fun i j hij hj => by
      have h : m j ≤ m i := Nat.floor_mono (by
        have := mul_le_mul_of_nonneg_right (hd_anti i j hij hj) hq.le
        linarith)
      show 2 * c - m i ≤ 2 * c - m j
      omega)
    (fun _ _ => Nat.sub_le _ _)
  -- Each rounding error lies in `[0, 1 / q]`.
  have hterm : ∀ i < K, 0 ≤ d i - ((m i : ℝ) - c) / q ∧ d i - ((m i : ℝ) - c) / q ≤ 1 / q := by
    intro i hi
    have h1 : (m i : ℝ) ≤ d i * q + c := Nat.floor_le (hm_arg i hi).1
    have h2 : d i * q + c < m i + 1 := Nat.lt_floor_add_one _
    constructor
    · rw [sub_nonneg, div_le_iff₀ hq]
      linarith
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hq]
      linarith
  -- The accumulated rounding error.
  set r : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, (d i - ((m i : ℝ) - c) / q)
  have hr0 : ∀ j ≤ K, 0 ≤ r j := fun j hj => Finset.sum_nonneg fun i hi =>
    (hterm i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)).1
  have hr_mono : ∀ i j, i ≤ j → j ≤ K → r i ≤ r j := fun i j hij hj =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hij) fun x hx _ =>
      (hterm x (lt_of_lt_of_le (Finset.mem_range.1 hx) hj)).1
  have hr_le : ∀ j ≤ K, r j ≤ j / q := by
    intro j hj
    have := Finset.sum_le_card_nsmul (Finset.range j) _ (1 / q) fun i hi =>
      (hterm i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)).2
    rw [Finset.card_range, nsmul_eq_mul, mul_one_div] at this
    exact this
  obtain ⟨C2, hC2⟩ := mono_code (K + 1) L2 (fun j => ⌊r j / η⌋₊)
    (fun i j hij hj => Nat.floor_mono (by
      have := hr_mono i j hij (by omega)
      gcongr))
    (fun j hj => by
      have h2 : r j ≤ K / q := (hr_le j (by omega)).trans (by
        have : (j : ℝ) ≤ K := by exact_mod_cast (by omega : j ≤ K)
        gcongr)
      have h3 : r j / η ≤ K / q / η := by gcongr
      rw [div_div] at h3
      have h4 : ⌊r j / η⌋₊ < L2 + 1 :=
        (Nat.floor_lt (div_nonneg (hr0 j (by omega)) hη.le)).2 (by push_cast; linarith)
      show ⌊r j / η⌋₊ ≤ L2
      omega)
  refine ⟨C1, C2, fun j hj => ?_⟩
  have e1 : ∀ i ∈ Finset.range j,
      (((2 * c - (Finset.univ.filter fun k => (C1 k : ℕ) ≤ i).card : ℕ) : ℝ) - c) =
        (m i : ℝ) - c := by
    intro i hi
    have hiK : i < K := by
      have := Finset.mem_range.1 hi
      omega
    have h1 : 2 * c - m i = (Finset.univ.filter fun k => (C1 k : ℕ) ≤ i).card := hC1 i hiK
    have h2 := hm_le i hiK
    have h3 : 2 * c - (Finset.univ.filter fun k => (C1 k : ℕ) ≤ i).card = m i := by omega
    rw [h3]
  have e2 : ((Finset.univ.filter fun k => (C2 k : ℕ) ≤ j).card : ℝ) = ⌊r j / η⌋₊ := by
    have h : ⌊r j / η⌋₊ = (Finset.univ.filter fun k => (C2 k : ℕ) ≤ j).card := hC2 j hj
    rw [h]
  have hS : p (l * j) = ∑ i ∈ Finset.range j, d i := by
    have := Finset.sum_range_sub (fun i : ℕ => p (l * (i : ℝ))) j
    simp only [Nat.cast_zero, mul_zero, h0, sub_zero] at this
    exact this.symm
  have hdec : decode q η c C1 C2 j =
      (∑ i ∈ Finset.range j, ((m i : ℝ) - c)) / q + η * ⌊r j / η⌋₊ := by
    unfold decode
    rw [Finset.sum_congr rfl e1, e2]
  rw [hdec, hS]
  have hsplit :
      ∑ i ∈ Finset.range j, d i - (∑ i ∈ Finset.range j, ((m i : ℝ) - c)) / q = r j := by
    show _ = ∑ i ∈ Finset.range j, (d i - ((m i : ℝ) - c) / q)
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  have hrj := hr0 j (by omega)
  have k1 : (⌊r j / η⌋₊ : ℝ) * η ≤ r j :=
    (le_div_iff₀ hη).1 (Nat.floor_le (div_nonneg hrj hη.le))
  have k2 : r j < (⌊r j / η⌋₊ + 1) * η := (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one _)
  rw [abs_le]
  constructor <;> linarith

/-- The values at the cut points `l i` of the concave paths with slope at most `K ^ (2/3)` and
value `0` at `0` have a net of mesh `η` with at most `exp (δ K)` elements, for all large `K`. -/
theorem NetStmt_holds : NetStmt := by
  intro l η δ hl hη hδ
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * l + 2 + η⁻¹ := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine Filter.eventually_atTop.2 ⟨⌈((24 * A + 2 * δ) / δ) ^ 12⌉₊, fun K hK => ?_⟩
  have hK0 : (0 : ℝ) ≤ K := by positivity
  -- The scale `t = (K + 2) ^ (1/12)`; the mesh of the increments is `1 / t ^ 2`.
  obtain ⟨t, ht1, ht12, hM⟩ :
      ∃ t : ℝ, 1 ≤ t ∧ t ^ 12 = K + 2 ∧ (K : ℝ) ^ (2 / 3 : ℝ) ≤ t ^ 8 := by
    have hx : (0 : ℝ) ≤ K + 2 := by positivity
    refine ⟨((K : ℝ) + 2) ^ ((12 : ℝ)⁻¹), Real.one_le_rpow (by linarith) (by norm_num), ?_, ?_⟩
    · exact_mod_cast Real.rpow_inv_natCast_pow (n := 12) hx (by norm_num)
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
      exact Real.rpow_le_rpow hK0 (by linarith) (by norm_num)
  have ht0 : 0 < t := by linarith
  have hT : (24 * A + 2 * δ) / δ ≤ t := by
    have h1 : ((24 * A + 2 * δ) / δ) ^ 12 ≤ t ^ 12 := by
      rw [ht12]
      have := Nat.le_ceil (((24 * A + 2 * δ) / δ) ^ 12)
      have h2 : (⌈((24 * A + 2 * δ) / δ) ^ 12⌉₊ : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    exact (pow_le_pow_iff_left₀ (div_nonneg (by linarith) hδ.le) ht0.le (by norm_num)).1 h1
  have hδt : 24 * A + 2 * δ ≤ t * δ := (div_le_iff₀ hδ).1 hT
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℕ, l * (K : ℝ) ^ (2 / 3 : ℝ) * t ^ 2 ≤ c ∧
      (c : ℝ) ≤ l * (K : ℝ) ^ (2 / 3 : ℝ) * t ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨L2, hL2a, hL2b⟩ : ∃ L2 : ℕ, (K : ℝ) / (t ^ 2 * η) < L2 + 1 ∧
      (L2 : ℝ) ≤ K / (t ^ 2 * η) :=
    ⟨_, Nat.lt_floor_add_one _, Nat.floor_le (by positivity)⟩
  refine ⟨Finset.univ.image fun C : (Fin (2 * c) → Fin (K + 1)) × (Fin L2 → Fin (K + 2)) =>
    fun j : Fin (K + 1) => decode (t ^ 2) η c C.1 C.2 j, ?_, ?_⟩
  · -- Counting the codes.
    have hlog : Real.log ((K : ℝ) + 2) ≤ 12 * t := by
      rw [← ht12, Real.log_pow]
      have := Real.log_le_sub_one_of_pos ht0
      push_cast
      linarith
    have hlog0 : 0 ≤ Real.log ((K : ℝ) + 2) := Real.log_nonneg (by linarith)
    have ht10 : 1 ≤ t ^ 10 := one_le_pow₀ ht1
    have hcb : (c : ℝ) ≤ l * t ^ 10 + 1 := by
      have : l * (K : ℝ) ^ (2 / 3 : ℝ) * t ^ 2 ≤ l * t ^ 8 * t ^ 2 := by gcongr
      linarith
    have hLb : (L2 : ℝ) ≤ t ^ 10 * η⁻¹ := by
      have : (K : ℝ) / (t ^ 2 * η) ≤ t ^ 10 * η⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have e : t ^ 10 * η⁻¹ * (t ^ 2 * η) = t ^ 12 := by
          rw [show t ^ 10 * η⁻¹ * (t ^ 2 * η) = t ^ 10 * t ^ 2 * (η⁻¹ * η) by ring,
            inv_mul_cancel₀ hη.ne']
          ring
        rw [e, ht12]
        linarith
      linarith
    have hsum : ((2 * c + L2 : ℕ) : ℝ) ≤ A * t ^ 10 := by
      push_cast
      rw [hA]
      linarith
    calc _ ≤ (((K + 1) ^ (2 * c) * (K + 2) ^ L2 : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_image_le.trans (by simp)
      _ ≤ ((K : ℝ) + 2) ^ (2 * c + L2) := by
          rw [pow_add]
          push_cast
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
            (by positivity)
      _ = Real.exp ((2 * c + L2 : ℕ) * Real.log (K + 2)) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp (δ * K) := by
          refine Real.exp_le_exp.2 ?_
          calc ((2 * c + L2 : ℕ) : ℝ) * Real.log (K + 2) ≤ (A * t ^ 10) * (12 * t) :=
                mul_le_mul hsum hlog hlog0 (by positivity)
            _ ≤ δ * K := by
                have h1 : (24 * A + 2 * δ) * (t ^ 10 * t) ≤ t * δ * (t ^ 10 * t) :=
                  mul_le_mul_of_nonneg_right hδt (by positivity)
                have h2 : 1 ≤ t ^ 10 * t := by nlinarith
                have h3 : 2 * δ ≤ 2 * δ * (t ^ 10 * t) := by nlinarith
                have h4 : 0 ≤ A * (t ^ 10 * t) := by positivity
                have hK2 : (K : ℝ) = t ^ 12 - 2 := by linarith
                rw [hK2]
                linarith
  · intro p p' hd ha hb h0
    obtain ⟨C1, C2, hC⟩ := approx hl hη (by positivity) hc1 hL2a hd ha hb h0
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (C1, C2)), fun i => hC i i.2⟩

end ArwHyper.Paths
