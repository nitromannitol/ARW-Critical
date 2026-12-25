/-
Above the density fixation does not hold almost surely. If it did, the limits of the jump counts
would be finite after every finite addition. One large finite addition starts the expansion, which
then never fails, so that the limit at the origin is infinite.
-/
import StoredChipsThreshold.InputLaw

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-- Heights that start at `0` and rise by at most `1` require at least `n - B` jumps after `n`
arrivals. -/
private lemma le_needed_add {B : ℕ} (s : ℕ → Fin (B + 1)) (h0 : s 0 = 0)
    (h1 : ∀ n, (s (n + 1) : ℕ) ≤ (s n : ℕ) + 1) (n : ℕ) : n ≤ needed s n + B := by
  have h : ∀ n, needed s n + (s n : ℕ) = n := by
    intro n
    induction n with
    | zero => simp [needed, h0]
    | succ n ih =>
      have := h1 n
      unfold needed at ih ⊢
      rw [Finset.sum_range_succ]
      omega
  have := h n
  have := (s n).isLt
  omega

/-- A site with many particles of the input jumps often. -/
private lemma le_jumps {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (hz : FromZero b) (x : Site d) (hx : x ∈ V) (m : ℕ)
    (hm : m + B ≤ t x) : (m : ℕ∞) ≤ jumps V t e b x := by
  unfold jumps
  rw [sInf_apply]
  refine le_iInf fun u => ?_
  have hu := u.2 x
  unfold required at hu
  rw [ite_eq_left hx] at hu
  refine le_trans ?_ hu
  have h := le_needed_add (b x) (hz x).1 (hz x).2 (t x)
  have h' : (m : ℕ∞) ≤ (needed (b x) (t x) : ℕ∞) := by
    exact_mod_cast (show m ≤ needed (b x) (t x) by omega)
  refine h'.trans ?_
  unfold upto
  exact le_iSup₂_of_le (t x) le_self_add le_rfl

private lemma bump_eq_zero (a : ℝ) (ha : 0 ≤ a) (r : ℕ) (y : Site d)
    (hy : y ∉ centred 0 (r + 1)) : bump a r y = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, y i ∉ Finset.Ioo ((0 : Site d) i - (r + 1 : ℕ)) ((0 : Site d) i
      + (r + 1 : ℕ)) := by
    by_contra h
    push Not at h
    exact hy (Fintype.mem_piFinset.2 h)
  rw [Finset.mem_Ioo] at hi
  simp only [Pi.zero_apply] at hi
  have h1 : (r : ℤ) ^ 2 ≤ (y i) ^ 2 := by
    refine sq_le_sq.2 ?_
    rw [Nat.abs_cast]
    rcases abs_cases (y i) with h | h <;> omega
  have h2 : (r : ℝ) ^ 2 ≤ (y i : ℝ) ^ 2 := by exact_mod_cast h1
  have h3 : (y i : ℝ) ^ 2 ≤ normSq y :=
    Finset.single_le_sum (f := fun j => (y j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha (by linarith))

private lemma bump_le (a : ℝ) (ha : 0 ≤ a) (r : ℕ) (y : Site d) :
    bump a r y ≤ a * (r : ℝ) ^ 2 := by
  refine max_le (mul_le_mul_of_nonneg_left ?_ ha) (mul_nonneg ha (sq_nonneg _))
  have : 0 ≤ normSq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem fixationFailsAbove_holds : Iid.ExpansionEverywhere → Iid.LimitsUnderFixation →
    Iid.ArrivalsAsStacks → Iid.FixationFailsAbove := by
  intro h6a3 h6b1 stationaryFromStored R d _ ρ hc ν p hν hfull hρp hfix
  have := hν.prob
  have : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw
    infer_instance
  have : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by
    unfold stackLaw dirLaw heightLaw
    infer_instance
  have : IsProbabilityMeasure (iidLaw R d ν) := by
    unfold iidLaw iidInput
    infer_instance
  set a : ℝ := ((p : ℝ) - ρ) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  obtain ⟨C, hC⟩ := h6a3 R d ρ hc ν p hν hρp 2
  -- a radius from which the failures of the expansion have total probability less than `1`
  set f : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal (max C 0 * (1 / (r : ℝ) ^ 2)) with hf
  have hfsum : ∑' r, f r ≠ ⊤ :=
    ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left (max C 0)).tsum_ofReal_ne_top
  obtain ⟨r0, hr0, hr01⟩ : ∃ r0 : ℕ, ∑' k, f (k + r0) < 1 ∧ 1 ≤ r0 :=
    (((ENNReal.tendsto_sum_nat_add f hfsum).eventually_lt_const zero_lt_one).and
      (eventually_ge_atTop 1)).exists
  set U : Set ((Site d → ℕ) × DirSt d × HtSt R d) :=
    ⋃ k : ℕ, ⋃ x : Site d, expandFail a (k + r0) x with hU
  have hUlt : iidLaw R d ν U < 1 := by
    refine lt_of_le_of_lt ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => ?_)) hr0
    refine (hC (k + r0) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hgood : ∀ᵐ ω ∂iidLaw R d ν, (∀ s : Site d → ℕ, (Function.support s).Finite →
      ∀ x, limJumps (ω.1 + s) ω.2 x ≠ ⊤) ∧ FromZero ω.2.2 := by
    refine ((h6b1 R d).1 ν hfull hfix).and ?_
    unfold iidLaw
    exact (Measure.quasiMeasurePreserving_snd (μ := iidInput d ν)
      (ν := stackLaw R d fun _ => 0)).ae (stationaryFromStored R d).2.1
  obtain ⟨ω, ⟨hfin, hz⟩, hωU⟩ : ∃ ω : (Site d → ℕ) × DirSt d × HtSt R d,
      ((∀ s : Site d → ℕ, (Function.support s).Finite →
        ∀ x, limJumps (ω.1 + s) ω.2 x ≠ ⊤) ∧ FromZero ω.2.2) ∧ ω ∉ U := by
    by_contra h
    have h0 : iidLaw R d ν Uᶜ = 0 :=
      measure_mono_null (fun ω hω hg => h ⟨ω, hg, hω⟩) (ae_iff.1 hgood)
    have h1 := measure_univ_le_add_compl (μ := iidLaw R d ν) U
    rw [measure_univ, h0, add_zero] at h1
    exact absurd hUlt (not_lt.2 h1)
  -- the addition that starts the expansion
  set m : ℕ := ⌈a * (r0 : ℝ) ^ 2⌉₊ with hm
  set s : Site d → ℕ := fun y => if y ∈ centred 0 (r0 + 1) then m + R.B else 0 with hs
  have hsfin : (Function.support s).Finite := by
    refine (centred (0 : Site d) (r0 + 1)).finite_toSet.subset fun y hy => ?_
    by_contra h
    exact hy (ite_eq_right (show y ∉ centred 0 (r0 + 1) from h))
  set t' : Site d → ℕ := ω.1 + s with ht'
  have hstart : ∀ y, (⌈bump a r0 y⌉₊ : ℕ∞) ≤ limJumps t' ω.2 y := by
    intro y
    by_cases hy : y ∈ centred 0 (r0 + 1)
    · have h1 : ⌈bump a r0 y⌉₊ ≤ m := Nat.ceil_mono (bump_le a ha0.le r0 y)
      have h2 : m + R.B ≤ t' y := by
        have : s y = m + R.B := ite_eq_left hy
        simp only [ht', Pi.add_apply, this]
        omega
      refine (show (⌈bump a r0 y⌉₊ : ℕ∞) ≤ m by exact_mod_cast h1).trans ?_
      unfold limJumps
      exact le_iSup_of_le (r0 + 1) (le_jumps _ _ _ _ hz y hy m h2)
    · rw [bump_eq_zero a ha0.le r0 y hy, Nat.ceil_zero, Nat.cast_zero]
      exact zero_le
  have hind : ∀ r, r0 ≤ r → ∀ y, (⌈bump a r y⌉₊ : ℕ∞) ≤ limJumps t' ω.2 y := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact hstart
    | succ r hr ih =>
      intro x
      by_contra h
      rw [not_le] at h
      refine hωU (Set.mem_iUnion.2 ⟨r - r0, Set.mem_iUnion.2 ⟨x, ?_⟩⟩)
      rw [Nat.sub_add_cancel hr]
      exact ⟨t', fun y => Nat.le_add_right _ _, ih, h⟩
  -- the limit at the origin is infinite
  obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.1 (hfin s hsfin 0)
  set r : ℕ := max r0 (⌈(K : ℝ) / a⌉₊ + 1) with hr
  have h1 := hind r (le_max_left _ _) 0
  rw [← ht'] at hK
  rw [← hK, Nat.cast_le, Nat.ceil_le] at h1
  have hb0 : bump a r (0 : Site d) = a * (r : ℝ) ^ 2 := by
    have : normSq (0 : Site d) = 0 := by simp [normSq]
    unfold bump
    rw [this, sub_zero]
    exact max_eq_left (mul_nonneg ha0.le (sq_nonneg _))
  rw [hb0] at h1
  have h2 : (K : ℝ) / a + 1 ≤ r := by
    have h3 : ⌈(K : ℝ) / a⌉₊ + 1 ≤ r := le_max_right _ _
    have h4 : (⌈(K : ℝ) / a⌉₊ : ℝ) + 1 ≤ r := by exact_mod_cast h3
    linarith [Nat.le_ceil ((K : ℝ) / a)]
  have h5 : (1 : ℝ) ≤ r := by
    exact_mod_cast le_trans hr01 (le_max_left r0 (⌈(K : ℝ) / a⌉₊ + 1))
  have h6 : (r : ℝ) ≤ (r : ℝ) ^ 2 := le_self_pow₀ h5 two_ne_zero
  have h7 := mul_le_mul_of_nonneg_left (h2.trans h6) ha0.le
  rw [mul_add, mul_div_cancel₀ _ ha0.ne', mul_one] at h7
  linarith

end HeightStacks.Threshold
