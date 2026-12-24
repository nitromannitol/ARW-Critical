/-
MT03 (l.1540-1545): the increment of the mean odometer.  The increments are
nonincreasing (concavity), so the increment at `j` lies between the secant slopes
to `⌊(1 ± h) j⌋`; eq:meanintro gives the limits of the secants, then `h ↓ 0`.
-/
import D4.Stage2.MeanTime
import Sandpile.Support.HeightLower

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The increments of the mean odometer are nonincreasing. -/
private theorem MT03_meanIncrement_antitone (ν : ℝ) :
    Antitone fun t : ℕ => Sandpile.meanOdometer (massesLaw ν) (t + 1) -
      Sandpile.meanOdometer (massesLaw ν) t := by
  refine antitone_nat_of_succ_le fun t => ?_
  have hi : Integrable id (gaussianReal 0 (ν ^ 2).toNNReal) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  exact Sandpile.meanOdometer_concave (d := 4) (by norm_num) (gaussianReal 0 (ν ^ 2).toNNReal)
    hi integral_id_gaussianReal hi.pos_part t

/-- A sum of `m` consecutive increments. -/
private theorem MT03_meanIncrement_secant (a : ℕ → ℝ)
    (ha : Antitone fun t => a (t + 1) - a t) (i m : ℕ) :
    (m : ℝ) * (a (i + m) - a (i + m - 1)) ≤ a (i + m) - a i ∧
      a (i + m) - a i ≤ m * (a (i + 1) - a i) := by
  have hsum : ∑ t ∈ Finset.range m, (a (i + t + 1) - a (i + t)) = a (i + m) - a i := by
    have h := Finset.sum_range_sub (fun t => a (i + t)) m
    simpa only [Nat.add_assoc, Nat.add_zero] using h
  constructor
  · rw [← hsum]
    have h := Finset.card_nsmul_le_sum (Finset.range m)
      (fun t => a (i + t + 1) - a (i + t)) (a (i + m) - a (i + m - 1)) (fun t ht => by
        rw [Finset.mem_range] at ht
        have h1 : i + t ≤ i + m - 1 := by omega
        have h2 : i + m - 1 + 1 = i + m := by omega
        have h3 : a (i + m - 1 + 1) - a (i + m - 1) ≤ a (i + t + 1) - a (i + t) := ha h1
        rwa [h2] at h3)
    rwa [Finset.card_range, nsmul_eq_mul] at h
  · rw [← hsum]
    have h := Finset.sum_le_card_nsmul (Finset.range m)
      (fun t => a (i + t + 1) - a (i + t)) (a (i + 1) - a i) (fun t _ => by
        have h1 : a (i + t + 1) - a (i + t) ≤ a (i + 1) - a i := ha (Nat.le_add_right i t)
        exact h1)
    rwa [Finset.card_range, nsmul_eq_mul] at h

/-- The growth of `log j - (3/4) log log j` along `k j ~ l j`. -/
private theorem MT03_meanIncrement_loglog (k : ℕ → ℕ) (l : ℝ) (hl : 0 < l)
    (hk : Tendsto (fun j : ℕ => (k j : ℝ) / j) atTop (𝓝 l)) :
    Tendsto k atTop atTop ∧
    Tendsto (fun j : ℕ => (Real.log (k j) - 3 / 4 * Real.log (Real.log (k j))) -
      (Real.log j - 3 / 4 * Real.log (Real.log j))) atTop (𝓝 (Real.log l)) := by
  have hkR : Tendsto (fun j : ℕ => (k j : ℝ)) atTop atTop := by
    have h := Tendsto.pos_mul_atTop hl hk (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have : (j : ℝ) ≠ 0 := by positivity
    field_simp
  have hkN : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.1 hkR
  refine ⟨hkN, ?_⟩
  have hlogj : Tendsto (fun j : ℕ => Real.log j) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun j : ℕ => Real.log ((k j : ℝ) / j)) atTop (𝓝 (Real.log l)) :=
    (Real.continuousAt_log hl.ne').tendsto.comp hk
  have h2 : Tendsto (fun j : ℕ => 1 + Real.log ((k j : ℝ) / j) / Real.log j) atTop (𝓝 1) := by
    have h := h1.div_atTop hlogj
    simpa using h.const_add 1
  have h3 : Tendsto (fun j : ℕ => Real.log (1 + Real.log ((k j : ℝ) / j) / Real.log j))
      atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
    rw [Real.log_one] at h
    exact h
  have h4 := h1.sub (h3.const_mul (3 / 4))
  rw [mul_zero, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 1, hkN.eventually_gt_atTop 1] with j hj hkj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (lt_trans zero_lt_one hj)
  have hk0 : (0 : ℝ) < k j := by exact_mod_cast (lt_trans zero_lt_one hkj)
  have hLj : 0 < Real.log j := Real.log_pos (by exact_mod_cast hj)
  have hLk : 0 < Real.log (k j) := Real.log_pos (by exact_mod_cast hkj)
  have e1 : Real.log ((k j : ℝ) / j) = Real.log (k j) - Real.log j :=
    Real.log_div hk0.ne' hj0.ne'
  have e2 : 1 + Real.log ((k j : ℝ) / j) / Real.log j = Real.log (k j) / Real.log j := by
    rw [e1]
    field_simp
    ring
  rw [e2, Real.log_div hLk.ne' hLj.ne', e1]
  ring

theorem MT03_meanIncrement_holds : MT03_meanIncrement := by
  intro ⟨C, hC⟩ ν hν
  set r : ℝ := ν / nuStar with hr
  have hr0 : 0 < r := by
    have : (0 : ℝ) < nuStar := by
      unfold nuStar
      positivity
    exact div_pos hν this
  set a : ℕ → ℝ := fun j => Sandpile.meanOdometer (massesLaw ν) j with ha
  have hanti : Antitone fun t => a (t + 1) - a t := MT03_meanIncrement_antitone ν
  set L : ℕ → ℝ := fun j => Real.log j - 3 / 4 * Real.log (Real.log j) with hL
  have hlim : Tendsto (fun j => a j / r - L j) atTop (𝓝 C) := hC ν hν
  have hsec : ∀ (k : ℕ → ℕ) (l : ℝ), 0 < l →
      Tendsto (fun j : ℕ => (k j : ℝ) / j) atTop (𝓝 l) →
      Tendsto (fun j => a (k j) - a j) atTop (𝓝 (r * Real.log l)) := by
    intro k l hl hk
    obtain ⟨hkN, hlog⟩ := MT03_meanIncrement_loglog k l hl hk
    have h := (((hlim.comp hkN).sub hlim).add hlog).const_mul r
    rw [sub_self, zero_add] at h
    refine h.congr fun j => ?_
    show r * (a (k j) / r - L (k j) - (a j / r - L j) + (L (k j) - L j)) = a (k j) - a j
    field_simp
    ring
  show Tendsto (fun j : ℕ => (j : ℝ) * (a (j + 1) - a j)) atTop (𝓝 r)
  have hm : ∀ h : ℝ, 0 < h → Tendsto (fun j : ℕ => (⌊h * j⌋₊ : ℝ) / j) atTop (𝓝 h) :=
    fun h hh => (tendsto_nat_floor_mul_div_atTop hh.le).comp tendsto_natCast_atTop_atTop
  have hm1 : ∀ h : ℝ, 0 < h → ∀ᶠ j : ℕ in atTop, 1 ≤ ⌊h * j⌋₊ := by
    intro h hh
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hh
    filter_upwards [this.eventually_ge_atTop 1] with j hj
    exact Nat.le_floor (by exact_mod_cast hj)
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨h, hh, hbh⟩ : ∃ h : ℝ, 0 < h ∧ b * (1 + h) < r := by
      refine ⟨(r - b) / (2 * (|b| + 1)), by
        have : 0 < r - b := sub_pos.2 hb
        positivity, ?_⟩
      have h1 : 0 < r - b := sub_pos.2 hb
      have h2 : b * ((r - b) / (2 * (|b| + 1))) ≤ (r - b) / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [le_abs_self b]
      nlinarith
    have hlow : b < r * Real.log (1 + h) / h := by
      have h1 : h / (1 + h) ≤ Real.log (1 + h) := by
        have := Real.one_sub_inv_le_log_of_pos (x := 1 + h) (by linarith)
        refine le_trans (le_of_eq ?_) this
        field_simp
        ring
      have h2 : b < r / (1 + h) := (lt_div_iff₀ (by linarith)).2 hbh
      refine h2.trans_le ?_
      rw [le_div_iff₀ hh]
      calc r / (1 + h) * h = r * (h / (1 + h)) := by ring
        _ ≤ r * Real.log (1 + h) := mul_le_mul_of_nonneg_left h1 hr0.le
    have hk : Tendsto (fun j : ℕ => ((j + ⌊h * j⌋₊ : ℕ) : ℝ) / j) atTop (𝓝 (1 + h)) := by
      refine ((hm h hh).const_add 1).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with j hj
      have : (j : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_add, add_div, div_self this]
    have hq := (hsec _ (1 + h) (by linarith) hk).div (hm h hh) hh.ne'
    filter_upwards [hq.eventually (eventually_gt_nhds hlow), hm1 h hh, eventually_gt_atTop 0]
      with j hj h1 hj0
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
    have hmR : (0 : ℝ) < ⌊h * j⌋₊ := by exact_mod_cast h1
    refine hj.trans_le ?_
    have h2 := (MT03_meanIncrement_secant a hanti j ⌊h * j⌋₊).2
    show (a (j + ⌊h * j⌋₊) - a j) / ((⌊h * j⌋₊ : ℝ) / j) ≤ j * (a (j + 1) - a j)
    rw [div_le_iff₀ (div_pos hmR hjR)]
    refine h2.trans (le_of_eq ?_)
    field_simp
  · intro b hb
    have hb0 : 0 < b := hr0.trans hb
    set h : ℝ := (b - r) / (2 * b) with hhdef
    have hh : 0 < h := div_pos (sub_pos.2 hb) (by positivity)
    have hh1 : h < 1 := by
      rw [hhdef, div_lt_one (by positivity)]
      linarith
    have hrb : r < b * (1 - h) := by
      have : b * (1 - h) = (b + r) / 2 := by
        rw [hhdef]
        field_simp
        ring
      rw [this]
      linarith
    have hup : -(r * Real.log (1 - h)) / h < b := by
      have h1 : -(h / (1 - h)) ≤ Real.log (1 - h) := by
        have := Real.one_sub_inv_le_log_of_pos (x := 1 - h) (by linarith)
        refine le_trans (le_of_eq ?_) this
        have : (1 - h) ≠ 0 := by linarith
        field_simp
        ring
      have h2 : r / (1 - h) < b := (div_lt_iff₀ (by linarith)).2 hrb
      refine lt_of_le_of_lt ?_ h2
      rw [div_le_iff₀ hh]
      have h3 := mul_le_mul_of_nonneg_left h1 hr0.le
      have h4 : r / (1 - h) * h = r * (h / (1 - h)) := by ring
      rw [h4]
      linarith
    have hle : ∀ j : ℕ, ⌊h * j⌋₊ ≤ j := fun j =>
      Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg j) hh1.le)
    have hk : Tendsto (fun j : ℕ => ((j - ⌊h * j⌋₊ : ℕ) : ℝ) / j) atTop (𝓝 (1 - h)) := by
      refine ((hm h hh).const_sub 1).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with j hj
      have : (j : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub (hle j), sub_div, div_self this]
    have hq := ((hsec _ (1 - h) (by linarith) hk).neg).div (hm h hh) hh.ne'
    have e : -(r * Real.log (1 - h)) / h < b := hup
    filter_upwards [hq.eventually (eventually_lt_nhds e), hm1 h hh, eventually_gt_atTop 0]
      with j hj h1 hj0
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
    have hmR : (0 : ℝ) < ⌊h * j⌋₊ := by exact_mod_cast h1
    refine lt_of_le_of_lt ?_ hj
    have h2 := (MT03_meanIncrement_secant a hanti (j - ⌊h * j⌋₊) ⌊h * j⌋₊).1
    rw [Nat.sub_add_cancel (hle j)] at h2
    have h3 : a (j + 1) - a j ≤ a j - a (j - 1) := by
      have h4 : a (j - 1 + 1 + 1) - a (j - 1 + 1) ≤ a (j - 1 + 1) - a (j - 1) :=
        hanti (Nat.le_succ (j - 1))
      rwa [Nat.sub_add_cancel (show 1 ≤ j from hj0)] at h4
    show (j : ℝ) * (a (j + 1) - a j)
      ≤ -(a (j - ⌊h * j⌋₊) - a j) / ((⌊h * j⌋₊ : ℝ) / j)
    rw [le_div_iff₀ (div_pos hmR hjR), neg_sub]
    have h5 : (j : ℝ) * (a (j + 1) - a j) * ((⌊h * j⌋₊ : ℝ) / j)
        = ⌊h * j⌋₊ * (a (j + 1) - a j) := by
      field_simp
    rw [h5]
    exact (mul_le_mul_of_nonneg_left h3 hmR.le).trans h2

end D4

#print axioms D4.MT03_meanIncrement_holds
