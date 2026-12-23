/-
The number of letters popped at a site is geometric: `P(kappa_i >= m) = (1 - 1/G(i,i))^m`.
-/
import ArwStacks.PopThin

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

namespace ArwStacks

universe u v

namespace Tail

attribute [local instance] instOptionSpace instOptionSingle

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

lemma tail_heads (h : net.Transient) (i0 : V) (m : ℕ) :
    (thin net i0 1 le_rfl).dirLaw {e | m ≤ (thin net i0 1 le_rfl).kappa e i0}
      = ENNReal.ofReal ((1 - 1 / net.green i0 i0) ^ m) := by
  set H := thin net i0 1 le_rfl with hH
  have hHt : H.Transient := thin_transient net h i0 1 le_rfl
  have hprob : IsProbabilityMeasure H.dirLaw := by unfold Net.dirLaw; infer_instance
  set g : ℝ := net.green i0 i0 with hg
  set f : (V → ℕ) → ℝ≥0∞ := fun k => runWeight H k * acyWeight H with hf
  have hfm : ∀ k, H.dirLaw {e | H.PopsTo e k} = f k := fun k => measure_popsTo H k
  have hf1 : ∑' k, f k = 1 := by
    rw [← tsum_popsTo H hHt]
    exact tsum_congr fun k => (hfm k).symm
  set a : ℕ → ℝ≥0∞ := fun n => ∑' k : V → ℕ, if k i0 = n then f k else 0 with ha
  have hswap : ∀ φ : ℕ → ℝ≥0∞, ∑' n, φ n * a n = ∑' k : V → ℕ, φ (k i0) * f k := by
    intro φ
    simp only [ha, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun k => ?_
    rw [tsum_eq_single (k i0)]
    · rw [ite_eq_left rfl]
    · intro n hn
      rw [ite_eq_right (Ne.symm hn), mul_zero]
  have ha1 : ∀ n, a n ≤ 1 := by
    intro n
    rw [← hf1]
    refine ENNReal.tsum_le_tsum fun k => ?_
    split
    · exact le_rfl
    · exact zero_le
  have hat : ∀ n, a n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (ha1 n)
  -- the generating function in real numbers
  have hgen : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      HasSum (fun n => (a n).toReal * x ^ n) (x + (1 - x) * g)⁻¹ := by
    intro x hx0 hx1
    set w : ℝ≥0∞ := ENNReal.ofReal x with hw
    have hw1 : w ≤ 1 := by
      rw [hw, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hx1
    have hwr : w.toReal = x := ENNReal.toReal_ofReal hx0
    have hG := genfun net h i0 w hw1
    rw [← hH, hwr, ← hg] at hG
    have hS : ∑' n, w ^ n * a n = ∑' k : V → ℕ, w ^ k i0 * f k := hswap fun n => w ^ n
    have hfin : ∑' n, w ^ n * a n ≠ ⊤ := by
      rw [hS]
      refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans ?_ hf1.le)
      refine ENNReal.tsum_le_tsum fun k => ?_
      exact mul_le_of_le_one_left' (pow_le_one' hw1 _)
    have hsum := ENNReal.hasSum_toReal hfin
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfin), hS,
      eq_inv_of_mul_eq_one_left hG] at hsum
    refine hsum.congr_fun fun n => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, hwr, mul_comm]
  -- the value at `0` shows that `g ≥ 1`
  have h0 : (a 0).toReal = g⁻¹ := by
    have h1 := hgen 0 le_rfl zero_le_one
    have h2 : HasSum (fun n => (a n).toReal * (0 : ℝ) ^ n) (a 0).toReal := by
      have h3 := hasSum_single (f := fun n => (a n).toReal * (0 : ℝ) ^ n) 0
        fun n hn => by rw [zero_pow hn, mul_zero]
      simpa using h3
    have := h1.unique h2
    simpa using this.symm
  have ha0 : (a 0).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ha1 0)
  have hg1 : 1 ≤ g := by
    have h1 : 0 ≤ g⁻¹ := h0 ▸ ENNReal.toReal_nonneg
    have h2 : g⁻¹ ≤ 1 := h0 ▸ ha0
    have h3 : g ≠ 0 := by
      intro e
      have h4 := genfun net h i0 0 zero_le_one
      rw [← hg, e] at h4
      simp at h4
    have h5 : 0 < g := lt_of_le_of_ne (inv_nonneg.1 h1) (Ne.symm h3)
    exact (inv_le_one₀ h5).1 h2
  have hg0 : 0 < g := lt_of_lt_of_le one_pos hg1
  set q : ℝ := 1 - 1 / g with hq
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg, div_le_one hg0]
    exact hg1
  have hq1 : q < 1 := by
    rw [hq]
    have : 0 < 1 / g := by positivity
    linarith
  have hgq : (1 - q) = g⁻¹ := by rw [hq]; ring
  -- the coefficients
  have hcoef : ∀ n, (a n).toReal = (1 - q) * q ^ n := by
    have hb1 : ∀ n, (1 - q) * q ^ n ≤ 1 := fun n =>
      (mul_le_mul (by linarith : 1 - q ≤ 1) (pow_le_one₀ hq0 hq1.le) (pow_nonneg hq0 _)
        zero_le_one).trans_eq (one_mul 1)
    have hb0 : ∀ n, 0 ≤ (1 - q) * q ^ n := fun n => mul_nonneg (by linarith) (pow_nonneg hq0 _)
    have hc := coeff_zero (fun n => (a n).toReal - (1 - q) * q ^ n) (fun n => by
      have h1 : (a n).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ha1 n)
      have h2 : 0 ≤ (a n).toReal := ENNReal.toReal_nonneg
      rw [abs_le]
      constructor <;> linarith [hb0 n, hb1 n]) (fun x hx hx2 => by
      have h1 := hgen x hx.le (by linarith)
      have h2 : HasSum (fun n => (1 - q) * q ^ n * x ^ n) ((1 - q) * (1 - q * x)⁻¹) := by
        have h3 : q * x < 1 := by
          have := mul_le_mul hq1.le (show x ≤ 1 / 2 from hx2) hx.le zero_le_one
          linarith
        refine ((hasSum_geometric_of_lt_one (mul_nonneg hq0 hx.le) h3).mul_left (1 - q)).congr_fun
          fun n => ?_
        rw [mul_pow, mul_assoc]
      have h4 : (x + (1 - x) * g)⁻¹ = (1 - q) * (1 - q * x)⁻¹ := by
        rw [hgq, ← mul_inv]
        congr 1
        rw [hq]
        field_simp
        ring
      have h5 := h1.sub h2
      rw [h4, sub_self] at h5
      refine h5.congr_fun fun n => ?_
      ring)
    exact fun n => sub_eq_zero.1 (hc n)
  -- the tail
  have hae : ({e | m ≤ H.kappa e i0} : Set _)
      =ᵐ[H.dirLaw] ⋃ k : V → ℕ, if m ≤ k i0 then {e | H.PopsTo e k} else ∅ := by
    have hk : ∀ e k, H.PopsTo e k → H.kappa e = k := by
      intro e k hk
      have hex : ∃ k, H.PopsTo e k := ⟨k, hk⟩
      unfold Net.kappa
      rw [dite_eq_left hex]
      exact PopUnique_holds H e _ _ hex.choose_spec hk
    refine Filter.eventuallyEqSet_iff.2 ((PopStops_holds H hHt).mono fun e ⟨k, hek⟩ => ?_)
    rw [Set.mem_ofPred_eq, Set.mem_iUnion, hk e k hek]
    constructor
    · intro hm
      exact ⟨k, by rw [ite_eq_left hm]; exact hek⟩
    · rintro ⟨k', hk'⟩
      split at hk'
      · rename_i hm
        have : k' = k := PopUnique_holds H e _ _ hk' hek
        rwa [this] at hm
      · exact absurd hk' (Set.notMem_empty _)
  have hmeasure : H.dirLaw {e | m ≤ H.kappa e i0} = ∑' n, (if m ≤ n then 1 else 0) * a n := by
    rw [measure_congr hae, measure_iUnion, hswap]
    · refine tsum_congr fun k => ?_
      split
      · rw [one_mul, hfm]
      · rw [zero_mul, measure_empty]
    · intro k k' hne
      refine Set.disjoint_left.2 fun e h1 h2 => ?_
      dsimp only at h1 h2
      split at h1
      · split at h2
        · exact hne (PopUnique_holds H e _ _ h1 h2)
        · exact absurd h2 (Set.notMem_empty _)
      · exact absurd h1 (Set.notMem_empty _)
    · intro k
      split
      · exact measurableSet_popsTo H k
      · exact MeasurableSet.empty
  have htail : HasSum (fun n => (if m ≤ n then (1 : ℝ) else 0) * ((1 - q) * q ^ n)) (q ^ m) := by
    have h1 : HasSum (fun j => (if m ≤ j + m then (1 : ℝ) else 0) * ((1 - q) * q ^ (j + m)))
        (q ^ m) := by
      have h2 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((1 - q) * q ^ m)
      have h3 : (1 - q) * q ^ m * (1 - q)⁻¹ = q ^ m := by
        have : (1 - q) ≠ 0 := by linarith
        field_simp
      rw [h3] at h2
      refine h2.congr_fun fun j => ?_
      rw [ite_eq_left (Nat.le_add_left _ _), pow_add]
      ring
    have h4 := (hasSum_nat_add_iff (f := fun n => (if m ≤ n then (1 : ℝ) else 0)
      * ((1 - q) * q ^ n)) m).1 h1
    rwa [Finset.sum_eq_zero (fun n hn => by
      rw [ite_eq_right (Nat.not_le.2 (Finset.mem_range.1 hn)), zero_mul]), add_zero] at h4
  rw [hmeasure, ← htail.tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ htail.summable]
  · refine tsum_congr fun n => ?_
    split
    · rw [one_mul, one_mul, ← hcoef, ENNReal.ofReal_toReal (hat n)]
    · rw [zero_mul, zero_mul, ENNReal.ofReal_zero]
  · intro n
    refine mul_nonneg (by split <;> norm_num) (mul_nonneg (by linarith) (pow_nonneg hq0 _))

/-- The tail, for a network with any alphabet. -/
theorem tail (h : net.Transient) (i : V) (m : ℕ) :
    net.dirLaw {e | m ≤ net.kappa e i} = ENNReal.ofReal ((1 - 1 / net.green i i) ^ m) := by
  set H := thin net i 1 le_rfl with hH
  set Φ : Dirs A → Dirs (fun _ : V => Option V) := fun e j l => net.head j (e j l) with hΦ
  have hhead : ∀ j, Measurable (net.head j) := fun j => measurable_of_finite _
  have hΦm : Measurable Φ := by
    refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun l => ?_
    exact (hhead j).comp ((measurable_pi_apply l).comp (measurable_pi_apply j))
  have hmap : Measure.map Φ net.dirLaw = H.dirLaw := by
    have h1 : ∀ j, Measurable fun x : ℤ → A j => fun l => net.head j (x l) := fun j =>
      measurable_pi_iff.2 fun l => (hhead j).comp (measurable_pi_apply l)
    unfold Net.dirLaw
    have h2 := Measure.infinitePi_map_pi
      (μ := fun j : V => Measure.infinitePi fun _ : ℤ => (net.p j).toMeasure)
      (f := fun j (x : ℤ → A j) l => net.head j (x l)) h1
    refine h2.trans (congrArg _ (funext fun j => ?_))
    have h3 := Measure.infinitePi_map_pi (μ := fun _ : ℤ => (net.p j).toMeasure)
      (f := fun _ => net.head j) (fun _ => hhead j)
    refine h3.trans (congrArg _ (funext fun _ => ?_))
    rw [PMF.toMeasure_map _ _ (hhead j), hH, thin_one]
    rfl
  have hk : ∀ e, net.kappa e = H.kappa (Φ e) := fun e => rfl
  have hset : MeasurableSet {e | m ≤ H.kappa e i} := by
    have hHm : ∀ k : V → ℕ, MeasurableSet {e | H.PopsTo e k} := measurableSet_popsTo H
    have e1 : {e | m ≤ H.kappa e i}
        = (⋃ k : V → ℕ, if m ≤ k i then {e | H.PopsTo e k} else ∅)
          ∪ {e | m ≤ 0 ∧ ∀ k, ¬ H.PopsTo e k} := by
      ext e
      by_cases hex : ∃ k, H.PopsTo e k
      · have hkap : H.PopsTo e (H.kappa e) := by
          unfold Net.kappa
          rw [dite_eq_left hex]
          exact hex.choose_spec
        constructor
        · intro hm
          refine Or.inl (Set.mem_iUnion.2 ⟨H.kappa e, ?_⟩)
          rw [ite_eq_left (show m ≤ H.kappa e i from hm)]
          exact hkap
        · rintro (h1 | ⟨-, h2⟩)
          · obtain ⟨k, hk'⟩ := Set.mem_iUnion.1 h1
            split at hk'
            · rename_i hm
              change m ≤ H.kappa e i
              rw [PopUnique_holds H e _ _ hkap hk']
              exact hm
            · exact absurd hk' (Set.notMem_empty _)
          · exact absurd hkap (h2 _)
      · have h0 : H.kappa e = 0 := by
          unfold Net.kappa
          rw [dite_eq_right hex]
        have hno : ∀ k, ¬ H.PopsTo e k := not_exists.1 hex
        constructor
        · intro hm
          refine Or.inr ⟨?_, hno⟩
          change m ≤ H.kappa e i at hm
          rwa [h0] at hm
        · rintro (h1 | ⟨h2, -⟩)
          · obtain ⟨k, hk'⟩ := Set.mem_iUnion.1 h1
            split at hk'
            · exact absurd hk' (hno k)
            · exact absurd hk' (Set.notMem_empty _)
          · change m ≤ H.kappa e i
            rw [h0]
            exact h2
    rw [e1]
    refine MeasurableSet.union (MeasurableSet.iUnion fun k => ?_) ?_
    · split
      · exact hHm k
      · exact MeasurableSet.empty
    · simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun k => (hHm k).compl)
  have e2 : {e | m ≤ net.kappa e i} = Φ ⁻¹' {e | m ≤ H.kappa e i} := rfl
  rw [e2, ← Measure.map_apply hΦm hset, hmap]
  exact tail_heads net h i m

end Tail

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- `PopTail`. -/
theorem PopTail_holds : PopTail net :=
  fun h i m => Tail.tail net h i m

end ArwStacks
