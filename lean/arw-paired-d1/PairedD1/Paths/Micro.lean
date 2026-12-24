import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import ArwDensity.DensityConjectureFinal

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

lemma MicroPiece_pre {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hf : MeasurePreserving f μ μ) (s : Set α) : μ (f ⁻¹' s) ≤ μ s :=
  (Measure.le_map_apply hf.measurable.aemeasurable s).trans_eq (by rw [hf.map_eq])

/-- The mean exit counts of the walks from a balanced source are `ρ m / 2` up to a bounded
error. -/
lemma MicroPiece_sums (ρ θ : ℝ) (m : ℕ) :
    |∑ i ∈ Finset.Icc 1 m, (balanced ρ θ (i : ℤ) : ℝ) * (1 - (i : ℝ) / (m + 1)) - ρ * m / 2| ≤ 2 ∧
      |∑ i ∈ Finset.Icc 1 m, (balanced ρ θ (i : ℤ) : ℝ) * ((i : ℝ) / (m + 1)) - ρ * m / 2|
        ≤ 2 := by
  set β : ℕ → ℝ := fun i => (balanced ρ θ (i : ℤ) : ℝ) with hβ
  set H : ℕ → ℝ := fun k => ∑ i ∈ Finset.Icc 1 k, β i with hH
  set e : ℕ → ℝ := fun k => H k - (k : ℝ) * ρ with he
  have hHs : ∀ k, H (k + 1) = H k + β (k + 1) := fun k =>
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 k) β
  have hHf : ∀ k : ℕ, H k = (⌊(k : ℝ) * ρ + θ⌋ : ℝ) - ⌊θ⌋ := by
    intro k
    induction k with
    | zero => simp [hH]
    | succ k ih =>
      have h1 : β (k + 1)
          = (⌊((k : ℝ) + 1) * ρ + θ⌋ : ℝ) - ⌊(k : ℝ) * ρ + θ⌋ := by
        simp only [hβ, balanced]
        push_cast
        rw [add_sub_cancel_right]
      rw [hHs, ih, h1]
      push_cast
      ring
  have hebd : ∀ k, |e k| ≤ 1 := by
    intro k
    simp only [he, hHf]
    rw [abs_le]
    have h1 := Int.floor_le ((k : ℝ) * ρ + θ)
    have h2 := Int.lt_floor_add_one ((k : ℝ) * ρ + θ)
    have h3 := Int.floor_le θ
    have h4 := Int.lt_floor_add_one θ
    constructor <;> linarith
  have hAbel : ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * β i
      = k * H k - ∑ j ∈ Finset.range k, H j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih, Finset.sum_range_succ, hHs]
      push_cast
      ring
  have hG : ∀ k : ℕ, ∑ j ∈ Finset.range k, H j
      = ρ * k * (k - 1) / 2 + ∑ j ∈ Finset.range k, e j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : H k = k * ρ + e k := by simp only [he]; ring
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, h1]
      push_cast
      ring
  have hE : |∑ j ∈ Finset.range m, e j| ≤ m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hebd j).trans ?_
    simp
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hS2 : ∑ i ∈ Finset.Icc 1 m, β i * ((i : ℝ) / (m + 1))
      = ρ * m / 2 + (m * e m - ∑ j ∈ Finset.range m, e j) / (m + 1) := by
    have h1 : ∑ i ∈ Finset.Icc 1 m, β i * ((i : ℝ) / (m + 1))
        = (∑ i ∈ Finset.Icc 1 m, (i : ℝ) * β i) / (m + 1) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : H m = m * ρ + e m := by simp only [he]; ring
    rw [h1, hAbel, hG, h2]
    field_simp
    ring
  have hS1 : ∑ i ∈ Finset.Icc 1 m, β i * (1 - (i : ℝ) / (m + 1))
      = ρ * m / 2 + (e m + ∑ j ∈ Finset.range m, e j) / (m + 1) := by
    have h1 : ∑ i ∈ Finset.Icc 1 m, β i * (1 - (i : ℝ) / (m + 1))
        = H m - ∑ i ∈ Finset.Icc 1 m, β i * ((i : ℝ) / (m + 1)) := by
      simp only [hH]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : H m = m * ρ + e m := by simp only [he]; ring
    rw [h1, hS2, h2]
    field_simp
    ring
  have hem := abs_le.1 (hebd m)
  have hE' := abs_le.1 hE
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  constructor
  · change |∑ i ∈ Finset.Icc 1 m, β i * (1 - (i : ℝ) / (m + 1)) - ρ * m / 2| ≤ 2
    rw [hS1, add_sub_cancel_left, abs_div, abs_of_pos hm1, div_le_iff₀ hm1, abs_le]
    constructor <;> linarith [hem.1, hem.2, hE'.1, hE'.2]
  · change |∑ i ∈ Finset.Icc 1 m, β i * ((i : ℝ) / (m + 1)) - ρ * m / 2| ≤ 2
    have h1 := mul_le_mul_of_nonneg_left hem.1 hm0
    have h2 := mul_le_mul_of_nonneg_left hem.2 hm0
    rw [hS2, add_sub_cancel_left, abs_div, abs_of_pos hm1, div_le_iff₀ hm1, abs_le]
    constructor <;> linarith [hE'.1, hE'.2]

set_option maxHeartbeats 1000000 in
theorem MicroPiece_holds (𝓜 : Set Model) : MicroPiece 𝓜 := by
  intro hTree hPres hAdd hChange hBern hSource hZero hShift lam hlam
  obtain ⟨c0, C0, hc0, hC0, hZ⟩ := hZero lam (3 / 5) hlam (by norm_num)
  obtain ⟨CB, hCB, hB⟩ := hBern
  set ρ : ℝ := lam.rho with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact lam.nonneg
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact_mod_cast lam.le_one
  set τ : ℝ := 1 + 1 / c0 with hτ
  have hτ1 : 1 ≤ τ := le_add_of_nonneg_right (by positivity)
  set C : ℝ := τ + 2 * CB + 2 * C0 + 20 with hC
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun m hm θ u a c t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans ht
  set θ' : ℝ := θ + u * ρ with hθ'
  set h : ℤ → ℤ := fun i => balanced ρ θ' i with hh
  have hh01 : ∀ i, 0 ≤ h i ∧ h i ≤ 1 := by
    intro i
    have hi : (i : ℝ) * ρ + θ' = (((i : ℝ) - 1) * ρ + θ') + ρ := by ring
    have h1 : ⌊((i : ℝ) - 1) * ρ + θ'⌋ ≤ ⌊(i : ℝ) * ρ + θ'⌋ :=
      Int.floor_le_floor (by rw [hi]; linarith)
    have h2 : ⌊(i : ℝ) * ρ + θ'⌋ ≤ ⌊((i : ℝ) - 1) * ρ + θ'⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_le_floor (by rw [hi]; linarith)
    simp only [hh, balanced]
    omega
  -- the origin
  obtain ⟨-, htrans, hshift⟩ := hShift lam hlam
  set M : ℝ := (m : ℝ) ^ (3 / 5 : ℝ) with hM
  set sq : ℝ := Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (m + 1)) with hsq
  set E : Set LineEnv := {ω | C * (M * t + sq + t) < resAt lam θ' ω 0 m a c} with hE
  have hset : {ω | C * (M * t + sq + t) < resAt lam θ ω u m a c} = trans u ⁻¹' E := by
    ext ω
    have : resAt lam θ ω u m a c = resAt lam θ' (trans u ω) 0 m a c := by
      unfold resAt
      rw [hshift θ ω u m a c]
    simp only [hE, Set.mem_ofPred_eq, Set.mem_preimage, this]
  rw [hset]
  refine (MicroPiece_pre (htrans u) E).trans ?_
  refine ((hTree lam hlam m).2 E).trans ?_
  -- the walks
  obtain ⟨R, W, hR, -, hRid, -, hWtail⟩ := hSource lam hlam m hm h hh01
  set a1 : ℕ := a.toNat with ha1
  set a2 : ℕ := (-a).toNat with ha2
  set c1 : ℕ := c.toNat with hc1
  set c2 : ℕ := (-c).toNat with hc2
  set v : ℤ → ℤ := endSrc m a c with hv
  set v1 : ℤ → ℤ := endSrc m a1 c1 with hv1
  set v2 : ℤ → ℤ := endSrc m a2 c2 with hv2
  have haa : a = (a1 : ℤ) - a2 := by omega
  have hcc : c = (c1 : ℤ) - c2 := by omega
  have hsum : v + v2 = v1 := by
    funext x
    simp only [hv, hv1, hv2, endSrc, Pi.add_apply]
    split_ifs <;> omega
  set μ := lawTree lam m with hμ
  have hPv : MeasurePreserving (walkR m v) μ μ := (hPres lam hlam m v).1
  set f : LineEnv → LineEnv := fun ω => walkR m v (R ω) with hf
  have hPf : MeasurePreserving f μ μ := hPv.comp hR
  set M1 : ℝ := ((a1 : ℝ) * m + c1) / (m + 1) with hM1
  set M2 : ℝ := ((a1 : ℝ) + c1 * m) / (m + 1) with hM2
  set N1 : ℝ := ((a2 : ℝ) * m + c2) / (m + 1) with hN1
  set N2 : ℝ := ((a2 : ℝ) + c2 * m) / (m + 1) with hN2
  set S1 : ℝ := ∑ i ∈ Finset.Icc 1 m, (h i : ℝ) * (1 - (i : ℝ) / (m + 1)) with hS1
  set S2 : ℝ := ∑ i ∈ Finset.Icc 1 m, (h i : ℝ) * ((i : ℝ) / (m + 1)) with hS2
  set s : ℝ := Real.sqrt (m * t) with hs
  set r1 : ℝ := CB * (Real.sqrt (t * (a1 + c1) / (m + 1)) + t) with hr1
  set r2 : ℝ := CB * (Real.sqrt (t * (a2 + c2) / (m + 1)) + t) with hr2
  set A1 : Set LineEnv := {ω | τ * t * M < |(respS 0 ω 0 m 0 0).1 - ρ * m / 2|} with hA1
  set A2 : Set LineEnv := {ω | τ * t * M < |(respS 0 ω 0 m 0 0).2 - ρ * m / 2|} with hA2
  set B1 : Set LineEnv := {ω | s < |((W ω).1 : ℝ) - S1|} with hB1
  set B2 : Set LineEnv := {ω | s < |((W ω).2 : ℝ) - S2|} with hB2
  set D1 : Set LineEnv := {ω | r1 < |((exitsW m v1 ω).1 : ℝ) - M1|} with hD1
  set D2 : Set LineEnv := {ω | r1 < |((exitsW m v1 ω).2 : ℝ) - M2|} with hD2
  set D3 : Set LineEnv := {ω | r2 < |((exitsW m v2 ω).1 : ℝ) - N1|} with hD3
  set D4 : Set LineEnv := {ω | r2 < |((exitsW m v2 ω).2 : ℝ) - N2|} with hD4
  set U : Set LineEnv := f ⁻¹' A1 ∪ f ⁻¹' A2 ∪ B1 ∪ B2 ∪ R ⁻¹' D1 ∪ R ⁻¹' D2
    ∪ f ⁻¹' D3 ∪ f ⁻¹' D4 with hU
  have hsub : E ≤ᵐ[μ] U := by
    have h1 := hR.quasiMeasurePreserving.ae (hAdd lam hlam m hm)
    have h2 := hR.quasiMeasurePreserving.ae (hChange lam hlam m hm)
    filter_upwards [hRid, h1, h2] with ω hid hadd hchange
    intro hω
    by_contra hbad
    change C * (M * t + sq + t) < resAt lam θ' ω 0 m a c at hω
    simp only [hU, Set.mem_union, Set.mem_preimage, not_or] at hbad
    obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩ := hbad
    replace g1 : |(respS 0 (f ω) 0 m 0 0).1 - ρ * m / 2| ≤ τ * t * M := not_lt.1 g1
    replace g2 : |(respS 0 (f ω) 0 m 0 0).2 - ρ * m / 2| ≤ τ * t * M := not_lt.1 g2
    replace g3 : |((W ω).1 : ℝ) - S1| ≤ s := not_lt.1 g3
    replace g4 : |((W ω).2 : ℝ) - S2| ≤ s := not_lt.1 g4
    replace g5 : |((exitsW m v1 (R ω)).1 : ℝ) - M1| ≤ r1 := not_lt.1 g5
    replace g6 : |((exitsW m v1 (R ω)).2 : ℝ) - M2| ≤ r1 := not_lt.1 g6
    replace g7 : |((exitsW m v2 (f ω)).1 : ℝ) - N1| ≤ r2 := not_lt.1 g7
    replace g8 : |((exitsW m v2 (f ω)).2 : ℝ) - N2| ≤ r2 := not_lt.1 g8
    have hex := (hadd v v2).2.1
    rw [hsum] at hex
    have hch := hchange 0 0 v a c 0 0 (by
      intro i
      have e1 : ((1 : ℤ) + (i.1 : ℤ) = 1) ↔ i.1 = 0 := by omega
      have e2 : ((1 : ℤ) + (i.1 : ℤ) = (m : ℤ)) ↔ i.1 + 1 = m := by omega
      simp only [srcAt, hv, endSrc, Pi.zero_apply, e1, e2, ite_self, add_zero, zero_add])
    have hresp : resp lam θ' ω 0 m a c = respS h ω 0 m a c := by
      have hm0 : 0 < m := hm
      unfold resp respS outS
      rw [dite_eq_left hm0, dite_eq_left hm0]
      rfl
    have hfull : resp lam θ' ω 0 m a c
        = respS 0 (f ω) 0 m 0 0 + ((a : ℝ), (c : ℝ))
          - (((exitsW m v (R ω)).1 : ℝ), ((exitsW m v (R ω)).2 : ℝ))
          - (((W ω).1 : ℝ), ((W ω).2 : ℝ)) := by
      rw [hresp, hid a c, hch]
      simp only [hf, Int.cast_zero, sub_zero]
    have hX1 : ((exitsW m v (R ω)).1 : ℝ)
        = ((exitsW m v1 (R ω)).1 : ℝ) - ((exitsW m v2 (f ω)).1 : ℝ) := by
      have := congrArg Prod.fst hex
      simp only [Prod.fst_add] at this
      rw [this]
      push_cast
      simp only [hf]
      ring
    have hX2 : ((exitsW m v (R ω)).2 : ℝ)
        = ((exitsW m v1 (R ω)).2 : ℝ) - ((exitsW m v2 (f ω)).2 : ℝ) := by
      have := congrArg Prod.snd hex
      simp only [Prod.snd_add] at this
      rw [this]
      push_cast
      simp only [hf]
      ring
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have haR : (a : ℝ) = (a1 : ℝ) - a2 := by exact_mod_cast haa
    have hcR : (c : ℝ) = (c1 : ℝ) - c2 := by exact_mod_cast hcc
    have hA : (a : ℝ) - ((a : ℝ) - c) / (m + 1) = M1 - N1 := by
      rw [hM1, hN1, haR, hcR]
      field_simp
      ring
    have hC' : (c : ℝ) - ((c : ℝ) - a) / (m + 1) = M2 - N2 := by
      rw [hM2, hN2, haR, hcR]
      field_simp
      ring
    obtain ⟨hs1, hs2⟩ := MicroPiece_sums ρ θ' m
    change |S1 - ρ * m / 2| ≤ 2 at hs1
    change |S2 - ρ * m / 2| ≤ 2 at hs2
    set B : ℝ := τ * t * M + 2 + s + r1 + r2 with hBdef
    have hres : resAt lam θ' ω 0 m a c ≤ B := by
      unfold resAt bigger
      rw [hfull]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      rw [abs_le] at g1 g2 g3 g4 g5 g6 g7 g8 hs1 hs2
      refine max_le ?_ ?_
      · rw [abs_le, hX1]
        constructor <;>
          linarith only [g1.1, g1.2, g3.1, g3.2, g5.1, g5.2, g7.1, g7.2, hs1.1, hs1.2, hA, hBdef]
      · rw [abs_le, hX2]
        constructor <;>
          linarith only [g2.1, g2.2, g4.1, g4.2, g6.1, g6.2, g8.1, g8.2, hs2.1, hs2.2, hC', hBdef]
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hM1' : 1 ≤ M := Real.one_le_rpow hm1' (by norm_num)
    have hsM : s ≤ M * t := by
      have h3 : Real.sqrt m ≤ M := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hm1' (by norm_num)
      have h4 : Real.sqrt t ≤ t := by
        rw [Real.sqrt_le_left ht0]
        nlinarith
      rw [hs, Real.sqrt_mul (Nat.cast_nonneg m)]
      exact mul_le_mul h3 h4 (Real.sqrt_nonneg _) (zero_le_one.trans hM1')
    have habs : ∀ (p q : ℕ), (p : ℝ) ≤ |(a : ℝ)| → (q : ℝ) ≤ |(c : ℝ)| →
        Real.sqrt (t * (p + q) / (m + 1)) ≤ sq := by
      intro p q hp hq
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hp hq) ht0) hm1.le)
    have hnat : ∀ z : ℤ, ((z.toNat : ℕ) : ℝ) ≤ |(z : ℝ)| := by
      intro z
      have h3 : ((z.toNat : ℕ) : ℤ) ≤ |z| := by
        rcases abs_cases z with h4 | h4 <;> omega
      rw [← Int.cast_abs]
      exact_mod_cast h3
    have hq1 := habs a1 c1 (hnat a) (hnat c)
    have hq2 := habs a2 c2 (by simpa [ha2] using hnat (-a)) (by simpa [hc2] using hnat (-c))
    have hr1' : r1 ≤ CB * (sq + t) := mul_le_mul_of_nonneg_left (by linarith only [hq1]) hCB.le
    have hr2' : r2 ≤ CB * (sq + t) := mul_le_mul_of_nonneg_left (by linarith only [hq2]) hCB.le
    have hMt : 0 ≤ M * t := mul_nonneg (zero_le_one.trans hM1') ht0
    have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
    have hfin : B ≤ C * (M * t + sq + t) := by
      have h5 : (τ + 1) * (M * t) ≤ C * (M * t) :=
        mul_le_mul_of_nonneg_right (by linarith only [hC, hCB, hC0, hτ1]) hMt
      have h6 : (2 * CB) * sq ≤ C * sq := mul_le_mul_of_nonneg_right (by linarith only [hC, hCB, hC0, hτ1]) hsq0
      have h7 : (2 * CB + 2) * t ≤ C * t := mul_le_mul_of_nonneg_right (by linarith only [hC, hCB, hC0, hτ1]) ht0
      have h8 : τ * t * M = τ * (M * t) := by ring
      linarith only [h5, h6, h7, h8, hBdef, hr1', hr2', hsM, ht]
    exact absurd (hω.trans_le (hres.trans hfin)) (lt_irrefl _)
  -- the probabilities
  set p : ℝ := Real.exp (-t) with hp
  have hp0 : 0 ≤ p := (Real.exp_pos _).le
  have hZt : 1 ≤ τ * t := by nlinarith
  have hzexp : C0 * Real.exp (-(c0 * (τ * t))) ≤ C0 * p := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0.le
    have h1 : c0 * τ = c0 + 1 := by
      rw [hτ]
      field_simp
    have h2 : c0 * (τ * t) = (c0 + 1) * t := by rw [← mul_assoc, h1]
    have h3 : 0 ≤ c0 * t := mul_nonneg hc0.le ht0
    linarith
  have hZ' := hZ m hm (τ * t) hZt
  have hA1le : μ A1 ≤ ENNReal.ofReal (C0 * p) := hZ'.1.trans (ENNReal.ofReal_le_ofReal hzexp)
  have hA2le : μ A2 ≤ ENNReal.ofReal (C0 * p) := hZ'.2.trans (ENNReal.ofReal_le_ofReal hzexp)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hW := hWtail s hs0
  have hwexp : 2 * Real.exp (-(2 * s ^ 2 / m)) ≤ 2 * p := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    have hm0 : (m : ℝ) ≠ 0 := by
      have : 0 < m := hm
      positivity
    have h1 : 2 * s ^ 2 / m = 2 * t := by
      rw [hs, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg m) ht0)]
      field_simp
    rw [h1]
    linarith
  have hB1le : μ B1 ≤ ENNReal.ofReal (2 * p) := hW.1.trans (ENNReal.ofReal_le_ofReal hwexp)
  have hB2le : μ B2 ≤ ENNReal.ofReal (2 * p) := hW.2.trans (ENNReal.ofReal_le_ofReal hwexp)
  have h12 := hB lam hlam m hm a1 c1 t ht
  have h34 := hB lam hlam m hm a2 c2 t ht
  have hD1le : μ D1 ≤ ENNReal.ofReal (2 * p) := h12.1
  have hD2le : μ D2 ≤ ENNReal.ofReal (2 * p) := h12.2
  have hD3le : μ D3 ≤ ENNReal.ofReal (2 * p) := h34.1
  have hD4le : μ D4 ≤ ENNReal.ofReal (2 * p) := h34.2
  have hUle : μ U ≤ ENNReal.ofReal (C0 * p) + ENNReal.ofReal (C0 * p) + ENNReal.ofReal (2 * p)
      + ENNReal.ofReal (2 * p) + ENNReal.ofReal (2 * p) + ENNReal.ofReal (2 * p)
      + ENNReal.ofReal (2 * p) + ENNReal.ofReal (2 * p) := by
    refine (measure_union_le _ _).trans (add_le_add ?_ ((MicroPiece_pre hPf _).trans hD4le))
    refine (measure_union_le _ _).trans (add_le_add ?_ ((MicroPiece_pre hPf _).trans hD3le))
    refine (measure_union_le _ _).trans (add_le_add ?_ ((MicroPiece_pre hR _).trans hD2le))
    refine (measure_union_le _ _).trans (add_le_add ?_ ((MicroPiece_pre hR _).trans hD1le))
    refine (measure_union_le _ _).trans (add_le_add ?_ hB2le)
    refine (measure_union_le _ _).trans (add_le_add ?_ hB1le)
    exact (measure_union_le _ _).trans
      (add_le_add ((MicroPiece_pre hPf _).trans hA1le) ((MicroPiece_pre hPf _).trans hA2le))
  have hC0p : 0 ≤ C0 * p := mul_nonneg hC0.le hp0
  have h2p : (0 : ℝ) ≤ 2 * p := mul_nonneg zero_le_two hp0
  rw [← ENNReal.ofReal_add hC0p hC0p, ← ENNReal.ofReal_add (by positivity) h2p,
    ← ENNReal.ofReal_add (by positivity) h2p, ← ENNReal.ofReal_add (by positivity) h2p,
    ← ENNReal.ofReal_add (by positivity) h2p, ← ENNReal.ofReal_add (by positivity) h2p,
    ← ENNReal.ofReal_add (by positivity) h2p] at hUle
  have hcast : (m : ℝ≥0∞) + 1 = ENNReal.ofReal ((m : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  refine (mul_le_mul_right ((measure_mono_ae hsub).trans hUle) _).trans ?_
  rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h9 : C0 * p + C0 * p + 2 * p + 2 * p + 2 * p + 2 * p + 2 * p + 2 * p
      = (2 * C0 + 12) * p := by ring
  have h10 : (2 * C0 + 12) * p ≤ C * p := mul_le_mul_of_nonneg_right (by linarith only [hC, hCB, hC0, hτ1]) hp0
  rw [h9]
  calc ((m : ℝ) + 1) * ((2 * C0 + 12) * p) ≤ ((m : ℝ) + 1) * (C * p) :=
        mul_le_mul_of_nonneg_left h10 (by positivity)
    _ = C * (m + 1) * p := by ring

end ArwHyper.Paths

#print axioms ArwHyper.Paths.MicroPiece_holds
