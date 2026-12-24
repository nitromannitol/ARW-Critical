/-
No particle crosses an annulus outside the critical radius. A particle which does has a path of
sites with jumps from the source. The part of the path inside the annulus is long, and the
odometer near it is small because the profile vanishes there: the path is a long empty path.
-/
import ArwPoint.PiecesB
import ArwDensity.StackProb
import ArwPoint.InterpProps
import ArwPoint.NoCrossPath
import ArwPoint.T5Bounds

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

private lemma floor_root {d n R : ℕ} (hd : d ≠ 0) (hn1 : R ^ d ≤ n) (hn2 : n < (R + 1) ^ d) :
    ⌊(n : ℝ) ^ ((d : ℝ)⁻¹)⌋₊ = R := by
  have hd' : (0 : ℝ) < (d : ℝ)⁻¹ := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    positivity
  rw [Nat.floor_eq_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  constructor
  · have h : (R : ℝ) ^ d ≤ n := by exact_mod_cast hn1
    have := Real.rpow_le_rpow (by positivity) h hd'.le
    rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg R) hd] at this
  · have h : (n : ℝ) < ((R : ℝ) + 1) ^ d := by exact_mod_cast hn2
    have := Real.rpow_lt_rpow (Nat.cast_nonneg n) h hd'
    rwa [Real.pow_rpow_inv_natCast (by positivity) hd] at this

private lemma eventually_poly_exp (A : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ R : ℕ in atTop, A * (R : ℝ) ^ k * Real.exp (-a * R) ≤ Real.exp (-(a / 2) * R) := by
  have h : Tendsto (fun R : ℕ => A * ((R : ℝ) ^ k * Real.exp (-(a / 2) * R))) atTop
      (𝓝 (A * 0)) := by
    refine Tendsto.const_mul A ?_
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (a / 2) (half_pos ha)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_natCast] using h
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one] with R hR
  have he : Real.exp (-a * R) = Real.exp (-(a / 2) * R) * Real.exp (-(a / 2) * R) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc A * (R : ℝ) ^ k * Real.exp (-a * R)
      = A * ((R : ℝ) ^ k * Real.exp (-(a / 2) * R)) * Real.exp (-(a / 2) * R) := by
        rw [he]
        ring
    _ ≤ Real.exp (-(a / 2) * R) := mul_le_of_le_one_left (Real.exp_pos _).le hR

theorem NoCross_holds : NoCross := by
  intro hEP hKC _ hPO hBF d _ hd lam hlam ρ hρ hρ0 hconc r1 r2 hr1 hr12 K hK hr2K
  have hd0 : d ≠ 0 := NeZero.ne d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
  have hprob : IsProbabilityMeasure (instrMeasure d lam) := by
    have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 hd0) hlam
    unfold instrMeasure
    infer_instance
  have hcrit : 0 ≤ critRad d ρ :=
    Real.rpow_nonneg (mul_nonneg ENNReal.toReal_nonneg hρ0.le) _
  have hr10 : 0 < r1 := lt_of_le_of_lt hcrit hr1
  set w : ℝ := (r2 - r1) / 3 with hw
  have hw0 : 0 < w := by
    rw [hw]
    linarith
  set ε : ℝ := w / (2 * d) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨θ, hθ, c1, hc1, H0, -, C1, hE⟩ := hEP d hd lam hlam ρ hρ hρ0 hconc
  set δ : ℝ := θ * ε ^ 2 / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set Ks : Set (E d) := {x | r1 ≤ ‖x‖ ∧ ‖x‖ ≤ r2} with hKs
  have hKsc : IsCompact Ks := by
    have h : Ks = Metric.closedBall 0 r2 ∩ {x | r1 ≤ ‖x‖} := by
      ext x
      simp [hKs, and_comm]
    rw [h]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have h0Ks : (0 : E d) ∉ Ks := fun h => by
    have := h.1
    rw [norm_zero] at this
    linarith
  obtain ⟨c2, hc2, C2, hD⟩ := hKC d hd lam hlam ρ hρ hρ0 hconc K hK Ks hKsc h0Ks δ hδ0
  set a : ℝ := min (c1 * w / (8 * d)) c2 with ha
  have ha0 : 0 < a := lt_min (by positivity) hc2
  refine expSmall_of_eventually _ (half_pos ha0) ?_
  have hlarge : ∀ T : ℝ, ∀ᶠ R : ℕ in atTop, T ≤ (R : ℝ) := fun T =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop T
  filter_upwards [eventually_poly_exp ((3 * K) ^ d * |C1| + 2 ^ d * |C2|) d ha0,
    eventually_ge_atTop 1, hlarge (2 / w), hlarge (4 * d / w), hlarge ((H0 + 2) / ε)]
    with R hR hR1 hRw hRl hRH
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hR0 : (0 : ℝ) < R := by linarith
  have hwR : 2 ≤ w * R := by
    have := (div_le_iff₀ hw0).1 hRw
    linarith
  have hwR4 : 4 * (d : ℝ) ≤ w * R := by
    have := (div_le_iff₀ hw0).1 hRl
    linarith
  have hεR : (H0 : ℝ) + 2 ≤ ε * R := by
    have := (div_le_iff₀ hε0).1 hRH
    linarith
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  set H := ⌊ε * R⌋₊ with hH
  have hHup : (H : ℝ) ≤ ε * R := Nat.floor_le (by positivity)
  have hHlow : ε * R / 2 ≤ H := by
    have h1 := Nat.lt_floor_add_one (ε * R)
    rw [← hH] at h1
    have h2 : (0 : ℝ) ≤ H0 := Nat.cast_nonneg _
    linarith
  have hH0 : H0 ≤ H := Nat.le_floor (by linarith)
  have hdH : (d : ℝ) * H ≤ w * R / 2 := by
    have h := mul_le_mul_of_nonneg_left hHup (Nat.cast_nonneg (α := ℝ) d)
    have h' : (d : ℝ) * (ε * R) = w * R / 2 := by
      rw [hε]
      field_simp
    linarith
  set l := ⌊w * R / (4 * d)⌋₊ with hl
  have hl1 : 1 ≤ l := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]
    linarith)
  have hlup : (l : ℝ) ≤ w * R / (4 * d) := Nat.floor_le (by positivity)
  have hllow : w * R / (8 * d) ≤ l := by
    have h1 := Nat.lt_floor_add_one (w * R / (4 * d))
    rw [← hl] at h1
    have h2 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have h3 : w * R / (8 * d) = w * R / (4 * d) / 2 := by
      field_simp
      ring
    linarith
  set V := nbox (0 : Site d) (K * R) with hV
  -- the exceptional events
  have hae : ∀ᵐ ins ∂instrMeasure d lam, ∀ n : ℕ,
      (∀ y, {j | ins y j ≠ none}.Infinite) ∧ ∀ x, odoV d V (Pi.single 0 n, ins) x ≠ ⊤ :=
    ae_all_iff.2 fun n => hBF d (by omega) lam hlam V (Pi.single 0 n)
  set N : Set (Site d → ℕ → Instr d) := {ins | ¬ ∀ n : ℕ,
    (∀ y, {j | ins y j ≠ none}.Infinite) ∧ ∀ x, odoV d V (Pi.single 0 n, ins) x ≠ ⊤} with hN
  have hN0 : instrMeasure d lam N = 0 := ae_iff.1 hae
  let Path : Site d → Set (Site d → ℕ → Instr d) := fun x0 =>
    {ins | LongEmptyPath (arwModel d lam) θ H l x0 ins}
  let Dev : ℕ → Set (Site d → ℕ → Instr d) := fun n =>
    {ins | ∃ x ∈ Ks, δ < |interp (fun z =>
        (((arwModel d lam).jumps V (Pi.single 0 n) ins z).toNat : ℝ)) R x / (R : ℝ) ^ 2
      - profile d ρ x|}
  have hPath : ∀ x0, instrMeasure d lam (Path x0)
      ≤ ENNReal.ofReal (|C1| * Real.exp (-a * R)) := by
    intro x0
    have h : instrMeasure d lam (Path x0) ≤ ENNReal.ofReal (C1 * Real.exp (-c1 * l)) :=
      hE H hH0 l hl1 x0
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    have h1 : a * R ≤ c1 * l := by
      have h2 : a * R ≤ c1 * w / (8 * d) * R :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le
      have h3 : c1 * w / (8 * d) * R = c1 * (w * R / (8 * d)) := by ring
      exact h2.trans (h3 ▸ mul_le_mul_of_nonneg_left hllow hc1.le)
    linarith
  have hDev : ∀ n, R ^ d ≤ n → n < (R + 1) ^ d →
      instrMeasure d lam (Dev n) ≤ ENNReal.ofReal (|C2| * Real.exp (-a * R)) := by
    intro n hn1 hn2
    have hn : 1 ≤ n := le_trans (Nat.one_le_pow _ _ hR1) hn1
    have h := hD n hn
    simp only [floor_root hd0 hn1 hn2] at h
    have h' : instrMeasure d lam (Dev n) ≤ ENNReal.ofReal (C2 * Real.exp (-c2 * R)) := h
    refine h'.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    have := mul_le_mul_of_nonneg_right (min_le_right (c1 * w / (8 * d)) c2) hR0.le
    rw [← ha] at this
    linarith
  have hcover : {ins : Site d → ℕ → Instr d | ∃ n : ℕ, R ^ d ≤ n ∧ n < (R + 1) ^ d ∧
      ∃ y : Site d, r2 * R ≤ ‖toE d y‖ ∧
        (0 < partCount d (Pi.single 0 n, ins)
            (fun z => (odoV d V (Pi.single 0 n, ins) z).toNat) y
          ∨ 1 ≤ (arwModel d lam).jumps V (Pi.single 0 n) ins y)}
      ⊆ N ∪ (⋃ x0 ∈ V, Path x0) ∪ ⋃ n ∈ Finset.Ico (R ^ d) ((R + 1) ^ d), Dev n := by
    rintro ins ⟨n, hn1, hn2, y, hy, hpart⟩
    by_cases hins : ins ∈ N
    · exact Or.inl (Or.inl hins)
    have hfin := (not_not.1 hins n).2
    by_cases hdev : ins ∈ Dev n
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨n, Finset.mem_Ico.2 ⟨hn1, hn2⟩, hdev⟩)
    refine Or.inl (Or.inr ?_)
    have hr2w : r1 + 3 * w = r2 := by
      rw [hw]
      ring
    have hzV : ∀ z : Site d, ‖toE d z‖ ≤ r2 * R → z ∈ V := by
      intro z hz
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have h1 : |(z i : ℝ)| ≤ ((K * R : ℕ) : ℝ) := by
        refine (abs_apply_le_norm z i).trans (hz.trans ?_)
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right hr2K.le hR0.le
      have h2 : |z i| ≤ ((K * R : ℕ) : ℤ) := by exact_mod_cast h1
      rw [Pi.zero_apply, zero_sub, zero_add]
      exact abs_le.1 h2
    have hsmall : ∀ z : Site d, r1 * R ≤ ‖toE d z‖ → ‖toE d z‖ ≤ r2 * R →
        (arwModel d lam).jumps V (Pi.single 0 n) ins z ≤ (⌊θ * (H : ℝ) ^ 2⌋₊ : ℕ∞) := by
      intro z hz1 hz2
      have hfinj : (arwModel d lam).jumps V (Pi.single 0 n) ins z ≠ ⊤ := by
        change (if odoV d V (Pi.single 0 n, ins) z = ⊤ then ⊤
          else (jumpsOut d (Pi.single 0 n, ins) z
            (odoV d V (Pi.single 0 n, ins) z).toNat : ℕ∞)) ≠ ⊤
        rw [ite_eq_right (hfin z)]
        exact ENat.natCast_ne_top _
      have hsc : scaled R z = (R : ℝ)⁻¹ • toE d z := by
        ext i
        simp [scaled, toE, div_eq_inv_mul]
      have hnorm : ‖scaled R z‖ = ‖toE d z‖ / R := by
        rw [hsc, norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]
      have hzKs : scaled R z ∈ Ks := by
        refine ⟨?_, ?_⟩
        · rw [hnorm, le_div_iff₀ hR0]
          exact hz1
        · rw [hnorm, div_le_iff₀ hR0]
          exact hz2
      have hprof : profile d ρ (scaled R z) = 0 := by
        rw [profile, ite_eq_right (not_lt.2 (hr1.le.trans hzKs.1))]
      have hbound : ((((arwModel d lam).jumps V (Pi.single 0 n) ins z).toNat : ℝ))
          ≤ δ * (R : ℝ) ^ 2 := by
        have h := le_of_not_gt fun h => hdev ⟨scaled R z, hzKs, h⟩
        rw [(InterpProps_holds d _ R hR1).2.1 z, hprof, sub_zero,
          abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)] at h
        exact h
      have hθH : δ * (R : ℝ) ^ 2 ≤ θ * (H : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hHlow 2
        have h2 := mul_le_mul_of_nonneg_left h1 hθ.le
        have h3 : δ * (R : ℝ) ^ 2 = θ * (ε * R / 2) ^ 2 * 1 := by
          rw [hδ]
          ring
        linarith
      rw [← ENat.natCast_toNat hfinj, Nat.cast_le]
      exact Nat.le_floor (hbound.trans hθH)
    have hdl : (d : ℝ) * l ≤ w * R / 4 := by
      have h4 := mul_le_mul_of_nonneg_left hlup (Nat.cast_nonneg (α := ℝ) d)
      have h5 : (d : ℝ) * (w * R / (4 * d)) = w * R / 4 := by field_simp
      linarith
    obtain ⟨x0, hx0, hpath⟩ := longEmptyPath_of_reaches hPO lam hlam V n ins hfin θ H l r1 w R
      hr10 hR0 hwR hdH hdl (fun z _ hz => hzV z (hr2w ▸ hz))
      (fun z hz1 hz2 => hsmall z hz1 (hr2w ▸ hz2)) y (hr2w.symm ▸ hy) hpart
    exact Set.mem_iUnion₂.2 ⟨x0, hx0, hpath⟩
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add_left (measure_union_le _ _) _).trans ?_
  rw [hN0, zero_add]
  have h1 : instrMeasure d lam (⋃ x0 ∈ V, Path x0)
      ≤ ENNReal.ofReal ((V.card : ℝ) * (|C1| * Real.exp (-a * R))) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun x0 _ => hPath x0).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have h2 : instrMeasure d lam (⋃ n ∈ Finset.Ico (R ^ d) ((R + 1) ^ d), Dev n)
      ≤ ENNReal.ofReal ((((R + 1) ^ d - R ^ d : ℕ) : ℝ) * (|C2| * Real.exp (-a * R))) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n hn =>
      hDev n (Finset.mem_Ico.1 hn).1 (Finset.mem_Ico.1 hn).2).trans ?_)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hR)
  have hc1' : (V.card : ℝ) ≤ (3 * K) ^ d * (R : ℝ) ^ d := by
    have hcard : V.card = (2 * (K * R) + 1) ^ d := by
      simp only [hV, nbox, Fintype.card_piFinset, Pi.zero_apply, zero_sub, zero_add, Int.card_Icc,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
    have h : V.card ≤ (3 * K * R) ^ d := by
      rw [hcard]
      refine Nat.pow_le_pow_left ?_ d
      have : 1 ≤ K * R := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      rw [mul_assoc]
      omega
    rw [← mul_pow]
    exact_mod_cast h
  have hc2' : (((R + 1) ^ d - R ^ d : ℕ) : ℝ) ≤ 2 ^ d * (R : ℝ) ^ d := by
    have h : (R + 1) ^ d - R ^ d ≤ (2 * R) ^ d :=
      le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_left (by omega) d)
    rw [← mul_pow]
    exact_mod_cast h
  have h3 := mul_le_mul_of_nonneg_right hc1'
    (show 0 ≤ |C1| * Real.exp (-a * R) by positivity)
  have h4 := mul_le_mul_of_nonneg_right hc2'
    (show 0 ≤ |C2| * Real.exp (-a * R) by positivity)
  calc _ ≤ (3 * K) ^ d * (R : ℝ) ^ d * (|C1| * Real.exp (-a * R))
        + 2 ^ d * (R : ℝ) ^ d * (|C2| * Real.exp (-a * R)) := add_le_add h3 h4
    _ = _ := by ring

end ArwPoint
