/-
Condition (T5) fails with exponentially small probability, for any model whose bit law is the
parity law on every finite set and which has the bound of `high` and the covers of the inputs of
small cubes. A small cube takes one of few inputs for a given field; for each, `high` bounds the law
of the final pattern by the terminal law of the walk on the cube, which concentrates.
-/
import HighDim.Ident.Pieces
import ArwPoint.T5Bounds

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

variable {d : ℕ}

/-- Concentration of the terminal density with parity bits on a translate of the cube: the
terminal law on the translate is the terminal law on the cube, relabelled. -/
private lemma conc_shift_par [NeZero d] (ρ γ c : ℝ) (s : ℕ) (z : Site d)
    (h : (gridNet d (cube d s)).stat parityBits
        {η | γ < |(∑ x, bitReal (η x)) / (s : ℝ) ^ d - ρ|}
      ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ) ^ d))) :
    (gridNet d (ArwDensity.shift d z (cube d s))).stat parityBits
        {η | γ < |(∑ x, bitReal (η x)) / (ArwDensity.shift d z (cube d s)).card - ρ|}
      ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ) ^ d)) := by
  obtain ⟨e, _, hlaw⟩ :=
    Th.Moved_of StatRelabel_holds GridTranslate_holds d none (cube d s) z
  change (gridNet d (ArwDensity.shift d z (cube d s))).stat parityBits
    = Measure.map (relabel e) ((gridNet d (cube d s)).stat parityBits) at hlaw
  rw [hlaw, Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  refine le_trans (measure_mono fun η hη => ?_) h
  have e1 : ∑ x, bitReal (relabel e η x) = ∑ x, bitReal (η x) :=
    Equiv.sum_comp e.symm fun x => bitReal (η x)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, e1, card_shift_cube, Nat.cast_pow] at hη ⊢
  exact hη

/-- The bound of `high` for one cube and one field. -/
private lemma one_cube [NeZero d] {m : Model d} {c c' C4 C5 ρ γ α κ R : ℝ} {s k n0 : ℕ}
    (hnu : ∀ V : Finset (Site d), m.nu V = parityBits)
    (hhigh : ∀ n : ℕ, 1 ≤ n → ∀ (z : Site d) (h : Site d → ℕ),
      let Q := ArwDensity.shift d z (cube d n)
      ∀ (E : Set (Q → Bool)) (k : ℕ),
        C4 * ((n : ℝ) ^ 2 + Real.log (2 * n) * Q.card) ≤ k →
        m.μ {ω | (∀ j : Q, (k : ℕ∞) ≤ m.jumps Q h ω j) ∧ (fun j : Q => m.occ Q h ω j) ∈ E}
          ≤ 3 * (gridNet d Q).stat (m.nu Q) E
            + ENNReal.ofReal (C5 * Q.card * Real.exp (-c * k / Real.log (2 * n))))
    (hn0 : ∀ n : ℕ, n0 ≤ n →
      (gridNet d (cube d n)).stat (m.nu (cube d n))
          {η | γ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
        ≤ ENNReal.ofReal (Real.exp (-c' * (n : ℝ) ^ d)))
    (hc' : 0 < c') (hα : 0 < α) (hR : 0 ≤ R) (hs1 : 1 ≤ s) (hsn : n0 ≤ s)
    (hsd : (s : ℝ) ^ d ≤ α * R) (hsd' : α * R ≤ 2 ^ d * (s : ℝ) ^ d)
    (hC4 : C4 * ((s : ℝ) ^ 2 + Real.log (2 * s) * (s : ℝ) ^ d) ≤ k)
    (hκ1 : κ ≤ c' * α / 2 ^ d) (htail : κ * R ≤ c * k / Real.log (2 * s))
    (z : Site d) (h : Site d → ℕ) :
    let Q := ArwDensity.shift d z (cube d s)
    m.μ {ω | (∀ j : Q, (k : ℕ∞) ≤ m.jumps Q h ω j) ∧
        (fun j : Q => m.occ Q h ω j) ∈ {η | γ < |(∑ x, bitReal (η x)) / Q.card - ρ|}}
      ≤ ENNReal.ofReal ((3 + |C5| * α * R) * Real.exp (-κ * R)) := by
  intro Q
  have h1 := hhigh s hs1 z h {η | γ < |(∑ x, bitReal (η x)) / Q.card - ρ|} k
    (by rw [card_shift_cube, Nat.cast_pow]; exact hC4)
  rw [hnu] at h1
  have h0 := hn0 s hsn
  rw [hnu] at h0
  have h2 := conc_shift_par ρ γ c' s z h0
  refine h1.trans ((add_le_add (mul_le_mul_right h2 3) le_rfl).trans ?_)
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    card_shift_cube, Nat.cast_pow]
  have h6 : C5 * (s : ℝ) ^ d * Real.exp (-c * k / Real.log (2 * s))
      ≤ |C5| * α * R * Real.exp (-κ * R) := by
    rw [mul_assoc |C5|]
    refine mul_le_mul (mul_le_mul (le_abs_self _) hsd (by positivity) (abs_nonneg _))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    rw [neg_mul, neg_mul, neg_div]
    exact neg_le_neg htail
  refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h6)) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : Real.exp (-c' * (s : ℝ) ^ d) ≤ Real.exp (-κ * R) := by
    refine Real.exp_le_exp.2 ?_
    have h4 : κ * R ≤ c' * α / 2 ^ d * R := mul_le_mul_of_nonneg_right hκ1 hR
    have h5 : c' * α / 2 ^ d * R ≤ c' * (s : ℝ) ^ d := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hsd' hc'.le
      linarith
    linarith
  linarith

/-- A failure of (T5) is one of the events of the cubes with corners in the box and of their
inputs. -/
private lemma T5_subset [NeZero d] {m : Model d} {M α ρ b γ : ℝ} {R N s k : ℕ}
    (hs : s = ⌊(α * R) ^ (d : ℝ)⁻¹⌋₊) (hs1 : 1 ≤ s) (hk : k = ⌈b * (R : ℝ) ^ 2⌉₊)
    (F : Site d → Finset (Site d → ℕ))
    (hw : ∀ z : Site d, ∀ (N : ℕ) (ν0 : Site d → ℕ) (ω : Site d → m.α)
      (t : Tuple d), Stabilizes m N M R ν0 ω t →
      (∀ x ∈ ArwDensity.shift d z (cube d s), x ∈ nbox (0 : Site d) (N - 1)) →
      (ArwDensity.shift d z (cube d s) : Set (Site d)) ⊆ t.V →
      ∃ w ∈ F z, ∀ x ∈ ArwDensity.shift d z (cube d s),
        (t.u x : ℕ∞) = m.jumps (ArwDensity.shift d z (cube d s)) (fun y => ν0 y + w y) ω x ∧
        t.η x = m.occ (ArwDensity.shift d z (cube d s)) (fun y => ν0 y + w y) ω x) :
    {x : (Site d → ℕ) × (Site d → m.α) | ∃ t : Tuple d,
        Stabilizes m N M R x.1 x.2 t ∧ ¬ T5 N R b γ α ρ t}
      ⊆ ⋃ z ∈ nbox (0 : Site d) N, ⋃ w ∈ F z,
        {x | (∀ j : ArwDensity.shift d z (cube d s), (k : ℕ∞) ≤
            m.jumps (ArwDensity.shift d z (cube d s)) (fun y => x.1 y + w y) x.2 j) ∧
          (fun j : ArwDensity.shift d z (cube d s) =>
            m.occ (ArwDensity.shift d z (cube d s)) (fun y => x.1 y + w y) x.2 j) ∈
          {η | γ < |(∑ x, bitReal (η x)) / (ArwDensity.shift d z (cube d s)).card - ρ|}} := by
  rintro x ⟨t, hst, hT⟩
  unfold T5 at hT
  rw [← hs] at hT
  obtain ⟨z', hT⟩ := not_forall.1 hT
  set z : Site d := fun i => (s : ℤ) * z' i with hz
  simp only [Classical.not_imp, not_le] at hT
  obtain ⟨hbox, hV, hu, hav⟩ := hT
  have hcorner : z ∈ ArwDensity.shift d z (cube d s) := by
    refine Finset.mem_map.2 ⟨0, Fintype.mem_piFinset.2 fun i => ?_, by simp⟩
    exact Finset.mem_Ico.2 ⟨le_rfl, by simp only [Pi.zero_apply]; omega⟩
  have hin : ∀ y ∈ ArwDensity.shift d z (cube d s), y ∈ nbox (0 : Site d) (N - 1) := by
    intro y hy
    refine Fintype.mem_piFinset.2 fun i => ?_
    have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 ((hbox y hy).2 (i, true)) i)
    have h2 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 ((hbox y hy).2 (i, false)) i)
    simp [nbr] at h1 h2
    rw [Finset.mem_Icc]
    simp only [Pi.zero_apply, zero_sub, zero_add]
    omega
  obtain ⟨w, hwF, hw'⟩ := hw z N x.1 x.2 t hst hin hV
  refine Set.mem_iUnion₂.2 ⟨z, (hbox z hcorner).1, Set.mem_iUnion₂.2 ⟨w, hwF, ?_, ?_⟩⟩
  · intro j
    rw [← (hw' j j.2).1, hk]
    exact_mod_cast Nat.ceil_le.2 (hu j j.2)
  · have e : ∑ j : ArwDensity.shift d z (cube d s),
        bitReal (m.occ (ArwDensity.shift d z (cube d s)) (fun y => x.1 y + w y) x.2 j)
        = ∑ y ∈ ArwDensity.shift d z (cube d s), (if t.η y then (1 : ℝ) else 0) := by
      rw [← Finset.sum_coe_sort (ArwDensity.shift d z (cube d s))
        fun y => if t.η y then (1 : ℝ) else 0]
      exact Finset.sum_congr rfl fun j _ => by rw [← (hw' j j.2).2]; rfl
    simp only [Set.mem_ofPred_eq, e]
    exact hav

/-- The event of one cube and one input, under the Poisson field and the lists: the event
depends on the field only through its values on the cube. -/
private lemma field_cube [NeZero d] {m : Model d} (hm : ModelFacts m) (p : ℝ≥0)
    (Q : Finset (Site d)) (w : Site d → ℕ) (k : ℕ) (S : Set (Q → Bool)) (β : ℝ≥0∞)
    (one : ∀ h : Site d → ℕ, m.μ
      {ω | (∀ j : Q, (k : ℕ∞) ≤ m.jumps Q h ω j) ∧ (fun j : Q => m.occ Q h ω j) ∈ S} ≤ β) :
    poissonInput m p
      {x | (∀ j : Q, (k : ℕ∞) ≤ m.jumps Q (fun y => x.1 y + w y) x.2 j) ∧
        (fun j : Q => m.occ Q (fun y => x.1 y + w y) x.2 j) ∈ S} ≤ β := by
  have := hm.prob
  refine prod_field_le _ _ Q (fun h => {ω |
    (∀ j : Q, (k : ℕ∞) ≤ m.jumps Q (fun y => h y + w y) ω j) ∧
    (fun j : Q => m.occ Q (fun y => h y + w y) ω j) ∈ S}) ?_ β (fun h => one _)
  intro h h' hh
  ext ω
  have e : ∀ j : Q,
      m.jumps Q (fun y => h y + w y) ω j = m.jumps Q (fun y => h' y + w y) ω j ∧
      m.occ Q (fun y => h y + w y) ω j = m.occ Q (fun y => h' y + w y) ω j := fun j =>
    hm.local_h Q _ _ ω (fun x hx => by simp only [hh x hx]) j j.2
  simp only [Set.mem_ofPred_eq, fun j => (e j).1, fun j => (e j).2]

/-- **T5Gen.** For a model with the facts used of it, the parity law of bits, the bound of
`high` and the covers of the inputs of small cubes, condition (T5) fails with exponentially
small probability. -/
theorem T5Gen_holds : T5Gen := by
  intro d _ hd m hm hnu high cover A M hA hM p ρ _ hconc b γ α hb hγ hα
  have hd0 : d ≠ 0 := NeZero.ne d
  have := hm.prob
  have : IsProbabilityMeasure (poissonInput m p) := by
    unfold poissonInput
    infer_instance
  obtain ⟨c, hc, C4, C5, hhigh⟩ := high
  simp only [gBound_of_two_le hd] at hhigh
  obtain ⟨c', hc', n0, hn0⟩ := hconc γ hγ
  set κ : ℝ := min (c' * α / 2 ^ d) (c * b / (2 * √α)) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  refine expSmall_of_eventually _ (c := κ / 2) (by positivity) ?_
  set r : ℝ := (d : ℝ)⁻¹ with hr
  have hd1 : (0 : ℝ) < d := by positivity
  have hr0 : 0 < r := inv_pos.2 hd1
  set ε : ℝ := κ / 8 * α ^ r / (4 * d * α) with hε
  have hε0 : 0 < ε := by
    have := Real.rpow_pos_of_pos hα r
    positivity
  have large : ∀ a : ℝ, ∀ᶠ R : ℕ in atTop, a ≤ (R : ℝ) := fun a =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop a
  filter_upwards [large 1, large (((n0 : ℝ) + 1) ^ d / α),
    large ((|C4| * α * (1 + 2 * √α) / b) ^ 2),
    log_sq_le (2 * A + 3) 1 (κ / 8 / d) (by positivity) one_pos (by positivity),
    log_sq_le (α + 1) 1 (κ / 8 / (2 * d)) (by positivity) one_pos (by positivity),
    log_sq_le (2 * d * M + 3) r ε (by positivity) hr0 hε0,
    log_sq_le (3 + |C5| * α) 1 (κ / 8) (by positivity) one_pos (by positivity)]
    with R hR1 hRn hR4 hlN hls hlK hlC
  have hR0 : (0 : ℝ) < R := by linarith
  have hR1' : 1 ≤ R := by exact_mod_cast hR1
  have hR2 : (R : ℝ) ≤ (R : ℝ) ^ 2 := le_self_pow₀ hR1 two_ne_zero
  rw [Real.rpow_one] at hlN hls hlC
  -- the side of the small cubes
  set s : ℕ := ⌊(α * R) ^ r⌋₊ with hs
  have hsn : n0 + 1 ≤ s := by
    refine Nat.le_floor ?_
    have h : ((n0 : ℝ) + 1) ^ d ≤ α * R := by
      rw [div_le_iff₀ hα] at hRn
      linarith
    have hroot : ((α * R) ^ r) ^ d = α * R := Real.rpow_inv_natCast_pow (by positivity) hd0
    push_cast
    exact le_of_pow_le_pow_left₀ hd0 (Real.rpow_nonneg (by positivity) _) (h.trans_eq hroot.symm)
  have hs1 : 1 ≤ s := le_trans (Nat.le_add_left 1 n0) hsn
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  obtain ⟨hsd, hsd', hs2, hslt⟩ := side_bounds hd hα hR0.le hs1 hs
  set k : ℕ := ⌈b * (R : ℝ) ^ 2⌉₊ with hk
  obtain ⟨hC4, htail⟩ := jumps_bounds (d := d) hα hb hc hR1 hs1' hsd hs2 hR4
    (Nat.le_ceil (b * (R : ℝ) ^ 2))
  rw [← hk] at hC4 htail
  have htail' : κ * R ≤ c * k / Real.log (2 * s) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le).trans htail
  set β : ℝ := (3 + |C5| * α * R) * Real.exp (-κ * R) with hβ
  set N : ℕ := ⌈A * R⌉₊ with hN
  choose F hF hw using fun z : Site d => cover M hM R s hR1' hs1 z
  have hEv : ∀ (z : Site d) (w : Site d → ℕ), poissonInput m p
      {x | (∀ j : ArwDensity.shift d z (cube d s), (k : ℕ∞) ≤
          m.jumps (ArwDensity.shift d z (cube d s)) (fun y => x.1 y + w y) x.2 j) ∧
        (fun j : ArwDensity.shift d z (cube d s) =>
          m.occ (ArwDensity.shift d z (cube d s)) (fun y => x.1 y + w y) x.2 j) ∈
        {η | γ < |(∑ x, bitReal (η x)) / (ArwDensity.shift d z (cube d s)).card - ρ|}}
      ≤ ENNReal.ofReal β := fun z w =>
    field_cube hm p _ w k _ _ fun h => one_cube hnu hhigh hn0 hc' hα hR0.le hs1
      (by omega) hsd hsd' hC4 (min_le_left _ _) htail' z h
  -- the count
  set X : ℝ := Real.exp (κ / 8 * R) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hcard : ∀ z, ((F z).card : ℝ) ≤ X * X := fun z =>
    (Nat.cast_le.2 (hF z)).trans (count_inputs hd hα hR1 hκ0 hε hs1 hsd hslt
      (Nat.floor_le (by positivity)) hls hlK)
  have hcN : ((2 * N + 1 : ℕ) : ℝ) ^ d ≤ X := by
    refine pow_le_exp (y := (2 * A + 3) * (R : ℝ) ^ 2) (by positivity) ?_ ?_
    · have h1 : (N : ℝ) ≤ A * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2 := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ 2 * A + 3 by positivity)
      push_cast
      linarith
    · have := mul_le_mul_of_nonneg_left hlN hd1.le
      refine this.trans (le_of_eq ?_)
      field_simp
  have hcC : 3 + |C5| * α * R ≤ X := by
    have h1 : 3 + |C5| * α * R ≤ (3 + |C5| * α) * (R : ℝ) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ |C5| * α by positivity)
      have h3 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1
      linarith
    refine h1.trans ?_
    rw [← Real.exp_log (show 0 < (3 + |C5| * α) * (R : ℝ) ^ 2 by positivity)]
    exact Real.exp_le_exp.2 hlC
  have hbox : (nbox (0 : Site d) N).card = (2 * N + 1) ^ d := by
    have : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - N) ((0 : Site d) i + N)).card
        = 2 * N + 1 := fun i => by
      simp only [Pi.zero_apply, Int.card_Icc]
      omega
    rw [nbox, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => this i,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the union over corners and inputs
  refine (measure_mono (T5_subset hs hs1 hk F hw)).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun z _ => (measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun w _ => hEv z w).trans (show _ ≤ ENNReal.ofReal (X * X * β) by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hcard z) (by positivity))))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hbox, Nat.cast_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : β ≤ X * Real.exp (-κ * R) :=
    mul_le_mul_of_nonneg_right hcC (Real.exp_pos _).le
  refine (mul_le_mul hcN (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    hX0.le).trans (le_of_eq ?_)
  rw [hX, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end ArwHighDim
