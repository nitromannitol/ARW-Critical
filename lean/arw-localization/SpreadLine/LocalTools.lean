/-
Tools for the local density in every dimension `d ≥ 1`. The proofs are those of the public files
HighDim/Ident/T5Gen.lean and ArwPoint/T5Bounds.lean with `1 ≤ d` for `2 ≤ d`, `gBound d n` for
`log (2 n)`, and either of the two laws of the bits.
-/
import SpreadLine.Pieces
import HighDim.Ident.Pieces
import ArwPoint.T5Bounds

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SpreadLine

variable {d : ℕ}

/-- The sizes of the side `s = ⌊(α R) ^ (1 / d)⌋` for large `R`. -/
lemma side_bounds_one (hd : 1 ≤ d) {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) {s : ℕ}
    (hs1 : 1 ≤ s) (hs : s = ⌊(α * R) ^ (d : ℝ)⁻¹⌋₊) :
    (s : ℝ) ^ d ≤ α * R ∧ α * R ≤ 2 ^ d * (s : ℝ) ^ d ∧
      (α * R) ^ (d : ℝ)⁻¹ ≤ 2 * s := by
  have hd0 : d ≠ 0 := by omega
  have hαR : 0 ≤ α * R := by positivity
  have hroot : ((α * R) ^ (d : ℝ)⁻¹) ^ d = α * R := Real.rpow_inv_natCast_pow hαR hd0
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsle : (s : ℝ) ≤ (α * R) ^ (d : ℝ)⁻¹ := hs ▸ Nat.floor_le (Real.rpow_nonneg hαR _)
  have hslt : (α * R) ^ (d : ℝ)⁻¹ ≤ 2 * s := by
    have := Nat.lt_floor_add_one ((α * R) ^ (d : ℝ)⁻¹)
    rw [← hs] at this
    linarith
  have hsd : (s : ℝ) ^ d ≤ α * R :=
    (pow_le_pow_left₀ (Nat.cast_nonneg s) hsle d).trans_eq hroot
  refine ⟨hsd, ?_, hslt⟩
  rw [← mul_pow]
  exact hroot.symm.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg hαR _) hslt d)

/-- The number of values of the inputs of one cube. -/
lemma count_inputs_one {d s K : ℕ} (hd : 1 ≤ d) {α M R κ ε : ℝ} (hα : 0 < α)
    (hR : 1 ≤ R) (hκ : 0 < κ) (hε : ε = κ / 8 * α ^ (d : ℝ)⁻¹ / (4 * d * α)) (hs1 : 1 ≤ s)
    (hsd : (s : ℝ) ^ d ≤ α * R) (hslt : (α * R) ^ (d : ℝ)⁻¹ ≤ 2 * s)
    (hK : (K : ℝ) ≤ M * R ^ 2)
    (hls : Real.log ((α + 1) * R ^ 2) ≤ κ / 8 / (2 * d) * R)
    (hlK : Real.log ((2 * d * M + 3) * R ^ 2) ≤ ε * R ^ (d : ℝ)⁻¹) :
    (((s + 1) ^ (2 * d) * (2 * d * K + 3) ^ (2 * d * s ^ (d - 1)) : ℕ) : ℝ)
      ≤ Real.exp (κ / 8 * R) * Real.exp (κ / 8 * R) := by
  have hR0 : 0 < R := by linarith
  have hd1 : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hR2 : R ≤ R ^ 2 := le_self_pow₀ hR two_ne_zero
  have hε0 : 0 < ε := by
    have := Real.rpow_pos_of_pos hα (d : ℝ)⁻¹
    rw [hε]
    positivity
  have hcs : ((s : ℝ) + 1) ^ (2 * d) ≤ Real.exp (κ / 8 * R) := by
    refine pow_le_exp (y := (α + 1) * R ^ 2) (by positivity) ?_ ?_
    · have h1 : (s : ℝ) ≤ α * R := (le_self_pow₀ hs1' (by omega : d ≠ 0)).trans hsd
      have h2 := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ α + 1 by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left hls (show (0 : ℝ) ≤ 2 * d by positivity)
      push_cast
      refine this.trans (le_of_eq ?_)
      field_simp
  have hcK : (2 * d * (K : ℝ) + 3) ^ (2 * d * s ^ (d - 1)) ≤ Real.exp (κ / 8 * R) := by
    refine pow_le_exp (y := (2 * d * M + 3) * R ^ 2) (by positivity) ?_ ?_
    · have h2 := mul_le_mul_of_nonneg_left hK (show (0 : ℝ) ≤ 2 * d by positivity)
      have h3 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR
      have e : (2 * d * M + 3) * R ^ 2 = 2 * d * (M * R ^ 2) + 3 * R ^ 2 := by ring
      rw [e]
      exact add_le_add h2 (by linarith)
    · have hαr : α ^ (d : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
      have hRr : R ^ (d : ℝ)⁻¹ ≤ 2 * s / α ^ (d : ℝ)⁻¹ := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hα _), mul_comm, ← Real.mul_rpow hα.le hR0.le]
        exact hslt
      have h1 := hlK.trans (mul_le_mul_of_nonneg_left hRr hε0.le)
      have h2 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ 2 * d * (s : ℝ) ^ (d - 1) by positivity)
      push_cast
      refine h2.trans ?_
      have e : 2 * d * (s : ℝ) ^ (d - 1) * (ε * (2 * s / α ^ (d : ℝ)⁻¹))
          = κ / 8 * ((s : ℝ) ^ d / α) := by
        have hpow : (s : ℝ) ^ d = (s : ℝ) ^ (d - 1) * s := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
        rw [hε, hpow]
        field_simp
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ hα, mul_comm]
      exact hsd
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  push_cast
  exact mul_le_mul hcs hcK (by positivity) (Real.exp_pos _).le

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

/-- The same for a model whose bits have one law on every finite set. -/
lemma conc_same [NeZero d] {m : Model d} (hnu : SameBits m) (ρ γ c : ℝ) (s : ℕ) (z : Site d)
    (h : (gridNet d (cube d s)).stat (m.nu (cube d s))
        {η | γ < |(∑ x, bitReal (η x)) / (s : ℝ) ^ d - ρ|}
      ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ) ^ d))) :
    (gridNet d (ArwDensity.shift d z (cube d s))).stat (m.nu (ArwDensity.shift d z (cube d s)))
        {η | γ < |(∑ x, bitReal (η x)) / (ArwDensity.shift d z (cube d s)).card - ρ|}
      ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ) ^ d)) := by
  rcases hnu with hnu | ⟨lam, _, hnu⟩ <;> rw [hnu] at h ⊢
  · exact conc_shift_par ρ γ c s z h
  · exact conc_shift _ ρ γ c s z h

/-- The bound of `high` for one cube and one field. -/
lemma one_cube [NeZero d] {m : Model d} {c c' C4 C5 ρ γ α κ R : ℝ} {s k n0 : ℕ}
    (hnu : SameBits m)
    (hhigh : ∀ n : ℕ, 1 ≤ n → ∀ (z : Site d) (h : Site d → ℕ),
      let Q := ArwDensity.shift d z (cube d n)
      ∀ (E : Set (Q → Bool)) (k : ℕ),
        C4 * ((n : ℝ) ^ 2 + gBound d n * Q.card) ≤ k →
        m.μ {ω | (∀ j : Q, (k : ℕ∞) ≤ m.jumps Q h ω j) ∧ (fun j : Q => m.occ Q h ω j) ∈ E}
          ≤ 3 * (gridNet d Q).stat (m.nu Q) E
            + ENNReal.ofReal (C5 * Q.card * Real.exp (-c * k / gBound d n)))
    (hn0 : ∀ n : ℕ, n0 ≤ n →
      (gridNet d (cube d n)).stat (m.nu (cube d n))
          {η | γ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
        ≤ ENNReal.ofReal (Real.exp (-c' * (n : ℝ) ^ d)))
    (hc' : 0 < c') (hα : 0 < α) (hR : 0 ≤ R) (hs1 : 1 ≤ s) (hsn : n0 ≤ s)
    (hsd : (s : ℝ) ^ d ≤ α * R) (hsd' : α * R ≤ 2 ^ d * (s : ℝ) ^ d)
    (hC4 : C4 * ((s : ℝ) ^ 2 + gBound d s * (s : ℝ) ^ d) ≤ k)
    (hκ1 : κ ≤ c' * α / 2 ^ d) (htail : κ * R ≤ c * k / gBound d s)
    (z : Site d) (h : Site d → ℕ) :
    let Q := ArwDensity.shift d z (cube d s)
    m.μ {ω | (∀ j : Q, (k : ℕ∞) ≤ m.jumps Q h ω j) ∧
        (fun j : Q => m.occ Q h ω j) ∈ {η | γ < |(∑ x, bitReal (η x)) / Q.card - ρ|}}
      ≤ ENNReal.ofReal ((3 + |C5| * α * R) * Real.exp (-κ * R)) := by
  intro Q
  have h1 := hhigh s hs1 z h {η | γ < |(∑ x, bitReal (η x)) / Q.card - ρ|} k
    (by rw [card_shift_cube, Nat.cast_pow]; exact hC4)
  have h0 := hn0 s hsn
  have h2 := conc_same hnu ρ γ c' s z h0
  refine h1.trans ((add_le_add (mul_le_mul_right h2 3) le_rfl).trans ?_)
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    card_shift_cube, Nat.cast_pow]
  have h6 : C5 * (s : ℝ) ^ d * Real.exp (-c * k / gBound d s)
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
lemma T5_subset [NeZero d] {m : Model d} {M α ρ b γ : ℝ} {R N s k : ℕ}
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
lemma field_cube [NeZero d] {m : Model d} (hm : ModelFacts m) (p : ℝ≥0)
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

end SpreadLine
