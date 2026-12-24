/-
Lemmas that several files of this library use, or that are copied from other folders of this
repository, where they are private. The files of critical-densities are those of commit 734ed0c,
the files of arw-spread those of commit d704c72.

* From `lean/critical-densities/HighDim/Ident/SubPiece.lean`: `arrowLaw_prob` and
  `translate_preserving`, there with the prefix `sub_`, and `isCube_image`, which is `sub_isCube`
  for every lattice cube.
* From `lean/critical-densities/HighDim/Ident/T5Gen.lean`: `conc_shift_par`.
* From `lean/arw-spread/Spread/P1.lean`: `shift_cube`.
* From `lean/arw-spread/Spread/P15.lean`: `mem_box'`, `adj_coord`, `isCube_box` and `poly_exp`.
-/
import SandpileSpread.Pieces
import ArwPoint.T5Bounds

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint
open scoped NNReal ENNReal Classical

namespace SandpileSpread

/-! ### Laws -/

/-- The uniform law on the `2d` directions is a probability measure. -/
lemma arrowLaw_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (arrowLaw d) := by
  have hd : (0 : ℝ) < 2 * d := by
    have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  refine ⟨?_⟩
  rw [arrowLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  have : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

/-- The law of the sandpile, Poisson particles and independent directions, is a probability
measure. -/
lemma sLaw_prob (d : ℕ) [NeZero d] (p : ℝ≥0) : IsProbabilityMeasure (sLaw d p) := by
  have := arrowLaw_prob d
  have : IsProbabilityMeasure (arrowMeasure d) := by unfold arrowMeasure; infer_instance
  unfold sLaw
  infer_instance

/-- A product of one law over the sites does not change when the sites are translated. -/
lemma translate_preserving {d : ℕ} {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (z : Site d) :
    MeasurePreserving (fun f : Site d → β => fun y => f (y + z))
      (Measure.infinitePi fun _ : Site d => ν) (Measure.infinitePi fun _ : Site d => ν) := by
  have hm : Measurable (fun f : Site d → β => fun y => f (y + z)) :=
    Measurable.of_eval fun y => measurable_pi_apply (y + z)
  refine ⟨hm, ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : Site d => ν) (Equiv.subRight z)
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Site d => β) (Equiv.subRight z) :
        (Site d → β) → Site d → β) = fun f y => f (y + z) := by
    funext f y
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site d => β)
      (Equiv.subRight z) f (y + z)
    simpa using this
  rw [e] at h
  exact h

/-! ### Boxes and cubes -/

/-- Membership in the box `B_n` is a bound on every coordinate. -/
lemma mem_box' {d n : ℕ} {x : Site d} :
    x ∈ box d n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp [box, Fintype.mem_piFinset]

/-- Neighbouring sites differ by at most one in every coordinate. -/
lemma adj_coord {d : ℕ} {w x : Site d} (h : Adj w x) (i : Fin d) :
    (w i - x i).natAbs ≤ 1 := by
  have h1 : ∑ k, (w k - x k).natAbs = 1 := h
  exact h1 ▸ Finset.single_le_sum (f := fun k => (w k - x k).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- The centred box `B_n` is a lattice cube of side `2n + 1`. -/
lemma isCube_box (d n : ℕ) : IsCube (box d n) := by
  refine ⟨fun _ => -(n : ℤ), 2 * n + 1, by omega, ?_⟩
  ext x
  simp only [ArwDensity.shift, Finset.mem_map_equiv, mem_box', ArwDensity.cube,
    Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  have : (Equiv.addRight (fun _ : Fin d => -(n : ℤ))).symm x i = x i + n := by simp
  rw [this]
  omega

/-- A translate of a lattice cube is a lattice cube. -/
lemma isCube_image {d : ℕ} {V : Finset (Site d)} (hV : IsCube V) (z : Site d) :
    IsCube (V.image fun w => w - z) := by
  obtain ⟨z0, m, hm, rfl⟩ := hV
  refine ⟨z0 - z, m, hm, ?_⟩
  ext w
  simp only [ArwDensity.shift, Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply,
    Equiv.coe_addRight]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, by abel⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b + z0, ⟨b, hb, rfl⟩, by abel⟩

/-- The centred box `B_R` is the cube of side `2R + 1` moved by `-R` in every coordinate. -/
lemma shift_cube (d R : ℕ) :
    ArwDensity.shift d (fun _ => -(R : ℤ)) (cube d (2 * R + 1)) = box d R := by
  ext w
  have hm : w ∈ ArwDensity.shift d (fun _ => -(R : ℤ)) (cube d (2 * R + 1)) ↔
      w - (fun _ => -(R : ℤ)) ∈ cube d (2 * R + 1) := by
    simp [ArwDensity.shift, Finset.mem_map_equiv, sub_eq_add_neg]
  rw [hm]
  simp only [cube, box, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_Icc, Pi.sub_apply]
  refine forall_congr' fun i => ?_
  push_cast
  omega

/-- Concentration of the terminal density with parity bits on a translate of the cube: the
terminal law on the translate is the terminal law on the cube, relabelled. -/
lemma conc_shift_par {d : ℕ} [NeZero d] (ρ γ c : ℝ) (s : ℕ) (z : Site d)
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

/-! ### An exponential bound -/

/-- A power of `aR + b` is absorbed by half of an exponential in `R`. -/
lemma poly_exp (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ,
      ((6 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (-κ * R) ≤ C * Real.exp (-(κ / 2) * R) := by
  refine ⟨d.factorial * (12 / κ) ^ d * Real.exp (κ / 12), by positivity, fun R => ?_⟩
  set X : ℝ := κ / 12 * (6 * R + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 := Real.pow_div_factorial_le_exp X hX0 d
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : ((6 * R + 1 : ℕ) : ℝ) ^ d = (12 / κ) ^ d * X ^ d := by
    rw [← mul_pow]; congr 1; rw [hX]; push_cast; field_simp
  have h3 : Real.exp X * Real.exp (-κ * R)
      = Real.exp (κ / 12) * Real.exp (-(κ / 2) * R) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hX]; ring
  calc ((6 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (-κ * R)
      ≤ (12 / κ) ^ d * (Real.exp X * d.factorial) * Real.exp (-κ * R) := by
        rw [h2]; gcongr
    _ = d.factorial * (12 / κ) ^ d * (Real.exp X * Real.exp (-κ * R)) := by ring
    _ = _ := by rw [h3]; ring

end SandpileSpread
