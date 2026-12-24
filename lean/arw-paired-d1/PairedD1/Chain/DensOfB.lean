/-
l.270-272: the density theorem for the stationary law of the chain on `1, ..., n`, from the
concentration on the graphs `[0, n-1]`. The terminal law of the line is that of the walk on
`1, ..., n`, which is the walk on `0, ..., n-1` moved by one.
-/
import PairedD1.Chain.StatLine
import ArwStacks.GridTranslate

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwStacks ArwDensity ArwHyper ArwPoint
  ArwThermodynamic.Sandpile
open scoped Classical

namespace ArwPaired

theorem DensOfB_holds :
    PileLaw → Concentrates 1 (fun _ => parityBits) (rhoCS 1 : ℝ) → DensTheorem := by
  intro hlaw hconc δ hδ
  obtain ⟨c, hc, n0, h0⟩ := hconc δ hδ
  refine ⟨c, Real.exp (c * n0), hc, Real.exp_pos _, fun n hn p hp => ?_⟩
  set ρ : ℝ := (rhoCS 1 : ℝ) with hρ
  set B : Set (Fin n → Bool) := {x | δ * n < |(∑ i, bitReal (x i)) - ρ * n|} with hB
  -- the count in the whole interval
  have count : ∀ y : seg 1 n → Bool,
      (countIn (seg 1 n) (seg 1 n) y : ℝ) = ∑ i : Fin n, bitReal (y (segSite n i)) := by
    intro y
    have h1 : ∑ i : Fin n, bitReal (y (segSite n i)) = ∑ v : seg 1 n, bitReal (y v) :=
      Equiv.sum_comp (Equiv.ofBijective _ (LineProof.segSite_bijective n))
        (fun v => bitReal (y v))
    have h2 : (Finset.univ.filter fun v : seg 1 n => (v : Site 1) ∈ seg 1 n ∧ y v = true)
        = Finset.univ.filter fun v : seg 1 n => y v = true :=
      Finset.filter_congr fun v _ => and_iff_right v.2
    rw [h1, countIn, h2, ← Finset.sum_boole]
    rfl
  have htail : tailP n p (seg 1 n) (ρ * n) (δ * n) = ((lineZ n).stat parityBits).real B := by
    rw [← hlaw n hn p hp B, tailP]
    refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
    rw [hB, Set.mem_ofPred_eq, count]
  rw [htail]
  have hle : ((lineZ n).stat parityBits).real B ≤ 1 := by
    rw [← htail, ← hp.2.1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hp.1 x
  rcases lt_or_ge n n0 with hsmall | hbig
  · refine hle.trans ?_
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : (n : ℝ) ≤ n0 := by exact_mod_cast hsmall.le
    nlinarith
  -- the walk on `0, ..., n-1`
  obtain ⟨e, -, hrel, -, hpar⟩ := GridTranslate_holds 1 (cube 1 n) (fun _ => 1)
  have hW : ArwDensity.shift 1 (fun _ => 1) (cube 1 n) = seg 1 n := by
    ext x
    have h : x ∈ ArwDensity.shift 1 (fun _ => 1) (cube 1 n) ↔ x - (fun _ => 1) ∈ cube 1 n := by
      rw [ArwDensity.shift, Finset.mem_map_equiv]
      simp [sub_eq_add_neg]
    rw [h, LineProof.mem_seg, cube, Fintype.mem_piFinset]
    constructor
    · intro h
      have := Finset.mem_Ico.1 (h 0)
      simp only [Pi.sub_apply] at this
      omega
    · intro h i
      rw [Subsingleton.elim i 0, Finset.mem_Ico]
      simp only [Pi.sub_apply]
      omega
  revert e hrel hpar
  generalize ArwDensity.shift 1 (fun _ => 1) (cube 1 n) = W at hW ⊢
  subst hW
  intro e hrel hpar
  have hmove := StatRelabel_holds (cube 1 n) (seg 1 n) (fun _ => Fin 1 × Bool)
    (fun _ => Fin 1 × Bool) (gridNet 1 (cube 1 n)) (gridNet 1 (seg 1 n)) e
    (fun _ => Equiv.refl _) hrel (GridTransient_holds 1 (cube 1 n)) parityBits
    (BitLawsStationary_holds (V := cube 1 n)).2
  rw [hpar] at hmove
  have hline : (lineZ n).stat parityBits
      = Measure.map (fun (y : cube 1 n → Bool) (i : Fin n) => relabel e y (segSite n i))
          ((gridNet 1 (cube 1 n)).stat parityBits) := by
    rw [← StatLine_holds n, hmove, Measure.map_map (measurable_of_finite _)
      (measurable_of_finite _)]
    rfl
  have hsum : ∀ y : cube 1 n → Bool,
      ∑ i : Fin n, bitReal (relabel e y (segSite n i)) = ∑ x, bitReal (y x) := by
    intro y
    exact Equiv.sum_comp ((Equiv.ofBijective _ (LineProof.segSite_bijective n)).trans e.symm)
      (fun x => bitReal (y x))
  have hpre : (fun (y : cube 1 n → Bool) (i : Fin n) => relabel e y (segSite n i)) ⁻¹' B
      = {η | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ 1 - ρ|} := by
    ext y
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : (∑ x, bitReal (y x)) / (n : ℝ) ^ 1 - ρ = ((∑ x, bitReal (y x)) - ρ * n) / n := by
      rw [pow_one]; field_simp
    simp only [Set.mem_preimage, hB, Set.mem_ofPred_eq, hsum]
    rw [this, abs_div, abs_of_pos hn0, lt_div_iff₀ hn0]
  have h1 := h0 n hbig
  rw [hline, measureReal_def, Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    hpre]
  refine (ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) h1).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [pow_one]
  have : (0 : ℝ) ≤ c * n0 := mul_nonneg hc.le (Nat.cast_nonneg _)
  linarith

end ArwPaired

#print axioms ArwPaired.DensOfB_holds
