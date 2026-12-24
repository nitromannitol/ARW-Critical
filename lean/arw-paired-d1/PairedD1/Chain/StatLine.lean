/-
The walk on the sites `1, ..., n` of `Z` is the walk on an interval of `n` sites, so both have the
same terminal law for the parity bits.
-/
import PairedD1.Pile.Statements
import ArwStacks.BNet
import ArwStacks.StatRelabel
import ArwStacks.GridRestrict

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwStacks ArwDensity ArwHyper

namespace ArwPaired

namespace LineProof

lemma segSite_bijective (n : ℕ) : Function.Bijective (segSite n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => ?_, ?_⟩
  · have h1 := congrFun (congrArg Subtype.val h) 0
    simp only [segSite] at h1
    exact Fin.ext (by omega)
  · rw [Fintype.card_fin, Fintype.card_coe, seg, Finset.card_map, Int.card_Ico]
    omega

lemma mem_seg (n : ℕ) (x : Site 1) : x ∈ seg 1 n ↔ 1 ≤ x 0 ∧ x 0 < 1 + (n : ℤ) := by
  unfold seg
  rw [Finset.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact Finset.mem_Ico.1 hz
  · intro h
    refine ⟨x 0, Finset.mem_Ico.2 h, funext fun k => ?_⟩
    rw [Subsingleton.elim k 0]
    rfl

lemma nbr_one (x : Site 1) (a : Fin 1 × Bool) : nbr x a 0 = x 0 + if a.2 then 1 else -1 := by
  have h : a.1 = 0 := Subsingleton.elim _ _
  simp [nbr, h]

/-- The sites `1, ..., n` numbered from `0`. -/
noncomputable def num (n : ℕ) : seg 1 n ≃ Fin n :=
  (Equiv.ofBijective _ (segSite_bijective n)).symm

lemma segSite_num (n : ℕ) (x : seg 1 n) : segSite n (num n x) = x :=
  (Equiv.ofBijective _ (segSite_bijective n)).apply_symm_apply x

lemma val_eq (n : ℕ) (x : seg 1 n) : (x : Site 1) 0 = 1 + ((num n x).1 : ℤ) := by
  conv_lhs => rw [← segSite_num n x]
  rfl

lemma relabels (n : ℕ) :
    Relabels (gridNet 1 (seg 1 n)) (lineZ n) (num n)
      (fun _ => Equiv.uniqueProd Bool (Fin 1)) := by
  refine ⟨fun i => ?_, fun i a => ?_⟩
  · refine PMF.toMeasure_injective (Measure.ext_of_singleton fun b => ?_)
    have h : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have h' : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
      rw [h]; exact min_eq_left (ENNReal.inv_le_one.2 one_le_two)
    have hl : ((lineZ n).p (num n i)).toMeasure {b} = 2⁻¹ := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
      show coin (1 / 2) b = 2⁻¹
      rw [coin, PMF.ofFintype_apply]
      cases b
      · simp only [Bool.cond_false, h', ENNReal.one_sub_inv_two]
      · simp only [Bool.cond_true, h']
    have hpre : (Equiv.uniqueProd Bool (Fin 1)) ⁻¹' {b} = {(0, b)} := by
      ext ⟨k, c⟩
      simp [Subsingleton.elim k 0]
    have hm : Measurable (Equiv.uniqueProd Bool (Fin 1)) := measurable_of_finite _
    change ((lineZ n).p (num n i)).toMeasure {b}
      = (((gridNet 1 (seg 1 n)).p i).map (Equiv.uniqueProd Bool (Fin 1))).toMeasure {b}
    rw [hl, ← PMF.toMeasure_map _ _ hm, Measure.map_apply hm (measurableSet_singleton b), hpre,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [gridNet, PMF.uniformOfFintype_apply]
  · obtain ⟨d, c⟩ := a
    have hx := val_eq n i
    have hj := (num n i).2
    have hn : nbr (i : Site 1) (d, c) 0 = (i : Site 1) 0 + if c then 1 else -1 := nbr_one _ _
    have hfc : (Equiv.uniqueProd Bool (Fin 1)) (d, c) = c := rfl
    rw [hfc]
    have hstep : ∀ (j : Fin n), nbr (i : Site 1) (d, c) 0 = 1 + (j.1 : ℤ) →
        ∀ h : nbr (i : Site 1) (d, c) ∈ seg 1 n, num n ⟨_, h⟩ = j := by
      intro j hj' h
      have h1 := val_eq n ⟨_, h⟩
      exact Fin.ext (by simp only at h1; omega)
    cases c
    · simp only [Bool.false_eq_true, ite_false] at hn
      by_cases h0 : 0 < (num n i).1
      · have hm : nbr (i : Site 1) (d, false) ∈ seg 1 n := (mem_seg n _).2 (by omega)
        have h0' : (num n i).1 ≠ 0 := by omega
        simp only [lineZ, gridNet, Bool.cond_false, ite_eq_right h0', dite_eq_left hm, Option.map_some]
        refine congrArg some (hstep _ ?_ hm).symm
        dsimp only
        omega
      · have hm : nbr (i : Site 1) (d, false) ∉ seg 1 n := fun h => by
          have := (mem_seg n _).1 h
          omega
        have h0' : (num n i).1 = 0 := by omega
        simp only [lineZ, gridNet, Bool.cond_false, ite_eq_left h0', dite_eq_right hm, Option.map_none]
    · simp only [ite_true] at hn
      by_cases h0 : (num n i).1 + 1 < n
      · have hm : nbr (i : Site 1) (d, true) ∈ seg 1 n := (mem_seg n _).2 (by omega)
        simp only [lineZ, gridNet, Bool.cond_true, dite_eq_left h0, dite_eq_left hm, Option.map_some]
        refine congrArg some (hstep _ ?_ hm).symm
        dsimp only
        omega
      · have hm : nbr (i : Site 1) (d, true) ∉ seg 1 n := fun h => by
          have := (mem_seg n _).1 h
          omega
        simp only [lineZ, gridNet, Bool.cond_true, dite_eq_right h0, dite_eq_right hm, Option.map_none]

end LineProof

open LineProof in
theorem StatLine_holds : StatLine := by
  intro n
  have hstat : Stationary (parityBits (V := seg 1 n)) :=
    (BitLawsStationary_holds (V := seg 1 n)).2
  have h := StatRelabel_holds (seg 1 n) (Fin n) (fun _ => Fin 1 × Bool) (fun _ => Bool)
    (gridNet 1 (seg 1 n)) (lineZ n) (num n) (fun _ => Equiv.uniqueProd Bool (Fin 1))
    (relabels n) (GridTransient_holds 1 (seg 1 n)) parityBits hstat
  have hb : Measure.map (relabel (num n)) (parityBits (V := seg 1 n)) = parityBits :=
    parityBits_comp _ (num n).symm.injective
  rw [hb] at h
  exact h.symm

end ArwPaired

#print axioms ArwPaired.StatLine_holds
