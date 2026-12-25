import StoredChipsThreshold.StageWeights
import StoredChipsThreshold.HeightWeightSum

/-!
The proposition on large jump counts: on a cube of side `m`, for `k` of order at
least `m^2 + g_m m^d`, the probability that every site makes at least `k` jumps and the terminal
heights are in `E` is at most `C π_Q(E) + C m^d exp (-c k / g_m)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule State Heights)

namespace HeightStacks.Threshold

open LargeJumps

theorem largeJumpCounts_holds : ResidueMixing → FirstStageFills → TwoStagesJumps →
    StageHeightsIndependent → FreshAfterStages → StationaryWeightBound → VisitDeviation →
    CyclicClasses → WalkCompletion → SecondStageVisits → LargeJumpCounts := by
  intro h2 firstStageFills h6 stageHeightsIndependent freshAfterStages h8 h10 h9 h1c
    secondStageVisits R d _
  obtain ⟨mu, hmu⟩ := exists_mu R
  obtain ⟨C3, c3, hC3, hc3, H3⟩ := firstStageFills R d
  obtain ⟨c10, hc10, H10⟩ := h10 d
  obtain ⟨C0, K, hC0, hK, Hw⟩ := weight_le h2 secondStageVisits stageHeightsIndependent h10 h9 R d
    hmu.invariant
  refine ⟨C3 + C0 + K + 2, min c3 (c10 / 24), by positivity,
    lt_min hc3 (by positivity), fun m hm z => ?_⟩
  intro Q h E k hk
  set C : ℝ := C3 + C0 + K + 2 with hC
  set c : ℝ := min c3 (c10 / 24) with hc
  have hg : 0 < gBound d m := gBound_pos hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmd : (1 : ℝ) ≤ (m : ℝ) ^ d := one_le_pow₀ hm1
  have hn : (0 : ℝ) ≤ gBound d m * (m : ℝ) ^ d := by positivity
  have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hC0' : 0 ≤ C := by positivity
  have hk0 : 0 < k := by
    refine lt_of_lt_of_le (mul_pos (by positivity : (0 : ℝ) < C) ?_) hk
    linarith
  have hkC : ∀ D : ℝ, 0 ≤ D → D ≤ C → D * ((m : ℝ) ^ 2 + gBound d m * (m : ℝ) ^ d) ≤ k :=
    fun D _ hD => le_trans (mul_le_mul_of_nonneg_right hD (by positivity)) hk
  have hcard : Q.card = m ^ d := by
    simp [Q, ArwDensity.shift, ArwDensity.cube, Fintype.card_piFinset, Int.card_Ico]
  set P := stackLaw R d (fun _ => 0) with hP
  have hPfst : ∀ X : Set (DirSt d), P {ω | ω.1 ∈ X} = dirLaw d X := fun X => stack_fst _ X
  have hnull : P {ω | ¬ FromZero ω.2} = 0 := ae_iff.1 (ae_fromZero (R := R) (d := d))
  set A : Set (DirSt d × HtSt R d) := {ω | (∀ x ∈ Q, k ≤ (madeJumps Q h ω x : ℝ)) ∧
    (fun i : Q => terminal Q h ω i) ∈ E} with hA
  have hfin : ∀ ω ∈ A, ∀ x, jumps Q h ω.1 ω.2 x ≠ ⊤ := by
    intro ω hω x htop
    by_cases hx : x ∈ Q
    · have h1 := hω.1 x hx
      rw [madeJumps, htop, ENat.toNat_top, Nat.cast_zero] at h1
      linarith
    · rw [jumps_of_notMem _ _ _ _ hx] at htop
      exact ENat.zero_ne_top htop
  have hπ : 0 ≤ StoredChips.prob (statVec R Q) E :=
    Finset.sum_nonneg fun y _ =>
      Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _
  have hexp : ∀ c' : ℝ, c ≤ c' →
      Real.exp (-(c' * k / gBound d m)) ≤ Real.exp (-(c * k / gBound d m)) := by
    intro c' hcc
    refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ hg.le))
    exact mul_le_mul_of_nonneg_right hcc hk0.le
  have hc10' : c ≤ c10 / 24 := min_le_right _ _
  set ε : ℝ := (m : ℝ) ^ d * Real.exp (-(c * k / gBound d m)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have htarget : C * StoredChips.prob (statVec R Q) E
      + C * (m : ℝ) ^ d * Real.exp (-(c * k / gBound d m))
      = C * StoredChips.prob (statVec R Q) E + C * ε := by
    rw [hε, mul_assoc]
  rw [htarget]
  by_cases hmean : ∀ x ∈ Q, k / 2 ≤ gpot Q (fun y => (h y : ℝ)) x
  swap
  · -- some site has few mean visits
    push Not at hmean
    obtain ⟨x, hx, hw⟩ := hmean
    set w := gpot Q (fun y => (h y : ℝ)) x with hwdef
    have hw0 : 0 ≤ w := gpot_nonneg hm z h hx
    set bad : Set (DirSt d) := {e | ¬ ∃ r : ℕ, walkVisits Q h e x = r ∧ |(r : ℝ) - w| ≤ k / 2}
      with hbad
    have hsub : A ⊆ {ω | ¬ FromZero ω.2} ∪ {ω | ω.1 ∈ bad} := by
      intro ω hω
      by_cases hFZ : FromZero ω.2
      swap
      · exact Or.inl hFZ
      refine Or.inr ?_
      rintro ⟨r, hr, hrw⟩
      have h1 := congrFun (h1c R d Q h ω.1 ω.2 hFZ (hfin ω hω)) x
      rw [hr, Pi.add_apply, ← ENat.natCast_toNat (hfin ω hω x)] at h1
      have h2 : (madeJumps Q h ω x : ℕ∞) ≤ (r : ℕ∞) := by
        rw [h1]
        exact le_self_add
      have h3 : (madeJumps Q h ω x : ℝ) ≤ r := by exact_mod_cast h2
      have h4 := hω.1 x hx
      have h5 := (abs_le.1 hrw).2
      linarith
    have hb : dirLaw d bad ≤ ENNReal.ofReal (2 * ε) := by
      refine (H10 m hm z h x hx (k / 2) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have h1 : Real.exp (-(c10 * (k / 2) ^ 2 / (gBound d m * (w + k / 2))))
          ≤ Real.exp (-(c10 / 24 * k / gBound d m)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have hden : 0 < gBound d m * (w + k / 2) := mul_pos hg (by linarith)
        rw [div_le_div_iff₀ hg hden]
        have h2 : c10 / 24 * k * (gBound d m * (w + k / 2))
            ≤ c10 / 24 * k * (gBound d m * k) := by
          have : w + k / 2 ≤ k := by linarith
          gcongr
        have h3 : 0 ≤ c10 * k ^ 2 * gBound d m := by positivity
        nlinarith
      refine h1.trans ((hexp _ hc10').trans ?_)
      exact le_mul_of_one_le_left (Real.exp_pos _).le hmd
    have h1 : P A ≤ dirLaw d bad := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [hnull, zero_add, hPfst]
    refine h1.trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
    have h2 : 2 * ε ≤ C * ε := mul_le_mul_of_nonneg_right (by linarith) hε0
    exact le_add_of_nonneg_of_le (mul_nonneg hC0' hπ) h2
  -- every site has many mean visits
  set h' : Site d → ℕ := fun y => (h y + 1) / 2 with hh'
  have hmean' : ∀ x ∈ Q, k / 4 ≤ gpot Q (fun y => (h' y : ℝ)) x := by
    intro x hx
    have h1 : gpot Q (fun y => (h y : ℝ) / 2) x ≤ gpot Q (fun y => (h' y : ℝ)) x := by
      refine gpot_mono hm z (fun y => ?_) hx
      have : h y ≤ 2 * h' y := by
        simp only [hh']
        omega
      have h2 : (h y : ℝ) ≤ 2 * (h' y : ℝ) := by exact_mod_cast this
      linarith
    rw [gpot_div Q _ hx] at h1
    have h2 := hmean x hx
    linarith
  -- the first stage does not fill the cube
  set N1 : Set (DirSt d) := {e | ¬ Full R.B Q h e} with hN1
  have hb1 : dirLaw d N1 ≤ ENNReal.ofReal (C3 * ε) := by
    refine (H3 m hm z h k (hkC C3 hC3.le (by linarith)) hmean).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hε, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hexp _ (min_le_left _ _)) (by positivity)) hC3.le
  -- the visits of the second stage are infinite
  set N2 : Set (DirSt d) := {e | ¬ ∀ x, secondVisits R.B Q h e x ≠ ⊤} with hN2
  have hb2 : dirLaw d N2 = 0 := ae_iff.1 (secondStageVisits d Q R.B h).1
  -- the visits of the second stage are few
  set few : Set (Site d → ℕ) := {u | ∃ x ∈ Q, (u x : ℝ) < k / 16} with hfew
  set N3 : Set (DirSt d) := {e | (fun x => (secondVisits R.B Q h e x).toNat) ∈ few} with hN3
  have hb3 : dirLaw d N3 ≤ ENNReal.ofReal (2 * ε) := by
    have hfm : MeasurableSet few := by
      have hrw : few = ⋃ x ∈ Q, (fun u : Site d → ℕ => u x) ⁻¹' {n : ℕ | (n : ℝ) < k / 16} := by
        ext u
        simp only [hfew, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop]
      rw [hrw]
      exact MeasurableSet.biUnion Q.countable_toSet fun x _ =>
        measurable_pi_apply x (Set.to_countable _).measurableSet
    have hlaw : dirLaw d N3
        = dirLaw d {e | (fun x => (walkVisits Q h' e x).toNat) ∈ few} := by
      have h1 := (secondStageVisits d Q R.B h).2 Set.univ few MeasurableSet.univ hfm
      simp only [Set.mem_univ, true_and, Set.ofPred_true, measure_univ, one_mul] at h1
      exact h1
    set far : Site d → Set (DirSt d) := fun x =>
      {e | ¬ ∃ r : ℕ, walkVisits Q h' e x = r ∧
        |(r : ℝ) - gpot Q (fun y => (h' y : ℝ)) x| ≤ gpot Q (fun y => (h' y : ℝ)) x / 2} with hfar
    have hsub : {e | (fun x => (walkVisits Q h' e x).toNat) ∈ few} ⊆ ⋃ x ∈ Q, far x := by
      rintro e ⟨x, hx, hlt⟩
      refine Set.mem_biUnion hx ?_
      rintro ⟨r, hr, hrw⟩
      have h1 := (abs_le.1 hrw).1
      have h2 := hmean' x hx
      simp only [hr, ENat.toNat_natCast] at hlt
      linarith
    have hone : ∀ x ∈ Q, dirLaw d (far x)
        ≤ ENNReal.ofReal (2 * Real.exp (-(c * k / gBound d m))) := by
      intro x hx
      set w := gpot Q (fun y => (h' y : ℝ)) x with hwdef
      have hw : k / 4 ≤ w := hmean' x hx
      have hw0 : 0 < w := by linarith
      refine (H10 m hm z h' x hx (w / 2) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have h1 : c10 * (w / 2) ^ 2 / (gBound d m * (w + w / 2)) = c10 * w / (6 * gBound d m) := by
        field_simp
        ring
      rw [← hwdef, h1]
      refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) (hexp _ hc10')
      rw [div_le_div_iff₀ hg (by positivity)]
      have h2 : c10 * (k / 4) ≤ c10 * w := mul_le_mul_of_nonneg_left hw hc10.le
      have h3 := mul_le_mul_of_nonneg_right h2
        (show (0 : ℝ) ≤ 6 * gBound d m by positivity)
      nlinarith
    rw [hlaw]
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum hone).trans ?_
    rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hε]
    push_cast
    ring
  -- the rest of the event, by the heights after the two stages
  set W : Set (DirSt d × HtSt R d) := {ω | (fun i : Q => restartHeights Q ω i) ∈ E} with hW
  set G : Set (DirSt d × HtSt R d) := ⋃ y : Q → Fin (R.B + 1), readHt Q h k y ∩ rest Q h ⁻¹' W
    with hG
  have hbG : P G ≤ ENNReal.ofReal (K * StoredChips.prob (statVec R Q) E) := by
    rw [ENNReal.ofReal_mul hK.le]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun y _ => rest_le freshAfterStages Q h k y W).trans ?_
    refine sum_rest_le h8 hmu d Q _ (fun y => P (readHt Q h k y)) (fun y => ?_) E
    refine Hw m hm z h k (le_trans ?_ hk) hcard hmean' y
    exact mul_le_mul (by linarith) (le_add_of_nonneg_left (sq_nonneg _)) hn hC0'
  have hsub : A ⊆ {ω | ¬ FromZero ω.2} ∪ {ω | ω.1 ∈ N1} ∪ {ω | ω.1 ∈ N2} ∪ {ω | ω.1 ∈ N3}
      ∪ G := by
    intro ω hω
    by_cases hFZ : FromZero ω.2
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inl hFZ)))
    by_cases hF : Full R.B Q h ω.1
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inr hF)))
    by_cases hZ : ∀ x, secondVisits R.B Q h ω.1 x ≠ ⊤
    swap
    · exact Or.inl (Or.inl (Or.inr hZ))
    by_cases hmany : ∀ x ∈ Q, k / 16 ≤ ((secondVisits R.B Q h ω.1 x).toNat : ℝ)
    swap
    · push Not at hmany
      exact Or.inl (Or.inr hmany)
    refine Or.inr ?_
    have h6' := h6 d Q R.B ω.2 h ω.1 hFZ hF hZ
    have hread : ω.1 ∈ readEv R.B Q h k := mem_readEv h6'.1 hmany
    refine Set.mem_iUnion.2 ⟨fun i => ω.2 i (bothA R.B Q h ω.1 i), ⟨hread, fun x hx => ?_⟩, ?_⟩
    · rw [extend, dite_eq_left hx]
    · have h1 : (fun i : Q => restartHeights Q (rest Q h ω) i)
          = fun i : Q => terminal Q h ω i := by
        funext i
        exact (h6'.2 (hfin ω hω) i i.2).symm
      change (fun i : Q => restartHeights Q (rest Q h ω) i) ∈ E
      rw [h1]
      exact hω.2
  have h1 : P A ≤ dirLaw d N1 + dirLaw d N3 + P G := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
    refine (measure_union_le _ _).trans (add_le_add ?_ (hPfst N3).le)
    refine (measure_union_le _ _).trans ?_
    rw [hPfst, hb2, add_zero]
    refine (measure_union_le _ _).trans ?_
    rw [hnull, zero_add, hPfst]
  refine h1.trans ((add_le_add (add_le_add hb1 hb3) hbG).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hC3.le hε0) (mul_nonneg zero_le_two hε0),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hK.le hπ)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : K * StoredChips.prob (statVec R Q) E ≤ C * StoredChips.prob (statVec R Q) E :=
    mul_le_mul_of_nonneg_right (by linarith) hπ
  have h3 : C3 * ε + 2 * ε ≤ C * ε := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hε0
  linarith

end HeightStacks.Threshold
