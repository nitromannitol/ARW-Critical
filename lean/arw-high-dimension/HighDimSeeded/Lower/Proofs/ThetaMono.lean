/-
`ThetaMonoStmt`: survival is monotone in the density of sleepers. One uniform number at every site
serves all densities, and the same list of topplings stays legal when there are more sleepers.

The proof follows `RangeMono.lean` of the threshold library: the same coupling, with the comparison
of the two toppling procedures proved here directly instead of through its transfer piece.

The coupling (`measurable_below`, `isProbabilityMeasure_uniform`, `coin_map` and the law of the
coupled environment) is copied from `ARW-Critical`, `lean/arw-threshold/Threshold/RangeMono.lean`,
commit eb18597f49c1f8e14756f3206669534b5e339f70 (Apache 2.0).
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Proofs.Shared.StateOrder
import HighDimSeeded.Proofs.MeasR
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

variable {d : ℕ}

private lemma actives_of_rank {s t : Option ℕ} (h : rank s ≤ rank t) (hs : 0 < actives s) :
    0 < actives t := by
  obtain ⟨j, k, -, rfl, -⟩ := rank_actives h hs
  exact Nat.succ_pos k

/-- A legal list stays legal when there are more sleepers, and every site state is larger. -/
private lemma legal_more (ω : Env d) (a : Site d → Bool) (ha : ∀ x, ω.1 x = true → a x = true)
    (l : List (Site d)) (hl : Legal ω l) :
    Legal (a, ω.2) l ∧ (runList (a, ω.2) l).2 = (runList ω l).2 ∧
      ∀ y, rank ((runList ω l).1 y) ≤ rank ((runList (a, ω.2) l).1 y) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun k hk => absurd hk (by simp), rfl, fun y => ?_⟩
    simp only [ArwThreshold.runList, List.foldl_nil, initState]
    split
    · exact le_rfl
    · cases hy : ω.1 y
      · simp [rank]
      · simp [ha y hy]
  | append_singleton l x ih =>
    have hpre : Legal ω l := by
      intro k hk
      have h := hl k (by simp; omega)
      rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at h
    have hx : 0 < actives ((runList ω l).1 x) := by
      have h := hl l.length (by simp)
      simpa using h
    obtain ⟨h1, h2, h3⟩ := ih hpre
    have hx' := actives_of_rank (h3 x) hx
    have run : ∀ ω₀ : Env d, runList ω₀ (l ++ [x])
        = toppleAt d (stk ω₀) (runList ω₀ l) x := fun ω₀ => by
      simp [ArwThreshold.runList, List.foldl_append]
    refine ⟨fun k hk => ?_, ?_, fun y => ?_⟩
    · rcases lt_or_ge k l.length with h | h
      · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]
        exact h1 k h
      · have hk' : k = l.length := by
          simp at hk
          omega
        subst hk'
        simpa using hx'
    · rw [run, run]
      simp only [toppleAt, h2]
    · rw [run, run]
      simp only [toppleAt, h2, stk]
      exact rank_use x _ h3 hx y

private lemma R_le_of_more (ω : Env d) (a : Site d → Bool) (ha : ∀ x, ω.1 x = true → a x = true) :
    R ω ≤ R (a, ω.2) := by
  refine Set.encard_le_encard ?_
  rintro x ⟨l, hl, hx⟩
  obtain ⟨h1, -, h3⟩ := legal_more ω a ha l hl
  exact ⟨l, h1, actives_of_rank (h3 x) hx⟩

private lemma measurable_below (ρ : ℝ) : Measurable fun t : ℝ => decide (t < ρ) := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · have e : (fun t : ℝ => decide (t < ρ)) ⁻¹' {false} = Set.Ici ρ := by
      ext t
      simp
    rw [e]
    exact measurableSet_Ici
  · have e : (fun t : ℝ => decide (t < ρ)) ⁻¹' {true} = Set.Iio ρ := by
      ext t
      simp
    rw [e]
    exact measurableSet_Iio

private lemma isProbabilityMeasure_uniform :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by
  rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

/-- The coin is the image of the uniform law. -/
private lemma coin_map {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun t => decide (t < ρ)) = coin ρ := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply (measurable_below ρ) (measurableSet_singleton b)]
  cases b
  · have e : (fun t : ℝ => decide (t < ρ)) ⁻¹' {false} = Set.Ici ρ := by
      ext t
      simp
    have e' : Set.Ici ρ ∩ Set.Ico (0 : ℝ) 1 = Set.Ico ρ 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h0.trans h.1, h.2⟩⟩
    rw [e, Measure.restrict_apply measurableSet_Ici, e', Real.volume_Ico]
    simp [coin]
  · have e : (fun t : ℝ => decide (t < ρ)) ⁻¹' {true} = Set.Iio ρ := by
      ext t
      simp
    have e' : Set.Iio ρ ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 ρ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le h1⟩⟩
    rw [e, Measure.restrict_apply measurableSet_Iio, e', Real.volume_Ico, sub_zero]
    simp [coin]

/-- The survival probability, read from uniform numbers and the instructions. -/
private lemma theta_coupled (hd : 0 < d) {lam ρ : ℝ} (hlam : 0 < lam) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    theta d lam ρ
      = ((Measure.infinitePi fun _ : Site d => volume.restrict (Set.Ico (0 : ℝ) 1)).prod
          (Measure.infinitePi fun _ : Site d =>
              Measure.infinitePi fun _ : ℕ => instrLaw d lam)).real
        {z | R (((fun x => decide (z.1 x < ρ)), z.2) : Env d) = ⊤} := by
  have := isProbabilityMeasure_uniform
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hm : Measurable fun (u : Site d → ℝ) x => decide (u x < ρ) :=
    measurable_pi_iff.2 fun x => (measurable_below ρ).comp (measurable_pi_apply x)
  have h := Measure.map_prod_map
    (Measure.infinitePi fun _ : Site d => volume.restrict (Set.Ico (0 : ℝ) 1))
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
    hm measurable_id
  rw [Measure.map_id, Measure.infinitePi_map_pi _ fun _ => measurable_below ρ] at h
  simp only [coin_map h0 h1] at h
  have hev : MeasurableSet {ω : Env d | R ω = ⊤} :=
    (MeasRStmt_holds d).1 (measurableSet_singleton ⊤)
  unfold theta ArwThreshold.law
  rw [measureReal_def, measureReal_def, h, Measure.map_apply (hm.prodMap measurable_id) hev]
  rfl

theorem ThetaMonoStmt_holds : ThetaMonoStmt := by
  intro d lam hd hlam ρ ρ' hρ hρ' hle
  have := isProbabilityMeasure_uniform
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  rw [theta_coupled hd hlam hρ.1 hρ.2, theta_coupled hd hlam hρ'.1 hρ'.2]
  refine measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)
  refine top_unique (le_trans (le_of_eq hz.symm)
    (R_le_of_more (((fun x => decide (z.1 x < ρ)), z.2) : Env d) _ fun x hx => ?_))
  exact decide_eq_true ((of_decide_eq_true hx).trans_le hle)

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.ThetaMonoStmt_holds
