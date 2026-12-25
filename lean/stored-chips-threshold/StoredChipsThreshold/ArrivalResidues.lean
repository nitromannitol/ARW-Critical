import StoredChipsThreshold.StageMeasurability

/-!
The residues of the arrivals. Given the first stage, the visits of the second stage
are those of walks from `⌈h/2⌉` on fresh directions, so the residues of the jumps of both stages
modulo `a` take a prescribed value with probability at most `(a + 1) a^(-|Q|)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks

namespace HeightStacks.Threshold.LargeJumps

variable {d : ℕ}

lemma extend_restrict_firstJ (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) (e : DirSt d) :
    extend (fun i : V => firstJ B V h e i) 0 = firstJ B V h e := by
  funext x
  unfold extend
  split_ifs with hx
  · rfl
  · simp only [firstJ, madeJumps, jumps_of_notMem _ _ _ _ hx, ENat.toNat_zero]

/-- The residues of `firstJ + ` the visits of the second stage. -/
lemma residues_le (h2 : ResidueMixing) (h7 : SecondStageVisits) (h10 : VisitDeviation) (d : ℕ)
    [NeZero d] (a : ℕ) (ha : 1 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B m : ℕ), 1 ≤ m → ∀ (z : Site d),
      let Q := shift d z (cube d m)
      ∀ (h : Site d → ℕ) (b : ℝ),
        (∀ x ∈ Q, b ≤ gpot Q (fun y => (((h y + 1) / 2 : ℕ) : ℝ)) x) →
        (a : ℝ) ^ Q.card * Real.exp (-(c * b / gBound d m)) ≤ 1 →
        ∀ β : Site d → ZMod a,
          dirLaw d {e | ∀ x ∈ Q,
              ((firstJ B Q h e x + (secondVisits B Q h e x).toNat : ℕ) : ZMod a) = β x}
            ≤ ENNReal.ofReal (((a : ℝ) + 1) / (a : ℝ) ^ Q.card) := by
  obtain ⟨c, hc, H⟩ := h2 d a ha
  refine ⟨c, hc, fun B m hm z => ?_⟩
  intro Q h b hb hsmall β
  set h' : Site d → ℕ := fun y => (h y + 1) / 2 with hh'
  let ext : (Q → ℕ) → Site d → ℕ := fun f => extend f 0
  let A : (Q → ℕ) → Set (Site d → ℕ) := fun f =>
    {u | ∀ x ∈ Q, ((ext f x + u x : ℕ) : ZMod a) = β x}
  have hA : ∀ f, MeasurableSet (A f) := fun f => by
    have hrw : A f = ⋂ x ∈ Q, (fun u : Site d → ℕ => u x) ⁻¹'
        {n : ℕ | ((ext f x + n : ℕ) : ZMod a) = β x} := by
      ext u
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rw [hrw]
    exact MeasurableSet.biInter Q.countable_toSet fun x _ =>
      measurable_pi_apply x (Set.to_countable _).measurableSet
  -- the law of the walks of the second stage
  have hwalk : ∀ f, dirLaw d {e | (fun x => (walkVisits Q h' e x).toNat) ∈ A f}
      ≤ ENNReal.ofReal (((a : ℝ) + 1) / (a : ℝ) ^ Q.card) := by
    intro f
    have hsub : {e | (fun x => (walkVisits Q h' e x).toNat) ∈ A f}
        ⊆ {e | ∀ x ∈ Q, ∃ r : ℕ, walkVisits Q h' e x = r ∧ (r : ZMod a) = β x - (ext f x : ZMod a)}
          ∪ ⋃ x ∈ Q, {e | walkVisits Q h' e x = ⊤} := by
      intro e he
      by_cases hfin : ∀ x ∈ Q, walkVisits Q h' e x ≠ ⊤
      · refine Or.inl fun x hx => ?_
        refine ⟨(walkVisits Q h' e x).toNat, (ENat.natCast_toNat (hfin x hx)).symm, ?_⟩
        have h1 := he x hx
        push_cast at h1
        rw [← h1]
        ring
      · push Not at hfin
        obtain ⟨x, hx, htop⟩ := hfin
        exact Or.inr (Set.mem_biUnion hx htop)
    have hnull : dirLaw d (⋃ x ∈ Q, {e | walkVisits Q h' e x = ⊤}) = 0 :=
      (measure_biUnion_null_iff Q.countable_toSet).2 fun x hx =>
        ae_walk_ne_top h10 hm z h' hx
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, add_zero]
    refine (H m hm z h' b hb (fun x => β x - (ext f x : ZMod a))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- the sum over the values of the first stage
  have hsub : {e | ∀ x ∈ Q,
        ((firstJ B Q h e x + (secondVisits B Q h e x).toNat : ℕ) : ZMod a) = β x}
      ⊆ ⋃ f : Q → ℕ, {e | (firstJ B Q h e, usedDirs e (firstJ B Q h e)) ∈ Prod.fst ⁻¹' {ext f}
          ∧ (fun x => (secondVisits B Q h e x).toNat) ∈ A f} := by
    intro e he
    have h1 : ext (fun i : Q => firstJ B Q h e i) = firstJ B Q h e :=
      extend_restrict_firstJ B Q h e
    refine Set.mem_iUnion.2 ⟨fun i => firstJ B Q h e i, h1.symm, fun x hx => ?_⟩
    rw [h1]
    exact he x hx
  have hF : ∀ f, {e | (firstJ B Q h e, usedDirs e (firstJ B Q h e)) ∈ Prod.fst ⁻¹' {ext f}}
      = (fun e => firstJ B Q h e) ⁻¹' {ext f} := fun f => rfl
  have hsum : ∑' f : Q → ℕ, dirLaw d ((fun e => firstJ B Q h e) ⁻¹' {ext f}) ≤ 1 := by
    have hinj : Function.Injective ext := fun f g hfg => by
      funext i
      have h1 := congrFun hfg i.1
      simp only [ext, extend, dite_eq_left i.2] at h1
      exact h1
    rw [← measure_iUnion (μ := dirLaw d)
      (fun f g hfg => Disjoint.preimage _ (Set.disjoint_singleton.2 (hinj.ne hfg)))
      fun f => measurable_firstJ B Q h (measurableSet_singleton _)]
    have : IsProbabilityMeasure (dirLaw d) := by
      unfold dirLaw
      infer_instance
    exact prob_le_one
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hstep : ∀ f : Q → ℕ,
      dirLaw d {e | (firstJ B Q h e, usedDirs e (firstJ B Q h e)) ∈ Prod.fst ⁻¹' {ext f}
          ∧ (fun x => (secondVisits B Q h e x).toNat) ∈ A f}
        ≤ dirLaw d ((fun e => firstJ B Q h e) ⁻¹' {ext f})
          * ENNReal.ofReal (((a : ℝ) + 1) / (a : ℝ) ^ Q.card) := by
    intro f
    rw [(h7 d Q B h).2 _ (A f) (measurable_fst (measurableSet_singleton _)) (hA f), hF]
    exact mul_le_mul_right (hwalk f) _
  refine (ENNReal.tsum_le_tsum hstep).trans ?_
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul_left hsum _).trans (one_mul _).le

end HeightStacks.Threshold.LargeJumps
