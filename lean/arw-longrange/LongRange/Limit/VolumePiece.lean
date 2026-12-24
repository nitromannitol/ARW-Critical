/-
Line 305: from the tori to a finite box. The mean number of visited sites of the box is at most the
mean number of sites reached on every large torus.
-/
import LongRange.StageBLimitPieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- The mean of a bounded count is the sum of its tails. -/
private lemma lintegral_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℕ∞}
    (hfm : Measurable f) {M : ℕ} (hf : ∀ ω, f ω ≤ M) :
    ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ = ∑ k ∈ Finset.Icc 1 M, μ {ω | (k : ℕ∞) ≤ f ω} := by
  have hm : ∀ k : ℕ, MeasurableSet {ω | (k : ℕ∞) ≤ f ω} := fun k =>
    hfm (MeasurableSet.of_discrete (s := Set.Ici (k : ℕ∞)))
  have hpt : ∀ ω, (f ω : ℝ≥0∞)
      = ∑ k ∈ Finset.Icc 1 M, {ω | (k : ℕ∞) ≤ f ω}.indicator 1 ω := by
    intro ω
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top M) (hf ω))
    have hnM : n ≤ M := by exact_mod_cast (hn ▸ hf ω)
    have e : (Finset.Icc 1 M).filter (fun k => k ≤ n) = Finset.Icc 1 n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← hn, Nat.cast_le, Pi.one_apply,
      ENat.toENNReal_coe]
    rw [Finset.sum_boole, e]
    simp
  rw [lintegral_congr hpt, lintegral_finsetSum _ fun k _ => measurable_one.indicator (hm k)]
  exact Finset.sum_congr rfl fun k _ => lintegral_indicator_one (hm k)

theorem VolumePiece_holds : VolumePiece := by
  intro hF hD d lam α r hd hlam hα hr β Λ hβ c a b hc hev
  obtain ⟨hR, hC, hE, hM, hMeas, -, hW, hT⟩ := hF
  rcases le_or_gt a 0 with ha | ha
  · rw [ENNReal.ofReal_of_nonpos ha, zero_mul]
    exact zero_le
  obtain ⟨N₀, hN₀⟩ := hD hR hC hE hM hMeas hW hT d lam α r 1 hd hlam hα hr
    ⟨zero_le_one, le_rfl⟩ Λ β hβ
  set X := ∫⁻ ω, ((boxVisited Λ β ω).encard : ℝ≥0∞) ∂keptLaw d lam α r 1 with hX
  -- the box against one large torus
  have key : ∀ m, N₀ ≤ m → 1 ≤ m →
      X ≤ ENNReal.ofReal (reachMean d (2 * m + 1) lam α r 1 (torusArrivals β)) := by
    intro m hm hm1
    set N := 2 * m + 1 with hN
    have : IsProbabilityMeasure (torusLaw d N lam α r 1) :=
      (hT d N lam α r 1 hd (by omega) hlam hα.1 hr ⟨zero_le_one, le_rfl⟩).2
    set M := Λ.card + Fintype.card (Torus d N) with hMdef
    have hbox : Measurable fun ω => (boxVisited Λ β ω).encard := by
      refine (hMeas.1 (Site d) (Env d × (Site d → ℕ → Bool)) keptMoves
        (fun ω => initConf (⇑β) ω.1.1) (fun x j o => ?_) (fun x o => ?_)
        (inside (↑Λ) fun _ => 1)).2 ↑Λ
      · have hf : Measurable fun ω : Env d × (Site d → ℕ → Bool) => (ω.2 x j, ω.1.2 x j) := by
          fun_prop
        have h := hf (.of_discrete (s := {q : Bool × Step d |
          (if q.1 then q.2.map (fun y => some (x + y))
            else (q.2.map fun y => some (x + y)).map fun _ => none) = o}))
        exact h
      · exact (show Measurable fun ω : Env d × (Site d → ℕ → Bool) => ω.1.1 x by fun_prop)
          (.of_discrete (s := {a | (if β x = 0 then (if a then none else some 0)
            else some (β x + if a then 1 else 0)) = o}))
    have htor : ∀ v : Torus d N, MeasurableSet {ω : TorusEnv d N | v ∈ torusVisited β ω} ∧
        Measurable fun ω : TorusEnv d N => (torusVisited β ω).encard := by
      intro v
      have h := hMeas.1 (Torus d N) (TorusEnv d N) torusMoves
        (fun ω => initConf (torusArrivals β) ω.1) (fun x j o => ?_) (fun x o => ?_) (fun _ => 1)
      · refine ⟨(h.1 v).2, ?_⟩
        simpa only [Set.inter_univ, torusVisited] using h.2 Set.univ
      · have hf : Measurable fun ω : TorusEnv d N => (ω.2.2 x j, ω.2.1 x j) := by fun_prop
        have h := hf (.of_discrete (s := {q : Bool × TorusInstr d N |
          (if q.1 then q.2.map (fun y => some (x + y))
            else (q.2.map fun y => some (x + y)).map fun _ => none) = o}))
        exact h
      · exact (show Measurable fun ω : TorusEnv d N => ω.1 x by fun_prop)
          (.of_discrete (s := {a | (if torusArrivals β x = 0 then (if a then none else some 0)
            else some (torusArrivals (N := N) β x + if a then 1 else 0)) = o}))
    have htm := (htor 0).2
    have hboxM : ∀ ω, (boxVisited Λ β ω).encard ≤ M := by
      intro ω
      refine (Set.encard_le_encard (s := boxVisited Λ β ω) (t := ↑Λ) Set.inter_subset_right).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast Nat.le_add_right _ _
    have htorM : ∀ ω : TorusEnv d N, (torusVisited β ω).encard ≤ M := by
      intro ω
      classical
      rw [Set.encard_eq_coe_toFinset_card]
      exact_mod_cast (Finset.card_le_univ _).trans (Nat.le_add_left _ _)
    have hsum : ∫⁻ ω, ((torusVisited β ω).encard : ℝ≥0∞) ∂torusLaw d N lam α r 1
        = ENNReal.ofReal (reachMean d N lam α r 1 (torusArrivals β)) := by
      classical
      have hpt : ∀ ω : TorusEnv d N, ((torusVisited β ω).encard : ℝ≥0∞)
          = ∑ v : Torus d N, {ω : TorusEnv d N | v ∈ torusVisited β ω}.indicator 1 ω := by
        intro ω
        rw [Set.encard_eq_coe_toFinset_card]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ENat.toENNReal_coe,
          Finset.sum_boole]
        exact congrArg (fun s : Finset _ => (s.card : ℝ≥0∞)) (by ext; simp)
      rw [lintegral_congr hpt,
        lintegral_finsetSum _ fun v _ => measurable_one.indicator (htor v).1]
      unfold reachMean
      rw [ENNReal.ofReal_sum_of_nonneg fun v _ => (show 0 ≤ reachProb d N lam α r 1
        (torusArrivals β) {v} from measureReal_nonneg)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [lintegral_indicator_one (htor v).1]
      unfold reachProb
      rw [ofReal_measureReal]
      exact congrArg _ (by ext ω; simp [torusVisited])
    rw [← hsum, hX, lintegral_tail _ hbox hboxM, lintegral_tail _ htm htorM]
    exact Finset.sum_le_sum fun k _ => hN₀ N (by omega) ⟨m, hN⟩ k
  -- the limit
  have hfin : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (key (max N₀ 1) (le_max_left _ _) (le_max_right _ _))
  have hle : a * X.toReal ≤ b := by
    refine le_of_tendsto (hc.mul_const X.toReal) ?_
    filter_upwards [hev, hc.eventually_const_lt ha, eventually_ge_atTop (max N₀ 1)]
      with m h1 h2 h3
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h2.le) h1
    refine ENNReal.toReal_le_of_le_ofReal ?_ (key m (le_of_max_le_left h3) (le_of_max_le_right h3))
    exact Finset.sum_nonneg fun v _ => measureReal_nonneg
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ha.le]
  exact ENNReal.ofReal_le_ofReal hle

end StageB
end ArwLongrange
