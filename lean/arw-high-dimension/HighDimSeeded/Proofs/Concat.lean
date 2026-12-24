/-
Two strategies one after the other: `ConcatStmt`. The first `N` marks are independent of the
later ones, so from the state reached at time `N` a new strategy can be started on fresh marks.
The bound by the survival probability is the second half of `AnyOrderStmt`.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.Thin

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

/-- The first `N` terms from `a`, then `b`. -/
private def splice {M : Type} (N : ℕ) (p : (Fin N → M) × (ℕ → M)) (i : ℕ) : M :=
  if h : i < N then p.1 ⟨i, h⟩ else p.2 (i - N)

private lemma measurable_splice {M : Type} [MeasurableSpace M] (N : ℕ) :
    Measurable (splice (M := M) N) := by
  refine Measurable.of_eval fun i => ?_
  unfold splice
  split
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- An independent sequence is a finite independent family followed by an independent
sequence. -/
private lemma map_splice {M : Type} [MeasurableSpace M] (ν : Measure M) [IsProbabilityMeasure ν]
    (N : ℕ) :
    ((Measure.pi fun _ : Fin N => ν).prod (Measure.infinitePi fun _ : ℕ => ν)).map (splice N)
      = Measure.infinitePi fun _ : ℕ => ν := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_splice N) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  set s' : Finset ℕ := (s.filter fun i => ¬ i < N).image fun i => i - N with hs'
  have e : splice N ⁻¹' Set.pi (s : Set ℕ) t
      = (Set.univ.pi fun j : Fin N => if (j : ℕ) ∈ s then t j else Set.univ)
        ×ˢ Set.pi (s' : Set ℕ) fun k => t (k + N) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Set.mem_univ,
      forall_const]
    constructor
    · intro h
      refine ⟨fun j => ?_, fun k hk => ?_⟩
      · split
        · rename_i hj
          have := h j hj
          rwa [splice, dite_eq_left j.2] at this
        · exact Set.mem_univ _
      · rw [hs', Finset.mem_image] at hk
        obtain ⟨i, hi, rfl⟩ := hk
        rw [Finset.mem_filter] at hi
        have := h i hi.1
        rw [splice, dite_eq_right hi.2] at this
        rwa [Nat.sub_add_cancel (not_lt.1 hi.2)]
    · rintro ⟨h1, h2⟩ i hi
      unfold splice
      split
      · rename_i hiN
        have := h1 ⟨i, hiN⟩
        rwa [ite_eq_left hi] at this
      · rename_i hiN
        have hk : i - N ∈ s' := by
          rw [hs', Finset.mem_image]
          exact ⟨i, Finset.mem_filter.2 ⟨hi, hiN⟩, rfl⟩
        have := h2 (i - N) hk
        rwa [Nat.sub_add_cancel (not_lt.1 hiN)] at this
  rw [e, Measure.prod_prod, Measure.pi_pi,
    Measure.infinitePi_pi _ fun k _ => ht (k + N)]
  have h1 : ∏ j : Fin N, ν (if (j : ℕ) ∈ s then t j else Set.univ)
      = ∏ i ∈ s.filter (fun i => i < N), ν (t i) := by
    have h0 : ∀ j : Fin N, ν (if (j : ℕ) ∈ s then t j else Set.univ)
        = if (j : ℕ) ∈ s then ν (t j) else 1 := fun j => by
      split_ifs <;> simp
    simp only [h0]
    rw [Fin.prod_univ_eq_prod_range (fun j => if j ∈ s then ν (t j) else 1) N,
      Finset.prod_ite_mem]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i
    simp [and_comm]
  have h2 : ∏ k ∈ s', ν (t (k + N)) = ∏ i ∈ s.filter (fun i => ¬ i < N), ν (t i) := by
    rw [hs', Finset.prod_image]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      rw [Nat.sub_add_cancel (not_lt.1 hi.2)]
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      simp only at hab
      omega
  rw [h1, h2, Finset.prod_filter_mul_prod_filter_not]

theorem ConcatStmt_holds : ConcatStmt := by
  intro hAny d lam r σ N η A hd hlam hr hη hA
  set ν : Measure (XMark d) :=
    (stepLaw d).prod ((stepLaw d).prod ((coin01 (sOf lam)).prod (coin01 r))) with hν
  have hμ : xLaw d lam r = Measure.infinitePi fun _ : ℕ => ν := rfl
  -- the strategy from a state of the given kind
  have hex : ∀ s : XState d, ∃ σ' : Strategy d,
      A s → 1 - η ≤ (xLaw d lam r).real {ω | XSurvives s σ' ω} := by
    intro s
    by_cases hs : A s
    · obtain ⟨σ', h⟩ := hA s hs
      exact ⟨σ', fun _ => h⟩
    · exact ⟨σ, fun h => absurd h hs⟩
  choose σ' hσ' using hex
  classical
  set st : List (XMark d) → XState d := fun h => xrun (xinit d) σ (fun i => h.getD i default) N
    with hst
  set τ : Strategy d := fun h =>
    if h.length < N then σ h else if A (st h) then σ' (st h) (h.drop N) else none with hτ
  have hbefore : ∀ (ω : ℕ → XMark d) k, k ≤ N →
      xrun (xinit d) τ ω k = xrun (xinit d) σ ω k := by
    intro ω k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have : τ ((List.range k).map ω) = σ ((List.range k).map ω) := by
        simp only [hτ, List.length_map, List.length_range]
        rw [ite_eq_left (by omega)]
      simp only [xrun, ih (by omega), this]
  have hafter : ∀ ω : ℕ → XMark d, A (xrun (xinit d) σ ω N) → ∀ m,
      xrun (xinit d) τ ω (N + m)
        = xrun (xrun (xinit d) σ ω N) (σ' (xrun (xinit d) σ ω N)) (fun i => ω (N + i)) m := by
    intro ω hω m
    induction m with
    | zero => exact hbefore ω N le_rfl
    | succ m ih =>
      have hs : st ((List.range (N + m)).map ω) = xrun (xinit d) σ ω N := by
        refine Thin.xrun_congr _ _ N fun i hi => ?_
        have : i < N + m := by omega
        simp [this]
      have hdrop : ((List.range (N + m)).map ω).drop N
          = (List.range m).map fun i => ω (N + i) := by
        rw [List.range_add, List.map_append, List.drop_left' (by simp), List.map_map]
        rfl
      have hτv : τ ((List.range (N + m)).map ω)
          = σ' (xrun (xinit d) σ ω N) ((List.range m).map fun i => ω (N + i)) := by
        simp only [hτ, List.length_map, List.length_range]
        rw [ite_eq_right (by omega), hs, ite_eq_left hω, hdrop]
      rw [← Nat.add_assoc]
      simp only [xrun, ih, hτv]
  -- the first `N` marks and the later ones
  set sa : (Fin N → XMark d) → XState d :=
    fun a => xrun (xinit d) σ (splice N (a, fun _ => default)) N with hsa
  have hsplit : ∀ (a : Fin N → XMark d) (b : ℕ → XMark d),
      xrun (xinit d) σ (splice N (a, b)) N = sa a := by
    intro a b
    refine Thin.xrun_congr _ _ N fun i hi => ?_
    simp [splice, hi]
  have hshift : ∀ (a : Fin N → XMark d) (b : ℕ → XMark d),
      (fun i => splice N (a, b) (N + i)) = b := by
    intro a b
    funext i
    simp [splice]
  set S : Set (ℕ → XMark d) := {ω | XSurvives (xinit d) τ ω} with hS
  set B : Set (ℕ → XMark d) := {ω | A (xrun (xinit d) σ ω N)} with hB
  have hSm : MeasurableSet S := Thin.measurableSet_survives _ _
  have hBm : MeasurableSet B := Thin.measurableSet_xrun _ _ _ A
  have hmap : ∀ E : Set (ℕ → XMark d), MeasurableSet E → xLaw d lam r E
      = ((Measure.pi fun _ : Fin N => ν).prod (Measure.infinitePi fun _ : ℕ => ν))
          (splice N ⁻¹' E) := by
    intro E hE
    rw [← Measure.map_apply (measurable_splice N) hE, map_splice, hμ]
  have hBpre : splice N ⁻¹' B = {a | A (sa a)} ×ˢ Set.univ := by
    ext ⟨a, b⟩
    simp [hB, hsplit]
  have hBa : xLaw d lam r B = (Measure.pi fun _ : Fin N => ν) {a | A (sa a)} := by
    rw [hmap B hBm, hBpre, Measure.prod_prod, measure_univ, mul_one]
  have key : ENNReal.ofReal (1 - η) * xLaw d lam r B ≤ xLaw d lam r S := by
    rw [hmap S hSm, Measure.prod_apply (measurable_splice N hSm), hBa,
      ← lintegral_indicator_const (Set.to_countable {a | A (sa a)}).measurableSet]
    refine lintegral_mono fun a => ?_
    by_cases ha : A (sa a)
    · rw [Set.indicator_of_mem (show a ∈ {a | A (sa a)} from ha)]
      have h1 := hσ' (sa a) ha
      have h2 : ENNReal.ofReal (1 - η) ≤ xLaw d lam r {ω | XSurvives (sa a) (σ' (sa a)) ω} := by
        rw [measureReal_def] at h1
        have : IsProbabilityMeasure (xLaw d lam r) := by rw [hμ]; infer_instance
        exact ENNReal.ofReal_le_of_le_toReal h1
      rw [hμ] at h2
      refine h2.trans (measure_mono fun b hb => ?_)
      have hω : A (xrun (xinit d) σ (splice N (a, b)) N) := by rw [hsplit]; exact ha
      intro n
      obtain ⟨k, hk⟩ := hb n
      refine ⟨N + k, ?_⟩
      rw [hafter _ hω k, hsplit, hshift]
      exact hk
    · rw [Set.indicator_of_notMem (show a ∉ {a | A (sa a)} from ha)]
      exact bot_le
  have hfin : IsProbabilityMeasure (xLaw d lam r) := by rw [hμ]; infer_instance
  have h3 := ENNReal.toReal_mono (measure_ne_top (xLaw d lam r) S) key
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h3
  exact h3.trans (hAny d lam r τ hd hlam hr).2

end ArwHighDim.Seeded
