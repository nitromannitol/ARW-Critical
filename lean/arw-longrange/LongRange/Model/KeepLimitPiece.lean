/-
On a fixed torus the probability of a visit is continuous as the retention probability increases to
`1`: it is at most the probability with all marks kept, by monotonicity in the marks, and at least
the probability of a visit by a list which uses at most `n` instructions of each site, times the
probability that these marks are all kept.
-/
import LongRange.StageBModelPieces
import LongRange.MarkLaws

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace KeepLimit

/-- A legal list and its run use only the moves below its counts. -/
lemma run_congr (hR : RunPiece) {V : Type} [DecidableEq V] (s s' : MStacks V) (η : Conf V)
    (l : List V) (h : ∀ x j, j < l.count x → s x j = s' x j) :
    (mrun s η l).1 = (mrun s' η l).1 ∧ (TLegal (fun _ => 1) s η l → TLegal (fun _ => 1) s' η l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, fun _ k hk => by simp at hk⟩
  | append_singleton l a ih =>
    have ih := ih fun x j hj => h x j (hj.trans_le (by simp))
    have ha : s a (l.count a) = s' a (l.count a) := h a _ (by simp)
    refine ⟨?_, fun H => ?_⟩
    · rw [(hR V s η).2.1, (hR V s' η).2.1, ih.1, ha]
    · have H' := ((hR V s η).2.2.1 _ l a).1 H
      exact ((hR V s' η).2.2.1 _ l a).2 ⟨ih.2 H'.1, ih.1 ▸ H'.2⟩

lemma keepLaw_cube {V : Type} [Fintype V] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    keepLaw V p {m | ∀ x, ∀ j < n, m x j = true}
      = (ENNReal.ofReal p) ^ (n * Fintype.card V) := by
  have := Short.MarkLaws.coin_prob h0 h1
  have hrow : (Measure.infinitePi fun _ : ℕ => coin p) (Set.pi (Finset.range n) fun _ => {true})
      = (ENNReal.ofReal p) ^ n := by
    rw [Measure.infinitePi_pi _ fun _ _ => .of_discrete]
    have hc : coin p {true} = ENNReal.ofReal p := by
      simp [coin]
    simp [hc]
  have h : {m : V → ℕ → Bool | ∀ x, ∀ j < n, m x j = true}
      = Set.pi (Finset.univ : Finset V) fun _ => Set.pi (Finset.range n) fun _ => {true} := by
    ext m
    simp [Set.mem_pi]
  rw [h, keepLaw, Measure.infinitePi_pi _ fun _ _ =>
    .pi (Finset.range n).countable_toSet fun _ _ => .of_discrete]
  simp only [hrow, Finset.prod_const, Finset.card_univ, pow_mul]

end KeepLimit

open KeepLimit in
theorem KeepLimitPiece_holds : KeepLimitPiece := by
  intro hR hC hE hM hMeas hT d N _ lam α r hd hN hlam hα hr β v
  set A : Measure (Torus d N → Bool) := Measure.infinitePi fun _ => coin r with hA
  set B : Measure (Torus d N → ℕ → TorusInstr d N) :=
    Measure.infinitePi fun _ => Measure.infinitePi fun _ : ℕ => sleepLaw (torusStepLaw d N α) lam
    with hB
  have hlaw : ∀ p, torusLaw d N lam α r p = A.prod (B.prod (keepLaw (Torus d N) p)) :=
    fun _ => rfl
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the parts are finite measures
  have : IsProbabilityMeasure (torusStepLaw d N α) :=
    (hT d N lam α r 1 hd hN hlam hα hr h1).1
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr.1 hr.2
  have : IsProbabilityMeasure (sleepLaw (torusStepLaw d N α) lam) := by
    have hs : Measurable (some : Torus d N → Option (Torus d N)) := .of_discrete
    have : IsProbabilityMeasure ((torusStepLaw d N α).map some) :=
      (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
    refine ⟨?_⟩
    have h0 := Short.MarkLaws.sOf_nonneg hlam
    have h1 := Short.MarkLaws.sOf_lt_one hlam
    simp only [sleepLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h0 (by unfold uOf; linarith)]
    simp [uOf]
  have hK : ∀ p, 0 ≤ p → p ≤ 1 → IsProbabilityMeasure (keepLaw (Torus d N) p) := by
    intro p hp0 hp1
    have := Short.MarkLaws.coin_prob hp0 hp1
    unfold keepLaw
    infer_instance
  -- the event
  set E : Set (TorusEnv d N) := {ω | v ∈ torusVisited β ω} with hEdef
  have hEm : MeasurableSet E := by
    refine ((hMeas.1 (Torus d N) (TorusEnv d N) (fun ω => torusMoves ω)
      (fun ω => initConf (torusArrivals β) ω.1) (fun x j m => ?_) (fun x o => ?_)
      (fun _ => 1)).1 v).2
    · have hf : Measurable fun ω : TorusEnv d N => (ω.2.2 x j, ω.2.1 x j) := by fun_prop
      exact hf (.of_discrete (s := {q : Bool × TorusInstr d N |
        (if q.1 then q.2.map (fun y => some (x + y)) else q.2.map fun _ => none) = m}))
        |> fun h => by
          convert h using 1
          ext ω
          show torusMoves ω x j = m ↔ _
          unfold torusMoves thin ofSteps
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          split <;> cases ω.2.1 x j <;> rfl
    · exact (show Measurable fun ω : TorusEnv d N => ω.1 x by fun_prop)
        (.of_discrete (s := {b | (if torusArrivals β x = 0 then (if b then none else some 0)
          else some (torusArrivals β x + if b then 1 else 0)) = o}))
  -- all marks kept
  set top : Torus d N → ℕ → Bool := fun _ _ => true with htop
  set F : Set ((Torus d N → Bool) × (Torus d N → ℕ → TorusInstr d N)) :=
    {q | (q.1, q.2, top) ∈ E} with hF
  set G : ℕ → Set ((Torus d N → Bool) × (Torus d N → ℕ → TorusInstr d N)) := fun n =>
    {q | ∃ l : List (Torus d N), (∀ x, l.count x ≤ n) ∧
      TLegal (fun _ => 1) (torusMoves (q.1, q.2, top)) (initConf (torusArrivals β) q.1) l ∧
      0 < actives ((mrun (torusMoves (q.1, q.2, top))
        (initConf (torusArrivals β) q.1) l).1 v)} with hG
  have hGmono : Monotone G := fun n n' h q ⟨l, hl, H⟩ => ⟨l, fun x => (hl x).trans h, H⟩
  have hGU : ⋃ n, G n = F := by
    ext q
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, l, -, H⟩
      exact ⟨l, H⟩
    · rintro ⟨l, H⟩
      exact ⟨l.length, l, fun x => List.count_le_length, H⟩
  have upper : ∀ p, 0 ≤ p → p ≤ 1 → torusLaw d N lam α r p E ≤ (A.prod B) F := by
    intro p hp0 hp1
    have := hK p hp0 hp1
    rw [hlaw, ← (measurePreserving_prodAssoc A B (keepLaw (Torus d N) p)).measure_preimage
      hEm.nullMeasurableSet]
    refine (measure_mono (t := F ×ˢ Set.univ) ?_).trans ?_
    · rintro ⟨⟨a, ins⟩, m⟩ h
      refine ⟨?_, trivial⟩
      have hmarks := ((hM hR hC hE (Torus d N)).2.1 m top (ofSteps ins) fun _ _ _ => rfl).1
      exact ((hM hR hC hE (Torus d N)).1 (fun _ => 1) (fun _ => 1) (thin m (ofSteps ins))
        (thin top (ofSteps ins)) (initConf (torusArrivals β) a) (initConf (torusArrivals β) a)
        (fun _ => le_rfl) (fun _ => le_rfl) hmarks (fun _ => le_rfl)).2 h
    · rw [Measure.prod_prod, measure_univ, mul_one]
  have lower : ∀ p, 0 ≤ p → p ≤ 1 → ∀ n,
      (A.prod B) (G n) * (ENNReal.ofReal p) ^ (n * Fintype.card (Torus d N))
        ≤ torusLaw d N lam α r p E := by
    intro p hp0 hp1 n
    have := hK p hp0 hp1
    rw [hlaw, ← (measurePreserving_prodAssoc A B (keepLaw (Torus d N) p)).measure_preimage
      hEm.nullMeasurableSet, ← keepLaw_cube hp0 hp1 n, ← Measure.prod_prod]
    refine measure_mono ?_
    rintro ⟨⟨a, ins⟩, m⟩ ⟨⟨l, hl, hleg, hact⟩, hm⟩
    have h := run_congr hR (torusMoves (a, ins, top)) (torusMoves (a, ins, m))
      (initConf (torusArrivals β) a) l fun x j hj => by
        have : m x j = true := hm x j (hj.trans_le (hl x))
        simp [torusMoves, thin, htop, this]
    exact ⟨l, h.2 hleg, h.1 ▸ hact⟩
  have hsup : ⨆ n, (A.prod B) (G n) = (A.prod B) F := by
    rw [← hGmono.measure_iUnion, hGU]
  have hone : torusLaw d N lam α r 1 E = (A.prod B) F := by
    refine le_antisymm (upper 1 zero_le_one le_rfl) ?_
    rw [← hsup]
    refine iSup_le fun n => ?_
    simpa using lower 1 zero_le_one le_rfl n
  have hev : ∀ᶠ p in 𝓝[<] (1 : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  rw [hone]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [← hsup] at ha
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 ha
    have hlim : Tendsto (fun p : ℝ => (A.prod B) (G n)
        * (ENNReal.ofReal p) ^ (n * Fintype.card (Torus d N))) (𝓝[<] 1) (𝓝 ((A.prod B) (G n))) := by
      have h0 : Tendsto (fun p : ℝ => ENNReal.ofReal p) (𝓝[<] 1) (𝓝 1) := by
        have := (ENNReal.continuous_ofReal.tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        rwa [ENNReal.ofReal_one] at this
      have h2 := ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.pow (n := n * Fintype.card (Torus d N)) h0)
        (a := (A.prod B) (G n)) (Or.inl (by simp))
      rwa [one_pow, mul_one] at h2
    filter_upwards [hlim.eventually_const_lt hn, hev] with p h hp
    exact h.trans_le (lower p hp.1.le hp.2.le n)
  · filter_upwards [hev] with p hp
    exact (upper p hp.1.le hp.2.le).trans_lt ha

end ArwLongrange
