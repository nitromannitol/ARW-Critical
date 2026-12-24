/-
Retention probability to `1`, then exhaustion of `ℤ^d` by finite sets.
-/
import HighDimSeeded.Lower.Proofs.Shared.BoxCount
import HighDimSeeded.Lower.Proofs.Shared.KeepAll
import ArwDensity.StackProb

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower

variable {d : ℕ}

/-- `x` is visited by a legal list in `Λ` with at most `N` topplings. -/
private def exSeen (α : Site d →₀ ℕ) (Λ : Finset (Site d)) (N : ℕ) (x : Site d) : Set (Env d) :=
  {ω | ∃ l : List (Site d), l.length ≤ N ∧ (∀ y ∈ l, y ∈ Λ) ∧ LegalA α ω l ∧
    0 < actives ((runListA α ω l).1 x)}

/-- `x` is visited by a legal list in `Λ`. -/
private def exSeenAll (α : Site d →₀ ℕ) (Λ : Finset (Site d)) (x : Site d) : Set (Env d) :=
  {ω | ∃ l : List (Site d), (∀ y ∈ l, y ∈ Λ) ∧ LegalA α ω l ∧ 0 < actives ((runListA α ω l).1 x)}

private lemma exSeen_mono (α : Site d →₀ ℕ) (Λ : Finset (Site d)) (x : Site d) :
    Monotone fun N => exSeen α Λ N x := fun _ _ h _ ⟨l, hl, hrest⟩ => ⟨l, hl.trans h, hrest⟩

private lemma exSeen_iUnion (α : Site d →₀ ℕ) (Λ : Finset (Site d)) (x : Site d) :
    ⋃ N, exSeen α Λ N x = exSeenAll α Λ x := by
  ext ω
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨_, l, _, hrest⟩ => ⟨l, hrest⟩, fun ⟨l, hrest⟩ => ⟨l.length, l, le_rfl, hrest⟩⟩

/-- A list of length at most `N` in `Λ` is realised with probability at least `p ^ (|Λ| N)` by
the retention. -/
private lemma exSeen_le_boxVis {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (α : Site d →₀ ℕ)
    (Λ : Finset (Site d)) (N : ℕ) :
    (∑ x ∈ Λ, ArwThreshold.law d lam r (exSeen α Λ N x)) * ENNReal.ofReal p ^ (Λ.card * N) ≤
      boxVis lam r p α Λ := by
  set ν : Measure (Site d → ℕ → Bool) :=
    Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p with hν
  have hlaw : lawK d lam r p = (ArwThreshold.law d lam r).prod ν := rfl
  set K : Set (Site d → ℕ → Bool) :=
    Set.pi ↑Λ fun _ => Set.pi ↑(Finset.range N) fun _ => ({true} : Set Bool) with hK
  have hcoin : coin01 p {true} = ENNReal.ofReal p := by
    simp [coin01, coin, min_eq_left hp.2, max_eq_right hp.1]
  have hνK : ν K = ENNReal.ofReal p ^ (Λ.card * N) := by
    rw [hν, hK, Measure.infinitePi_pi _ fun _ _ =>
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _]
    have : ∀ y ∈ Λ, (Measure.infinitePi fun _ : ℕ => coin01 p)
        (Set.pi ↑(Finset.range N) fun _ => ({true} : Set Bool)) = ENNReal.ofReal p ^ N := by
      intro y _
      rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
      simp [hcoin]
    rw [Finset.prod_congr rfl this, Finset.prod_const, ← pow_mul, mul_comm]
  rw [boxVis_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  have hsub : exSeen α Λ N x ×ˢ K ⊆ {κ : KEnv d | x ∈ VisitedW nbr ↑Λ ∅ α κ} := by
    rintro κ ⟨⟨l, hN, hΛ, hleg, hact⟩, hkeep⟩
    have hk : ∀ y : Site d, ∀ j < l.count y, κ.2 y j = true := by
      intro y j hj
      have hy : y ∈ l := List.count_pos_iff.1 (by omega)
      have hjN : j < N := lt_of_lt_of_le hj (List.count_le_length.trans hN)
      exact hkeep y (hΛ y hy) j (Finset.mem_range.2 hjN)
    refine ⟨hx, l, (legalW_iff_legalA α κ _ l hk).2 ⟨hleg, hΛ⟩, ?_⟩
    rw [runListK_eq_runListA α κ l hk]
    exact hact
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin r) := by
    have e : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    rw [e]
    infer_instance
  calc ArwThreshold.law d lam r (exSeen α Λ N x) * ENNReal.ofReal p ^ (Λ.card * N)
      = lawK d lam r p (exSeen α Λ N x ×ˢ K) := by
        rw [hlaw, Measure.prod_prod, hνK]
    _ ≤ _ := measure_mono hsub

/-- The bound in a fixed finite set, at retention probability `1`. -/
private lemma exSeenAll_le {lam r : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (α : Site d →₀ ℕ) (Λ : Finset (Site d)) (B : ℝ≥0∞)
    (hB : liminf (fun p => boxVis lam r p α Λ) (𝓝[<] (1 : ℝ)) ≤ B) :
    ∑ x ∈ Λ, ArwThreshold.law d lam r (exSeenAll α Λ x) ≤ B := by
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin r) := by
    have e : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    rw [e]
    infer_instance
  have : IsProbabilityMeasure (ArwThreshold.law d lam r) := by
    unfold ArwThreshold.law
    infer_instance
  have hN : ∀ N, ∑ x ∈ Λ, ArwThreshold.law d lam r (exSeen α Λ N x) ≤ B := by
    intro N
    set S := ∑ x ∈ Λ, ArwThreshold.law d lam r (exSeen α Λ N x) with hS
    have hSt : S ≠ ⊤ := ENNReal.sum_ne_top.2 fun x _ => measure_ne_top _ _
    have ht : Tendsto (fun p : ℝ => S * ENNReal.ofReal p ^ (Λ.card * N)) (𝓝[<] (1 : ℝ))
        (𝓝 S) := by
      have h1 : Tendsto (fun p : ℝ => ENNReal.ofReal p) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := Λ.card * N) h1)
        (a := S) (Or.inr hSt)
      simpa using h2
    have hev : ∀ᶠ p in 𝓝[<] (1 : ℝ),
        S * ENNReal.ofReal p ^ (Λ.card * N) ≤ boxVis lam r p α Λ := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with p hp
      exact exSeen_le_boxVis hd hlam hr ⟨hp.1.le, hp.2.le⟩ α Λ N
    calc S = liminf (fun p : ℝ => S * ENNReal.ofReal p ^ (Λ.card * N)) (𝓝[<] (1 : ℝ)) :=
          ht.liminf_eq.symm
      _ ≤ liminf (fun p => boxVis lam r p α Λ) (𝓝[<] (1 : ℝ)) := liminf_le_liminf hev
      _ ≤ B := hB
  have hsup : ∀ x, ArwThreshold.law d lam r (exSeenAll α Λ x) =
      ⨆ N, ArwThreshold.law d lam r (exSeen α Λ N x) := by
    intro x
    rw [← exSeen_iUnion]
    exact (exSeen_mono α Λ x).measure_iUnion
  simp only [hsup]
  rw [ENNReal.finsetSum_iSup_of_monotone fun x _ _ h => measure_mono (exSeen_mono α Λ x h)]
  exact iSup_le hN

theorem ExhaustStmt_holds : ExhaustStmt := by
  intro d lam r hd hlam hr α B h
  have hm : ∀ x : Site d, MeasurableSet {ω : Env d | x ∈ VisitedA α ω} :=
    measurableSet_visitedA α
  have hcount : ∀ ω : Env d, (RA α ω : ℝ≥0∞) =
      ∑' x : Site d, {ω : Env d | x ∈ VisitedA α ω}.indicator 1 ω := by
    intro ω
    unfold RA
    rw [← ENNReal.tsum_set_one, tsum_subtype (VisitedA α ω) fun _ => (1 : ℝ≥0∞)]
    exact tsum_congr fun x => by
      classical
      simp [Set.indicator_apply]
  simp only [hcount]
  rw [lintegral_tsum fun x => (measurable_one.indicator (hm x)).aemeasurable]
  simp only [lintegral_indicator_one (hm _)]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  obtain ⟨e, he⟩ := exists_surjective_nat (Site d)
  choose k hk using he
  set Λ : ℕ → Finset (Site d) := fun n => α.support ∪ F ∪ (Finset.range n).image e with hΛ
  have hmono : Monotone Λ := fun m n hmn =>
    Finset.union_subset_union le_rfl (Finset.image_subset_image (Finset.range_mono hmn))
  have hsm : ∀ x, Monotone fun n => exSeenAll α (Λ n) x :=
    fun x m n hmn ω ⟨l, hl, hrest⟩ => ⟨l, fun y hy => hmono hmn (hl y hy), hrest⟩
  have hun : ∀ x, {ω : Env d | x ∈ VisitedA α ω} = ⋃ n, exSeenAll α (Λ n) x := by
    intro x
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨l, hl, hx⟩
      refine ⟨l.toFinset.sup k + 1, l, fun y hy => ?_, hl, hx⟩
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨k y, Finset.mem_range.2 ?_, hk y⟩)
      exact Nat.lt_succ_of_le (Finset.le_sup (f := k) (List.mem_toFinset.2 hy))
    · rintro ⟨_, l, _, hl, hx⟩
      exact ⟨l, hl, hx⟩
  have hsup : ∀ x, ArwThreshold.law d lam r {ω : Env d | x ∈ VisitedA α ω} =
      ⨆ n, ArwThreshold.law d lam r (exSeenAll α (Λ n) x) := by
    intro x
    rw [hun]
    exact (hsm x).measure_iUnion
  simp only [hsup]
  rw [ENNReal.finsetSum_iSup_of_monotone fun x _ _ hmn => measure_mono (hsm x hmn)]
  refine iSup_le fun n => ?_
  have hF : F ⊆ Λ n := Finset.subset_union_right.trans Finset.subset_union_left
  have hα : α.support ⊆ Λ n := Finset.subset_union_left.trans Finset.subset_union_left
  exact (Finset.sum_le_sum_of_subset hF).trans (exSeenAll_le hd hlam hr α (Λ n) B (h _ hα))

#print axioms ExhaustStmt_holds

end ArwHighDim.Seeded.Lower
