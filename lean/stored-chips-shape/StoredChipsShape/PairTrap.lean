import StoredChipsShape.PairStep

/-!
`PairTrap`, inequality (trap) (S l.397-401). The first occasions of the pair are disjoint events;
each ends well with the conditional probability `c = K(0,1) / (2d)` at least, and then the pair
keeps a particle. So the pair keeps one with the probability `c P(the pair is visited)` at least.
The shape of the cube and the place of the input are not used.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

/-- An injective rank on `V` in which `i` and `j` come last. -/
private lemma exists_rank (V : Finset (Site d)) (i j : Site d) :
    ∃ rk : Site d → ℕ, Set.InjOn rk V ∧ PairLast V rk i j := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Site d)
  have hM : ∀ a ∈ V, f a < V.sup f + 1 := fun a ha => Nat.lt_succ_of_le (Finset.le_sup ha)
  refine ⟨fun a => (if a = i ∨ a = j then V.sup f + 1 else 0) + f a, fun a ha b hb hab => ?_,
    fun a ha hi hj => ?_⟩
  · have h1 := hM a (Finset.mem_coe.1 ha)
    have h2 := hM b (Finset.mem_coe.1 hb)
    simp only at hab
    exact hf (by split_ifs at hab <;> omega)
  · have h1 := hM a ha
    have hne : ¬ (a = i ∨ a = j) := fun h => h.elim hi hj
    constructor
    · change (if a = i ∨ a = j then V.sup f + 1 else 0) + f a
        < (if i = i ∨ i = j then V.sup f + 1 else 0) + f i
      rw [ite_eq_right hne, ite_eq_left (Or.inl rfl)]
      omega
    · change (if a = i ∨ a = j then V.sup f + 1 else 0) + f a
        < (if j = i ∨ j = j then V.sup f + 1 else 0) + f j
      rw [ite_eq_right hne, ite_eq_left (Or.inr rfl)]
      omega

theorem isProbabilityMeasure_stackLaw (R : Rule) (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (stackLaw R d fun _ => 0) := by
  have hp : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hc : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by unfold chainLaw; infer_instance
  have hq : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by unfold heightLaw; infer_instance
  unfold stackLaw
  infer_instance

/-- If the heights start at `0` and rise by at most `1`, no final number is negative. -/
theorem frozenFinal_nonneg (hA : FrozenProcessFacts) (R : Rule) (d : ℕ) [NeZero d] (k : ℕ)
    (V : Finset (Site d)) (t : Site d → ℕ) {ω : DirSt d × HtSt R d} (h0 : FromZero ω.2)
    {x : Site d} (hx : x ∈ V) : 0 ≤ frozenFinal k V t ω x := by
  have h := (hA R d k).1 V t ω.1 ω.2
  obtain ⟨w, hw, hst⟩ := h.2.2.2.2.1
  have h1 := (frozen_of_counts (h.2.2.2.2.2.1 w hw hst) hx).2.2
  have h2 := hw.height_le h0 x
  change frozenFinal k V t ω x = _ at h1
  omega

/-- The pair keeps a particle with the probability `c P(the pair is visited)` at least. -/
private lemma keep_prob (h8 : ArrivalsAsStacks) (hA : FrozenProcessFacts) (hB : RankedOrder)
    (h12 : PairOccasion) (hC : PairStep) (R : Rule)
    (d : ℕ) [NeZero d] (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) {i j : Site d} (hi : i ∈ V)
    (hj : j ∈ V) (hadj : Adj i j) {c : ℝ} (hc : c = (R.K 0 1).toReal / (2 * (d : ℝ)))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * (stackLaw R d (fun _ => 0)).real
        {ω | 0 < frozenArrived k V t ω i + frozenArrived k V t ω j}
      ≤ (stackLaw R d (fun _ => 0)).real
        {ω | 1 ≤ frozenFinal k V t ω i + frozenFinal k V t ω j} := by
  have hprob := isProbabilityMeasure_stackLaw R d
  have hz : ∀ᵐ ω ∂stackLaw R d fun _ => 0, FromZero ω.2 := (h8 R d).2.1
  have hij : i ≠ j := Adj.ne_sites hadj
  obtain ⟨rk, hinj, hlast⟩ := exists_rank V i j
  obtain ⟨hmeas, hdet⟩ := hB R d k V t i hi j hj rk hij hinj hlast
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = stackLaw R d fun _ => 0 := ⟨_, rfl⟩
  rw [← hμ] at hprob hz ⊢
  obtain ⟨o, ho⟩ : ∃ o : Site d → Site d, ∀ a, a = i ∨ a = j →
      (a = i ∧ o a = j ∨ a = j ∧ o a = i) := by
    refine ⟨fun a => if a = i then j else i, fun a ha => ?_⟩
    rcases ha with rfl | rfl
    · exact Or.inl ⟨rfl, ite_eq_left rfl⟩
    · exact Or.inr ⟨rfl, ite_eq_right hij.symm⟩
  let E : List (Site d) × Site d → Set (DirSt d × HtSt R d) :=
    fun q => {ω | FirstAt k V t ω.1 ω.2 rk i j q.1 q.2}
  let F : List (Site d) × Site d → Set (DirSt d × HtSt R d) :=
    fun q => {ω | FirstAt k V t ω.1 ω.2 rk i j q.1 q.2 ∧ nbr q.2 (ω.1 q.2 (q.1.count q.2)) = o q.2 ∧
      (q.1.count (o q.2) = k ∨ (ω.2 (o q.2) (arrAfter V t ω.1 q.1 (o q.2) + 1) : ℕ) = 1)}
  let J : Set (DirSt d × HtSt R d) := {ω | 0 < frozenArrived k V t ω i + frozenArrived k V t ω j}
  let N : Set (DirSt d × HtSt R d) := {ω | 1 ≤ frozenFinal k V t ω i + frozenFinal k V t ω j}
  have hEm : ∀ q, MeasurableSet (E q) := fun q => hmeas q.1 q.2
  have hFm : ∀ q, MeasurableSet (F q) := fun q => measurableSet_goodStep (o q.2) (hmeas q.1 q.2)
  have hFE : ∀ q, F q ⊆ E q := by
    intro q ω h
    have h1 : FirstAt k V t ω.1 ω.2 rk i j q.1 q.2 ∧ _ := h
    exact h1.1
  have hEd : Pairwise (Function.onFun Disjoint E) := fun q q' hqq =>
    Set.disjoint_left.2 fun ω h1 h2 => by
      obtain ⟨e1, e2⟩ := (hdet ω.1 ω.2).2.2.1 q.1 q'.1 q.2 q'.2 h1 h2
      exact hqq (Prod.ext e1 e2)
  have hFd : Pairwise (Function.onFun Disjoint F) := fun q q' hqq =>
    (hEd hqq).mono (hFE q) (hFE q')
  have hstep : ∀ q, ENNReal.ofReal c * μ (E q) ≤ μ (F q) := by
    intro q
    by_cases hq : q.2 = i ∨ q.2 = j
    · have h1 := hC R d k V t i hi j hj rk hadj hinj hlast q.1 q.2 (o q.2) (ho q.2 hq)
      rw [← hc, ← hμ] at h1
      exact h1
    · have h1 : E q = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun ω h => ?_
        have h2 : FirstAt k V t ω.1 ω.2 rk i j q.1 q.2 := h
        exact hq h2.2.1.1
      rw [h1, measure_empty, mul_zero]
      exact zero_le
  have hsum : ENNReal.ofReal c * μ (⋃ q, E q) ≤ μ (⋃ q, F q) := by
    rw [measure_iUnion hEd hEm, measure_iUnion hFd hFm, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hstep
  have hkeep : ∀ ω : DirSt d × HtSt R d, FromZero ω.2 → ω ∈ (⋃ q, F q) → ω ∈ N := by
    intro ω h0 h
    obtain ⟨q, hq'⟩ := Set.mem_iUnion.1 h
    have hq : FirstAt k V t ω.1 ω.2 rk i j q.1 q.2 ∧ nbr q.2 (ω.1 q.2 (q.1.count q.2)) = o q.2 ∧
      (q.1.count (o q.2) = k ∨ (ω.2 (o q.2) (arrAfter V t ω.1 q.1 (o q.2) + 1) : ℕ) = 1) := hq'
    exact (((h12 R d k V t i hi j hj rk hadj hinj hlast ω.1 ω.2 h0).2 q.1 q.2 (o q.2)
      (ho q.2 hq.1.2.1.1) hq.1).2.2.2 hq.2.1 hq.2.2).2.2
  have hFN : μ (⋃ q, F q) ≤ μ N := by
    refine measure_mono_ae ?_
    filter_upwards [hz] with ω h0 h
    exact hkeep ω h0 h
  have hJN : μ J ≤ μ (N ∪ ((⋃ q, E q) \ ⋃ q, F q)) := by
    refine measure_mono_ae ?_
    filter_upwards [hz] with ω h0 hv
    by_cases hn : ω ∈ N
    · exact Or.inl hn
    have h1 := frozenFinal_nonneg hA R d k V t h0 hi
    have h2 := frozenFinal_nonneg hA R d k V t h0 hj
    have h3 : ¬ 1 ≤ frozenFinal k V t ω i + frozenFinal k V t ω j := hn
    obtain ⟨w, a, hw⟩ := (h12 R d k V t i hi j hj rk hadj hinj hlast ω.1 ω.2 h0).1 hv
      (show frozenFinal k V t ω i = 0 by omega) (show frozenFinal k V t ω j = 0 by omega)
    exact Or.inr ⟨Set.mem_iUnion.2 ⟨(w, a), hw⟩, fun h => hn (hkeep ω h0 h)⟩
  have h1 : c * μ.real (⋃ q, E q) ≤ μ.real (⋃ q, F q) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) hsum
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at h
  have h2 : μ.real (⋃ q, F q) ≤ μ.real N := ENNReal.toReal_mono (measure_ne_top _ _) hFN
  have h3 : μ.real J ≤ μ.real N + (μ.real (⋃ q, E q) - μ.real (⋃ q, F q)) := by
    rw [← measureReal_sdiff (Set.iUnion_mono hFE) (MeasurableSet.iUnion hFm)]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hJN).trans (measureReal_union_le _ _)
  have h4 := mul_le_mul_of_nonneg_left h3 hc0
  have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hc1)
  change c * μ.real J ≤ μ.real N
  linear_combination h4 + h5 + h1

theorem pairTrap_holds : ArrivalsAsStacks → FrozenProcessFacts → RankedOrder → PairOccasion →
    PairStep → PairTrap := by
  intro h8 hA hB h12 hC R d _ k hk x L t _ i hi j hj hadj c P
  have hprob := isProbabilityMeasure_stackLaw R d
  have hz : ∀ᵐ ω ∂stackLaw R d fun _ => 0, FromZero ω.2 := (h8 R d).2.1
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hK : (R.K 0 1).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (R.K 0) 1)
    rwa [ENNReal.toReal_one] at h
  have hc0 : 0 ≤ c := div_nonneg ENNReal.toReal_nonneg (by linarith)
  have hc1 : c ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  obtain ⟨hjm, hfm, hint⟩ := (hA R d k).2.2 (centred x L) t
  have hnn : ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ y ∈ centred x L,
      0 ≤ frozenFinal k (centred x L) t ω y := by
    filter_upwards [hz] with ω h0 y hy
    exact frozenFinal_nonneg hA R d k _ t h0 hy
  constructor
  · refine (keep_prob h8 hA hB h12 hC R d k (centred x L) t hi hj hadj rfl hc0 hc1).trans ?_
    have hpos : ∀ᵐ ω ∂stackLaw R d fun _ => 0, (0 : ℝ)
        ≤ (frozenFinal k (centred x L) t ω i : ℝ) + frozenFinal k (centred x L) t ω j := by
      filter_upwards [hnn] with ω h
      exact add_nonneg (Int.cast_nonneg (h i hi)) (Int.cast_nonneg (h j hj))
    have hmarkov : 1 * (stackLaw R d fun _ => 0).real {ω | (1 : ℝ)
          ≤ (frozenFinal k (centred x L) t ω i : ℝ) + frozenFinal k (centred x L) t ω j}
        ≤ ∫ ω, ((frozenFinal k (centred x L) t ω i : ℝ) + frozenFinal k (centred x L) t ω j)
          ∂stackLaw R d fun _ => 0 :=
      mul_meas_ge_le_integral_of_nonneg hpos ((hint i).add (hint j)) 1
    rw [one_mul, integral_add (hint i) (hint j)] at hmarkov
    refine le_trans (le_of_eq ?_) hmarkov
    refine congrArg _ (Set.ext fun ω => ?_)
    change 1 ≤ frozenFinal k (centred x L) t ω i + frozenFinal k (centred x L) t ω j ↔ (1 : ℝ)
      ≤ (frozenFinal k (centred x L) t ω i : ℝ) + frozenFinal k (centred x L) t ω j
    constructor <;> intro h <;> exact_mod_cast h
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    let S : Set (DirSt d × HtSt R d) := {ω | 0 < frozenMade k (centred x L) t ω i}
    have hSm : MeasurableSet S := by
      have h1 : Measurable fun ω : DirSt d × HtSt R d => frozenMade k (centred x L) t ω i :=
        (measurable_of_countable ENat.toNat).comp (hjm i)
      exact measurableSet_lt measurable_const h1
    have hSP : (stackLaw R d fun _ => 0).real S ≤ P := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hnn] with ω h hs
      have h1 := h i hi
      have h2 : 0 < frozenMade k (centred x L) t ω i := hs
      unfold frozenFinal at h1
      change 0 < frozenArrived k (centred x L) t ω i + frozenArrived k (centred x L) t ω j
      omega
    have hm : meanJumps R d k (centred x L) t i ≤ (stackLaw R d fun _ => 0).real S * k := by
      have hle : ∀ ω : DirSt d × HtSt R d,
          (frozenMade k (centred x L) t ω i : ℝ) ≤ S.indicator (fun _ => (k : ℝ)) ω := by
        intro ω
        by_cases hs : ω ∈ S
        · rw [Set.indicator_of_mem hs]
          have h1 := ((hA R d k).1 (centred x L) t ω.1 ω.2).2.2.1 i
          have h2 : frozenMade k (centred x L) t ω i ≤ k := ENat.toNat_le_of_le_natCast h1
          exact_mod_cast h2
        · rw [Set.indicator_of_notMem hs]
          have h1 : ¬ 0 < frozenMade k (centred x L) t ω i := hs
          have h2 : frozenMade k (centred x L) t ω i = 0 := by omega
          rw [h2, Nat.cast_zero]
      have h1 : meanJumps R d k (centred x L) t i
          ≤ ∫ ω, S.indicator (fun _ => (k : ℝ)) ω ∂stackLaw R d fun _ => 0 :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => Nat.cast_nonneg _)
          ((integrable_const (k : ℝ)).indicator hSm) (ae_of_all _ hle)
      rwa [integral_indicator_const _ hSm, smul_eq_mul] at h1
    rw [div_le_iff₀ hkpos, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_right hSP hkpos.le)) hc0

end HeightStacks.Shape
