/-
Independent sequences with one law at each index, cut at a height which is read from the entries
below it: the height and the sequences from the height on are independent, and the latter have the
law of fresh sequences.
-/
import HighDim.Ident.Pieces
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

section

variable {ι α : Type} [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

/-- The law of independent sequences, the entries of the sequence at `i` having law `μ i`. -/
private noncomputable abbrev seqP : Measure (ι → ℕ → α) :=
  Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => μ i

/-- The sequences from the height `v` on. -/
private def cut (v : ι → ℕ) (X : ι → ℕ → α) : ι → ℕ → α := fun i k => X i (v i + k)

private lemma measurable_cut (v : ι → ℕ) : Measurable (cut (α := α) v) :=
  Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply (v i + k)).comp (measurable_pi_apply i)

/-- Cutting at a fixed height does not change the law. -/
private lemma cut_preserving (v : ι → ℕ) : MeasurePreserving (cut v) (seqP μ) (seqP μ) := by
  refine ⟨measurable_cut v, ?_⟩
  have h : ∀ i, Measurable fun (x : ℕ → α) (k : ℕ) => x (v i + k) := fun i =>
    Measurable.of_eval fun k => measurable_pi_apply _
  refine (Measure.infinitePi_map_pi (μ := fun i => Measure.infinitePi fun _ : ℕ => μ i) h).trans
    (congrArg Measure.infinitePi (funext fun i => ?_))
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ i)
    (f := fun k => v i + k) (add_right_injective _)

/-- All entries are independent. -/
private lemma iIndepFun_entries :
    iIndepFun (fun (p : ι × ℕ) (X : ι → ℕ → α) => X p.1 p.2) (seqP μ) :=
  iIndepFun_uncurry_infinitePi' (fun i (_ : ℕ) => μ i) (X := fun _ _ (a : α) => a)
    fun _ _ => measurable_id

/-- An event which reads only the entries below `v` is independent of the sequences from `v`
on. -/
private lemma fresh_indep (v : ι → ℕ) (A B : Set (ι → ℕ → α)) (hA : MeasurableSet A)
    (hB : MeasurableSet B)
    (hloc : ∀ X Y : ι → ℕ → α, (∀ i k, k < v i → X i k = Y i k) → X ∈ A → Y ∈ A) :
    seqP μ (A ∩ cut v ⁻¹' B) = seqP μ A * seqP μ (cut v ⁻¹' B) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨X₀, -⟩
  · simp
  set m : ι × ℕ → MeasurableSpace (ι → ℕ → α) := fun p =>
    MeasurableSpace.comap (fun X => X p.1 p.2) inferInstance
  have hle : ∀ p, m p ≤ MeasurableSpace.pi := fun p =>
    Measurable.comap_le (show Measurable fun X : ι → ℕ → α => X p.1 p.2 from
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  have hind : iIndep m (seqP μ) :=
    (iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_entries μ)
  set S : Set (ι × ℕ) := {p | p.2 < v p.1}
  have key := indep_iSup_of_disjoint hle hind (disjoint_compl_right (a := S))
  have entry : ∀ (T : Set (ι × ℕ)) (p : ι × ℕ), p ∈ T →
      Measurable[⨆ q ∈ T, m q] fun X : ι → ℕ → α => X p.1 p.2 := fun T p hp =>
    Measurable.of_comap_le (le_iSup₂ (f := fun q (_ : q ∈ T) => m q) p hp)
  -- Replacing the entries from `v` on by those of a fixed point does not change membership
  -- in `A`.
  set e : (ι → ℕ → α) → ι → ℕ → α :=
    fun X i k => if k < v i then X i k else X₀ i k
  have hem : Measurable[⨆ q ∈ S, m q] e := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun i =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun k => ?_
    by_cases hk : k < v i
    · have : (fun X => e X i k) = fun X => X i k := funext fun _ => ite_eq_left hk
      rw [this]
      exact entry S (i, k) hk
    · have : (fun X => e X i k) = fun _ => X₀ i k := funext fun _ => ite_eq_right hk
      rw [this]
      exact measurable_const
  have hsm : Measurable[⨆ q ∈ Sᶜ, m q] (cut v) := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun i =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun k => ?_
    refine entry Sᶜ (i, v i + k) ?_
    change ¬ v i + k < v i
    omega
  have eA : A = e ⁻¹' A := by
    ext X
    have h1 : ∀ i k, k < v i → X i k = e X i k := fun i k hk => (ite_eq_left hk).symm
    exact ⟨hloc X (e X) h1, hloc (e X) X fun i k hk => (h1 i k hk).symm⟩
  have mA : MeasurableSet[⨆ q ∈ S, m q] A := by
    rw [eA]
    exact hem hA
  exact (Indep_iff _ _ _).1 key A _ mA (hsm hB)

end

/-- Cutting independent sequences at a height read from the entries below it leaves fresh
sequences which are independent of the height. -/
theorem ShiftFresh_holds : ShiftFresh := by
  intro ι α _ _ μ _ U G P hU hG hR hae hloc
  have hP : P = seqP μ := rfl
  clear_value P
  subst hP
  have := hR.to_subtype
  have hcut : Measurable fun X : ι → ℕ → α => cut (U X) X := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
    have h1 : Measurable fun p : (ι → ℕ → α) × ℕ => p.1 i (p.2 + k) :=
      measurable_from_prod_countable_left fun n =>
        (measurable_pi_apply (n + k)).comp (measurable_pi_apply i)
    exact h1.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hU))
  have hF : Measurable fun X : ι → ℕ → α => (U X, cut (U X) X) := hU.prodMk hcut
  change MeasurePreserving (fun X : ι → ℕ → α => (U X, cut (U X) X)) _ _
  refine ⟨hF, (Measure.prod_eq fun S B hS hB => ?_).symm⟩
  rw [Measure.map_apply hF (hS.prod hB), Measure.map_apply hU hS]
  change seqP μ (U ⁻¹' S ∩ (fun X => cut (U X) X) ⁻¹' B) = _
  -- Split along the countably many values of the height.
  have split : ∀ C, MeasurableSet C →
      seqP μ C = ∑' v : Set.range U, seqP μ (G ∩ U ⁻¹' {v.1} ∩ C) := by
    intro C hC
    have e : G ∩ C = ⋃ v : Set.range U, G ∩ U ⁻¹' {v.1} ∩ C := by
      ext X
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨⟨U X, X, rfl⟩, ⟨h.1, rfl⟩, h.2⟩, fun ⟨_, ⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hd : Pairwise (Function.onFun Disjoint
        fun v : Set.range U => G ∩ U ⁻¹' {v.1} ∩ C) := by
      intro v w hvw
      refine Set.disjoint_left.2 fun X h1 h2 => hvw (Subtype.ext ?_)
      exact (show U X = v.1 from h1.1.2).symm.trans h2.1.2
    rw [← measure_iUnion hd fun v => (hG.inter (hU (measurableSet_singleton v.1))).inter hC,
      ← e, Measure.measure_inter_eq_of_ae hae]
  have each : ∀ v : Set.range U,
      seqP μ (G ∩ U ⁻¹' {v.1} ∩ (U ⁻¹' S ∩ (fun X => cut (U X) X) ⁻¹' B))
        = seqP μ (G ∩ U ⁻¹' {v.1} ∩ U ⁻¹' S) * seqP μ B := by
    intro v
    have e : G ∩ U ⁻¹' {v.1} ∩ (U ⁻¹' S ∩ (fun X => cut (U X) X) ⁻¹' B)
        = G ∩ U ⁻¹' {v.1} ∩ U ⁻¹' S ∩ cut v.1 ⁻¹' B := by
      ext X
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨⟨h1, h2⟩, h3⟩, by rwa [← h2]⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, h2⟩, h3, by rwa [h2]⟩
    have hloc' : ∀ X Y : ι → ℕ → α, (∀ i k, k < v.1 i → X i k = Y i k) →
        X ∈ G ∩ U ⁻¹' {v.1} ∩ U ⁻¹' S → Y ∈ G ∩ U ⁻¹' {v.1} ∩ U ⁻¹' S := by
      rintro X Y hXY ⟨⟨h1, h2⟩, h3⟩
      have h2' : U X = v.1 := h2
      obtain ⟨hY, hUY⟩ := hloc X h1 Y fun i k hk =>
        (hXY i k (by rw [← h2']; exact hk)).symm
      refine ⟨⟨hY, ?_⟩, ?_⟩
      · change U Y = v.1
        rw [hUY, h2']
      · change U Y ∈ S
        rw [hUY]
        exact h3
    rw [e, fresh_indep μ v.1 _ B ((hG.inter (hU (measurableSet_singleton _))).inter (hU hS)) hB
      hloc', (cut_preserving μ v.1).measure_preimage hB.nullMeasurableSet]
  rw [split _ ((hU hS).inter (hcut hB)), split _ (hU hS), tsum_congr each,
    ENNReal.tsum_mul_right]

end ArwHighDim
