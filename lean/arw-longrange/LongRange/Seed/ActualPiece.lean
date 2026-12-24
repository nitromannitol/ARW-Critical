/-
The law of `J` and `R` is the law read off the tree with independent marks (line 93 of the text).
-/
import LongRange.Seed.ActualLaws
import LongRange.Seed.LaplaceCut
import LongRange.Model.GapLawPiece
import LongRange.WalkMassPiece

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal
open ArwLongrange.Forest
open ArwLongrange.Short.LevelOne (infinitePi_sum)
open ArwLongrange.Short.MarkLaws (coin_prob sOf_nonneg sOf_lt_one)

namespace ArwLongrange.StageB.Actual

variable {d : ℕ} {lam α r : ℝ}

/-- The law of the gap representation of the stacks, with the sleepers. -/
lemma ins_law (hr : r ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam)
    [IsProbabilityMeasure (stepLaw d α)] (n n' : ℕ) :
    law d lam α r {η | (n : ℕ∞) ≤ J η ∧ (n' : ℕ∞) ≤ R η} = dataLaw d lam α r (event n n') := by
  have := coin_prob hr.1 hr.2
  have := coin_prob (sOf_nonneg hlam) (sOf_lt_one hlam).le
  have := coin_prob (zero_le_one' ℝ) le_rfl
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hae, hmap, -⟩ := GapLawPiece_holds (Site d) (stepLaw d α) lam 1 hlam hone
  have : IsProbabilityMeasure (sleepLaw (stepLaw d α) lam) := Gap.prob_sleep hlam
  have : IsProbabilityMeasure (instrLawP d lam α) := Gap.prob_sleep (P := stepLaw d α) hlam
  set S : Measure (ℕ → Step d) := Measure.infinitePi fun _ => sleepLaw (stepLaw d α) lam with hS
  set gd : (ℕ → Step d) → (ℕ → Site d) × (ℕ → Bool) := fun a => (gapDir a, gapBit a) with hgd
  set read : (ℕ → Step d) × (ℕ → Bool) → (ℕ → Site d) × (ℕ → Bool) × (ℕ → Bool) :=
    fun q => (gapDir q.1, gapBit q.1, gapKeep q.1 q.2) with hread
  have hrm : Measurable read := by
    have e : read = Prod.map id Gap.unz ∘ Gap.unz ∘ (fun z k => Gap.out z k)
        ∘ fun w i => (w.1 i, w.2 i) := rfl
    rw [e]
    exact (measurable_id.prodMap Gap.measurable_unz).comp
      (Gap.measurable_unz.comp (Gap.measurable_out.comp (by fun_prop)))
  have hh : Measurable fun t : (ℕ → Site d) × (ℕ → Bool) × (ℕ → Bool) => (t.1, t.2.1) := by
    fun_prop
  have hgm : Measurable gd := hh.comp (hrm.comp (measurable_id.prodMk
    (measurable_const (a := fun _ : ℕ => false))))
  have lawgd : S.map gd = (Measure.infinitePi fun _ : ℕ => stepLaw d α).prod
      (Measure.infinitePi fun _ : ℕ => coin (sOf lam)) := by
    have h1 : (S.prod (Measure.infinitePi fun _ : ℕ => coin 1)).map Prod.fst = S :=
      measurePreserving_fst.map_eq
    conv_lhs => rw [← h1, Measure.map_map hgm measurable_fst]
    change (S.prod (Measure.infinitePi fun _ : ℕ => coin 1)).map
      ((fun t => (t.1, t.2.1)) ∘ read) = _
    have h2 : Measurable fun t : (ℕ → Bool) × (ℕ → Bool) => t.1 := measurable_fst
    rw [← Measure.map_map hh hrm, hmap]
    change ((Measure.infinitePi fun _ : ℕ => stepLaw d α).prod
      ((Measure.infinitePi fun _ : ℕ => coin (sOf lam)).prod
        (Measure.infinitePi fun _ : ℕ => coin 1))).map (Prod.map id Prod.fst) = _
    rw [← Measure.map_prod_map _ _ measurable_id h2, Measure.map_id,
      measurePreserving_fst.map_eq]
  set T : Env d → Data d := Prod.map id fun F x => gd (F x) with hT
  have hT2 : Measurable fun (F : Site d → ℕ → Step d) x => gd (F x) :=
    measurable_pi_iff.2 fun x => hgm.comp (measurable_pi_apply x)
  have hTm : Measurable T := measurable_id.prodMap hT2
  have lawT : (law d lam α r).map T = dataLaw d lam α r := by
    change ((Measure.infinitePi fun _ : Site d => coin r).prod
      (Measure.infinitePi fun _ : Site d => S)).map T = _
    rw [hT, ← Measure.map_prod_map _ _ measurable_id hT2, Measure.map_id,
      Measure.infinitePi_map_pi _ (f := fun _ => gd) (fun _ => hgm), dataLaw]
    simp only [lawgd]
  have jumps : ∀ᵐ η ∂law d lam α r, ∀ x, {j | η.2 x j ≠ none}.Infinite := by
    have h1 : ∀ᵐ a ∂S, {j | a j ≠ none}.Infinite := by
      filter_upwards [Measure.ae_ae_of_ae_prod hae] with a ha
      obtain ⟨_, h⟩ := ha.exists
      exact h
    refine ae_all_iff.2 fun x => ?_
    have h2 : MeasurePreserving (fun η : Env d => η.2 x) (law d lam α r) S :=
      (measurePreserving_eval_infinitePi (fun _ : Site d => S) x).comp measurePreserving_snd
    exact h2.quasiMeasurePreserving.ae h1
  rw [← lawT, Measure.map_apply hTm (measurableSet_event n n')]
  refine measure_congr ?_
  filter_upwards [jumps] with η h
  exact propext (ends η.1 η.2 h n n')

/-- The same event under the independent marks of the tree. -/
lemma mark_law (hr : r ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam)
    [IsProbabilityMeasure (stepLaw d α)] (n n' : ℕ) :
    markLaw d lam α r {ω | (∃ m, n + 1 ≤ sizeAfter Set.univ m m (rootZero ω)) ∧
        ∃ m, n' ≤ sitesAfter Set.univ m m (rootZero ω)} = dataLaw d lam α r (event n n') := by
  have := coin_prob hr.1 hr.2
  have := coin_prob (sOf_nonneg hlam) (sOf_lt_one hlam).le
  set μ : Measure (Mark d) := (coin r).prod ((coin (sOf lam)).prod (stepLaw d α)) with hμ
  set k : (Fin 3 → Mark d) → Mark d := fun u => ((u 0).1, (u 1).2.1, (u 2).2.2) with hk
  have m1 : μ.map Prod.fst = coin r := measurePreserving_fst.map_eq
  have m2 : μ.map (fun m => m.2.1) = coin (sOf lam) :=
    (measurePreserving_fst.comp measurePreserving_snd).map_eq
  have m3 : μ.map (fun m => m.2.2) = stepLaw d α :=
    (measurePreserving_snd.comp measurePreserving_snd).map_eq
  have lawk : (Measure.infinitePi fun _ : Fin 3 => μ).map k = μ := by
    refine Measure.ext_of_singleton fun m => ?_
    have e : k ⁻¹' {m} = Set.univ.pi ![Prod.fst ⁻¹' {m.1}, (fun u => u.2.1) ⁻¹' {m.2.1},
        (fun u => u.2.2) ⁻¹' {m.2.2}] := by
      ext u
      simp [hk, Fin.forall_fin_succ, Prod.ext_iff]
    have em : ({m} : Set (Mark d)) = {m.1} ×ˢ ({m.2.1} ×ˢ {m.2.2}) := by
      rw [Set.singleton_prod_singleton, Set.singleton_prod_singleton]
    rw [Measure.map_apply .of_discrete (measurableSet_singleton m), Measure.infinitePi_eq_pi, e,
      Measure.pi_pi, Fin.prod_univ_three]
    change μ (Prod.fst ⁻¹' {m.1}) * μ ((fun u => u.2.1) ⁻¹' {m.2.1})
      * μ ((fun u => u.2.2) ⁻¹' {m.2.2}) = μ {m}
    rw [← Measure.map_apply .of_discrete (measurableSet_singleton _),
      ← Measure.map_apply .of_discrete (measurableSet_singleton _),
      ← Measure.map_apply .of_discrete (measurableSet_singleton _), m1, m2, m3, em, hμ,
      Measure.prod_prod, Measure.prod_prod, mul_assoc]
  set P1 : Measure (Place d → Mark d) := Measure.infinitePi fun _ => μ with hP1
  set P2 : Measure (Addr → Mark d) := Measure.infinitePi fun _ => μ with hP2
  have hro := AdaptRead.measurable_readOut (plan (d := d)) once
  have hmk : Measurable (marks (d := d)) := by
    refine measurable_pi_iff.2 fun w => ?_
    unfold marks
    fun_prop
  have lawmarks : (P1.prod P2).map (marks ∘ readOut plan) = markLaw d lam α r := by
    have hc := (MeasurableEquiv.curry (List (Fin 2)) (Fin 3) (Mark d)).measurable
    have hk' : Measurable fun (h : List (Fin 2) → Fin 3 → Mark d) w => k (h w) :=
      measurable_pi_iff.2 fun w =>
        (Measurable.of_discrete (f := k)).comp (measurable_pi_apply w)
    have hA : (P1.prod P2).map (readOut plan) = Measure.infinitePi fun _ : Addr => μ :=
      AdaptReadPiece_holds (Place d) Addr (Mark d) μ plan once
    rw [← Measure.map_map hmk hro, hA]
    change (Measure.infinitePi fun _ : List (Fin 2) × Fin 3 => μ).map
      ((fun h w => k (h w)) ∘ MeasurableEquiv.curry (List (Fin 2)) (Fin 3) (Mark d)) = _
    rw [← Measure.map_map hk' hc, Measure.infinitePi_map_curry (fun _ _ => μ),
      Measure.infinitePi_map_pi _ (f := fun _ => k) (fun _ => .of_discrete)]
    simp only [lawk]
    rfl
  set M : Set (List (Fin 2) → Mark d) :=
    {ω | (∃ m, n + 1 ≤ sizeAfter Set.univ m m (rootZero ω)) ∧
      ∃ m, n' ≤ sitesAfter Set.univ m m (rootZero ω)} with hM
  have e : (marks ∘ readOut plan) ⁻¹' M = (data ⁻¹' event (d := d) n n') ×ˢ Set.univ := by
    ext ⟨ξ, ζ⟩
    have h : ∀ m, after Set.univ m m (rootZero (marks (readOut plan (ξ, ζ))))
        = (dataRun (data ξ) m).1 := fun m => read_tree ξ ζ m
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_prod, Set.mem_univ, and_true]
    refine and_congr (exists_congr fun m => ?_) (exists_congr fun m => ?_)
    · rw [sizeAfter, h]
      rfl
    · rw [sitesAfter, h]
      rfl
  have hMm : MeasurableSet M := by
    have e' : M = (⋃ m, rootZero ⁻¹' {ω | n + 1 ≤ sizeAfter Set.univ m m ω})
        ∩ ⋃ m, rootZero ⁻¹' {ω | n' ≤ sitesAfter Set.univ m m ω} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
      rfl
    rw [e']
    refine .inter (.iUnion fun m => measurable_rootZero ?_)
      (.iUnion fun m => measurable_rootZero ?_)
    · exact measurable_after (K := Set.univ) (h := m) m (fun s => s.1.length + s.2.length)
        (MeasurableSet.of_discrete (s := Set.Ici (n + 1)))
    · exact measurable_after (K := Set.univ) (h := m) m
        (fun s => (s.1.map Visit.pos ++ s.2.map Prod.snd).toFinset.card)
        (MeasurableSet.of_discrete (s := Set.Ici n'))
  have hdata : Measurable (data (d := d)) := by unfold data aOf bOf; fun_prop
  rw [← lawmarks, Measure.map_apply (hmk.comp hro) hMm, e, Measure.prod_prod, measure_univ,
    mul_one, ← Measure.map_apply hdata (measurableSet_event n n'), hP1, hμ, data_law hr hlam]

end ArwLongrange.StageB.Actual

namespace ArwLongrange.StageB

theorem ActualPiece_holds : ActualPiece := by
  intro d hd lam hlam α hα r hr n n'
  obtain ⟨-, c, C, -, -, h⟩ := WalkMassPiece_holds d hd
  obtain ⟨-, -, hx, hsum⟩ := h α hα
  have : IsProbabilityMeasure (stepLaw d α) := Short.StepLawFacts.prob _ (fun x => (hx x).1) hsum
  unfold Measure.real
  rw [Actual.ins_law hr hlam n n', Actual.mark_law hr hlam n n']

end ArwLongrange.StageB
