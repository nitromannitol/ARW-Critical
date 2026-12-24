/-
The data which the exploration reads: its event is measurable, and its law under the marks of the
places.
-/
import LongRange.Seed.ActualEnds
import LongRange.Seed.ActualTree
import LongRange.Seed.ExploreMeasurable
import LongRange.LevelOne

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal
open ArwLongrange.Forest
open ArwLongrange.Short.LevelOne (infinitePi_sum)
open ArwLongrange.Short.MarkLaws (coin_prob sOf_nonneg sOf_lt_one)

namespace ArwLongrange.StageB.Actual

variable {d : ℕ} {lam α r : ℝ}

/-- What the exploration reads of the sleepers, the directions and the sleep bits. -/
abbrev Data (d : ℕ) := (Site d → Bool) × (Site d → (ℕ → Site d) × (ℕ → Bool))

def data (ξ : Place d → Mark d) : Data d :=
  (aOf ξ, fun x => (fun j => (ξ (.inr (x, .inr j))).2.2, bOf ξ x))

def dataRun (δ : Data d) (m : ℕ) : State d :=
  run δ.1 (fun x => (δ.2 x).2) (fun x j i => (δ.2 x).1 (j + i)) m

def event (n n' : ℕ) : Set (Data d) :=
  {δ | (∃ m, n + 1 ≤ size (dataRun δ m)) ∧ ∃ m, n' ≤ (sites (dataRun δ m)).card}

noncomputable def dataLaw (d : ℕ) (lam α r : ℝ) : Measure (Data d) :=
  (Measure.infinitePi fun _ : Site d => coin r).prod (Measure.infinitePi fun _ : Site d =>
    (Measure.infinitePi fun _ : ℕ => stepLaw d α).prod
      (Measure.infinitePi fun _ : ℕ => coin (sOf lam)))

/-! ## The event is measurable -/

lemma measurableSet_event (n n' : ℕ) : MeasurableSet (event (d := d) n n') := by
  let sec : Data d → Place d → Mark d := fun δ => Sum.elim (fun x => (δ.1 x, false, 0))
    fun p => Sum.elim (fun k => (false, (δ.2 p.1).2 k, 0))
      (fun j => (false, false, (δ.2 p.1).1 j)) p.2
  have hsec : Measurable sec := by
    refine measurable_pi_iff.2 ?_
    rintro (x | ⟨x, k | j⟩) <;> simp only [sec, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hg : Measurable fun δ => marks (readOut plan (sec δ, fun _ => default)) := by
    have h := (AdaptRead.measurable_readOut (plan (d := d)) once).comp
      (hsec.prodMk (measurable_const (a := fun _ : Addr => (default : Mark d))))
    refine measurable_pi_iff.2 fun w => ?_
    exact ((measurable_pi_apply (w, (0 : Fin 3))).comp h).fst.prodMk
      (((measurable_pi_apply (w, (1 : Fin 3))).comp h).snd.fst.prodMk
        ((measurable_pi_apply (w, (2 : Fin 3))).comp h).snd.snd)
  have hz := measurable_rootZero.comp hg
  have e : event (d := d) n n'
      = (⋃ m, (fun δ => rootZero (marks (readOut plan (sec δ, fun _ => default)))) ⁻¹'
          {ω | n + 1 ≤ sizeAfter Set.univ m m ω})
        ∩ ⋃ m, (fun δ => rootZero (marks (readOut plan (sec δ, fun _ => default)))) ⁻¹'
          {ω | n' ≤ sitesAfter Set.univ m m ω} := by
    ext δ
    have h : ∀ m, after Set.univ m m (rootZero (marks (readOut plan (sec δ, fun _ => default))))
        = (dataRun δ m).1 := fun m => read_tree (sec δ) _ m
    simp only [event, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
    refine and_congr (exists_congr fun m => ?_) (exists_congr fun m => ?_)
    · change _ ↔ n + 1 ≤ sizeAfter Set.univ m m _
      rw [sizeAfter, h]
      rfl
    · change _ ↔ n' ≤ sitesAfter Set.univ m m _
      rw [sitesAfter, h]
      rfl
  rw [e]
  refine .inter (.iUnion fun m => hz ?_) (.iUnion fun m => hz ?_)
  · exact measurable_after (K := Set.univ) (h := m) m (fun s => s.1.length + s.2.length)
      (MeasurableSet.of_discrete (s := Set.Ici (n + 1)))
  · exact measurable_after (K := Set.univ) (h := m) m
      (fun s => (s.1.map Visit.pos ++ s.2.map Prod.snd).toFinset.card)
      (MeasurableSet.of_discrete (s := Set.Ici n'))

/-! ## The two laws of the data -/

lemma data_law (hr : r ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam)
    [IsProbabilityMeasure (stepLaw d α)] :
    (Measure.infinitePi fun _ : Place d =>
      (coin r).prod ((coin (sOf lam)).prod (stepLaw d α))).map data = dataLaw d lam α r := by
  have := coin_prob hr.1 hr.2
  have := coin_prob (sOf_nonneg hlam) (sOf_lt_one hlam).le
  set μ : Measure (Mark d) := (coin r).prod ((coin (sOf lam)).prod (stepLaw d α)) with hμ
  have m1 : μ.map Prod.fst = coin r := measurePreserving_fst.map_eq
  have m2 : μ.map (fun m => m.2.1) = coin (sOf lam) :=
    (measurePreserving_fst.comp measurePreserving_snd).map_eq
  have m3 : μ.map (fun m => m.2.2) = stepLaw d α :=
    (measurePreserving_snd.comp measurePreserving_snd).map_eq
  set H : (ℕ ⊕ ℕ → Mark d) → (ℕ → Site d) × (ℕ → Bool) :=
    fun u => (fun j => (u (.inr j)).2.2, fun k => (u (.inl k)).2.1) with hH
  have hHm : Measurable H := by rw [hH]; fun_prop
  have lawH : (Measure.infinitePi fun _ : ℕ ⊕ ℕ => μ).map H
      = (Measure.infinitePi fun _ : ℕ => stepLaw d α).prod
        (Measure.infinitePi fun _ : ℕ => coin (sOf lam)) := by
    have h1 : Measurable fun (u : ℕ → Mark d) k => (u k).2.1 := by fun_prop
    have h2 : Measurable fun (u : ℕ → Mark d) k => (u k).2.2 := by fun_prop
    rw [← infinitePi_sum (fun _ : ℕ ⊕ ℕ => μ), Measure.map_map hHm (MeasurableEquiv.measurable _)]
    change ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ)).map
      (Prod.swap ∘ Prod.map (fun u k => (u k).2.1) (fun u k => (u k).2.2)) = _
    rw [← Measure.map_map measurable_swap (h1.prodMap h2), ← Measure.map_prod_map _ _ h1 h2,
      Measure.infinitePi_map_pi _ (f := fun _ (m : Mark d) => m.2.1) (fun _ => by fun_prop),
      Measure.infinitePi_map_pi _ (f := fun _ (m : Mark d) => m.2.2) (fun _ => by fun_prop),
      Measure.prod_swap]
    simp only [m2, m3]
  have hF : Measurable fun (f : Site d → Mark d) x => (f x).1 := by fun_prop
  have hc := (MeasurableEquiv.curry (Site d) (ℕ ⊕ ℕ) (Mark d)).measurable
  have hG : Measurable fun (g : Site d × (ℕ ⊕ ℕ) → Mark d) x => H fun y => g (x, y) := by
    refine measurable_pi_iff.2 fun x => ?_
    have h : Measurable fun (g : Site d × (ℕ ⊕ ℕ) → Mark d) y => g (x, y) :=
      measurable_pi_iff.2 fun y => measurable_pi_apply (x, y)
    exact hHm.comp h
  have hdata : Measurable (data (d := d)) := by unfold data aOf bOf; fun_prop
  have lawG : (Measure.infinitePi fun _ : Site d × (ℕ ⊕ ℕ) => μ).map
        (fun g x => H fun y => g (x, y))
      = Measure.infinitePi fun _ : Site d => (Measure.infinitePi fun _ : ℕ => stepLaw d α).prod
        (Measure.infinitePi fun _ : ℕ => coin (sOf lam)) := by
    have hH' : Measurable fun (h : Site d → ℕ ⊕ ℕ → Mark d) x => H (h x) :=
      measurable_pi_iff.2 fun x => hHm.comp (measurable_pi_apply x)
    change (Measure.infinitePi fun _ : Site d × (ℕ ⊕ ℕ) => μ).map
      ((fun h x => H (h x)) ∘ MeasurableEquiv.curry (Site d) (ℕ ⊕ ℕ) (Mark d)) = _
    rw [← Measure.map_map hH' hc, Measure.infinitePi_map_curry (fun _ _ => μ),
      Measure.infinitePi_map_pi _ (f := fun _ => H) (fun _ => hHm)]
    simp only [lawH]
  rw [← infinitePi_sum (fun _ : Place d => μ), Measure.map_map hdata (MeasurableEquiv.measurable _)]
  change ((Measure.infinitePi fun _ : Site d => μ).prod
      (Measure.infinitePi fun _ : Site d × (ℕ ⊕ ℕ) => μ)).map
    (Prod.map (fun f x => (f x).1) (fun g x => H fun y => g (x, y))) = _
  rw [← Measure.map_prod_map _ _ hF hG,
    Measure.infinitePi_map_pi _ (f := fun _ => Prod.fst) (fun _ => measurable_fst), lawG, dataLaw]
  simp only [m1]

end ArwLongrange.StageB.Actual
