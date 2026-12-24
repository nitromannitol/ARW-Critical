/-
The steps of the two children of the vertex being processed are independent of what has been
read, so a new vertex is a repeat with small conditional probability (line 159).
-/
import LongRange.Seed.RepeatState
import LongRange.Tree.TreeMarkPiece

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Reps

open Coinc

variable {d : ℕ} (h H : ℕ)

variable (ν : Measure (Mark d)) [IsProbabilityMeasure ν] (π : Measure (Site d))
  [IsProbabilityMeasure π] (hν : ∀ z, ν {m | m.2.2 = z} = π {z})

include hν

omit [IsProbabilityMeasure π] in
/-- The steps at two unread addresses are independent of an event which does not read them. -/
lemma two_steps (c c' : List (Fin 2)) (hcc : c ≠ c') (A : Set (List (Fin 2) → Mark d))
    (hA : MeasurableSet A) (hinv : ∀ ω m, Function.update ω c m ∈ A ↔ ω ∈ A)
    (hinv' : ∀ ω m, Function.update ω c' m ∈ A ↔ ω ∈ A) (g : Site d → Site d → ℝ≥0∞) :
    ∫⁻ ω in A, g (ω c).2.2 (ω c').2.2 ∂Measure.infinitePi (fun _ : List (Fin 2) => ν)
      = Measure.infinitePi (fun _ : List (Fin 2) => ν) A * ∫⁻ y, ∫⁻ z, g y z ∂π ∂π := by
  set μ := Measure.infinitePi (fun _ : List (Fin 2) => ν) with hμ
  have hstep : ∀ b : List (Fin 2), Measurable fun ω : List (Fin 2) → Mark d => (ω b).2.2 :=
    fun b => measurable_snd.comp (measurable_snd.comp (measurable_pi_apply b))
  have hφ := (hstep c).prodMk (hstep c')
  have e : (μ.restrict A).map (fun ω => ((ω c).2.2, (ω c').2.2)) = μ A • π.prod π := by
    refine Measure.ext_of_singleton fun q => ?_
    obtain ⟨y, z⟩ := q
    rw [Measure.map_apply hφ (measurableSet_singleton _), Measure.restrict_apply
      (hφ (measurableSet_singleton _)), Measure.smul_apply, smul_eq_mul,
      ← Set.singleton_prod_singleton, Measure.prod_prod]
    have hs : (fun ω : List (Fin 2) → Mark d => ((ω c).2.2, (ω c').2.2)) ⁻¹' ({y} ×ˢ {z}) ∩ A
        = (A ∩ {ω | (ω c).2.2 = y}) ∩ {ω | (ω c').2.2 = z} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun q => ⟨⟨q.2, q.1.1⟩, q.1.2⟩, fun q => ⟨⟨q.1.2, q.2⟩, q.1.1⟩⟩
    have hAy : MeasurableSet (A ∩ {ω | (ω c).2.2 = y}) :=
      hA.inter (hstep c (measurableSet_singleton y))
    have hinvy : ∀ ω m, Function.update ω c' m ∈ A ∩ {ω | (ω c).2.2 = y}
        ↔ ω ∈ A ∩ {ω | (ω c).2.2 = y} := by
      intro ω m
      refine and_congr (hinv' ω m) ?_
      change (Function.update ω c' m c).2.2 = y ↔ (ω c).2.2 = y
      rw [Function.update_of_ne hcc]
    rw [hs, hμ, one_step ν (fun z => π {z}) hν c' _ hAy hinvy,
      one_step ν (fun z => π {z}) hν c A hA hinv, mul_assoc]
  rw [← lintegral_map (measurable_of_countable fun q : Site d × Site d => g q.1 q.2) hφ, e,
    lintegral_smul_measure, smul_eq_mul,
    lintegral_prod _ (measurable_of_countable _).aemeasurable]

variable (p : ℝ≥0∞) (hp : ∀ F : Finset (Site d), F.card ≤ 2 ^ (h + 1) → π F ≤ p)

include hp

omit hν [IsProbabilityMeasure ν] in
/-- A new vertex is a repeat with probability at most `p`. -/
lemma rep_le (c : List (Fin 2)) (x : Site d) (l : List (Entry d)) (hl : (l.map Prod.fst).Nodup)
    (hlen : ∀ v ∈ l, v.1.length ≤ c.length) :
    ∫⁻ y, 2 ^ (open Classical in if Rep h (c, x + y) l then 1 else 0 : ℕ) ∂π ≤ 1 + p := by
  classical
  set A := c.take (c.length - h) with hA
  set l' := l.filter fun v => decide (A <+: v.1) with hl'
  set F := (l'.map fun v => v.2 - x).toFinset with hF
  have hsub : (l'.map Prod.fst) ⊆ (words h).toList.map (A ++ ·) := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
    rw [hl', List.mem_filter, decide_eq_true_eq] at hv
    obtain ⟨hv, u, hu⟩ := hv
    refine List.mem_map.2 ⟨u, Finset.mem_toList.2 (mem_words.2 ?_), hu⟩
    have h1 := hlen v hv
    rw [← hu, List.length_append, hA, List.length_take] at h1
    omega
  have hcard : F.card ≤ 2 ^ (h + 1) := by
    have hnd : (l'.map Prod.fst).Nodup := hl.sublist (List.filter_sublist.map _)
    have h1 := (List.subperm_of_subset hnd hsub).length_le
    rw [List.length_map, List.length_map, Finset.length_toList] at h1
    exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact h1.trans (card_words h))
  have hpt : ∀ y, (2 : ℝ≥0∞) ^ (if Rep h (c, x + y) l then 1 else 0 : ℕ)
      ≤ 1 + (F : Set (Site d)).indicator 1 y := by
    intro y
    split_ifs with hr
    · obtain ⟨v, hv, e, hpre⟩ := hr
      have : y ∈ (F : Set (Site d)) := by
        rw [hF, List.coe_toFinset]
        refine List.mem_map.2 ⟨v, List.mem_filter.2 ⟨hv, decide_eq_true hpre⟩, ?_⟩
        simp [e]
      rw [Set.indicator_of_mem this]
      norm_num
    · simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_indicator_one F.measurableSet,
    lintegral_const, measure_univ, mul_one]
  gcongr
  exact hp F hcard

end Reps
end StageB
end ArwLongrange
