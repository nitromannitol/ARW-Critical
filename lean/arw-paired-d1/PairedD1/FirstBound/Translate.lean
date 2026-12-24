import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open MeasureTheory ProbabilityTheory ArwStacks

namespace ArwHyper

/-- A product of one law over the integers is preserved by the shift of the index. -/
lemma P1_Translate_shift {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (u : ℤ) :
    MeasurePreserving (fun (f : ℤ → X) (s : ℤ) => f (s + u))
      (Measure.infinitePi fun _ : ℤ => ν) (Measure.infinitePi fun _ : ℤ => ν) := by
  have hm : Measurable (fun (f : ℤ → X) (s : ℤ) => f (s + u)) :=
    Measurable.of_eval fun s => measurable_pi_apply (s + u)
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hpre : (fun (f : ℤ → X) (s : ℤ) => f (s + u)) ⁻¹' Set.pi s t
      = Set.pi (s.map (Equiv.addRight u).toEmbedding) (fun j => t (j - u)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_map, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      simpa using h i hi
    · intro h i hi
      simpa using h (i + u) ⟨i, hi, rfl⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre,
    Measure.infinitePi_pi _ (fun j _ => ht (j - u)), Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => by simp

lemma P1_Translate_restr (ω : LineEnv) (u : ℤ) (m : ℕ) :
    restr 0 m (moveSites u ω) = restr u m ω := by
  have h : ∀ i : Fin m, (0 : ℤ) + 1 + (i.1 : ℤ) + u = u + 1 + (i.1 : ℤ) := fun i => by ring
  unfold restr moveSites
  simp only [h]

lemma P1_Translate_src (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    srcAt (fun s => h (s + u)) 0 m a c = srcAt h u m a c := by
  funext i
  have e : (0 : ℤ) + 1 + (i.1 : ℤ) + u = u + 1 + (i.1 : ℤ) := by ring
  simp only [srcAt, e]

lemma P1_Translate_out (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    outS h ω u m a c = outS (fun s => h (s + u)) (moveSites u ω) 0 m a c := by
  have hy : ysolS (fun s => h (s + u)) (moveSites u ω) 0 m a c = ysolS h ω u m a c := by
    unfold ysolS
    rw [P1_Translate_restr, P1_Translate_src]
  have e1 : (0 : ℤ) + 1 + u = u + 1 := by ring
  have e2 : (0 : ℤ) + (m : ℤ) + u = u + (m : ℤ) := by ring
  unfold outS
  rw [hy]
  simp only [moveSites, e1, e2]

theorem P1_Translate_holds (𝓜 : Set Model) : P1_Translate 𝓜 := by
  refine ⟨fun lam _ u => ?_, fun h ω u m a c => P1_Translate_out h ω u m a c⟩
  unfold lawLeft
  exact (P1_Translate_shift _ u).prod (P1_Translate_shift _ u)

end ArwHyper
