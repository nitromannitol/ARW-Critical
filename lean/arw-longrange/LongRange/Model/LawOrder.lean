/-
Monotonicity in the law of the moves. Two laws of one move with the same chance of a sleep, the
second giving more to every jump, are coupled so that the first move delivers no more; hence on a
finite set of sites the number of visited sites is larger under the second law. Also the images of
independent instructions and marks under an injective choice of sites.
-/
import LongRange.StageBModelPieces
import LongRange.MarkLaws

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace LawOrder

open Short.MarkLaws (infinitePi_zip)

/-! ## Product laws -/

lemma map_comp_injective {V ι A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {e : V → ι} (he : Function.Injective e) :
    (Measure.infinitePi fun _ : ι => μ).map (fun f v => f (e v))
      = Measure.infinitePi fun _ : V => μ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable fun (f : ι → A) (v : V) => f (e v) := by fun_prop
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  set t' : ι → Set A := Function.extend e t fun _ => Set.univ with ht'
  have h1 : ∀ v, t' (e v) = t v := fun v => he.extend_apply _ _ _
  have h : (fun (f : ι → A) (v : V) => f (e v)) ⁻¹' Set.pi s t = Set.pi (s.image e) t' := by
    ext f
    simp [Set.mem_pi, h1]
  rw [h, Measure.infinitePi_pi, Finset.prod_image he.injOn]
  · simp only [h1]
  · intro i hi
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hi
    rw [h1]
    exact ht v

/-- Independent instructions and marks at the sites `e v`, moved by `F v`. -/
lemma map_moves {V G A B M : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace M]
    (I : Measure A) (K : Measure B) [IsProbabilityMeasure I] [IsProbabilityMeasure K]
    {e : V → G} (he : Function.Injective e) (F : V → A × B → M) (hF : ∀ v, Measurable (F v)) :
    ((Measure.infinitePi fun _ : G => Measure.infinitePi fun _ : ℕ => I).prod
        (Measure.infinitePi fun _ : G => Measure.infinitePi fun _ : ℕ => K)).map
      (fun ω v j => F v (ω.1 (e v) j, ω.2 (e v) j))
      = Measure.infinitePi fun v : V => Measure.infinitePi fun _ : ℕ => (I.prod K).map (F v) := by
  have zipsite : ((Measure.infinitePi fun _ : G => Measure.infinitePi fun _ : ℕ => I).prod
      (Measure.infinitePi fun _ : G => Measure.infinitePi fun _ : ℕ => K)).map
        (fun p x => (p.1 x, p.2 x))
      = Measure.infinitePi fun _ : G => (Measure.infinitePi fun _ : ℕ => I).prod
          (Measure.infinitePi fun _ : ℕ => K) := infinitePi_zip _ _
  have hsite : ∀ v, ((Measure.infinitePi fun _ : ℕ => I).prod
      (Measure.infinitePi fun _ : ℕ => K)).map (fun p j => F v (p.1 j, p.2 j))
      = Measure.infinitePi fun _ : ℕ => (I.prod K).map (F v) := by
    intro v
    rw [← Measure.infinitePi_map_pi (μ := fun _ : ℕ => I.prod K) (fun _ => hF v),
      ← infinitePi_zip, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hm : ∀ v : V, Measurable fun (p : (ℕ → A) × (ℕ → B)) j => F v (p.1 j, p.2 j) :=
    fun _ => by fun_prop
  simp only [← hsite]
  rw [← Measure.infinitePi_map_pi (μ := fun _ : V => (Measure.infinitePi fun _ : ℕ => I).prod
      (Measure.infinitePi fun _ : ℕ => K)) hm,
    ← map_comp_injective _ he, ← zipsite,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-! ## The coupling of two moves -/

/-- A law on the moves as the sum of its atoms. -/
lemma atoms {V : Type} [Fintype V] (μ : Measure (Move V)) :
    μ = μ {none} • Measure.dirac none + (μ {some none} • Measure.dirac (some none)
      + ∑ z : V, μ {some (some z)} • Measure.dirac (some (some z))) := by
  conv_lhs => rw [← Measure.sum_smul_dirac μ]
  rw [Measure.sum_fintype, Fintype.sum_option, Fintype.sum_option]

/-- Two laws of one move with the same chance of a sleep, the second giving more to every jump, are
the marginals of a law under which the first move delivers no more than the second. -/
lemma couple {V : Type} [Fintype V] (μ ν : Measure (Move V)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h0 : μ {none} = ν {none})
    (h1 : ∀ z, μ {some (some z)} ≤ ν {some (some z)}) :
    ∃ π : Measure (Move V × Move V), IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧
      π.map Prod.snd = ν ∧ ∀ᵐ q ∂π, MoveLe q.1 q.2 := by
  have total : ∀ ρ : Measure (Move V), IsProbabilityMeasure ρ →
      ρ {none} + (ρ {some none} + ∑ z, ρ {some (some z)}) = 1 := by
    intro ρ _
    have := congrArg (fun m : Measure (Move V) => m Set.univ) (atoms ρ)
    simpa [measure_univ] using this.symm
  have hsink : (∑ z, (ν {some (some z)} - μ {some (some z)})) + ν {some none}
      = μ {some none} := by
    have hfin : μ {none} + ∑ z, μ {some (some z)} ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
        ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _⟩
    refine (ENNReal.add_right_inj hfin).1 ?_
    have hsum : ∑ z, μ {some (some z)} + ∑ z, (ν {some (some z)} - μ {some (some z)})
        = ∑ z, ν {some (some z)} := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => add_tsub_cancel_of_le (h1 z)
    calc μ {none} + ∑ z, μ {some (some z)}
          + (∑ z, (ν {some (some z)} - μ {some (some z)}) + ν {some none})
        = ν {none} + (ν {some none} + ∑ z, ν {some (some z)}) := by rw [← hsum, h0]; ring
      _ = μ {none} + (μ {some none} + ∑ z, μ {some (some z)}) := by
          rw [total ν inferInstance, total μ inferInstance]
      _ = μ {none} + ∑ z, μ {some (some z)} + μ {some none} := by ring
  set π : Measure (Move V × Move V) :=
    μ {none} • Measure.dirac (none, none)
      + (ν {some none} • Measure.dirac (some none, some none)
        + ∑ z : V, (μ {some (some z)} • Measure.dirac (some (some z), some (some z))
          + (ν {some (some z)} - μ {some (some z)})
              • Measure.dirac (some none, some (some z)))) with hπ
  have hmap : ∀ f : Move V × Move V → Move V, π.map f
      = μ {none} • Measure.dirac (f (none, none))
        + (ν {some none} • Measure.dirac (f (some none, some none))
          + ∑ z : V, (μ {some (some z)} • Measure.dirac (f (some (some z), some (some z)))
            + (ν {some (some z)} - μ {some (some z)})
                • Measure.dirac (f (some none, some (some z))))) := by
    intro f
    have hf : Measurable f := .of_discrete
    rw [hπ]
    simp only [← Measure.mapₗ_apply_of_measurable hf, map_add, map_sum, map_smul]
    simp only [Measure.mapₗ_apply_of_measurable hf, Measure.map_dirac' hf]
  have hsnd : π.map Prod.snd = ν := by
    rw [hmap]
    conv_rhs => rw [atoms ν]
    rw [h0]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun z _ => ?_))
    rw [← add_smul, add_tsub_cancel_of_le (h1 z)]
  have hfst : π.map Prod.fst = μ := by
    rw [hmap]
    conv_rhs => rw [atoms μ]
    dsimp only
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← hsink, add_smul]
    abel
  have hp : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have := congrArg (fun m : Measure (Move V) => m Set.univ) hfst
    simpa [Measure.map_apply (measurable_fst) .univ] using this
  refine ⟨π, hp, hfst, hsnd, ?_⟩
  rw [ae_iff, hπ]
  simp [MoveLe, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]

/-! ## Domination of the visited sites on one set of sites -/

lemma dominate (hR : RunPiece) (hC : ComparisonPiece) (hE : ExtendPiece) (hM : MonotonePiece)
    (hMeas : MeasurablePiece) {V : Type} [DecidableEq V] [Fintype V] (ρ : Measure (V → Bool))
    [IsProbabilityMeasure ρ] (β : V → ℕ) (μ ν : V → Measure (Move V))
    [∀ v, IsProbabilityMeasure (μ v)] [∀ v, IsProbabilityMeasure (ν v)]
    (h0 : ∀ v, μ v {none} = ν v {none})
    (h1 : ∀ v z, μ v {some (some z)} ≤ ν v {some (some z)}) (k : ℕ) :
    (ρ.prod (Measure.infinitePi fun v => Measure.infinitePi fun _ : ℕ => μ v))
        {q | (k : ℕ∞) ≤ (visitedSites (fun _ => 1) q.2 (initConf β q.1)).encard}
      ≤ (ρ.prod (Measure.infinitePi fun v => Measure.infinitePi fun _ : ℕ => ν v))
        {q | (k : ℕ∞) ≤ (visitedSites (fun _ => 1) q.2 (initConf β q.1)).encard} := by
  choose π hπ hfst hsnd hae using fun v => couple (μ v) (ν v) (h0 v) (h1 v)
  set Q := Measure.infinitePi fun v : V => Measure.infinitePi fun _ : ℕ => π v with hQ
  set E := {q : (V → Bool) × MStacks V |
    (k : ℕ∞) ≤ (visitedSites (fun _ => 1) q.2 (initConf β q.1)).encard} with hEdef
  have hEm : MeasurableSet E := by
    have h := (hMeas.1 V ((V → Bool) × MStacks V) (fun q => q.2) (fun q => initConf β q.1)
      (fun x j m => ?_) (fun x o => ?_) (fun _ => 1)).2 Set.univ
    · simp only [Set.inter_univ] at h
      exact h (.of_discrete (s := Set.Ici (k : ℕ∞)))
    · exact (show Measurable fun q : (V → Bool) × MStacks V => q.2 x j by fun_prop)
        (.of_discrete (s := {m}))
    · exact (show Measurable fun q : (V → Bool) × MStacks V => q.1 x by fun_prop)
        (.of_discrete (s := {b | (if β x = 0 then (if b then none else some 0)
          else some (β x + if b then 1 else 0)) = o}))
  have side : ∀ (f : Move V × Move V → Move V) (κ : V → Measure (Move V))
      [∀ v, IsProbabilityMeasure (κ v)], (∀ v, (π v).map f = κ v) →
      (ρ.prod (Measure.infinitePi fun v => Measure.infinitePi fun _ : ℕ => κ v)) E
        = (ρ.prod Q) (Prod.map id (fun m v j => f (m v j)) ⁻¹' E) := by
    intro f κ _ hf
    have hfm : Measurable f := .of_discrete
    have h2 : Q.map (fun m v j => f (m v j))
        = Measure.infinitePi fun v => Measure.infinitePi fun _ : ℕ => κ v := by
      have hrow : ∀ v, (Measure.infinitePi fun _ : ℕ => π v).map (fun r j => f (r j))
          = Measure.infinitePi fun _ : ℕ => κ v := by
        intro v
        rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => π v) fun _ => hfm]
        simp only [hf]
      have hm : ∀ _ : V, Measurable fun (r : ℕ → Move V × Move V) j => f (r j) :=
        fun _ => by fun_prop
      rw [hQ, Measure.infinitePi_map_pi (μ := fun v => Measure.infinitePi fun _ : ℕ => π v) hm]
      simp only [hrow]
    have hm2 : Measurable fun (m : V → ℕ → Move V × Move V) v j => f (m v j) := by fun_prop
    rw [← Measure.map_apply (measurable_id.prodMap hm2) hEm,
      ← Measure.map_prod_map _ _ measurable_id hm2, Measure.map_id, h2]
  rw [side Prod.fst μ hfst, side Prod.snd ν hsnd]
  refine measure_mono_ae ?_
  have hall : ∀ᵐ m ∂Q, ∀ (v : V) (j : ℕ), MoveLe (m v j).1 (m v j).2 := by
    refine ae_all_iff.2 fun v => ae_all_iff.2 fun j => ?_
    have hmp : MeasurePreserving (fun m : V → ℕ → Move V × Move V => m v j) Q (π v) :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => π v) j).comp
        (measurePreserving_eval_infinitePi (fun w : V => Measure.infinitePi fun _ : ℕ => π w) v)
    exact hmp.quasiMeasurePreserving.ae (hae v)
  have hall' : ∀ᵐ q ∂(ρ.prod Q), ∀ (v : V) (j : ℕ), MoveLe (q.2 v j).1 (q.2 v j).2 :=
    Measure.quasiMeasurePreserving_snd.ae hall
  filter_upwards [hall'] with q hq
  intro (hk : (k : ℕ∞) ≤ _)
  refine hk.trans (Set.encard_le_encard ?_)
  exact ((hM hR hC hE V).1 (fun _ => 1) (fun _ => 1) _ _ (initConf β q.1) (initConf β q.1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun x j => hq x j) (fun _ => le_rfl)).2

end LawOrder
end ArwLongrange
