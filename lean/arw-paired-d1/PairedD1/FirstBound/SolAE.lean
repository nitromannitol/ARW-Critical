import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.Common.LeastExistence

/-
Lines 308-318: the least solutions exist for every source, almost surely under `P^L` and under
`P^tree`. Under `P^tree` some arrows at index zero point right; flipping them maps the pinned
arrows to such a law and preserves the fair one.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Flip the arrow at index zero at the chosen sites. -/
def P1_SolAE.flip {m : ℕ} (q : Fin m → Prop) [DecidablePred q] (e : Fin m → ℤ → Bool) :
    Fin m → ℤ → Bool := fun i k => if k = 0 ∧ q i then !(e i k) else e i k

lemma P1_SolAE.coin_not :
    ((coin (1 / 2)).toMeasure).map (fun b : Bool => !b) = (coin (1 / 2)).toMeasure := by
  have h : ∀ b : Bool, (coin (1 / 2)) (!b) = (coin (1 / 2)) b := by
    intro b
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
    rw [LeastAE.coin_half, LeastAE.coin_half]
  refine Measure.ext_of_singleton fun b => ?_
  have e : (fun b : Bool => !b) ⁻¹' {b} = {!b} := by
    ext x; cases x <;> cases b <;> simp
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), e,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), h]

lemma P1_SolAE.measurePreserving_flip {m : ℕ} (q : Fin m → Prop) [DecidablePred q] :
    MeasurePreserving (P1_SolAE.flip q)
      (Measure.infinitePi fun _ : Fin m => LeastAE.fairSite)
      (Measure.infinitePi fun _ : Fin m => LeastAE.fairSite) := by
  let g : Fin m → ℤ → Bool → Bool := fun i k b => if k = 0 ∧ q i then !b else b
  have hg : ∀ i k, Measurable (g i k) := fun i k => measurable_of_finite _
  have hs : ∀ i, Measurable fun s : ℤ → Bool => fun k => g i k (s k) := fun i =>
    measurable_pi_iff.2 fun k => (hg i k).comp (measurable_pi_apply k)
  have e : P1_SolAE.flip q = fun (w : Fin m → ℤ → Bool) i => fun k => g i k (w i k) := by
    funext w i k
    simp only [P1_SolAE.flip, g]
  have h1 : ∀ i, LeastAE.fairSite.map (fun s : ℤ → Bool => fun k => g i k (s k))
      = LeastAE.fairSite := by
    intro i
    unfold LeastAE.fairSite
    rw [Measure.infinitePi_map_pi (f := g i) _ (hg i)]
    congr 1
    funext k
    by_cases h : k = 0 ∧ q i
    · have : g i k = fun b => !b := by funext b; simp only [g, ite_eq_left h]
      rw [this, P1_SolAE.coin_not]
    · have : g i k = id := by funext b; simp only [g, ite_eq_right h, id]
      rw [this, Measure.map_id]
  refine ⟨?_, ?_⟩
  · rw [e]
    exact measurable_pi_iff.2 fun i => (hs i).comp (measurable_pi_apply i)
  · rw [e, Measure.infinitePi_map_pi
      (f := fun (i : Fin m) (s : ℤ → Bool) k => g i k (s k)) _ hs]
    exact congrArg _ (funext h1)

lemma P1_SolAE.measurable_setArrows (n b : ℕ) : Measurable (setArrows n b) := by
  unfold setArrows
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun k => ?_)
    measurable_snd
  by_cases h : k = 0 ∧ 1 ≤ x ∧ x ≤ (n : ℤ)
  · simp only [ite_eq_left h]; exact measurable_const
  · simp only [ite_eq_right h]
    exact (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_fst)

/-- The pinned arrows at index zero all point left. -/
lemma P1_SolAE.ae_pinned (m : ℕ) :
    ∀ᵐ e ∂(Measure.infinitePi fun _ : Fin m => LeastAE.pinSite), ∀ i, e i 0 = false := by
  have h1 : ∀ᵐ s ∂LeastAE.pinSite, s 0 = false := by
    have hE : MeasurableSet LeastAE.leftAtZero :=
      measurable_pi_apply (X := fun _ : ℤ => Bool) 0 (measurableSet_singleton false)
    rw [LeastAE.pinSite_eq]
    exact Measure.ae_smul_measure (ae_restrict_mem hE) _
  refine ae_all_iff.2 fun i => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : Fin m => LeastAE.pinSite) i
    ).quasiMeasurePreserving.ae h1

/-- The stacks of an interval under one of the laws mixed in `P^tree`. -/
lemma P1_SolAE.absolutelyContinuous (𝓜 : Set Model) (lam : Model) (_hlam : lam ∈ 𝓜) (n b : ℕ) (u : ℤ) (m : ℕ) :
    ((lawLeft lam).map (setArrows n b)).map (restr u m)
      ≪ (lineZ m).law (lam.all _) := by
  classical
  have := (LeastAE.stationary_modelAll lam (Fin m)).prob
  let q : Fin m → Prop := fun i =>
    (1 ≤ u + 1 + (i.1 : ℤ) ∧ u + 1 + (i.1 : ℤ) ≤ n) ∧ (b : ℤ) < u + 1 + i.1
  let F : (Fin m → ℤ → Bool) → (Fin m → ℤ → Bool) := fun e i k =>
    if k = 0 ∧ 1 ≤ u + 1 + (i.1 : ℤ) ∧ u + 1 + (i.1 : ℤ) ≤ n then
      decide ((b : ℤ) < u + 1 + i.1) else e i k
  have hF : Measurable F := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
    by_cases h : k = 0 ∧ 1 ≤ u + 1 + (i.1 : ℤ) ∧ u + 1 + (i.1 : ℤ) ≤ n
    · simp only [F, ite_eq_left h]; exact measurable_const
    · simp only [F, ite_eq_right h]
      exact (measurable_pi_apply k).comp (measurable_pi_apply i)
  have hcomp : restr u m ∘ setArrows n b = Prod.map F id ∘ restr u m := rfl
  have hae : F =ᵐ[Measure.infinitePi fun _ : Fin m => LeastAE.pinSite] P1_SolAE.flip q := by
    filter_upwards [P1_SolAE.ae_pinned m] with e he
    funext i k
    by_cases hk : k = 0
    · subst hk
      by_cases hr : 1 ≤ u + 1 + (i.1 : ℤ) ∧ u + 1 + (i.1 : ℤ) ≤ n
      · by_cases hb : (b : ℤ) < u + 1 + i.1
        · have hq : q i := ⟨hr, hb⟩
          simp [F, P1_SolAE.flip, hr, hb, hq, he i]
        · have hq : ¬ q i := fun h => hb h.2
          simp [F, P1_SolAE.flip, hr, hb, hq, he i]
      · have hq : ¬ q i := fun h => hr h.1
        simp [F, P1_SolAE.flip, hr, hq]
    · simp [F, P1_SolAE.flip, hk]
  rw [Measure.map_map (LeastAE.measurable_restr u m) (P1_SolAE.measurable_setArrows n b), hcomp,
    ← Measure.map_map (hF.prodMap measurable_id) (LeastAE.measurable_restr u m),
    LeastAE.map_restr, ← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id,
    Measure.map_congr hae]
  refine Measure.AbsolutelyContinuous.prod ?_ .rfl
  have hfair : (lineZ m).dirLaw = Measure.infinitePi fun _ : Fin m => LeastAE.fairSite := rfl
  have h1 : (Measure.infinitePi fun _ : Fin m => LeastAE.pinSite) ≪ (lineZ m).dirLaw :=
    LeastAE.pin_absolutelyContinuous m
  rw [hfair] at h1 ⊢
  have h2 := P1_SolAE.measurePreserving_flip q
  have h3 := h1.map h2.measurable
  rwa [h2.map_eq] at h3

theorem P1_SolAE_holds (𝓜 : Set Model) : P1_SolAE 𝓜 := by
  intro hL lam hlam
  refine ⟨?_, fun n => ?_⟩
  · refine ae_all_iff.2 fun u => ae_all_iff.2 fun m => ?_
    exact (LeastAE.ae_least 𝓜) hL hlam u m
  · have key : ∀ b : ℕ, ∀ᵐ ω ∂(lawLeft lam).map (setArrows n b), SolEnv ω := by
      intro b
      refine ae_all_iff.2 fun u => ae_all_iff.2 fun m => ?_
      have h := (hL lam hlam m).1 (LeastAE.stationary_modelAll lam _) (LeastAE.transient_lineZ m)
      refine ae_of_ae_map (p := fun ω' => ∀ t : Fin m → ℤ,
        ∃ z, IsLeast {z | (lineZ m).Super ω' t z} z)
        (LeastAE.measurable_restr u m).aemeasurable ?_
      exact (P1_SolAE.absolutelyContinuous 𝓜 lam hlam n b u m).ae_le (h.mono fun ω' hω' t => (hω' t).1)
    rw [ae_iff, lawTree, Measure.smul_apply, Measure.finsetSum_apply,
      Finset.sum_eq_zero fun b _ => ae_iff.1 (key b), smul_zero]

end ArwHyper

#print axioms ArwHyper.P1_SolAE_holds
