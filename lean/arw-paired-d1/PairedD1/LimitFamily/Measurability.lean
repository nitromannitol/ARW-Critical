/-
Measurability of the responses, the shift of origin and the phase that goes with it
(lines 393-398, used at line 736).
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import ArwStacks.AllMeasurable

open MeasureTheory ProbabilityTheory ArwStacks

namespace ArwHyper

namespace L1bAux

lemma measurable_restr (u : ℤ) (m : ℕ) : Measurable (restr u m) := by
  refine Measurable.prodMk ?_ ?_ <;> refine measurable_pi_iff.2 fun i => ?_
  · exact (measurable_pi_apply (u + 1 + (i.1 : ℤ))).comp measurable_fst
  · exact (measurable_pi_apply (u + 1 + (i.1 : ℤ))).comp measurable_snd

lemma measurable_ysol (u : ℤ) (m : ℕ) (t : Fin m → ℤ) :
    Measurable fun ω : LineEnv => (lineZ m).ysol (restr u m ω) t := by
  have hz : Measurable fun ω : LineEnv => (lineZ m).zsol (restr u m ω) t :=
    (AllMeas.measurable_zsol (lineZ m) t).comp (measurable_restr u m)
  have hd : Measurable fun p : LineEnv × (Fin m → ℤ) => dep (restr u m p.1).2 p.2 :=
    measurable_from_prod_countable_left fun z =>
      (AllMeas.measurable_dep (A := fun _ : Fin m => Bool) z).comp (measurable_restr u m)
  exact hd.comp (measurable_id.prodMk hz)

lemma measurable_sol (lam : Model) (θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    Measurable fun ω => sol lam θ ω u m a c := by
  unfold sol
  exact measurable_ysol u m (fun i => balanced lam.rho θ (u + 1 + i.1)
    + (if i.1 = 0 then a else 0) + (if i.1 + 1 = m then c else 0))

lemma measurable_exit (x : ℤ) (b : Bool) (y : LineEnv → ℤ) (hy : Measurable y) :
    Measurable fun ω : LineEnv => count (ω.1 x) {b} (y ω) := by
  have hl : ∀ l : ℤ, Measurable fun ω : LineEnv => count (ω.1 x) {b} l := fun l =>
    AllMeas.measurable_count (α := LineEnv) (β := Bool) (fun ω => ω.1 x)
      (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_fst))
      {b} (measurableSet_singleton b) l
  have h : Measurable fun p : LineEnv × ℤ => count (p.1.1 x) {b} p.2 :=
    measurable_from_prod_countable_left (f := fun p : LineEnv × ℤ => count (p.1.1 x) {b} p.2) hl
  exact h.comp (f := fun ω => (ω, y ω)) (measurable_id.prodMk hy)

lemma measurable_resp (lam : Model) (θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    Measurable fun ω => resp lam θ ω u m a c := by
  unfold resp
  by_cases h : 0 < m
  · simp only [dite_eq_left h]
    have hcast : Measurable fun z : ℤ => (z : ℝ) := measurable_of_countable _
    have hsub : ∀ d : ℤ, Measurable fun z : ℤ => d - z := fun d => measurable_of_countable _
    refine Measurable.prodMk (hcast.comp ((hsub a).comp ?_)) (hcast.comp ((hsub c).comp ?_))
    · exact measurable_exit _ _ _ ((measurable_pi_apply _).comp (measurable_sol lam θ u m a c))
    · exact measurable_exit _ _ _ ((measurable_pi_apply _).comp (measurable_sol lam θ u m a c))
  · simp only [dite_eq_right h]
    exact measurable_const

/-- A product of one law over `ℤ` does not see a translation. -/
lemma shift_preserving {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (u : ℤ) : MeasurePreserving (fun (x : ℤ → X) i => x (i + u))
      (Measure.infinitePi fun _ => μ) (Measure.infinitePi fun _ => μ) := by
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ => μ) (Equiv.addRight (-u))
  have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ => X) (Equiv.addRight (-u)))
      = fun (x : ℤ → X) i => x (i + u) := by
    funext x i
    obtain ⟨j, rfl⟩ := (Equiv.addRight (-u)).surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp
  rw [e] at h
  exact ⟨measurable_pi_iff.2 fun i => measurable_pi_apply _, h⟩

lemma trans_preserving (lam : Model) (u : ℤ) :
    MeasurePreserving (trans u) (lawLeft lam) (lawLeft lam) := by
  have := lam.prob
  have h1 := shift_preserving
    (Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure) u
  have h2 := shift_preserving
    lam.bits u
  exact h1.prod h2

lemma restr_trans (u : ℤ) (m : ℕ) (ω : LineEnv) : restr 0 m (trans u ω) = restr u m ω := by
  refine Prod.ext ?_ ?_ <;> funext i <;>
    · simp only [restr, trans]
      rw [show (0 : ℤ) + 1 + (i.1 : ℤ) + u = u + 1 + i.1 by ring]

lemma balanced_shift (ρ θ : ℝ) (u i : ℤ) :
    balanced ρ (θ + u * ρ) (0 + 1 + i) = balanced ρ θ (u + 1 + i) := by
  unfold balanced
  congr 2 <;> push_cast <;> ring

lemma resp_shift (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    resp lam θ ω u m a c = resp lam (θ + u * lam.rho) (trans u ω) 0 m a c := by
  unfold resp
  by_cases h : 0 < m
  · have hs : sol lam (θ + u * lam.rho) (trans u ω) 0 m a c = sol lam θ ω u m a c := by
      unfold sol
      rw [restr_trans]
      congr 1
      funext i
      rw [balanced_shift]
    have h1 : (trans u ω).1 (0 + 1) = ω.1 (u + 1) := by
      change ω.1 (0 + 1 + u) = _
      rw [show (0 : ℤ) + 1 + u = u + 1 by ring]
    have h2 : (trans u ω).1 (0 + m) = ω.1 (u + m) := by
      change ω.1 (0 + (m : ℤ) + u) = _
      rw [show (0 : ℤ) + m + u = u + m by ring]
    simp only [dite_eq_left h, hs, h1, h2]
  · simp only [dite_eq_right h]

end L1bAux

open L1bAux in
theorem L1b_holds (𝓜 : Set Model) : L1b 𝓜 := fun _ lam _ =>
  ⟨fun θ u m a c => measurable_resp lam θ u m a c, fun u => trans_preserving lam u,
    fun θ ω u m a c => resp_shift lam θ ω u m a c⟩

end ArwHyper
