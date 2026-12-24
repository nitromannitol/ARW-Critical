import HyperuniformD1.LimitFamily.Steps
import HyperuniformD1.LimitFamily.Basics
import HyperuniformD1.Balanced.Statements
import ArwStacks.AllMeasurable

/-! Least solutions and responses of an interval: measurability, shifts and casts. -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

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

lemma measurable_sol (lam θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    Measurable fun ω => sol lam θ ω u m a c := by
  unfold sol
  exact measurable_ysol u m (fun i => balanced (ArwDensity.rhoC 1 lam) θ (u + 1 + i.1)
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

lemma measurable_resp (lam θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) :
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

/-- The responses of the limit family are those of the system with the balanced source. -/
lemma resp_eq_respS_balanced (lam θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    resp lam θ ω u m a c = respS (balanced (rhoC 1 lam) θ) ω u m a c := by
  unfold resp respS outS
  split_ifs with hm
  · rfl
  · rfl

/-- An event on the responses of the sites after `u` is at most as likely as the same event on the
sites after `0`, at the phase that goes with the shift. -/
lemma lawLeft_resp_shift_le (sh : LineShiftStmt) (lam : ℝ) (hl : 0 < lam) (θ : ℝ) (u : ℤ) (m : ℕ)
    (P : (ℤ → ℤ → ℝ × ℝ) → Prop) :
    lawLeft lam {ω | P (resp lam θ ω u m)}
      ≤ lawLeft lam {ω | P (resp lam (θ + u * (rhoC 1 lam : ℝ)) ω 0 m)} := by
  obtain ⟨-, mp, eq⟩ := sh lam hl
  have e : {ω | P (resp lam θ ω u m)}
      = trans u ⁻¹' {ω | P (resp lam (θ + u * (rhoC 1 lam : ℝ)) ω 0 m)} := by
    ext ω
    have : resp lam θ ω u m = resp lam (θ + u * (rhoC 1 lam : ℝ)) (trans u ω) 0 m := by
      funext a c
      exact eq θ ω u m a c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, this]
  rw [e]
  exact (Measure.le_map_apply (mp u).measurable.aemeasurable _).trans_eq (by rw [(mp u).map_eq])

theorem respI_cast (lam θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    ((respI lam θ ω u m a c).1 : ℝ) = (resp lam θ ω u m a c).1 ∧
    ((respI lam θ ω u m a c).2 : ℝ) = (resp lam θ ω u m a c).2 := by
  unfold respI resp
  split_ifs <;> simp only [Int.floor_intCast, and_self]

lemma respI_cast_snd (lam θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    ((respI lam θ ω u m a c).2 : ℝ) = (resp lam θ ω u m a c).2 := by
  unfold respI resp
  split_ifs <;> simp only [Int.floor_intCast]

/-- The source of the sites `u+1, ..., u+m` with the inputs `a` and `c`. -/
noncomputable def src (lam θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) : Fin m → ℤ := fun i =>
  balanced (rhoC 1 lam) θ (u + 1 + i.1) + (if i.1 = 0 then a else 0)
    + (if i.1 + 1 = m then c else 0)

lemma sol_eq_ysol (lam θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    sol lam θ ω u m a c = (lineZ m).ysol (restr u m ω) (src lam θ u m a c) := rfl

end ArwHyper
