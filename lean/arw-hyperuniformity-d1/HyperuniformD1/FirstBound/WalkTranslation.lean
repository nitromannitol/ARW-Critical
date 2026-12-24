import HyperuniformD1.FirstBound.TreeMarginal
import ArwStacks.OrdinaryAction
import HyperuniformD1.Common.Responses

/-!
The walk translation `R^v`, seen on the sites `1, ..., n`: it is the ordinary random walk
translation of the no-cycle law, which preserves that law (`OrdinaryAction` of the library
`ArwStacks`).
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The source on `Fin n` cut out of a source on the line. -/
def Lib_Walk_src (n : ℕ) (v : ℤ → ℤ) : Fin n → ℤ := fun i => v (1 + i.1)

/-- The no-cycle law of the interval. -/
noncomputable def Lib_Walk_law (lam : ℝ) (n : ℕ) : Measure (Env (fun _ : Fin n => Bool)) :=
  (lineZ n).lawF (iidBits fun _ => lam / (1 + lam))

lemma Lib_Walk_restr_join (n : ℕ) (η : Env (fun _ : Fin n => Bool)) (ω : LineEnv) :
    restr 0 n (Lib_TreeMarginal_join n (η, ω)) = η := by
  have h : ∀ i : Fin n, (1 ≤ (0 : ℤ) + 1 + (i.1 : ℤ) ∧ (0 : ℤ) + 1 + (i.1 : ℤ) ≤ (n : ℤ)) := by
    intro i
    have := i.2
    omega
  have e : ∀ i : Fin n, ((0 : ℤ) + 1 + (i.1 : ℤ) - 1).toNat = i.1 := fun i => by omega
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [restr, Lib_TreeMarginal_join, dite_eq_left (h i)]
    funext k
    exact congrArg (fun j => η.1 j k) (Fin.ext (e i))
  · simp only [restr, Lib_TreeMarginal_join, dite_eq_left (h i)]
    funext k
    exact congrArg (fun j => η.2 j k) (Fin.ext (e i))

lemma Lib_Walk_walkAt (n : ℕ) (v : ℤ → ℤ) (ω : LineEnv) (i : Fin n) :
    walkAt n v ω (0 + 1 + (i.1 : ℤ)) = walkQ n v ω i := by
  have h : 1 ≤ (0 : ℤ) + 1 + (i.1 : ℤ) ∧ (0 : ℤ) + 1 + (i.1 : ℤ) ≤ (n : ℤ) := by
    have := i.2
    omega
  unfold walkAt
  rw [dite_eq_left h]
  congr 1
  exact Fin.ext (by simp only []; omega)

/-- On the interval `R^v` is the random walk translation by the source there. -/
lemma Lib_Walk_restr (n : ℕ) (v : ℤ → ℤ) (ω : LineEnv) :
    restr 0 n (walkR n v ω) = (lineZ n).R (Lib_Walk_src n v) (restr 0 n ω) := by
  refine Prod.ext (funext fun i => funext fun k => ?_) (funext fun i => funext fun k => ?_)
  · change ω.1 (0 + 1 + (i.1 : ℤ)) (walkAt n v ω (0 + 1 + (i.1 : ℤ)) + k)
      = ω.1 (0 + 1 + (i.1 : ℤ)) (walkQ n v ω i + k)
    rw [Lib_Walk_walkAt]
  · change ω.2 (0 + 1 + (i.1 : ℤ)) (walkAt n v ω (0 + 1 + (i.1 : ℤ)) + k)
      = ω.2 (0 + 1 + (i.1 : ℤ)) (walkQ n v ω i + k)
    rw [Lib_Walk_walkAt]

lemma Lib_Walk_measurable_qsol (n : ℕ) (s : Fin n → ℤ) :
    Measurable fun η : Env (fun _ : Fin n => Bool) => (lineZ n).qsol η.1 s := by
  obtain ⟨-, -, -, -, hq, -⟩ := AllMeasurable_holds (net := lineZ n)
  exact (hq s).comp measurable_fst

lemma Lib_Walk_measurable_R (n : ℕ) (s : Fin n → ℤ) :
    Measurable fun η : Env (fun _ : Fin n => Bool) => (lineZ n).R s η := by
  have h : Measurable fun p : (Fin n → ℤ) × Env (fun _ : Fin n => Bool) =>
      shift p.1 p.1 p.2 := by
    refine measurable_from_prod_countable_right fun q => ?_
    refine Measurable.prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_)
      (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_)
    · exact (measurable_pi_apply (q i + k)).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (measurable_pi_apply (q i + k)).comp ((measurable_pi_apply i).comp measurable_snd)
  exact h.comp ((Lib_Walk_measurable_qsol n s).prodMk measurable_id)

/-- The translation preserves the no-cycle law. -/
lemma Lib_Walk_preserve (lam : ℝ) (n : ℕ) (s : Fin n → ℤ) :
    MeasurePreserving (fun η => (lineZ n).R s η) (Lib_Walk_law lam n) (Lib_Walk_law lam n) :=
  ⟨Lib_Walk_measurable_R n s,
    OrdinaryAction_holds (net := lineZ n)
      (ν := iidBits fun _ : Fin n => lam / (1 + lam))
      (LeastAE.stationary_iidBits _) (LeastAE.transient_lineZ n) s⟩

lemma Lib_Walk_measurableSet_Fev (n : ℕ) : MeasurableSet (lineZ n).Fev := by
  obtain ⟨h, -⟩ := AllMeasurable_holds (net := lineZ n)
  exact h

lemma Lib_Walk_ae_Fev (lam : ℝ) (n : ℕ) : ∀ᵐ η ∂Lib_Walk_law lam n, η ∈ (lineZ n).Fev :=
  ae_cond_mem (Lib_Walk_measurableSet_Fev n)

/-- Least solutions exist under the no-cycle law. -/
lemma Lib_Walk_ae_exists (lam : ℝ) (n : ℕ) :
    ∀ᵐ η ∂Lib_Walk_law lam n, ∀ t : Fin n → ℤ,
      (∃ z, IsLeast {z | (lineZ n).Super η t z} z) ∧
      (∃ q, IsLeast {q | (lineZ n).Super0 η.1 t q} q) := by
  have h := LeastExists_holds (lineZ n) (iidBits fun _ : Fin n => lam / (1 + lam))
    (LeastAE.stationary_iidBits _) (LeastAE.transient_lineZ n)
  refine Filter.Eventually.mono (ProbabilityTheory.cond_absolutelyContinuous.ae_le h)
    fun η hη t => ?_
  exact ⟨(hη t).1, (hη t).2.1⟩

/-- A property of the no-cycle law holds for the interval of a tree environment. -/
lemma Lib_Walk_ae_tree (lam : ℝ) (n : ℕ) {p : Env (fun _ : Fin n => Bool) → Prop}
    (h : ∀ᵐ η ∂Lib_Walk_law lam n, p η) : ∀ᵐ ω ∂lawTree lam n, p (restr 0 n ω) := by
  refine ae_of_ae_map (measurable_restr 0 n).aemeasurable ?_
  rw [Lib_TreeMarginal_map_restr]
  exact h

end ArwHyper
