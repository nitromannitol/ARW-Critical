/-
The exploration takes countably many values, and after any number of moves every value is taken on
a measurable set of environments.
-/
import HighDimSeeded.Lower.Defs2
import HighDimSeeded.Lower.Proofs.Shared.ReleaseFib

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

variable {d n : ℕ}

instance : Countable (Exp d n) :=
  Function.Injective.countable
    (f := fun E : Exp d n =>
      (E.conf, E.cnt, E.forest, E.queue, E.dfr, E.bdry, E.acc, E.defer, E.trees))
    fun E E' h => by
      cases E
      cases E'
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      subst h1 h2 h3 h4 h5 h6 h7 h8 h9
      rfl

/-- One move reads the environment only through one local toppling. -/
lemma measurableSet_expStep (H : ℕ) (E E' : Exp d n) :
    MeasurableSet {κ : KEnvV (Torus d n) d | Exp.step κ H E = E'} := by
  cases hq : E.queue with
  | nil =>
    have h : ∀ κ κ' : KEnvV (Torus d n) d, Exp.step κ H E = Exp.step κ' H E := fun κ κ' => by
      simp only [Exp.step, hq]
    by_cases hE : ∃ κ₀ : KEnvV (Torus d n) d, Exp.step κ₀ H E = E'
    · obtain ⟨κ₀, h₀⟩ := hE
      exact (show {κ | Exp.step κ H E = E'} = Set.univ from
        Set.eq_univ_of_forall fun κ => (h κ κ₀).trans h₀) ▸ MeasurableSet.univ
    · exact (show {κ | Exp.step κ H E = E'} = ∅ from
        Set.eq_empty_of_forall_notMem fun κ hκ => hE ⟨κ, hκ⟩) ▸ MeasurableSet.empty
  | cons a rest =>
    obtain ⟨y, w⟩ := a
    set X := fun κ : KEnvV (Torus d n) d =>
      localW tstep κ ∅ y (Function.update E.conf y (arrive (E.conf y)), E.cnt) with hX
    have h : ∀ κ κ', X κ = X κ' → Exp.step κ H E = Exp.step κ' H E := fun κ κ' hκ => by
      simp only [hX] at hκ
      simp only [Exp.step, hq, hκ]
    have e : {κ | Exp.step κ H E = E'}
        = ⋃ c ∈ {c | ∃ κ', X κ' = c ∧ Exp.step κ' H E = E'}, {κ | X κ = c} := by
      ext κ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hκ => ⟨_, ⟨κ, rfl, hκ⟩, rfl⟩,
        fun ⟨_, ⟨κ', h1, h2⟩, h3⟩ => (h κ κ' (h3.trans h1.symm)).trans h2⟩
    rw [e]
    exact .biUnion (Set.to_countable _) fun c _ => measurableSet_localW tstep ∅ y _ c

lemma measurableSet_exploRun (α : Torus d n →₀ ℕ) (H N : ℕ) (E : Exp d n) :
    MeasurableSet {κ : KEnvV (Torus d n) d | (Exp.step κ H)^[N] (Exp.start α κ.1.1) = E} := by
  induction N generalizing E with
  | zero =>
    exact (measurable_fst.comp measurable_fst)
      (Set.to_countable {a | Exp.start α a = E}).measurableSet
  | succ N ih =>
    simp only [Function.iterate_succ_apply']
    exact measurableSet_bind ih (g := fun a κ => Exp.step κ H a)
      (measurableSet_expStep H) E

end ArwHighDim.Seeded.Lower
