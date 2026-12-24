/-
`l:cone_alg`(ii) of `localization.tex` (l.486-488): `A_i` keeps the cone and the mass.
-/
import Localization.Pieces
import ArwMonotonicity.ProjTwice
import ArwMonotonicity.Grid

open ArwMonotonicity ArwDensity
open scoped NNReal Classical

namespace ArwLocalization

variable {V : Type*} [Fintype V] [DecidableEq V] {N : Data V}

/-- `q_j A_i = A_i^{j} q_j` for `i ≠ j`, at stable states: avoiding `j` after a particle was
added at `i` is the same as avoiding `j` from the start. -/
lemma proj_add_other (hN : Admissible N) {i j : V} (hij : i ≠ j) (g : Conf V → ℝ) {η : Conf V}
    (hη : StableOn Finset.univ η) :
    proj N Finset.univ ∅ j g (addParticle η i)
      = proj N Finset.univ ∅ j
          (fun ξ => avoid N (Finset.univ.erase j) (insert j ∅) g (addParticle ξ i)) η := by
  set G := avoid N (Finset.univ.erase j) (insert j ∅) g with hG
  set h : Conf V → ℝ := fun ξ => G (addParticle ξ i) with hh
  have harm : HarmonicOn N (Finset.univ.erase j) h :=
    harmonic_addParticle (harmonic_avoid hN g) i
  have hact : ∀ ζ : Conf V, 0 < actives (ζ j) → h ζ = 0 := fun ζ c => by
    refine avoid_eq_zero hN g (Finset.mem_insert_self j ∅) (Finset.notMem_erase j _) ?_
    rw [addParticle_apply_ne _ hij.symm]
    intro e
    rw [e] at c
    simp [actives] at c
  have fix : ∀ ζ : Conf V, ζ j ≠ none →
      avoid N (Finset.univ.erase j) (insert j ∅) h ζ = h ζ :=
    fun ζ c => avoid_of_vanish hN harm hact c
  have hj : addParticle η i j = η j := addParticle_apply_ne _ hij.symm
  cases e : η j with
  | some n =>
    have h0 : η j = some 0 := by
      have := hη j (Finset.mem_univ j)
      rw [e] at this ⊢
      simpa [actives] using this
    simp only [proj, hj, h0, ite_true]
    exact (fix η (by rw [h0]; simp)).symm
  | none =>
    set ξ := emptyAt j η with hξ
    have h0 : ξ j = some 0 := by rw [hξ, emptyAt_apply_self]
    have hs : sendOut N j (avoid N (Finset.univ.erase j) (insert j ∅) h) ξ
        = sendOut N j G (addParticle ξ i) := by
      unfold sendOut
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => congrArg (N.P j k * ·) ?_)
        (congrArg _ (fix ξ (by rw [h0]; simp)))
      rw [fix]
      · exact congrArg G (addParticle_comm _ _ _)
      · by_cases hk : j = k
        · subst hk
          rw [addParticle_apply_self]
          exact arrive_ne_sleeper _
        · rw [addParticle_apply_ne _ hk, h0]; simp
    have en : addParticle η i j = none := by rw [hj, e]
    simp only [proj, en, e, reduceCtorEq, ite_false, ite_true, emptyAt_addParticle_ne η hij,
      ← hξ]
    rw [hs]

/-- `A_i` keeps the cone and the mass. -/
theorem AddCone_holds : AddCone := by
  intro d lam hd hlam V μ hμ i
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  refine ⟨⟨⟨fun f g => ?_, fun a f => ?_⟩, fun g hg => ?_, fun j _ g _ hg => ?_⟩, ?_⟩
  · unfold addOp
    rw [← hμ.lin.map_add]
    exact congrArg μ (funext fun η => stab_add hN f g _)
  · unfold addOp
    rw [← hμ.lin.map_smul]
    exact congrArg μ (funext fun η => stab_smul hN a f _)
  · exact hμ.nonneg _ fun η _ => stab_nonneg hN hg _
  · change 0 ≤ μ (fun η => stab (net d lam V) Finset.univ
      (proj (net d lam V) Finset.univ ∅ j g) (addParticle η i))
    rw [stab_proj hN (Finset.mem_univ j) (Finset.disjoint_empty_right _)]
    by_cases hij : i = j
    · subst hij
      have : (fun η => proj (net d lam V) Finset.univ ∅ i g (addParticle η i)) = 0 :=
        funext fun η => proj_of_active g (by
          rw [addParticle_apply_self]; cases η i <;> simp [arrive, actives])
      rw [this, hμ.lin.map_zero]
    · rw [hμ.eq_of_stable fun η hs => proj_add_other hN hij g hs]
      refine hμ.proj j (Finset.mem_univ j) _ (fun η ζ e => ?_) fun ξ _ => ?_
      · rw [funext fun k => e k (Finset.mem_univ k)]
      · refine avoid_nonneg_cover hN (R := Finset.univ) (fun k _ => ?_) hg _
        by_cases e : k = j
        · exact Or.inr (by simp [e])
        · exact Or.inl (Finset.mem_erase.mpr ⟨e, Finset.mem_univ k⟩)
  · exact congrArg μ (funext fun η => stab_one hN _ _)

end ArwLocalization
