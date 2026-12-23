import ArwDensity.Statements
/-
Activated random walk: stabilization does not see the names of the sites, nor sites which are
neither toppled nor read. Both are proved by the uniqueness of harmonic functions with given
values on the stable states.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

/-- Renaming the sites. -/
lemma stab_relabel {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (N : Data V) (hN : Admissible N) (e : V' ≃ V) (W : Finset V) (f : Conf V → ℝ) (η : Conf V) :
    stab (N.relabel e) (W.map e.symm.toEmbedding) (fun ζ => f (ζ ∘ e.symm)) (η ∘ e)
      = stab N W f η := by
  have h : (fun ξ : Conf V' => stab N W f (ξ ∘ e.symm))
      = stab (N.relabel e) (W.map e.symm.toEmbedding) (fun ζ => f (ζ ∘ e.symm)) := by
    refine eq_stab_of_harmonic (hN.relabel e) (fun ξ i hi ha => ?_) (fun ξ hs => ?_)
    · have hi' : e i ∈ W := by
        rw [Finset.mem_map_equiv, Equiv.symm_symm] at hi
        exact hi
      have ha' : 0 < actives ((ξ ∘ e.symm) (e i)) := by
        rw [Function.comp_apply, Equiv.symm_apply_apply]
        exact ha
      refine Eq.trans ?_ (harmonic_stab (W := W) hN f (ξ ∘ e.symm) (e i) hi' ha')
      have h1 : attempt (ξ ∘ e.symm) (e i) = attempt ξ i ∘ e.symm := by
        rw [attempt_comp_equiv, Equiv.symm_apply_apply]
      have h2 : leave (ξ ∘ e.symm) (e i) = leave ξ i ∘ e.symm := by
        rw [leave_comp_equiv, Equiv.symm_apply_apply]
      have hrow : ∑ j, (N.relabel e).P i j = ∑ k, N.P (e i) k := Equiv.sum_comp e (N.P (e i))
      have hjmp : ∑ j, (N.relabel e).P i j * stab N W f (jump ξ i j ∘ e.symm)
          = ∑ k, N.P (e i) k * stab N W f (jump (ξ ∘ e.symm) (e i) k) := by
        rw [← Equiv.sum_comp e
          (fun k => N.P (e i) k * stab N W f (jump (ξ ∘ e.symm) (e i) k))]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h3 : jump (ξ ∘ e.symm) (e i) (e j) = jump ξ i j ∘ e.symm := by
          rw [jump_comp_equiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact congrArg (fun z => N.P (e i) (e j) * stab N W f z) h3.symm
      unfold topple
      beta_reduce
      rw [h1, h2, hjmp, hrow]
      rfl
    · refine stab_of_stable (fun j hj => ?_) f
      have hj' : e.symm j ∈ W.map e.symm.toEmbedding :=
        Finset.mem_map_of_mem e.symm.toEmbedding hj
      exact hs _ hj'
  have h' := congrFun h (η ∘ e)
  rw [← h']
  show stab N W f ((η ∘ e) ∘ e.symm) = stab N W f η
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

section Box

variable {V : Type} [Fintype V] [DecidableEq V] (B : Finset V) (η : Conf V)

omit [Fintype V] in
lemma box_attempt (u : B) :
    (fun b : B => attempt η u b) = attempt (fun b : B => η b) u :=
  Function.update_comp_eq_of_injective η Subtype.val_injective u _

omit [Fintype V] in
lemma box_leave (u : B) :
    (fun b : B => leave η u b) = leave (fun b : B => η b) u :=
  Function.update_comp_eq_of_injective η Subtype.val_injective u _

omit [Fintype V] in
lemma box_jump_in (u v : B) :
    (fun b : B => jump η u v b) = jump (fun b : B => η b) u v := by
  unfold jump
  rw [← box_leave B η u]
  exact Function.update_comp_eq_of_injective (leave η u) Subtype.val_injective v _

omit [Fintype V] in
/-- A particle which jumps out of `B` is not seen on `B`. -/
lemma box_jump_out (u : B) {j : V} (hj : j ∉ B) :
    (fun b : B => jump η u j b) = leave (fun b : B => η b) u := by
  rw [← box_leave B η u]
  funext b
  unfold jump
  have hne : (b : V) ≠ j := fun h => hj (h ▸ b.2)
  exact Function.update_of_ne hne _ _

end Box

/-- If only sites of `B` are toppled and read, jumps out of `B` may be sent to the sink. -/
lemma stab_box {V : Type} [Fintype V] [DecidableEq V] (N : Data V) (hN : Admissible N)
    (B : Finset V) (U : Finset B) (f : Conf B → ℝ) (η : Conf V) :
    stab N (U.map (Function.Embedding.subtype _)) (fun ζ => f (fun b => ζ b)) η
      = stab (N.restrict B) U f (fun b => η b) := by
  have hB : Admissible (N.restrict B) := restrictAdmissible V N hN B
  have h : (fun ξ : Conf V => stab (N.restrict B) U f (fun b : B => ξ b))
      = stab N (U.map (Function.Embedding.subtype _)) (fun ζ => f (fun b => ζ b)) := by
    refine eq_stab_of_harmonic hN (fun ξ i hi ha => ?_) (fun ξ hs => ?_)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
      change topple N (u : V) (fun ξ : Conf V => stab (N.restrict B) U f (fun b : B => ξ b)) ξ
        = stab (N.restrict B) U f (fun b : B => ξ b)
      have ha' : 0 < actives ((fun b : B => ξ b) u) := ha
      refine Eq.trans ?_ (harmonic_stab (W := U) hB f (fun b : B => ξ b) u hu ha')
      have hrow : ∑ j, N.P u j
          = (∑ b : B, (N.restrict B).P u b) + ∑ j ∈ Bᶜ, N.P u j :=
        (Finset.sum_add_sum_compl B (N.P u)).symm.trans
          (congrArg (· + ∑ j ∈ Bᶜ, N.P u j) (Finset.sum_coe_sort B (N.P u)).symm)
      have hjmp : ∑ j, N.P u j * stab (N.restrict B) U f (fun b : B => jump ξ u j b)
          = (∑ b : B, (N.restrict B).P u b
                * stab (N.restrict B) U f (jump (fun c : B => ξ c) u b))
            + (∑ j ∈ Bᶜ, N.P u j)
                * stab (N.restrict B) U f (leave (fun c : B => ξ c) u) := by
        rw [← Finset.sum_add_sum_compl B, Finset.sum_mul, ← Finset.sum_coe_sort B]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          exact congrArg (fun z => N.P u b * stab (N.restrict B) U f z) (box_jump_in B ξ u b)
        · refine Finset.sum_congr rfl fun j hj => ?_
          exact congrArg (fun z => N.P u j * stab (N.restrict B) U f z)
            (box_jump_out B ξ u (Finset.mem_compl.mp hj))
      have hs1 : sleepProb (N.restrict B) u = sleepProb N u := rfl
      unfold topple
      beta_reduce
      rw [box_attempt, box_leave, hjmp, hrow, hs1]
      ring
    · refine stab_of_stable (fun u hu => ?_) f
      exact hs _ (Finset.mem_map_of_mem (Function.Embedding.subtype _) hu)
  exact (congrFun h η).symm

end ArwDensity
