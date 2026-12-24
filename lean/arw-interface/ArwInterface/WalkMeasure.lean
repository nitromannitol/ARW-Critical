/-
The walk is a measurable function of the direction stacks.
-/
import ArwInterface.WalkBasics

open MeasureTheory Filter
open scoped Topology

namespace ArwInterface

lemma measurable_walkStep (n : ℕ) :
    Measurable fun p : (ℕ → ℕ → ℤ) × ℕ × (ℕ → ℕ) => walkStep n p.1 p.2 := by
  have h : ∀ x : ℕ, Measurable fun p : (ℕ → ℕ → ℤ) × (ℕ → ℕ) => walkStep n p.1 (x, p.2) := by
    intro x
    unfold walkStep
    by_cases hx : x ∈ Finset.Icc 1 n
    swap
    · simp only [ite_eq_right hx]
      exact measurable_const.prodMk measurable_snd
    simp only [ite_eq_left hx]
    have hk : Measurable fun p : (ℕ → ℕ → ℤ) × (ℕ → ℕ) => p.2 x :=
      (measurable_pi_apply x).comp measurable_snd
    have he : Measurable fun q : (ℕ → ℕ → ℤ) × ℕ => q.1 x q.2 :=
      measurable_from_prod_countable_left fun k =>
        (measurable_pi_apply k).comp (measurable_pi_apply x)
    have hs : Measurable fun p : (ℕ → ℕ → ℤ) × (ℕ → ℕ) => p.1 x (p.2 x) :=
      he.comp (measurable_fst.prodMk hk)
    refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun j => ?_)
    · exact (measurable_of_countable fun z : ℤ => ((x : ℤ) + z).toNat).comp hs
    by_cases hj : j = x
    · subst hj
      simp only [Function.update_self]
      exact (measurable_of_countable fun k : ℕ => k + 1).comp hk
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_snd
  have h' : Measurable fun q : ((ℕ → ℕ → ℤ) × (ℕ → ℕ)) × ℕ => walkStep n q.1.1 (q.2, q.1.2) :=
    measurable_from_prod_countable_left h
  exact h'.comp ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd))

lemma measurable_walkPath (n x t : ℕ) :
    Measurable fun p : (ℕ → ℕ → ℤ) × (ℕ → ℕ) => walkPath n p.1 x p.2 t := by
  induction t with
  | zero => exact measurable_const.prodMk measurable_snd
  | succ t ih =>
    simp only [walkPath_succ]
    exact (measurable_walkStep n).comp (measurable_fst.prodMk ih)

lemma measurableSet_walkEnds (n x : ℕ) :
    MeasurableSet {p : (ℕ → ℕ → ℤ) × (ℕ → ℕ) | WalkEnds n p.1 x p.2} := by
  have h : {p : (ℕ → ℕ → ℤ) × (ℕ → ℕ) | WalkEnds n p.1 x p.2}
      = ⋃ t, (fun p => (walkPath n p.1 x p.2 t).1) ⁻¹' (↑(Finset.Icc 1 n) : Set ℕ)ᶜ := by
    ext p
    simp only [WalkEnds, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff,
      Finset.mem_coe]
  rw [h]
  exact MeasurableSet.iUnion fun t =>
    (measurable_fst.comp (measurable_walkPath n x t)) MeasurableSet.of_discrete

lemma measurable_walkAfter (n x : ℕ) :
    Measurable fun p : (ℕ → ℕ → ℤ) × (ℕ → ℕ) => walkAfter n p.1 x p.2 := by
  classical
  refine measurable_pi_iff.2 fun j => ?_
  set f : ℕ → (ℕ → ℕ → ℤ) × (ℕ → ℕ) → ℕ := fun t p =>
    if WalkEnds n p.1 x p.2 then (walkPath n p.1 x p.2 t).2 j else p.2 j with hf
  have meas : ∀ t, Measurable (f t) := fun t =>
    Measurable.ite (measurableSet_walkEnds n x)
      ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_walkPath n x t)))
      ((measurable_pi_apply j).comp measurable_snd)
  refine measurable_of_tendsto_metrizable meas (tendsto_pi_nhds.2 fun p => ?_)
  by_cases h : WalkEnds n p.1 x p.2
  · have h' := h
    obtain ⟨T, hT⟩ := h'
    refine tendsto_atTop_of_eventually_const (i₀ := T) fun t ht => ?_
    simp only [hf, ite_eq_left h]
    rw [walkAfter_eq_of_exit n _ _ _ hT, walkPath_of_exit n _ _ _ hT ht]
  · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun t _ => ?_
    simp only [hf, ite_eq_right h]
    unfold walkAfter
    rw [dite_eq_right h]

lemma measurable_usedAfter (n : ℕ) (l : List ℕ) :
    Measurable fun σ : ℕ → ℕ → ℤ => usedAfter n σ l := by
  induction l using List.reverseRecOn with
  | nil => exact measurable_const
  | append_singleton l x ih =>
    simp only [usedAfter_concat]
    exact (measurable_walkAfter n x).comp (measurable_id.prodMk ih)

lemma measurable_visits (n : ℕ) (l : List ℕ) (r j : ℕ) :
    Measurable fun σ : ℕ → ℕ → ℤ => visits n σ l r j := by
  unfold visits
  exact ((measurable_pi_apply j).comp (measurable_usedAfter n _)).sub
    ((measurable_pi_apply j).comp (measurable_usedAfter n _))

lemma measurable_coinSig : Measurable coinSig :=
  measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k =>
    (measurable_of_countable fun b : Bool => if b then (1 : ℤ) else -1).comp
      (measurable_pi_apply (j, k))

end ArwInterface
