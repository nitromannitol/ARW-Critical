/-
Line 938: first crossings of a function without upward jumps. Every level is
attained, and only countably many levels are exceptional. No probability here.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps

open Filter Set
open scoped Topology

namespace ArwHyper

theorem L10a1_holds : L10a1 := by
  intro T g h husc hrise hbot htop hg hh
  have hne : ∀ u : ℝ, {s | u ≤ T s}.Nonempty := fun u =>
    (htop.eventually (eventually_ge_atTop u)).exists
  have hne' : ∀ u : ℝ, {s | u < T s}.Nonempty := fun u =>
    (htop.eventually (eventually_gt_atTop u)).exists
  have hbdd : ∀ u : ℝ, BddBelow {s | u ≤ T s} := by
    intro u
    obtain ⟨M, hM⟩ := eventually_atBot.1 (hbot.eventually (eventually_lt_atBot u))
    refine ⟨M, fun s (hs : u ≤ T s) => ?_⟩
    by_contra hsM
    exact absurd hs (not_le.2 (hM s (le_of_lt (not_le.1 hsM))))
  have hsub : ∀ u : ℝ, {s | u < T s} ⊆ {s | u ≤ T s} := fun u s (hs : u < T s) => le_of_lt hs
  have hmem : ∀ u : ℝ, u ≤ T (sInf {s | u ≤ T s}) := fun u =>
    (husc.isClosed_preimage u).csInf_mem (hne u) (hbdd u)
  have heq : ∀ u : ℝ, T (sInf {s | u ≤ T s}) = u := by
    intro u
    refine le_antisymm (not_lt.1 fun hlt => ?_) (hmem u)
    set t := sInf {s | u ≤ T s} with ht
    obtain ⟨δ, hδ, hr⟩ := hrise (|t| + 1) ((T t - u) / 2) (by linarith)
    have hd0 : 0 < min δ 1 := lt_min hδ one_pos
    have hd1 : min δ 1 ≤ 1 := min_le_right _ _
    have hdδ : min δ 1 ≤ δ := min_le_left _ _
    have h1 := neg_abs_le t
    have h2 := le_abs_self t
    have hstep := hr (t - min δ 1) t (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)
    have hm : t - min δ 1 ∈ {s | u ≤ T s} := by
      show u ≤ T (t - min δ 1)
      linarith
    have := csInf_le (hbdd u) hm
    linarith
  refine ⟨fun u => ⟨⟨hmem u, fun s hs => csInf_le (hbdd u) hs⟩, heq u⟩, ?_⟩
  have hinj : Function.Injective fun u : ℝ => sInf {s | u ≤ T s} := by
    intro u v huv
    have := congrArg T huv
    simpa only [heq] using this
  have h1 : {u : ℝ | sInf {s | u < T s} ≠ sInf {s | u ≤ T s}}.Countable := by
    have hlt : ∀ u ∈ {u : ℝ | sInf {s | u < T s} ≠ sInf {s | u ≤ T s}},
        ∃ z : ℚ, sInf {s | u ≤ T s} < z ∧ (z : ℝ) < sInf {s | u < T s} := by
      intro u hu
      exact exists_rat_btwn
        (lt_of_le_of_ne (csInf_le_csInf (hbdd u) (hne' u) (hsub u)) (Ne.symm hu))
    choose! z hz using hlt
    refine MapsTo.countable_of_injOn (f := z) (mapsTo_univ _ _) ?_ countable_univ
    have key : ∀ u v, u ∈ {u : ℝ | sInf {s | u < T s} ≠ sInf {s | u ≤ T s}} →
        v ∈ {u : ℝ | sInf {s | u < T s} ≠ sInf {s | u ≤ T s}} → u < v → z u < z v := by
      intro u v hu hv huv
      have hstep : sInf {s | u < T s} ≤ sInf {s | v ≤ T s} :=
        csInf_le_csInf ((hbdd u).mono (hsub u)) (hne v)
          fun s (hs : v ≤ T s) => lt_of_lt_of_le huv hs
      exact_mod_cast ((hz u hu).2.trans_le hstep).trans (hz v hv).1
    intro u hu v hv huv
    rcases lt_trichotomy u v with h | h | h
    · exact absurd huv (key u v hu hv h).ne
    · exact h
    · exact absurd huv (key v u hv hu h).ne'
  have h2 := hg.countable_not_continuousAt.preimage hinj
  have h3 := hh.countable_not_continuousAt.preimage hinj
  exact (h1.union (h2.union h3)).mono fun u hu => hu

end ArwHyper
