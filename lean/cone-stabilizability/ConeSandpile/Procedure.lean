/-
A configuration stabilizes exactly when it has a supersolution.
-/
import ConeSandpile.Root

open Filter Topology

namespace ConeSandpile

namespace Procedure

/-- The procedure which does all the toppling at time 1. -/
noncomputable def jump (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) : TopplingProcedure where
  times := {0, 1}
  times_nonneg := by
    rintro t (rfl | rfl)
    · exact Set.self_mem_Ici
    · exact Set.mem_Ici.2 zero_le_one
  times_wf := (Set.toFinite {(0 : ℝ), 1}).isWF
  times_closed := (Set.toFinite {(0 : ℝ), 1}).isClosed
  zero_mem := Or.inl rfl
  u t x := if t ≤ 0 then 0 else f x
  u_zero _ := ite_eq_left le_rfl
  mono x := by
    intro s _ t _ hst
    show (if s ≤ 0 then 0 else f x) ≤ (if t ≤ 0 then 0 else f x)
    split_ifs with h1 h2
    · exact le_rfl
    · exact hf x
    · exact absurd (hst.trans ‹t ≤ 0›) h1
    · exact le_rfl
  leftCont x t l ht _ hl hlim := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.1 hlim 1 one_pos] with n hn
    have h : t n = l := by
      have h1 := ht n
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 hl
      rcases h1 with h1 | h1 <;> rcases hl with h2 | h2 <;> rw [h1, h2] at hn ⊢ <;>
        norm_num at hn
    rw [h]

private lemma jump_image (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Site) :
    (fun t => (jump f hf).u t x) '' (jump f hf).times = {0, f x} := by
  show (fun t : ℝ => if t ≤ 0 then 0 else f x) '' {0, 1} = {0, f x}
  rw [Set.image_pair, ite_eq_left le_rfl, ite_eq_right (not_le.2 one_pos)]

private lemma jump_final (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) : (jump f hf).final = f := by
  funext x
  rw [TopplingProcedure.final, jump_image, csSup_pair, sup_eq_right.2 (hf x)]

end Procedure

open Procedure in
theorem procedurePiece : ProcedurePiece := by
  intro s
  constructor
  · rintro ⟨P, hfin, hle⟩
    refine ⟨P.final, fun x => ?_, hle⟩
    exact le_csSup (hfin x) ⟨0, P.zero_mem, P.u_zero x⟩
  · rintro ⟨u, hu0, hu1⟩
    refine ⟨jump u hu0, fun x => ?_, fun x => ?_⟩
    · rw [jump_image]
      exact (Set.toFinite _).bddAbove
    · rw [jump_final]
      exact hu1 x

end ConeSandpile
