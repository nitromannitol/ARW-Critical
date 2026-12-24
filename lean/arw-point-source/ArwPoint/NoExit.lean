/-
If no particle leaves a set when it is stabilized, the stabilization of a larger set is the same.
-/
import ArwPoint.PiecesB
import ArwPoint.TupleBalance

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwPoint

theorem NoExit_holds : NoExit := by
  intro d _ V W hVW h ins hh hfin hout x
  obtain ⟨l, hl, hs⟩ := exists_stable_list V (h, ins) hfin
  have hu : (fun y => (odoV d V (h, ins) y).toNat) = fun y => l.count y := by
    funext y
    rw [odoV_eq_count V (h, ins) l hl hs y, ENat.toNat_natCast]
  have hlW : Legal d W (h, ins) l := hl.mono hVW
  have hsW : ∀ z ∈ W, actives ((runList d (h, ins) l).1 z) = 0 := by
    intro z _
    by_cases hz : z ∈ V
    · exact hs z hz
    have h0 : l.count z = 0 := List.count_eq_zero.2 fun hmem => hz (legal_mem hl z hmem)
    have h1 := count_add_jumpsOut W (h, ins) l hlW z
    have h2 := hout z hz
    rw [hu] at h2
    simp only [partCount] at h2
    have h3 : jumpsOut d (h, ins) z (l.count z) = 0 := by simp [h0, jumpsOut]
    have e0 : ((h, ins) : Stacks d).1 z = 0 := hh z hz
    have e1 : h z = 0 := hh z hz
    have h4 : ArwMonotonicity.count ((runList d (h, ins) l).1 z) = 0 := by omega
    cases e : (runList d (h, ins) l).1 z with
    | none => rfl
    | some k =>
      rw [e] at h4
      exact h4
  rw [odoV_eq_count W (h, ins) l hlW hsW x, odoV_eq_count V (h, ins) l hl hs x]

end ArwPoint
