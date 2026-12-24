/-
The final state of a finite set of sites: it does not depend on the list, it exists when every site
of the set jumps to the sink infinitely often, and it is unchanged by one legal toppling. The stacks
are those of line 93 of the text.
-/
import LongRange.StageBBridgeParts
import LongRange.Model.RunPiece
import LongRange.Model.ComparisonPiece
import LongRange.Model.LeastActionPiece
import LongRange.Model.OrderPiece
import LongRange.Model.BoxPiece
import ArwDensity.OdoExchange

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB

theorem SettlePiece_holds : SettlePiece := by
  intro V _ W s η
  have hθ : ∀ x, 1 ≤ inside (↑W : Set V) (fun _ => 1) x := fun x => by
    rw [inside]
    split <;> simp
  have same : ∀ (s : MStacks V) (η : Conf V) l, Settles W s η l →
      settled W s η = (mrun s η l).1 := by
    intro s η l hl
    have h : ∃ l, Settles W s η l := ⟨l, hl⟩
    rw [settled, dite_eq_left h]
    exact (OrderPiece_holds RunPiece_holds ComparisonPiece_holds LeastActionPiece_holds V
      (inside ↑W fun _ => 1) s η h.choose l Set.univ hθ h.choose_spec.1 hl.1
      (fun _ _ => trivial) (fun _ _ => trivial) h.choose_spec.2 hl.2).2
  have box : ∀ (s : MStacks V) (η : Conf V), SinkOften W s → ∃ l, Settles W s η l ∧
      ∀ x, odometer (inside (↑W) fun _ => 1) s η x = (l.count x : ℕ∞) := by
    intro s η hs
    obtain ⟨l, h1, h2, h3⟩ := BoxPiece_holds RunPiece_holds ComparisonPiece_holds
      LeastActionPiece_holds V (fun _ => 1) W s η (fun _ => le_rfl) fun x hx =>
        (hs x hx).mono fun j hj => by
          have hj' : s x j = some none := hj
          exact ⟨by rw [hj']; simp, fun y _ => by rw [hj']; simp⟩
    exact ⟨l, ⟨h1, h2⟩, h3⟩
  refine ⟨same s η, box s η, fun h0 => ?_, fun z hz ha hs => ?_⟩
  · refine same s η [] ⟨fun k hk => by simp at hk, fun x _ => ?_⟩
    show (actives (η x) : ℕ∞) < inside (↑W) (fun _ => 1) x
    rw [inside]
    split
    · rename_i hx
      rw [h0 x hx]
      simp
    · exact ENat.natCast_lt_top _
  · have hs' : SinkOften W (shiftAt z s) := by
      intro x hx
      refine Set.infinite_of_forall_exists_gt fun a => ?_
      obtain ⟨b, hb, hab⟩ := (hs x hx).exists_gt (a + 1)
      by_cases hxz : x = z
      · subst hxz
        refine ⟨b - 1, ?_, by omega⟩
        have e : b - 1 + 1 = b := by omega
        show shiftAt x s x (b - 1) = some none
        rw [shiftAt, Function.update_self, e]
        exact hb
      · refine ⟨b, ?_, by omega⟩
        show shiftAt z s x b = some none
        rw [shiftAt, Function.update_of_ne hxz]
        exact hb
    obtain ⟨l, hl, -⟩ := box (shiftAt z s) (move z (s z 0) η) hs'
    have hz1 : inside (↑W) (fun _ => 1) z ≤ (actives (η z) : ℕ∞) := by
      rw [inside, ite_eq_left (show z ∈ (↑W : Set V) from hz)]
      exact_mod_cast ha
    have hcons : Settles W s η (z :: l) := by
      refine ⟨fun k hk => ?_, fun x hx => ?_⟩
      · cases k with
        | zero => simpa [mrun] using hz1
        | succ k =>
          have := hl.1 k (by simpa using hk)
          simpa only [List.take_succ_cons, List.getElem_cons_succ, mrun_cons] using this
      · rw [mrun_cons]
        exact hl.2 x hx
    rw [same s η _ hcons, same _ _ l hl, mrun_cons]

end StageB
end ArwLongrange
