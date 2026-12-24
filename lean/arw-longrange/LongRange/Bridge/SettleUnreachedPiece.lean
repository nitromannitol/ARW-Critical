/-
`SettleUnreachedPiece`: no site of `E` is ever reached exactly when the run which never topples
`E` ends with no active particle on `E`. A list which settles the complement of `E` and leaves `E`
inactive is stable everywhere, so by least action no legal list topples a site of `E`.
-/
import LongRange.StageBBridgeParts
import LongRange.Model.RunPiece
import LongRange.Model.ComparisonPiece
import LongRange.Model.LeastActionPiece

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

private lemma tlegal_snoc {V : Type} [DecidableEq V] {θ : V → ℕ∞} {s : MStacks V} {η : Conf V}
    {l : List V} {v : V} (hl : TLegal θ s η l) (hv : θ v ≤ (actives ((mrun s η l).1 v) : ℕ∞)) :
    TLegal θ s η (l ++ [v]) := by
  intro k hk
  rcases lt_or_ge k l.length with h | h
  · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
    exact hl k h
  · have hk' : k = l.length := by
      rw [List.length_append, List.length_singleton] at hk
      omega
    subst hk'
    simpa using hv

theorem SettleUnreachedPiece_holds : SettleUnreachedPiece := by
  intro hF V _ _ E s η hsink
  set W : Finset V := Finset.univ \ E with hW
  obtain ⟨h1, h2, -, -⟩ := hF V W s η
  obtain ⟨l, hl, -⟩ := h2 hsink
  have hin : ∀ x ∈ W, inside (W : Set V) (fun _ => 1) x = 1 := fun x hx =>
    ite_eq_left (Finset.mem_coe.2 hx)
  have hout : ∀ x ∈ E, inside (W : Set V) (fun _ => 1) x = ⊤ := fun x hx =>
    ite_eq_right fun h => (Finset.mem_sdiff.1 (Finset.mem_coe.1 h)).2 hx
  have h1le : ∀ x, (1 : ℕ∞) ≤ inside (W : Set V) (fun _ => 1) x := fun x => by
    unfold inside
    split
    · exact le_rfl
    · exact le_top
  have hlegal : TLegal (fun _ => 1) s η l := fun k hk => (h1le _).trans (hl.1 k hk)
  rw [h1 l hl]
  constructor
  · intro h i hi
    by_contra hne
    exact h i hi ⟨l, hlegal, Nat.pos_of_ne_zero hne⟩
  · rintro h v hv ⟨l', hl', hact⟩
    have hstable : TStable (fun _ => 1) s η l Set.univ := by
      intro x _
      have h0 : actives ((mrun s η l).1 x) = 0 := by
        by_cases hx : x ∈ E
        · exact h x hx
        · have hxW : x ∈ W := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩
          have := hl.2 x (Set.mem_univ x)
          rw [hin x hxW] at this
          exact Nat.lt_one_iff.1 (by exact_mod_cast this)
      rw [h0]
      exact zero_lt_one
    have hlegal' : TLegal (fun _ => 1) s η (l' ++ [v]) :=
      tlegal_snoc hl' (by exact_mod_cast Nat.succ_le_of_lt hact)
    have hcount := LeastActionPiece_holds RunPiece_holds ComparisonPiece_holds V (fun _ => 1)
      (fun _ => 1) s s η η (l' ++ [v]) l (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ _ => Or.inl rfl) (fun _ => le_rfl) hlegal' (fun x _ => hstable x (Set.mem_univ x)) v
    have hzero : l.count v = 0 := by
      refine List.count_eq_zero.2 fun hmem => ?_
      obtain ⟨k, hk, e⟩ := List.getElem_of_mem hmem
      have := hl.1 k hk
      rw [e, hout v hv] at this
      exact absurd this (not_le.2 (ENat.natCast_lt_top _))
    rw [hzero, List.count_append, List.count_singleton_self] at hcount
    omega

end StageB
end ArwLongrange
