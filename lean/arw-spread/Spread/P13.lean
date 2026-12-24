/-
A site which had no particle at the start but uses an instruction has received a particle from a
neighbour; tracing back the trajectory of that particle gives a path of sites with jumps which
starts at a site that had a particle.
-/
import Spread.Pieces
import ArwDensity.Conservation
import ArwStacks.Restriction
import ArwPoint.Toppling

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

namespace P13

variable {d : ℕ}

/-- The site `y` is reached after the list `m`: some path of sites, each of which has made a jump
during `m`, starts at a site with an initial particle and ends at a neighbour of `y`. -/
def Reached (ω : Stacks d) (m : List (Site d)) (y : Site d) : Prop :=
  ∃ (Γ : List (Site d)) (z w : Site d), Γ.IsChain Adj ∧ Γ.head? = some z ∧
    Γ.getLast? = some w ∧ ω.1 z ≠ 0 ∧ Adj w y ∧ ∀ v ∈ Γ, 1 ≤ jumpsOut d ω v (m.count v)

/-- The number of jumps at a site can only grow when the list is extended. -/
lemma jumpsOut_snoc_mono (ω : Stacks d) (m : List (Site d)) (a v : Site d) :
    jumpsOut d ω v (m.count v) ≤ jumpsOut d ω v ((m ++ [a]).count v) :=
  Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_mono ((List.sublist_append_left m [a]).count_le v)))

lemma reached_snoc {ω : Stacks d} {m : List (Site d)} (a : Site d) {y : Site d}
    (h : Reached ω m y) : Reached ω (m ++ [a]) y := by
  obtain ⟨Γ, z, w, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨Γ, z, w, h1, h2, h3, h4, h5, fun v hv => (h6 v hv).trans (jumpsOut_snoc_mono ω m a v)⟩

/-- Along a legal list, every site which holds a particle or has toppled either had a particle at
the start or is reached by a path of sites with jumps from a site which had one. -/
lemma source_or_reached (V : Finset (Site d)) (ω : Stacks d) (m : List (Site d))
    (hm : Legal d V ω m) (y : Site d)
    (hy : 0 < ArwMonotonicity.count ((runList d ω m).1 y) ∨ y ∈ m) :
    ω.1 y ≠ 0 ∨ Reached ω m y := by
  induction m using List.reverseRecOn generalizing y with
  | nil =>
    left
    rcases hy with hy | hy
    · intro h0
      simp [runList, ArwMonotonicity.count, h0] at hy
    · simp at hy
  | append_singleton m a ih =>
    obtain ⟨hm0, -, hact⟩ := (legal_snoc V ω m a).1 hm
    have hga : ω.1 a ≠ 0 ∨ Reached ω m a := by
      refine ih hm0 a (Or.inl ?_)
      cases e : (runList d ω m).1 a with
      | none => simp [e, actives] at hact
      | some k =>
        rw [e] at hact
        exact hact
    have hlift : ∀ u, (ω.1 u ≠ 0 ∨ Reached ω m u) → ω.1 u ≠ 0 ∨ Reached ω (m ++ [a]) u :=
      fun u h => h.imp_right (reached_snoc a)
    by_cases hya : y = a
    · exact hya ▸ hlift a hga
    rcases hy with hy | hy
    swap
    · rcases List.mem_append.1 hy with hy | hy
      · exact hlift y (ih hm0 y (Or.inr hy))
      · exact absurd (List.mem_singleton.1 hy) hya
    have hidx : (runList d ω m).2 a = m.count a := runList_snd ω m a
    rw [runList_snoc] at hy
    simp only [toppleAt, hidx] at hy
    cases hi : ω.2 a (m.count a) with
    | none =>
      rw [hi] at hy
      simp only [useInstr] at hy
      rw [Function.update_of_ne hya] at hy
      exact hlift y (ih hm0 y (Or.inl hy))
    | some p =>
      rw [hi] at hy
      simp only [useInstr] at hy
      by_cases hyw : y = nbr a p
      · by_cases hy0 : ω.1 y ≠ 0
        · exact Or.inl hy0
        right
        have hadj : Adj a y := hyw ▸ (ArwStacks.Restrict.adj_iff _ _).2 ⟨p, rfl⟩
        have hja : 1 ≤ jumpsOut d ω a ((m ++ [a]).count a) := by
          rw [show (m ++ [a]).count a = m.count a + 1 by simp, jumpsOut_succ, hi]
          simp
        rcases hga with hga | ⟨Γ, z, w, h1, h2, h3, h4, h5, h6⟩
        · refine ⟨[a], a, a, List.isChain_singleton _, rfl, rfl, hga, hadj, fun v hv => ?_⟩
          rw [List.mem_singleton.1 hv]
          exact hja
        · refine ⟨Γ ++ [a], z, a, ?_, ?_, List.getLast?_concat, h4, hadj, fun v hv => ?_⟩
          · refine h1.append (List.isChain_singleton _) fun u hu v hv => ?_
            rw [h3, Option.mem_some_iff] at hu
            simp only [List.head?_cons, Option.mem_some_iff] at hv
            rw [← hu, ← hv]
            exact h5
          · rw [List.head?_append, h2]
            rfl
          · rcases List.mem_append.1 hv with hv | hv
            · exact (h6 v hv).trans (jumpsOut_snoc_mono ω m a v)
            · rw [List.mem_singleton.1 hv]
              exact hja
      · rw [Function.update_of_ne hyw, Function.update_of_ne hya] at hy
        exact hlift y (ih hm0 y (Or.inl hy))

/-- A jump made during a legal list is counted by `jumpsV`. -/
lemma one_le_jumpsV (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d))
    (hl : Legal d V ω l) (v : Site d) (h : 1 ≤ jumpsOut d ω v (l.count v)) :
    1 ≤ jumpsV d V ω v := by
  unfold jumpsV
  split_ifs with ht
  · simp
  · have hle : (l.count v : ℕ∞) ≤ odoV d V ω v :=
      le_iSup₂ (f := fun (l : List (Site d)) (_ : Legal d V ω l) => (l.count v : ℕ∞)) l hl
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
    rw [← hn] at hle ⊢
    rw [ENat.toNat_natCast]
    have hle' : l.count v ≤ n := by exact_mod_cast hle
    have hmono : jumpsOut d ω v (l.count v) ≤ jumpsOut d ω v n :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle'))
    exact_mod_cast h.trans hmono

end P13

/-- A site which had no particle and uses an instruction has a neighbour reached by a path of
sites with jumps from a site which had a particle. -/
theorem PathBack_holds : PathBack := by
  intro d V ω x hx0 hx
  have hl : ∃ l, Legal d V ω l ∧ x ∈ l := by
    by_contra hne
    push Not at hne
    apply hx
    refine le_antisymm (iSup₂_le fun l hl => ?_) (by simp)
    rw [List.count_eq_zero.2 (hne l hl)]
    simp
  obtain ⟨l, hl, hxl⟩ := hl
  rcases P13.source_or_reached V ω l hl x (Or.inr hxl) with h | ⟨Γ, z, w, h1, h2, h3, h4, h5, h6⟩
  · exact absurd hx0 h
  exact ⟨Γ, z, w, h1, h2, h3, h4, h5, fun v hv => P13.one_le_jumpsV V ω l hl v (h6 v hv)⟩

end ArwSpread
