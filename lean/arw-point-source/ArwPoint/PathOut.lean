/-
A particle which reaches a site, from a single source at the origin, has come along a path of
sites which all have a jump.
-/
import ArwPoint.PiecesB
import ArwPoint.TupleBalance
import ArwStacks.Restriction

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwPoint

variable {d : ℕ}

/-- Along a legal list from a source at `0`, every site with a particle, and every site with a
jump, is joined to `0` by a path whose earlier sites all have a jump. -/
theorem path_of_legal (V : Finset (Site d)) (n : ℕ) (ins : Site d → ℕ → Instr d)
    (l : List (Site d)) (hl : Legal d V (Pi.single 0 n, ins) l) (y : Site d)
    (hy : 0 < ArwMonotonicity.count ((runList d (Pi.single 0 n, ins) l).1 y) ∨
      1 ≤ jumpsOut d (Pi.single 0 n, ins) y (l.count y)) :
    ∃ Γ : List (Site d), Γ.IsChain Adj ∧ Γ.head? = some 0 ∧ Γ.getLast? = some y ∧
      ∀ x ∈ Γ, x ≠ y → 1 ≤ jumpsOut d (Pi.single 0 n, ins) x (l.count x) := by
  set ω : Stacks d := (Pi.single 0 n, ins) with hω
  set good : List (Site d) → Site d → Prop := fun m y =>
    ∃ Γ : List (Site d), Γ.IsChain Adj ∧ Γ.head? = some 0 ∧ Γ.getLast? = some y ∧
      ∀ x ∈ Γ, x ≠ y → 1 ≤ jumpsOut d ω x (m.count x) with hgood
  have hmono : ∀ (m : List (Site d)) a x,
      jumpsOut d ω x (m.count x) ≤ jumpsOut d ω x ((m ++ [a]).count x) := by
    intro m a x
    refine Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ?_))
    exact (List.sublist_append_left m [a]).count_le x
  have hkeep : ∀ m a y, good m y → good (m ++ [a]) y := by
    rintro m a y ⟨Γ, h1, h2, h3, h4⟩
    exact ⟨Γ, h1, h2, h3, fun x hx hxy => (h4 x hx hxy).trans (hmono m a x)⟩
  have main : ∀ m, Legal d V ω m → ∀ y,
      0 < ArwMonotonicity.count ((runList d ω m).1 y) ∨ 1 ≤ jumpsOut d ω y (m.count y) → good m y := by
    intro m
    induction m using List.reverseRecOn with
    | nil =>
      intro _ y hy
      have h0 : y = 0 := by
        by_contra h
        simp [runList, ArwMonotonicity.count, hω, h, jumpsOut] at hy
      subst h0
      exact ⟨[0], List.isChain_singleton _, rfl, rfl, fun x hx hx0 => by
        simp at hx
        exact absurd hx hx0⟩
    | append_singleton m a ih =>
      intro hm y hy
      obtain ⟨hm0, -, hact⟩ := (legal_snoc V ω m a).1 hm
      have hga : good m a := by
        refine ih hm0 a (Or.inl ?_)
        cases e : (runList d ω m).1 a with
        | none => simp [e, actives] at hact
        | some k =>
          rw [e] at hact
          exact hact
      have hidx : (runList d ω m).2 a = m.count a := runList_snd ω m a
      have hjumps : ∀ x, x ≠ a →
          jumpsOut d ω x ((m ++ [a]).count x) = jumpsOut d ω x (m.count x) := by
        intro x hx
        rw [List.count_append, List.count_singleton, ite_eq_right (by simpa using Ne.symm hx),
          add_zero]
      have hca : (m ++ [a]).count a = m.count a + 1 := by simp
      rw [runList_snoc] at hy
      simp only [toppleAt, hidx] at hy
      cases hi : ω.2 a (m.count a) with
      | none =>
        rw [hi] at hy
        simp only [useInstr] at hy
        by_cases hya : y = a
        · exact hkeep _ _ _ (hya ▸ hga)
        refine hkeep _ _ _ (ih hm0 y ?_)
        rwa [Function.update_of_ne hya, hjumps y hya] at hy
      | some p =>
        rw [hi] at hy
        simp only [useInstr] at hy
        by_cases hya : y = a
        · exact hkeep _ _ _ (hya ▸ hga)
        by_cases hyw : y = nbr a p
        · obtain ⟨Γ, h1, h2, h3, h4⟩ := hga
          have hja : 1 ≤ jumpsOut d ω a ((m ++ [a]).count a) := by
            rw [hca, jumpsOut_succ, hi]
            simp
          refine ⟨Γ ++ [y], ?_, ?_, List.getLast?_concat, fun x hx hxy => ?_⟩
          · refine h1.append (List.isChain_singleton _) fun u hu v hv => ?_
            rw [h3, Option.mem_some_iff] at hu
            simp only [List.head?_cons, Option.mem_some_iff] at hv
            rw [← hu, ← hv, hyw]
            exact (ArwStacks.Restrict.adj_iff _ _).2 ⟨p, rfl⟩
          · rw [List.head?_append, h2]
            rfl
          · rcases List.mem_append.1 hx with hx | hx
            · by_cases hxa : x = a
              · exact hxa ▸ hja
              · exact (h4 x hx hxa).trans (hmono m a x)
            · exact absurd (List.mem_singleton.1 hx) hxy
        refine hkeep _ _ _ (ih hm0 y ?_)
        rwa [Function.update_of_ne hyw, Function.update_of_ne hya, hjumps y hya] at hy
  exact main l hl y hy

theorem PathOut_holds : PathOut := by
  intro d _ lam _ V n ins hfin y _ hy
  obtain ⟨l, hl, hs⟩ := exists_stable_list V (Pi.single 0 n, ins) hfin
  have hj := jumps_of_stable lam V (Pi.single 0 n) ins l hl hs
  have hu : (fun z => (odoV d V (Pi.single 0 n, ins) z).toNat) = fun z => l.count z := by
    funext z
    rw [odoV_eq_count V (Pi.single 0 n, ins) l hl hs z, ENat.toNat_natCast]
  have hy' : 0 < ArwMonotonicity.count ((runList d (Pi.single 0 n, ins) l).1 y) ∨
      1 ≤ jumpsOut d (Pi.single 0 n, ins) y (l.count y) := by
    rcases hy with hy | hy
    · left
      have h1 := count_add_jumpsOut V (Pi.single 0 n, ins) l hl y
      rw [hu] at hy
      simp only [partCount] at hy h1
      omega
    · right
      rw [hj y] at hy
      exact_mod_cast hy
  obtain ⟨Γ, h1, h2, h3, h4⟩ := path_of_legal V n ins l hl y hy'
  refine ⟨Γ, h1, h2, h3, fun x hx hxy => ?_⟩
  rw [hj x]
  exact_mod_cast h4 x hx hxy

end ArwPoint
