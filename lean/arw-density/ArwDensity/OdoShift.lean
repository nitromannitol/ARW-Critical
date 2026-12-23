import ArwDensity.MissPieces
/-
Translating the numbers of particles and the instructions translates legal lists and their runs,
so the odometer is translated too.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal ENNReal

namespace ArwDensity

private lemma nbr_add {d : ℕ} (x z : Site d) (p : Fin d × Bool) : nbr (x + z) p = nbr x p + z := by
  funext i
  simp only [nbr, Pi.add_apply, Function.update_apply]
  split_ifs
  all_goals try subst i
  all_goals ring

private lemma useInstr_shift {d : ℕ} (x z y : Site d) (m : Instr d) (η : Site d → Option ℕ) :
    useInstr d x m (fun w => η (w + z)) y = useInstr d (x + z) m η (y + z) := by
  cases m with
  | none => simp only [useInstr, Function.update_apply, add_left_inj]
  | some p => simp only [useInstr, Function.update_apply, nbr_add, add_left_inj]

private lemma runList_concat {d : ℕ} (ω : Stacks d) (l : List (Site d)) (x : Site d) :
    runList d ω (l ++ [x]) = toppleAt d ω (runList d ω l) x := by
  simp [runList, List.foldl_append]

private lemma runList_shift {d : ℕ} (z : Site d) (ω : Stacks d) (l : List (Site d)) :
    (runList d (shiftStacks z ω) l).1 = (fun w => (runList d ω (l.map (· + z))).1 (w + z)) ∧
      (runList d (shiftStacks z ω) l).2 = fun w => (runList d ω (l.map (· + z))).2 (w + z) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton l x ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.map_append, List.map_singleton, runList_concat, runList_concat]
    constructor
    · funext y
      simp only [toppleAt, h1, h2]
      exact useInstr_shift x z y _ _
    · funext y
      simp only [toppleAt, h2, Function.update_apply, add_left_inj]

private lemma legal_shift {d : ℕ} (z : Site d) (ω : Stacks d) (V : Finset (Site d))
    (l : List (Site d)) :
    Legal d V (shiftStacks z ω) l ↔ Legal d (shift d z V) ω (l.map (· + z)) := by
  have hmem : ∀ w : Site d, w + z ∈ shift d z V ↔ w ∈ V := fun w =>
    Finset.mem_map' (Equiv.addRight z).toEmbedding
  have key : ∀ (k : ℕ) (h : k < l.length),
      (runList d (shiftStacks z ω) (l.take k)).1 l[k] =
        (runList d ω ((l.map (· + z)).take k)).1 (l[k] + z) := by
    intro k h
    rw [(runList_shift z ω (l.take k)).1, List.map_take]
  constructor
  · intro H k hk
    have hk' : k < l.length := by simpa using hk
    obtain ⟨a, b⟩ := H k hk'
    rw [List.getElem_map]
    exact ⟨(hmem _).2 a, key k hk' ▸ b⟩
  · intro H k hk
    have hk' : k < (l.map (· + z)).length := by simpa using hk
    obtain ⟨a, b⟩ := H k hk'
    rw [List.getElem_map] at a b
    exact ⟨(hmem _).1 a, (key k hk).symm ▸ b⟩

private lemma odoV_shift {d : ℕ} (z : Site d) (ω : Stacks d) (V : Finset (Site d)) (x : Site d) :
    odoV d V (shiftStacks z ω) x = odoV d (shift d z V) ω (x + z) := by
  have hc : ∀ l : List (Site d), (l.map (· + z)).count (x + z) = l.count x := fun l =>
    List.count_map_of_injective l (· + z) (add_left_injective z) x
  refine le_antisymm (iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => ?_)
  · exact le_iSup₂_of_le (l.map (· + z)) ((legal_shift z ω V l).1 hl) (by rw [hc])
  · have e : (l.map (· - z)).map (· + z) = l := by
      simp [Function.comp_def]
    refine le_iSup₂_of_le (l.map (· - z)) ((legal_shift z ω V _).2 (e.symm ▸ hl)) ?_
    rw [← hc, e]

theorem odoShift_holds : OdoShift := by
  intro d z ω x
  unfold odometer
  simp only [odoV_shift]
  exact (Equiv.addRight z).finsetCongr.iSup_comp (g := fun W => odoV d W ω (x + z))

end ArwDensity

#print axioms ArwDensity.odoShift_holds
