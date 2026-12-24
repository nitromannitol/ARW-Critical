/-
The marked delivery of o.300 (the part `MarkStmt` of the cut of `RedirectTreeStmt`): the bits stay
`0` or asleep, a release which sleeps sends nothing, and if the release jumps and the final bit at
`j` is `1`, the last delivery to `j` which turns the bit from `0` to `1` is marked.
-/
import HighDimSeeded.Lower.Proofs.Shared.ReleaseTree
import HighDimSeeded.Lower.Proofs.Shared.TreeBits

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The last turn of the bit at `j` from `0` to `1` in a list of deliveries. -/
private lemma Mark_last (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n))
    (hc : ∀ x, c x = some 0 ∨ c x = none) (j : Torus d n) (h0 : c j = some 0)
    (l : List (Torus d n × List (Fin 2))) (h : bitsRun t c l j = none) :
    ∃ pre w post, l = pre ++ (j, w) :: post ∧ (t w).1 = true ∧ bitsRun t c pre j = some 0 ∧
      ∀ v ∈ post, v.1 = j → (t v.2).1 = true := by
  induction l using List.reverseRecOn with
  | nil => simp [bitsRun, h0] at h
  | append_singleton l x ih =>
    have e : bitsRun t c (l ++ [x]) =
        Function.update (bitsRun t c l) x.1 (if (t x.2).1 then none else some 0) := by
      simp [bitsRun, List.foldl_append]
    rw [e] at h
    have extend : bitsRun t c l j = none → (x.1 = j → (t x.2).1 = true) →
        ∃ pre w post, l ++ [x] = pre ++ (j, w) :: post ∧ (t w).1 = true ∧
          bitsRun t c pre j = some 0 ∧ ∀ v ∈ post, v.1 = j → (t v.2).1 = true := by
      intro hl hx
      obtain ⟨pre, w, post, rfl, hw, hpre, hpost⟩ := ih hl
      refine ⟨pre, w, post ++ [x], by simp, hw, hpre, fun v hv hvj => ?_⟩
      rcases List.mem_append.1 hv with hv | hv
      · exact hpost v hv hvj
      · rw [List.mem_singleton] at hv
        subst hv
        exact hx hvj
    by_cases hx : x.1 = j
    · have hb : (t x.2).1 = true := by
        rw [hx, Function.update_self] at h
        by_contra hb
        simp [hb] at h
      rcases bitsRun_stable t l c hc j with hl | hl
      · exact ⟨l, x.2, [], by rw [← hx], hb, hl, by simp⟩
      · exact extend hl fun _ => hb
    · rw [Function.update_of_ne (Ne.symm hx)] at h
      exact extend h fun hx' => absurd hx' hx

theorem MarkStmt_holds : MarkStmt := by
  intro d n st j hst b t
  have h0 : (treeLevels t st j 0).1 =
      Function.update st j (if (t []).1 then none else some 0) := rfl
  have hc : ∀ x, (treeLevels t st j 0).1 x = some 0 ∨ (treeLevels t st j 0).1 x = none := by
    intro x
    rw [h0]
    by_cases hx : x = j
    · subst hx
      rw [Function.update_self]
      split <;> simp
    · rw [Function.update_of_ne hx]
      exact hst.2 x hx
  have hend : endConf t st j b = bitsRun t (treeLevels t st j 0).1 (trace t st j b) :=
    levels_bits t st j b
  refine ⟨fun x => ?_, fun hroot => ?_, fun hroot hnone => ?_⟩
  · rw [hend]
    exact bitsRun_stable t _ _ hc x
  · induction b with
    | zero => simp [treeLevels, hroot, treeKids]
    | succ b ih =>
      rw [levels_succ, ih (levels_bits t st j b)]
      rfl
  · have hj : (treeLevels t st j 0).1 j = some 0 := by
      rw [h0]
      simp [hroot]
    rw [hend] at hnone
    obtain ⟨pre, w, post, e, hw, hpre, hpost⟩ := Mark_last t _ hc j hj _ hnone
    have hlen := trace_length t st j b (j, w) (by rw [e]; simp)
    exact ⟨w, hlen.1, hlen.2, hroot, pre, post, e, hw, hpre, hpost⟩

end ArwHighDim.Seeded.Lower.LowerCut
