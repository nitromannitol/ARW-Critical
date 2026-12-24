/-
The site of the proposal at an address one step below `u` is one step from the site at `u`.
-/
import HighDimSeeded.Lower.Cuts.AdjPath

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

lemma propSite_snoc (t : List (Fin 2) → TreeDatum d) (v : Torus d n) (u : List (Fin 2))
    (i : Fin 2) : propSite t v (u ++ [i]) = tstep (propSite t v u) ((t u).2 i).1 := by
  have snd : ∀ u : List (Fin 2), (u.foldl (fun (q : Torus d n × List (Fin 2)) i =>
      (tstep q.1 ((t q.2).2 i).1, q.2 ++ [i])) (v, [])).2 = u := by
    intro u
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u i ih => rw [List.foldl_append]; simp [ih]
  unfold propSite
  rw [List.foldl_append]
  simp [snd u]

end ArwHighDim.Seeded.Lower.LowerCut
