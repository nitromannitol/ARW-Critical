/-
The release read as a tree (`runLevels`): the addresses of each depth, and what the run reads.
-/
import HighDimSeeded.Lower.Defs3

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

open ArwMonotonicity ArwDensity ArwThreshold

variable {V : Type} [DecidableEq V]

lemma runKids_length (w : List (Fin 2)) (c : NodeDatum) (k : ℕ) :
    ∀ u ∈ runKids w c k, u.length = w.length + 1 := by
  intro u hu
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
  simp

/-- One delivery changes the state at one site and appends addresses of the next depth. -/
private lemma runDeliver_spec (π : List (Fin 2) → V) (H : Finset V)
    (D : List (Fin 2) → NodeDatum) (q : Conf V × List (List (Fin 2))) (w : List (Fin 2)) :
    (∀ x, x ≠ π w → (runDeliver π H D q w).1 x = q.1 x) ∧
      ∀ u ∈ (runDeliver π H D q w).2, u ∈ q.2 ∨ u.length = w.length + 1 := by
  unfold runDeliver
  split <;> refine ⟨fun x hx => Function.update_of_ne hx _ _, fun u hu => ?_⟩ <;>
    exact (List.mem_append.1 hu).imp id (runKids_length _ _ _ u)

private lemma runFold_length (π : List (Fin 2) → V) (H : Finset V)
    (D : List (Fin 2) → NodeDatum) (n : ℕ) (l : List (List (Fin 2)))
    (q : Conf V × List (List (Fin 2))) (hl : ∀ w ∈ l, w.length = n)
    (hq : ∀ u ∈ q.2, u.length = n + 1) :
    ∀ u ∈ (l.foldl (runDeliver π H D) q).2, u.length = n + 1 := by
  induction l generalizing q with
  | nil => exact hq
  | cons w l ih =>
    refine ih _ (fun v hv => hl v (List.mem_cons_of_mem _ hv)) fun u hu => ?_
    rcases (runDeliver_spec π H D q w).2 u hu with h | h
    · exact hq u h
    · rw [h, hl w List.mem_cons_self]

lemma runLevels_length (π : List (Fin 2) → V) (H : Finset V) (D : List (Fin 2) → NodeDatum)
    (st : Conf V) (k : ℕ) : ∀ w ∈ (runLevels π H D st k).2, w.length = k + 1 := by
  induction k with
  | zero => exact runKids_length [] _ _
  | succ k ih =>
    exact runFold_length π H D (k + 1) _ _ ih fun u hu => absurd hu List.not_mem_nil

private lemma runFold_apply (π : List (Fin 2) → V) (H : Finset V)
    (D : List (Fin 2) → NodeDatum) (x : V) (l : List (List (Fin 2)))
    (q : Conf V × List (List (Fin 2))) (hl : ∀ w ∈ l, π w ≠ x) :
    (l.foldl (runDeliver π H D) q).1 x = q.1 x := by
  induction l generalizing q with
  | nil => rfl
  | cons w l ih =>
    rw [List.foldl_cons, ih _ fun v hv => hl v (List.mem_cons_of_mem _ hv)]
    exact (runDeliver_spec π H D q w).1 x (hl w List.mem_cons_self).symm

/-- A site which no address of positive depth `≤ k` maps to keeps its state after depth `0`. -/
lemma runLevels_apply (π : List (Fin 2) → V) (H : Finset V) (D : List (Fin 2) → NodeDatum)
    (st : Conf V) (x : V) (k : ℕ) (hx : ∀ w, w ≠ [] → w.length ≤ k → π w ≠ x) :
    (runLevels π H D st k).1 x = (runLevels π H D st 0).1 x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine (runFold_apply π H D x _ _ fun w hw => ?_).trans
      (ih fun w h0 hk => hx w h0 (hk.trans k.le_succ))
    have h := runLevels_length π H D st k w hw
    exact hx w (by rintro rfl; simp at h) h.le

private lemma runFold_congr (π π' : List (Fin 2) → V) (H : Finset V)
    (D : List (Fin 2) → NodeDatum) (N : Set V) (l : List (List (Fin 2)))
    (q q' : Conf V × List (List (Fin 2))) (hl : ∀ w ∈ l, π' w = π w ∧ π w ∈ N)
    (h2 : q'.2 = q.2) (h1 : ∀ x ∈ N, q'.1 x = q.1 x) :
    (l.foldl (runDeliver π' H D) q').2 = (l.foldl (runDeliver π H D) q).2 ∧
      ∀ x ∈ N, (l.foldl (runDeliver π' H D) q').1 x = (l.foldl (runDeliver π H D) q).1 x := by
  induction l generalizing q q' with
  | nil => exact ⟨h2, h1⟩
  | cons w l ih =>
    obtain ⟨hπ, hN⟩ := hl w List.mem_cons_self
    have h3 : q'.1 (π w) = q.1 (π w) := h1 _ hN
    have step : (runDeliver π' H D q' w).2 = (runDeliver π H D q w).2 ∧
        ∀ x ∈ N, (runDeliver π' H D q' w).1 x = (runDeliver π H D q w).1 x := by
      unfold runDeliver
      rw [hπ, h3, h2]
      split <;> refine ⟨rfl, fun x hx => ?_⟩ <;> dsimp only <;>
        rw [Function.update_apply, Function.update_apply, h1 x hx]
    exact ih _ _ (fun v hv => hl v (List.mem_cons_of_mem _ hv)) step.1 step.2

/-- The run up to depth `b` reads the sites of the addresses of length `≤ b` and the start state on
a set `N` which holds these sites. -/
lemma runLevels_congr (π π' : List (Fin 2) → V) (H : Finset V) (D : List (Fin 2) → NodeDatum)
    (st st' : Conf V) (N : Set V) (b : ℕ)
    (hπ : ∀ w : List (Fin 2), w.length ≤ b → π' w = π w ∧ π w ∈ N)
    (hst : ∀ x ∈ N, st' x = st x) (k : ℕ) (hk : k ≤ b) :
    (runLevels π' H D st' k).2 = (runLevels π H D st k).2 ∧
      ∀ x ∈ N, (runLevels π' H D st' k).1 x = (runLevels π H D st k).1 x := by
  induction k with
  | zero =>
    refine ⟨rfl, fun x hx => ?_⟩
    show Function.update st' (π' []) _ x = Function.update st (π []) _ x
    rw [(hπ [] (Nat.zero_le _)).1, Function.update_apply, Function.update_apply, hst x hx]
  | succ k ih =>
    obtain ⟨e2, e1⟩ := ih (k.le_succ.trans hk)
    have hl : ∀ w ∈ (runLevels π H D st k).2, π' w = π w ∧ π w ∈ N := fun w hw =>
      hπ w (by rw [runLevels_length π H D st k w hw]; exact hk)
    have h := runFold_congr π π' H D N (runLevels π H D st k).2 ((runLevels π H D st k).1, [])
      ((runLevels π' H D st' k).1, []) hl rfl e1
    simpa only [runLevels, e2] using h

end ArwHighDim.Seeded.Lower.LowerCut
