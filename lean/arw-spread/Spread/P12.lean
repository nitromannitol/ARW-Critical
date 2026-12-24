/-
If the stabilization of the box of radius `3R` uses no instruction in the shell between the
boxes of radius `2R` and `3R`, and all particles start in the box of radius `R`, then the
stabilization of `ℤ^d` uses no instruction outside the box of radius `2R`.
-/
import Spread.Pieces
import ArwDensity.Conservation

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- Boxes grow with the radius. -/
private lemma box_mono' {d m n : ℕ} (h : m ≤ n) : box d m ⊆ box d n := by
  intro x hx
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  constructor <;> omega

/-- A neighbour of a site of the box of radius `n` lies in the box of radius `n + 1`. -/
private lemma nbr_mem_box {d n : ℕ} {b : Site d} (hb : b ∈ box d n) (p : Fin d × Bool) :
    nbr b p ∈ box d (n + 1) := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb i)
  unfold nbr
  by_cases h' : i = p.1
  · subst h'
    rw [Function.update_self]
    cases p.2 <;> simp <;> omega
  · rw [Function.update_of_ne h']
    push_cast
    constructor <;> omega

/-- A site which is not toppled in a list, and to which no toppled site can send a particle,
keeps its initial particles. -/
private lemma run_fst_eq {d : ℕ} (ω : Stacks d) (y : Site d) :
    ∀ m : List (Site d), y ∉ m → (∀ b ∈ m, ∀ p, nbr b p ≠ y) →
      (runList d ω m).1 y = some (ω.1 y) := by
  intro m
  induction m using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton m a ih =>
    intro hy hn
    have hya : y ≠ a := fun h => hy (by simp [h])
    have h1 := ih (fun h => hy (List.mem_append_left _ h))
      (fun b hb => hn b (List.mem_append_left _ hb))
    have hna : ∀ p, y ≠ nbr a p := fun p => (hn a (by simp) p).symm
    rw [runList_snoc]
    simp only [toppleAt]
    cases ω.2 a ((runList d ω m).2 a) with
    | none =>
      simp only [useInstr]
      rw [Function.update_of_ne hya, h1]
    | some p =>
      simp only [useInstr]
      rw [Function.update_of_ne (hna p), Function.update_of_ne hya, h1]

/-- Under the hypotheses of `StableVolume`, every legal list topples only sites of the box of
radius `2R`. -/
private lemma letters_mem {d : ℕ} {ω : Stacks d} {R : ℕ} (hR : 1 ≤ R)
    (h0 : ∀ x ∉ box d R, ω.1 x = 0)
    (hz : ∀ x ∈ box d (3 * R), x ∉ box d (2 * R) → odoV d (box d (3 * R)) ω x = 0)
    (V : Finset (Site d)) (m : List (Site d)) (hm : Legal d V ω m) :
    ∀ a ∈ m, a ∈ box d (2 * R) := by
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m a ih =>
    obtain ⟨hm0, -, hact⟩ := (legal_snoc V ω m a).1 hm
    have ih := ih hm0
    have ha : a ∈ box d (2 * R) := by
      by_contra ha
      have haR : a ∉ box d R := fun h => ha (box_mono' (by omega) h)
      have hnot : a ∉ m := fun h => ha (ih a h)
      obtain ⟨b, hb, p, hbp⟩ : ∃ b ∈ m, ∃ p, nbr b p = a := by
        by_contra hc
        push Not at hc
        rw [run_fst_eq ω a m hnot hc, h0 a haR] at hact
        simp [actives] at hact
      have ha3 : a ∈ box d (3 * R) :=
        box_mono' (by omega) (hbp ▸ nbr_mem_box (ih b hb) p)
      have hmem : ∀ z ∈ m ++ [a], z ∈ box d (3 * R) := by
        intro z hz'
        rcases List.mem_append.1 hz' with hz' | hz'
        · exact box_mono' (by omega) (ih z hz')
        · rw [List.mem_singleton.1 hz']
          exact ha3
      have hl3 : Legal d (box d (3 * R)) ω (m ++ [a]) := fun k hk =>
        ⟨hmem _ (List.getElem_mem hk), (hm k hk).2⟩
      have hc : 1 ≤ (m ++ [a]).count a := List.count_pos_iff.2 (by simp)
      have h1 : (1 : ℕ∞) ≤ odoV d (box d (3 * R)) ω a :=
        le_trans (by exact_mod_cast hc)
          (le_iSup₂ (f := fun (l : List (Site d)) (_ : Legal d (box d (3 * R)) ω l) =>
            (l.count a : ℕ∞)) (m ++ [a]) hl3)
      rw [hz a ha3 ha] at h1
      simp at h1
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih x hx
    · rw [List.mem_singleton.1 hx]
      exact ha

/-- If all particles start in `B_R` and the stabilization of `B_{3R}` uses no instruction in
`B_{3R} \ B_{2R}`, then the stabilization of `ℤ^d` uses no instruction outside `B_{2R}`. -/
theorem StableVolume_holds : StableVolume := by
  intro d ω R hR h0 hz x hx
  unfold odometer odoV
  refine nonpos_iff_eq_zero.mp (iSup_le fun V => iSup₂_le fun l hl => ?_)
  rw [List.count_eq_zero.2 fun h => hx (letters_mem hR h0 hz V l hl x h)]
  simp

end ArwSpread
