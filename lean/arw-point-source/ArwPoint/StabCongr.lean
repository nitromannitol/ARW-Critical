/-
The stabilization of a finite set `V` of sites by activated random walk depends only on the
numbers of particles and on the instructions at the sites of `V`.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

private lemma runList_snoc_eq (ω : Stacks d) (l : List (Site d)) (x : Site d) :
    runList d ω (l ++ [x]) = toppleAt d ω (runList d ω l) x := by
  simp [runList, List.foldl_append]

private lemma useInstr_congr_on (V : Set (Site d)) (x : Site d) (hx : x ∈ V) (m : Instr d)
    (η η' : Site d → Option ℕ) (h : ∀ w ∈ V, η w = η' w) :
    ∀ w ∈ V, useInstr d x m η w = useInstr d x m η' w := by
  intro w hw
  cases m with
  | none => simp only [useInstr, Function.update_apply, h x hx, h w hw]
  | some p =>
    simp only [useInstr, Function.update_apply]
    by_cases hwn : w = nbr x p
    · subst hwn
      simp only [ite_true, h x hx, h _ hw]
    · simp only [hwn, ite_false, h x hx, h w hw]

/-- Two inputs which agree on `V` give, along a list of sites of `V`, the same states on `V` and
the same numbers of instructions used. -/
theorem runList_congr_stacks (V : Finset (Site d)) (ω ω' : Stacks d)
    (hω : ∀ y ∈ V, ω.1 y = ω'.1 y ∧ ω.2 y = ω'.2 y) (l : List (Site d)) (hl : ∀ x ∈ l, x ∈ V) :
    (∀ w ∈ V, (runList d ω l).1 w = (runList d ω' l).1 w) ∧
      (runList d ω l).2 = (runList d ω' l).2 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun w hw => by simp [runList, (hω w hw).1], rfl⟩
  | append_singleton l x ih =>
    have hx : x ∈ V := hl x (by simp)
    obtain ⟨h1, h2⟩ := ih fun y hy => hl y (List.mem_append_left _ hy)
    rw [runList_snoc_eq, runList_snoc_eq]
    refine ⟨?_, by simp only [toppleAt, h2]⟩
    simp only [toppleAt, ← h2, ← (hω x hx).2]
    exact useInstr_congr_on (V : Set (Site d)) x hx _ _ _ h1

private lemma legal_congr_on (V : Finset (Site d)) (ω ω' : Stacks d)
    (hω : ∀ y ∈ V, ω.1 y = ω'.1 y ∧ ω.2 y = ω'.2 y) (l : List (Site d))
    (hl : Legal d V ω l) : Legal d V ω' l := by
  intro k hk
  obtain ⟨a, b⟩ := hl k hk
  have hmem : ∀ x ∈ l.take k, x ∈ V := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.getElem_take]
    exact (hl i (lt_of_lt_of_le hi (List.length_take_le' k l))).1
  refine ⟨a, ?_⟩
  rw [← (runList_congr_stacks V ω ω' hω _ hmem).1 _ a]
  exact b

/-- The odometer of `V` depends only on the input on `V`. -/
theorem odoV_congr_on (V : Finset (Site d)) (ω ω' : Stacks d)
    (hω : ∀ y ∈ V, ω.1 y = ω'.1 y ∧ ω.2 y = ω'.2 y) (x : Site d) :
    odoV d V ω x = odoV d V ω' x := by
  have hω' : ∀ y ∈ V, ω'.1 y = ω.1 y ∧ ω'.2 y = ω.2 y :=
    fun y hy => ⟨(hω y hy).1.symm, (hω y hy).2.symm⟩
  refine le_antisymm (iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => ?_)
  · exact le_iSup₂_of_le l (legal_congr_on V ω ω' hω l hl) le_rfl
  · exact le_iSup₂_of_le l (legal_congr_on V ω' ω hω' l hl) le_rfl

/-- A site outside `V` is never toppled. -/
private theorem odoV_eq_zero_outside (V : Finset (Site d)) (ω : Stacks d) (x : Site d) (hx : x ∉ V) :
    odoV d V ω x = 0 := by
  refine le_antisymm (iSup₂_le fun l hl => ?_) zero_le
  have : x ∉ l := by
    intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
    exact hx (hl i hi).1
  simp [List.count_eq_zero_of_not_mem this]

variable [NeZero d] (lam : ℝ)

/-- The number of jumps from `x` depends only on the input on `V` and at `x`. -/
theorem jumps_congr_on (V : Finset (Site d)) (h h' : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d)
    (hω : ∀ y ∈ V, h y = h' y ∧ ins y = ins' y) (x : Site d) :
    (arwModel d lam).jumps V h ins x = (arwModel d lam).jumps V h' ins' x := by
  have ho : odoV d V (h, ins) x = odoV d V (h', ins') x := odoV_congr_on V (h, ins) (h', ins') hω x
  show (if odoV d V (h, ins) x = ⊤ then ⊤
      else (jumpsOut d (h, ins) x (odoV d V (h, ins) x).toNat : ℕ∞))
    = if odoV d V (h', ins') x = ⊤ then ⊤
      else (jumpsOut d (h', ins') x (odoV d V (h', ins') x).toNat : ℕ∞)
  rw [← ho]
  by_cases hx : x ∈ V
  · simp only [jumpsOut, (hω x hx).2]
  · simp [odoV_eq_zero_outside V (h, ins) x hx, jumpsOut]

/-- The occupation after the stabilization of `V` depends only on the input on `V`. -/
theorem occ_congr_on (V : Finset (Site d)) (h h' : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d)
    (hω : ∀ y ∈ V, h y = h' y ∧ ins y = ins' y) (x : Site d) :
    (arwModel d lam).occ V h ins x = (arwModel d lam).occ V h' ins' x := by
  show finalOcc d V (h, ins) x = finalOcc d V (h', ins') x
  unfold finalOcc
  refine decide_eq_decide.2 (and_congr_right fun hx => ?_)
  have ho : (fun y => (odoV d V (h, ins) y).toNat) = fun y => (odoV d V (h', ins') y).toNat := by
    funext y
    rw [odoV_congr_on V (h, ins) (h', ins') hω y]
  have hj : ∀ y, jumpsTo d (h, ins) y x ((odoV d V (h', ins') y).toNat)
      = jumpsTo d (h', ins') y x ((odoV d V (h', ins') y).toNat) := by
    intro y
    by_cases hy : y ∈ V
    · simp only [jumpsTo, (hω y hy).2]
    · simp [odoV_eq_zero_outside V (h', ins') y hy, jumpsTo]
  have hp : partCount d (h, ins) (fun y => (odoV d V (h', ins') y).toNat) x
      = partCount d (h', ins') (fun y => (odoV d V (h', ins') y).toNat) x := by
    simp only [partCount, hj, (hω x hx).1, jumpsOut, (hω x hx).2]
  rw [ho, hp]

theorem StabCongr_holds : StabCongr := by
  intro d _ lam N M R ν0 ν0' ω t hν hs
  have hsub : ∀ w ∈ nbox (0 : Site d) (N - 1), w ∈ nbox (0 : Site d) N := by
    intro w hw
    simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc] at hw ⊢
    intro i
    have := hw i
    omega
  have hin : ∀ w ∈ nbox (0 : Site d) N, input ν0 t.S w = input ν0' t.S w := by
    intro w hw
    simp only [input, hν w hw]
  refine ⟨hs.domain, hs.seed, hs.vanish, hs.cap, fun x hx hxV => ?_, fun Q hQ hQV hQB x hx => ?_⟩
  · rw [← hin x (hsub x hx)]
    exact hs.balance x hx hxV
  · have hag : ∀ y ∈ Q,
        (fun z => input ν0 t.S z + arrivals ((arwModel d lam).arrow ω) t.u
            ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z) y
          = (fun z => input ν0' t.S z + arrivals ((arwModel d lam).arrow ω) t.u
            ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z) y
        ∧ ω y = ω y := by
      intro y hy
      refine ⟨?_, rfl⟩
      simp only [hin y (hsub y (hQB hy))]
    have h := hs.stab Q hQ hQV hQB x hx
    exact ⟨h.1.trans (jumps_congr_on lam Q _ _ _ _ hag x),
      h.2.trans (occ_congr_on lam Q _ _ _ _ hag x)⟩

end ArwPoint
