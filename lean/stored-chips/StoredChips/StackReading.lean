import StoredChips.StackReadingLeastAction
import StoredChips.Claims.LeastSolutions
import StoredChips.Claims.TwoSidedChain
import ArwStacks.BNet
import ArwStacks.OrdinaryTranslate

/-!
On the stacks, one particle more at `i` is the stabilization of the terminal
heights with one waiting particle at `i`, read from the unread letters and heights.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open ArwMonotonicity ArwDensity
open StoredChips (Rule State Heights run step receive neighbour)

namespace HeightStacks

variable {R : Rule} {d : ℕ} {W : Finset (Site d)}

/-! ### The stacks -/

/-- The second statement of `P5a`. -/
theorem P5aSplit_holds (h1b : T1b) (h31 : P3a1) : P5aSplit := by
  intro R d _ W
  have hst : Stationary (nuK R W) :=
    h31.2 (Fin (R.B + 1)) (siteLaw R) (h31.1 R).2 W
  have hall := h1b (Fin (R.B + 1)) W (fun _ => Fin d × Bool) (gridNet d W)
  have hex := hall.2.2.2.2 (nuK R W) hst (ArwStacks.GridTransient_holds d W)
  refine (cond_absolutelyContinuous).ae_le ?_
  filter_upwards [hex] with ω hω t i
  have hleast : ∀ s : W → ℤ,
      IsLeast {z | (gridNet d W).Super ω s z} ((gridNet d W).zsol ω s) := by
    intro s
    have h := (hω s).1
    unfold Net.zsol ArwStacks.least
    rw [dite_eq_left h]
    exact h.choose_spec
  set z0 := (gridNet d W).zsol ω t with hz0
  set z1 := (gridNet d W).zsol ω (t + Pi.single i 1) with hz1def
  have hsol0 : ∀ j, t j + (gridNet d W).arr ω.1 (dep ω.2 z0) j = z0 j :=
    (hall.2.1 ω t z0).1 (hleast t)
  have h01 : z0 ≤ z1 :=
    ((hall.2.2.1 ω t (t + Pi.single i 1) z0 z1
      (le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one))).1 (hleast _) (hleast _)).1
  set C : W → ℕ := fun j => (z1 j - z0 j).toNat with hCdef
  have hz1 : ∀ j, z1 j = z0 j + C j := by
    intro j
    have : z0 j ≤ z1 j := h01 j
    simp only [hCdef]
    omega
  set e := (gridNet d W).restDirs ω t with he
  set b := (gridNet d W).restHeights ω t with hbdef
  have hbv : ∀ j (n : ℕ), b j n = ω.2 j (z0 j + n) := fun _ _ => rfl
  have hb : ∀ j n, (b j (n + 1) : ℕ) ≤ b j n + 1 := by
    intro j n
    have := (ω.2 j).rise (z0 j + n)
    rw [hbv, hbv, Nat.cast_add_one, ← add_assoc]
    exact this
  have hdep : ∀ c : W → ℕ, dep ω.2 (fun j => z0 j + c j)
      = dep ω.2 z0 + fun j => (dSeq b j (c j) : ℤ) := by
    intro c
    funext j
    have h2 := height_le b hb j (Nat.zero_le (c j))
    have h3 : (dSeq b j (c j) : ℤ) = c j + (b j 0 : ℕ) - (b j (c j) : ℕ) := by
      unfold dSeq
      omega
    have h4 : b j 0 = ω.2 j (z0 j) := by rw [hbv, Nat.cast_zero, add_zero]
    simp only [dep, bit, hgt_fin, Pi.sub_apply, Pi.add_apply, h3, h4, hbv j (c j)]
    ring
  have harr : ∀ (c : W → ℕ) (j : W),
      (gridNet d W).arr ω.1 (dep ω.2 (fun j => z0 j + c j)) j
        = (gridNet d W).arr ω.1 (dep ω.2 z0) j + (arrN e (fun l => dSeq b l (c l)) j : ℕ) := by
    intro c j
    rw [hdep, ArwStacks.Ord.arr_add, Pi.add_apply]
    exact congrArg _ (arr_eq_arrN _ _ _)
  have hδ : ∀ j, (((Pi.single i 1 : W → ℕ) j : ℕ) : ℤ) = (Pi.single i 1 : W → ℤ) j := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have hC : ∀ j, C j = (Pi.single i 1 : W → ℕ) j + arrN e (fun l => dSeq b l (C l)) j := by
    intro j
    have h1 : ∀ j, (t + (Pi.single i 1 : W → ℤ)) j
        + (gridNet d W).arr ω.1 (dep ω.2 z1) j = z1 j :=
      (hall.2.1 ω _ z1).1 (hleast _)
    have h2 := h1 j
    rw [show z1 = fun j => z0 j + (C j : ℤ) from funext hz1, harr, Pi.add_apply] at h2
    dsimp only at h2
    have := hsol0 j
    have := hδ j
    omega
  have hmin : ∀ c : W → ℕ,
      (∀ j, (Pi.single i 1 : W → ℕ) j + arrN e (fun l => dSeq b l (c l)) j ≤ c j) → C ≤ c := by
    intro c hc j
    have hs : (gridNet d W).Super ω (t + Pi.single i 1) fun j => z0 j + c j := by
      intro x
      rw [harr, Pi.add_apply]
      dsimp only
      have := hsol0 x
      have := hδ x
      have := hc x
      omega
    have h1 : z1 j ≤ z0 j + c j := (hleast _).2 hs j
    have := hz1 j
    dsimp only
    omega
  obtain ⟨k, hk⟩ := fwd_least (R := R) e b (Pi.single i 1) C hb hC hmin
  have h0 : (gridNet d W).eta ω t = fun j => b j 0 := by
    funext j
    rw [hbv, Nat.cast_zero, add_zero]
    rfl
  have h1 : (gridNet d W).eta ω (t + Pi.single i 1) = fun j => b j (C j) := by
    funext j
    change ω.2 j (z1 j) = ω.2 j (z0 j + C j)
    rw [hz1]
  refine ⟨k, ?_⟩
  rw [h0, h1]
  exact hk

/-- Proof of `P5a`, from `T1b` and `P3a1`. -/
theorem P5a_holds (h1b : T1b) (h31 : P3a1) : P5a := ⟨P5aRun_holds, P5aSplit_holds h1b h31⟩

end HeightStacks
