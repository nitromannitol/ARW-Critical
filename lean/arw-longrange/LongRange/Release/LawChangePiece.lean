/-
The law of the positions of the release tree: the map from the steps to the positions of the
addresses is a bijection, and by invariance under shifts a step is weighted by the kernel from the
position of the parent address.

Text: line 215.
-/
import LongRange.StageBReleaseStep

namespace ArwLongrange
namespace StageB
namespace Release

/-- A weight on one coordinate is split off when the function does not read it. -/
private lemma sum_update {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (i : ι) (j : V) (a : V → ℝ) (G : (ι → V) → ℝ) :
    ∑ W : ι → V, a (W i) * G (Function.update W i j) =
      (∑ v, a v) * ∑ z : ι → V, if z i = j then G z else 0 := by
  have key : ∀ (f : (ι → V) → ℝ), ∑ W, f W =
      ∑ v : V, ∑ t : ({l : ι // l ≠ i} → V), f ((Equiv.funSplitAt i V).symm (v, t)) := by
    intro f
    rw [← Fintype.sum_prod_type' (fun v t => f ((Equiv.funSplitAt i V).symm (v, t)))]
    exact ((Equiv.funSplitAt i V).symm.sum_comp f).symm
  have hat : ∀ (v : V) (t : {l : ι // l ≠ i} → V), (Equiv.funSplitAt i V).symm (v, t) i = v := by
    intro v t
    simp [Equiv.funSplitAt, Equiv.piSplitAt]
  have hup : ∀ (v : V) (t : {l : ι // l ≠ i} → V),
      Function.update ((Equiv.funSplitAt i V).symm (v, t)) i j =
        (Equiv.funSplitAt i V).symm (j, t) := by
    intro v t
    funext l
    by_cases h : l = i
    · subst h; rw [Function.update_self, hat]
    · rw [Function.update_of_ne h]
      simp [Equiv.funSplitAt, Equiv.piSplitAt, h]
  rw [key, key, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [hat, hup]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single j (fun u _ hu => Finset.sum_eq_zero fun t _ => ite_eq_right hu)
    (fun h => absurd (Finset.mem_univ j) h)]
  exact (Finset.sum_congr rfl fun t _ => ite_eq_left rfl).symm

/-- **The law of the positions.** -/
theorem LawChange_holds : LawChange := by
  intro V _ _ _ P D j hshift hsum F
  have hpos0 : ∀ Y : Fin (2 ^ D) → V, posY D j Y 0 = j := fun Y => by
    simp [posY, heapPos]
  have hposS : ∀ (Y : Fin (2 ^ D) → V) (l : Fin (2 ^ D)), l ≠ 0 →
      posY D j Y l = posY D j Y (halfAddr l) + Y l := by
    intro Y l hl
    obtain ⟨m, hm⟩ : ∃ m, l.val = m + 1 :=
      ⟨l.val - 1, by have := Fin.val_ne_zero_iff.2 hl; omega⟩
    have hY : (if h : m + 1 < 2 ^ D then Y ⟨m + 1, h⟩ else 0) = Y l := by
      rw [dite_eq_left_of_eq_true (by simp [← hm])]
      exact congrArg Y (Fin.ext hm.symm)
    show posY D j Y l.val = posY D j Y (l.val / 2) + Y l
    rw [hm, ← hY]
    unfold posY
    rw [heapPos]
  -- the positions, with the unused step of address zero kept in place
  let Ψ : (Fin (2 ^ D) → V) → (Fin (2 ^ D) → V) :=
    fun Y => Function.update (fun l => posY D j Y l) 0 (Y 0)
  have hX : ∀ Y, Function.update (Ψ Y) 0 j = fun l : Fin (2 ^ D) => posY D j Y l := by
    intro Y
    funext l
    by_cases h : l = 0
    · subst h; rw [Function.update_self]; exact (hpos0 Y).symm
    · rw [Function.update_of_ne h]; exact Function.update_of_ne h _ _
  have hbij : Function.Bijective Ψ := by
    refine Finite.surjective_iff_bijective.1 fun W => ?_
    let X := Function.update W 0 j
    let Y : Fin (2 ^ D) → V := fun l => if l = 0 then W 0 else W l - X (halfAddr l)
    have h : ∀ n (hn : n < 2 ^ D), posY D j Y n = X ⟨n, hn⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_cases h0 : (⟨n, hn⟩ : Fin (2 ^ D)) = 0
        · have : n = 0 := by simpa using congrArg Fin.val h0
          subst this
          rw [hpos0, h0]
          exact (Function.update_self (0 : Fin (2 ^ D)) j W).symm
        · have hn0 : n ≠ 0 := by simpa using Fin.val_ne_zero_iff.2 h0
          have hstep : posY D j Y n = posY D j Y (n / 2) + Y ⟨n, hn⟩ := hposS Y ⟨n, hn⟩ h0
          have hhalf : posY D j Y (n / 2) = X (halfAddr ⟨n, hn⟩) :=
            ih (n / 2) (by omega) (by omega)
          have hY : Y ⟨n, hn⟩ = W ⟨n, hn⟩ - X (halfAddr ⟨n, hn⟩) := ite_eq_right h0
          have hXn : X ⟨n, hn⟩ = W ⟨n, hn⟩ := Function.update_of_ne h0 _ _
          rw [hstep, hhalf, hY, hXn, add_sub_cancel]
    refine ⟨Y, funext fun l => ?_⟩
    by_cases hl : l = 0
    · subst hl
      exact (Function.update_self _ _ _).trans (ite_eq_left rfl)
    · exact (Function.update_of_ne hl _ _).trans
        ((h l.val l.isLt).trans (Function.update_of_ne hl _ _))
  have hw : ∀ Y, pathW P D Y = P 0 (Ψ Y 0) *
      ∏ l ∈ Finset.univ.erase 0,
        P (Function.update (Ψ Y) 0 j (halfAddr l)) (Function.update (Ψ Y) 0 j l) := by
    intro Y
    unfold pathW
    rw [← Finset.mul_prod_erase Finset.univ (fun l => P 0 (Y l)) (Finset.mem_univ 0)]
    have h0 : Ψ Y 0 = Y 0 := Function.update_self _ _ _
    rw [h0, hX]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    show P 0 (Y l) = P (posY D j Y (halfAddr l)) (posY D j Y l)
    rw [hposS Y l (Finset.ne_of_mem_erase hl), add_comm]
    simpa using (hshift 0 (Y l) (posY D j Y (halfAddr l))).symm
  let G : (Fin (2 ^ D) → V) → ℝ :=
    fun z => (∏ l ∈ Finset.univ.erase 0, P (z (halfAddr l)) (z l)) * F z
  calc ∑ Y, pathW P D Y * F (fun l => posY D j Y l)
      = ∑ Y, P 0 (Ψ Y 0) * G (Function.update (Ψ Y) 0 j) := by
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [hw, mul_assoc]
        simp only [G, hX]
    _ = ∑ W : Fin (2 ^ D) → V, P 0 (W 0) * G (Function.update W 0 j) :=
        Fintype.sum_bijective Ψ hbij _ _ fun _ => rfl
    _ = ∑ z : Fin (2 ^ D) → V, if z 0 = j then G z else 0 := by
        rw [sum_update 0 j (P 0) G, hsum, one_mul]
    _ = _ := Finset.sum_congr rfl fun z _ => by
        simp only [G, ite_mul, zero_mul]

end Release
end StageB
end ArwLongrange
