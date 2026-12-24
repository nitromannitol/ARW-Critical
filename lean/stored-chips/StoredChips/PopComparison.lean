import StoredChips.Network
import ArwStacks.PopCompare

/-!
The comparison with the popped lists, for states with heights.

Taken from `ArwStacks/PopCompare.lean` (`PopCompare_holds`), whose lemmas on signed counts are
used as they are. What changes: `z - b(z)` is nondecreasing because the heights rise by at most `1`.
-/

open MeasureTheory ProbabilityTheory
open scoped Classical
open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht] [MeasurableSingletonClass Ht]
  {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-! ### `z - b(z)` -/

lemma seq_mono (s : Seq Ht) : Monotone fun k : ℤ => k - (hgt (s k) : ℤ) :=
  monotone_int_of_le_succ fun k => by
    have := s.2 k
    show k - (hgt (s k) : ℤ) ≤ k + 1 - (hgt (s (k + 1)) : ℤ)
    omega

lemma move_apply (s : Seq Ht) (n k : ℤ) : s.move n k = s (n + k) := rfl

omit [Fintype V] [DecidableEq V] in
lemma dep_mono (b : Bits Ht V) {z w : V → ℤ} (h : z ≤ w) : dep b z ≤ dep b w :=
  fun i => seq_mono (b i) (h i)

variable (net : Net V A)

/-! ### Cycle popping -/

theorem PopCompare_holds : PopCompare Ht net := by
  intro ω t z z' hk hz hz'
  dsimp only
  set κ : V → ℤ := fun i => (net.kappa ω.1 i : ℤ) with hκ
  have hpops : net.PopsTo ω.1 (net.kappa ω.1) := by
    unfold ArwStacks.Net.kappa
    rw [dite_eq_left hk]
    exact hk.choose_spec
  have hflux : ∀ j, net.arr ω.1 (-κ) j = -κ j := fun j => Compare.arr_neg net ω.1 _ hpops.1 j
  -- the environment shifted by `-κ` at every index
  set eh : Dirs A := fun i l => ω.1 i (l - κ i) with heh
  set bh : Bits Ht V := fun i => (ω.2 i).move (-κ i) with hbh
  have hb : (Net.popped net ω).2 = bh := rfl
  have hbv : ∀ (i : V) (l : ℤ), bh i l = ω.2 i (l - κ i) := fun i l => by
    rw [hbh]
    show ω.2 i (-κ i + l) = _
    rw [neg_add_eq_sub]
  have he : ∀ i, ∀ l ≤ 0, (Net.popped net ω).1 i l = eh i l := by
    intro i l hl
    simp only [Net.popped, ite_eq_left hl, heh, hκ]
  have harr : ∀ y : V → ℤ, ∀ j, net.arr eh y j = net.arr ω.1 (y - κ) j + κ j := by
    intro y j
    have h := hflux j
    unfold ArwStacks.Net.arr at h ⊢
    simp only [heh, Compare.count_shift, Pi.sub_apply]
    rw [Finset.sum_sub_distrib]
    simp only [Pi.neg_apply] at h
    rw [h]; ring
  have hdep : ∀ x : V → ℤ, dep bh x = dep ω.2 (x - κ) + κ := by
    intro x
    funext i
    simp only [dep, bit, hbv, Pi.sub_apply, Pi.add_apply]
    ring
  have hsuper : ∀ x, Net.Super net (eh, bh) t x ↔ Net.Super net ω t (x - κ) := by
    intro x
    refine forall_congr' fun j => ?_
    show t j + net.arr eh (dep bh x) j ≤ x j ↔ t j + net.arr ω.1 (dep ω.2 (x - κ)) j ≤ x j - κ j
    rw [harr, hdep, add_sub_cancel_right]
    omega
  have hagree : ∀ x : V → ℤ, dep bh x ≤ 0 →
      (Net.Super net (Net.popped net ω) t x ↔ Net.Super net (eh, bh) t x) := by
    intro x hx
    refine forall_congr' fun j => ?_
    have : net.arr (Net.popped net ω).1 (dep bh x) j = net.arr eh (dep bh x) j :=
      Finset.sum_congr rfl fun i _ => Compare.count_congr (he i) _ (hx i)
    show t j + net.arr (Net.popped net ω).1 (dep bh x) j ≤ x j
      ↔ t j + net.arr eh (dep bh x) j ≤ x j
    rw [this]
  -- the least supersolution of the shifted environment
  have hzh : IsLeast {x | Net.Super net (eh, bh) t x} (z + κ) := by
    refine ⟨?_, fun x hx => ?_⟩
    · show Net.Super net (eh, bh) t (z + κ)
      rw [hsuper, add_sub_cancel_right]
      exact hz.1
    · exact le_sub_iff_add_le.1 (hz.2 ((hsuper x).1 hx))
  have hyh : dep bh (z + κ) = dep ω.2 z + κ := by rw [hdep, add_sub_cancel_right]
  rw [hb]
  refine ⟨fun hy' => ?_, fun hy => ?_⟩
  · have h1 : z + κ ≤ z' := hzh.2 ((hagree z' hy').1 hz'.1)
    have h2 : dep bh (z + κ) ≤ 0 := (dep_mono bh h1).trans hy'
    have h3 : z' ≤ z + κ := hz'.2 ((hagree _ h2).2 hzh.1)
    have hzz : z' = z + κ := le_antisymm h3 h1
    have hyy : dep bh z' = dep ω.2 z + κ := by rw [hzz, hyh]
    refine ⟨by rw [hyy, add_sub_cancel_right], fun i => ?_, fun i S => ?_⟩
    · simp only [hbv, hzz, Pi.add_apply, add_sub_cancel_right]
    · have hi : dep bh z' i ≤ 0 := hy' i
      have hc : count ((Net.popped net ω).1 i) S (dep bh z' i)
          = count (ω.1 i) S (dep ω.2 z i) - count (ω.1 i) S (-κ i) := by
        rw [Compare.count_congr (he i) S hi]
        simp only [heh, Compare.count_shift, hyy, Pi.add_apply, add_sub_cancel_right]
      have hbd := Compare.count_neg_bounds (ω.1 i) S (net.kappa ω.1 i)
      rw [hc, sub_sub_cancel, abs_le]
      simp only [hκ]
      omega
  · have h2 : dep bh (z + κ) ≤ 0 := by rw [hyh]; exact hy
    have h3 : z' ≤ z + κ := hz'.2 ((hagree _ h2).2 hzh.1)
    exact (dep_mono bh h3).trans_eq hyh

end HeightStacks
