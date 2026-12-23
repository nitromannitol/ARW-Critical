/-
On the event where the centred sums are small, the stopped exploration solves the equation without
bits, every count is positive, and the counts are close to the Green matrix applied to the source.
-/
import ArwStacks.InvCut

open Matrix

namespace ArwStacks

universe u v

namespace Inv

variable {W : Type u} [Fintype W] [DecidableEq W] {L : W → Type v} [∀ i, Fintype (L i)]

/-- The sum of the centred increments towards `x`, in terms of the arrivals. -/
private lemma tot_zinc (net : Net W L) (hinv : (1 - net.P) * net.green = 1)
    (hsym : ∀ i j, net.green i j = net.green j i) (f : Fut L) (r : W → ℕ) (x : W) :
    tot (zinc net x) f r
      = (net.green *ᵥ fun j => (arrF net f r j : ℝ) - (r j : ℝ)) x + (r x : ℝ) := by
  have hPG : net.P * net.green = net.green - 1 := by
    rw [sub_mul, one_mul] at hinv
    rw [← hinv, sub_sub_cancel]
  have hpsi : ∀ o : Option W, psi net x o = ∑ j, if o = some j then net.green j x else 0 := by
    intro o
    cases o with
    | none => simp [psi]
    | some a => simp [psi]
  have h1 : ∑ i, ∑ k ∈ Finset.range (r i), psi net x (net.head i (f i k))
      = ∑ j, net.green x j * (arrF net f r j : ℝ) := by
    simp only [hpsi, arrF, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero,
      Finset.mul_sum, mul_ite, mul_one, mul_zero]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [hsym j x]
  have h2 : ∑ i, (r i : ℝ) * (net.P *ᵥ fun j => net.green j x) i
      = (∑ j, net.green x j * (r j : ℝ)) - (r x : ℝ) := by
    have h : ∀ i, (net.P *ᵥ fun j => net.green j x) i
        = net.green x i - if i = x then 1 else 0 := by
      intro i
      have h3 : (net.P *ᵥ fun j => net.green j x) i = (net.P * net.green) i x := rfl
      rw [h3, hPG, Matrix.sub_apply, Matrix.one_apply, hsym i x]
    simp only [h, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
  have h4 : tot (zinc net x) f r
      = (∑ i, ∑ k ∈ Finset.range (r i), psi net x (net.head i (f i k)))
        - ∑ i, (r i : ℝ) * (net.P *ᵥ fun j => net.green j x) i := by
    simp only [tot, zinc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [h4, h1, h2]
  simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  ring

end Inv

open ArwStacks.Inv in
theorem InvSolves_holds (hexp : InvExplore.{u, v}) (hgreen : InvGreen.{u, v}) :
    InvSolves.{u, v} := by
  intro W _ _ L _ net htr hP w B Λ hB hΛ h hh f r hZ
  obtain ⟨hmax, hinv, -, hsym, -⟩ := hgreen W L net htr hP
  obtain ⟨-, hrun⟩ := hexp W L net w ⌈4 * B⌉₊
  obtain ⟨hcap, hpos, hstop, -⟩ := hrun f
  set d : W → ℝ := fun j => (w j : ℝ) + (arrF net f r j : ℝ) - (r j : ℝ) with hd
  set g : W → ℝ := -(net.green *ᵥ d) with hg
  -- `g` is the difference between the counts and their prediction
  have hgr : ∀ x, g x = (r x : ℝ) - h x - tot (zinc net x) f r := by
    intro x
    have h1 : d = (fun j => (w j : ℝ)) + fun j => (arrF net f r j : ℝ) - (r j : ℝ) :=
      funext fun j => add_sub_assoc _ _ _
    have h2 : h x = (net.green *ᵥ fun j => (w j : ℝ)) x := rfl
    rw [tot_zinc net hinv hsym, h2, hg, h1, Matrix.mulVec_add]
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  have hlap : ∀ i, g i - (net.P *ᵥ g) i = -d i := by
    have h1 : (1 - net.P) *ᵥ g = -d := by
      rw [hg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    intro i
    have := congrFun h1 i
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at this
  have hrM : ∀ i, r i ≤ ⌈4 * B⌉₊ := hcap _
  -- `g ≤ 0`, by the maximum principle
  have hg0 : ∀ i, g i ≤ 0 := by
    refine hmax g fun i hi => ?_
    rcases Nat.eq_zero_or_pos (r i) with h0 | h0
    · have h1 := hgr i
      rw [h0, Nat.cast_zero] at h1
      have h2 := (hh i).1
      have h3 := (abs_le.1 (hZ i)).1
      linarith
    · have h1 : (r i : ℤ) ≤ w i + arrF net f r i := hpos i h0
      have h2 : (r i : ℝ) ≤ (w i : ℝ) + (arrF net f r i : ℝ) := by exact_mod_cast h1
      have h3 := hlap i
      have h4 : 0 ≤ d i := by
        simp only [hd]
        linarith
      linarith
  have hlt : ∀ i, r i ≠ ⌈4 * B⌉₊ := by
    intro i hi
    have h1 : 4 * B ≤ (r i : ℝ) := by
      rw [hi]
      exact Nat.le_ceil _
    have h2 := hgr i
    have h3 := hg0 i
    have h4 := (hh i).2
    have h5 := (abs_le.1 (hZ i)).2
    linarith
  have hdone : ∀ i, w i + arrF net f r i ≤ r i :=
    hstop.resolve_right fun ⟨i, hi⟩ => hlt i hi
  have hd0 : ∀ i, d i ≤ 0 := by
    intro i
    have h1 : (w i : ℝ) + (arrF net f r i : ℝ) ≤ (r i : ℝ) := by exact_mod_cast hdone i
    simp only [hd]
    linarith
  -- `g ≥ 0`, by the maximum principle for `-g`
  have hg1 : ∀ i, -g i ≤ 0 := by
    refine hmax (-g) fun i _ => ?_
    have h1 := hlap i
    have h2 := hd0 i
    rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply]
    linarith
  have hgz : g = 0 := funext fun i => le_antisymm (hg0 i) (neg_nonpos.1 (hg1 i))
  have hr : ∀ i, (r i : ℝ) = h i + tot (zinc net i) f r := by
    intro i
    have h1 := hgr i
    rw [hgz, Pi.zero_apply] at h1
    linarith
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => ?_⟩
  · have h1 := hlap i
    rw [hgz, Matrix.mulVec_zero] at h1
    have h2 : d i = 0 := by
      simp only [Pi.zero_apply, sub_zero] at h1
      linarith
    have h3 : (w i : ℝ) + (arrF net f r i : ℝ) = (r i : ℝ) := by
      simp only [hd] at h2
      linarith
    exact_mod_cast h3
  · have h1 := (hh i).1
    have h2 := (abs_le.1 (hZ i)).1
    have h3 : (0 : ℝ) < (r i : ℝ) := by
      rw [hr i]
      linarith
    exact_mod_cast h3
  · rw [hr i, add_sub_cancel_left]
    exact hZ i

end ArwStacks
