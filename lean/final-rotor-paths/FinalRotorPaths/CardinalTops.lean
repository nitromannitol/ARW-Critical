/-
Proposition `prop:cardinal`: the symmetries of the lattice keep the connectivity of comparison sets, and the column tops
are almost concave. The planar lemma on two interlaced sets is a hypothesis.
-/
import FinalRotorPaths.RowsCardinal

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor

/-- **C0.** The symmetries of the lattice. -/
theorem rowC0_holds : rowC0 := by
  intro σ hσ f hf w x hx y hy
  have hx' : σ x ∈ {z | f (z + σ w) < f z} := by
    show f (σ x + σ w) < f (σ x)
    rw [← map_add]; exact hx
  have hy' : σ y ∈ {z | f (z + σ w) < f z} := by
    show f (σ y + σ w) < f (σ y)
    rw [← map_add]; exact hy
  have h := Relation.ReflTransGen.lift (p := fun a b => b ∈ {x | (f ∘ σ) (x + w) < (f ∘ σ) x} ∧ (zd 2).Adj a b)
    σ.symm (fun a b hab => by
      refine ⟨?_, ?_⟩
      · show f (σ (σ.symm b + w)) < f (σ (σ.symm b))
        rw [map_add, AddEquiv.apply_symm_apply]; exact hab.1
      · refine (hσ _ _).1 ?_
        rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; exact hab.2) _ _ (hf (σ w) _ hx' _ hy')
  simpa only [Function.onFun, AddEquiv.symm_apply_apply] using h

private theorem tps_adj_sub (a b w : Z2) (h : (zd 2).Adj a b) : (zd 2).Adj (a - w) (b - w) := by
  rw [zd_adj_iff] at h ⊢
  simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h

/-- A column which meets a finite set has a top. -/
private theorem tps_colTop {S : Set Z2} (hS : S.Finite) {s : Z2} (hs : s ∈ S) : ∃ h, IsColTop S (s 0) h := by
  have he : ![s 0, s 1] = s := by
    ext i; fin_cases i <;> rfl
  have hfin : {h : ℤ | ![s 0, h] ∈ S}.Finite :=
    hS.preimage (fun a _ b _ hab => by simpa using congrFun hab 1)
  have hs' : s 1 ∈ {h : ℤ | ![s 0, h] ∈ S} := by
    show ![s 0, s 1] ∈ S
    rw [he]; exact hs
  obtain ⟨t, ht, hmax⟩ := Set.exists_max_image _ id hfin ⟨_, hs'⟩
  exact ⟨t, ht, fun h' hh' => hmax h' hh'⟩

/-- **C2.** The column tops are almost concave. -/
theorem rowC2_of (hT3 : rowT3) : rowC2 := by
  intro f hfin hcc i j p h1 h2 h3 h4 hp hij t1 t2 t3 t4
  by_contra hne
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = h2 - h1 + 1 := ⟨_, rfl⟩
  have hPc : NNConnected {x | f (x + ![p, q]) < f x} := hcc _
  have hNc : NNConnected {x | f x < f (x + ![p, q])} := by
    intro x hx y hy
    have key : ∀ z : Z2, f z < f (z + ![p, q]) → z + ![p, q] ∈ {y | f (y + -![p, q]) < f y} := by
      intro z hz
      show f (z + ![p, q] + -![p, q]) < f (z + ![p, q])
      rw [add_neg_cancel_right]; exact hz
    have h := Relation.ReflTransGen.lift
      (p := fun a b => b ∈ {x | f x < f (x + ![p, q])} ∧ (zd 2).Adj a b) (fun a => a - ![p, q])
      (fun a b hab => by
        refine ⟨?_, tps_adj_sub _ _ _ hab.2⟩
        show f (b - ![p, q]) < f (b - ![p, q] + ![p, q])
        rw [sub_add_cancel, sub_eq_add_neg]
        exact hab.1) _ _ (hcc (-![p, q]) _ (key x hx) _ (key y hy))
    simpa only [Function.onFun, add_sub_cancel_right] using h
  have hdisj : Disjoint {x | f (x + ![p, q]) < f x} {x | f x < f (x + ![p, q])} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd (show f (x + ![p, q]) < f x from hx) (not_lt.2 (le_of_lt hx'))
  -- the leftmost and the rightmost column of the support
  have hne' : {x | 0 < f x}.Nonempty := ⟨_, t1.1⟩
  obtain ⟨sl, hsl, hmin⟩ := Set.exists_min_image _ (fun x : Z2 => x 0) hfin hne'
  obtain ⟨sr, hsr, hmax⟩ := Set.exists_max_image _ (fun x : Z2 => x 0) hfin hne'
  obtain ⟨HL, tL⟩ := tps_colTop hfin hsl
  obtain ⟨HR, tR⟩ := tps_colTop hfin hsr
  have habove : ∀ col T h : ℤ, IsColTop {x | 0 < f x} col T → T < h → f ![col, h] = 0 := by
    intro col T h ht hlt
    by_contra h0
    have := ht.2 h (Nat.pos_of_ne_zero h0)
    omega
  have hout : ∀ col h : ℤ, col < sl 0 ∨ sr 0 < col → f ![col, h] = 0 := by
    intro col h hc
    by_contra h0
    have m1 : sl 0 ≤ col := by simpa using hmin ![col, h] (Nat.pos_of_ne_zero h0)
    have m2 : col ≤ sr 0 := by simpa using hmax ![col, h] (Nat.pos_of_ne_zero h0)
    omega
  have hadd : ∀ x y : ℤ, (![x, y] : Z2) + ![p, q] = ![x + p, y + q] := by
    intro x y
    ext k; fin_cases k <;> simp
  have hi0 : sl 0 ≤ i := by simpa using hmin _ t1.1
  have hj0 : j + p ≤ sr 0 := by simpa using hmax _ t4.1
  have pos : ∀ x : Z2, x ∈ {x | 0 < f x} → 0 < f x := fun _ h => h
  refine hT3 _ _ hPc hNc hdisj ![sl 0 - p, HL - q] ![i, h1] ![j, h4 - q] ![sr 0, HR]
    (by simp; omega) (by simpa using hij) (by simp; omega) ?_ ?_ ?_ ?_ ?_
  · show f ![sl 0 - p, HL - q] < f (![sl 0 - p, HL - q] + ![p, q])
    rw [hadd, sub_add_cancel, sub_add_cancel, hout _ _ (Or.inl (by omega))]
    exact pos _ tL.1
  · show f (![i, h1] + ![p, q]) < f ![i, h1]
    rw [hadd, habove _ _ _ t2 (by omega)]
    exact pos _ t1.1
  · show f ![j, h4 - q] < f (![j, h4 - q] + ![p, q])
    rw [hadd, sub_add_cancel, habove _ _ _ t3 (by omega)]
    exact pos _ t4.1
  · show f (![sr 0, HR] + ![p, q]) < f ![sr 0, HR]
    rw [hadd, hout _ _ (Or.inr (by omega))]
    exact pos _ tR.1
  · intro z hz h hzh hmem
    have h0 : f ![z 0, h] = 0 ∧ f (![z 0, h] + ![p, q]) = 0 := by
      rw [hadd]
      rcases hz with rfl | rfl | rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hzh ⊢
      · rw [sub_add_cancel]
        exact ⟨hout _ _ (Or.inl (by omega)), habove _ _ _ tL (by omega)⟩
      · exact ⟨habove _ _ _ t1 hzh, habove _ _ _ t2 (by omega)⟩
      · exact ⟨habove _ _ _ t3 (by omega), habove _ _ _ t4 (by omega)⟩
      · exact ⟨habove _ _ _ tR hzh, hout _ _ (Or.inr (by omega))⟩
    rcases hmem with h' | h'
    · have : f (![z 0, h] + ![p, q]) < f ![z 0, h] := h'
      omega
    · have : f ![z 0, h] < f (![z 0, h] + ![p, q]) := h'
      omega

end FinalRotors

#print axioms FinalRotors.rowC0_holds
#print axioms FinalRotors.rowC2_of
