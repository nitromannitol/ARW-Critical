module

public import DimRed.Later.PointSourceFinite

@[expose] public section

/-!
# The radius of the point source in the plane is unbounded

The final heights are at most `3` and grains are conserved, so `n ≤ (2 rad + 1)²`.
-/

namespace DimRed.Later

open LatticeProb LatticeProb.Sandpile

variable {d : ℕ}

/-- The Laplacian of a finitely supported function sums to zero. -/
theorem finsum_lap_eq_zero (v : Site d → ℤ) (hv : (Function.support v).Finite) :
    ∑ᶠ x, Sandpile.lap v x = 0 := by
  have hshift : ∀ e : Site d, (Function.support fun x => v (x + e)).Finite := fun e =>
    hv.preimage (add_left_injective e).injOn
  have hsum : ∀ e : Site d, ∑ᶠ x, v (x + e) = ∑ᶠ x, v x := fun e =>
    finsum_comp_equiv (Equiv.addRight e) (f := v)
  have hrw : (fun x => Sandpile.lap v x)
      = fun x => ∑ i : Fin d, (v (x + unit i) + v (x + -unit i) + (-2) * v x) := by
    funext x
    rw [Sandpile.lap_eq_sum_second_diff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg]
    ring
  have hsupp : ∀ i : Fin d, (Function.support fun x =>
      v (x + unit i) + v (x + -unit i) + (-2) * v x).Finite := by
    intro i
    refine (((hshift (unit i)).union (hshift (-unit i))).union hv).subset ?_
    intro x hx
    by_contra h
    simp only [Set.mem_union, not_or, Function.mem_support, not_not] at h
    apply hx
    simp [h.1.1, h.1.2, h.2]
  rw [hrw, finsum_sum_comm Finset.univ _ (fun i _ => hsupp i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : (Function.support fun x => (-2) * v x).Finite := by
    refine hv.subset fun x hx => ?_
    exact right_ne_zero_of_mul hx
  have h12 : (Function.support fun x => v (x + unit i) + v (x + -unit i)).Finite := by
    refine ((hshift (unit i)).union (hshift (-unit i))).subset ?_
    exact Function.support_add _ _
  rw [finsum_add_distrib h12 h2, finsum_add_distrib (hshift _) (hshift _), hsum, hsum,
    ← mul_finsum v (-2)]
  ring

theorem radUnbounded_holds (hP : PointSourceFinite) (hR : RadFacts) : RadUnbounded := by
  intro R
  refine ⟨(2 * R + 1) ^ 2 + 1, ?_⟩
  set n := (2 * R + 1) ^ 2 + 1 with hn
  by_contra hlt
  obtain ⟨-, hfin⟩ := hP 2 (Or.inr rfl) n
  obtain ⟨T, -, -, hvfin, hsig⟩ := source_stable (d := 2) (by norm_num) n
  set v := podo (source 2 n) T with hv
  -- the radius is attained
  have hne : {r : ℕ | ∀ x : Site 2, sig 2 n x ≠ 2 * ((2 : ℕ) : ℤ) - 2 →
      ∀ i, |x i| ≤ (r : ℤ)}.Nonempty := by
    refine ⟨hfin.toFinset.sup fun x => Finset.univ.sup fun i => (x i).natAbs, fun x hx i => ?_⟩
    have h1 : (x i).natAbs ≤ Finset.univ.sup fun i => (x i).natAbs :=
      Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun i => (x i).natAbs)
        ≤ hfin.toFinset.sup fun x => Finset.univ.sup fun i => (x i).natAbs :=
      Finset.le_sup (f := fun x : Site 2 => Finset.univ.sup fun i => (x i).natAbs)
        (hfin.mem_toFinset.2 hx)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  have hrad : ∀ x : Site 2, sig 2 n x ≠ 2 * ((2 : ℕ) : ℤ) - 2 → ∀ i, |x i| ≤ (rad 2 n : ℤ) :=
    Nat.sInf_mem hne
  -- conservation of grains
  have htotal : ∑ᶠ x : Site 2, (sig 2 n x - 2) = (n : ℤ) := by
    have h1 : (fun x : Site 2 => sig 2 n x - 2)
        = fun x => (n : ℤ) * dirac 0 x + Sandpile.lap v x := by
      funext x
      rw [hsig x]
      simp only [source]
      push_cast
      ring
    have hd : (Function.support fun x : Site 2 => (n : ℤ) * dirac 0 x).Finite := by
      refine (Set.finite_singleton (0 : Site 2)).subset fun x hx => ?_
      by_contra h
      exact hx (by simp [dirac_of_ne (show x ≠ 0 from h)])
    have hl : (Function.support fun x : Site 2 => Sandpile.lap v x).Finite := by
      have : (Function.support fun x : Site 2 => Sandpile.lap v x)
          ⊆ {x | sig 2 n x ≠ 2 * ((2 : ℕ) : ℤ) - 2} ∪ {0} := by
        intro x hx
        by_contra h
        simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff] at h
        apply hx
        have := hsig x
        rw [h.1] at this
        simp only [source, dirac_of_ne h.2, mul_zero, add_zero] at this
        show Sandpile.lap v x = 0
        omega
      exact (hfin.union (Set.finite_singleton 0)).subset this
    rw [h1, finsum_add_distrib hd hl, finsum_lap_eq_zero v hvfin, add_zero,
      finsum_eq_single _ (0 : Site 2)]
    · simp
    · intro x hx
      simp [dirac_of_ne hx]
  set B : Finset (Site 2) :=
    Finset.Icc (fun _ => -(rad 2 n : ℤ)) (fun _ => (rad 2 n : ℤ)) with hB
  have hBsum : ∑ᶠ x : Site 2, (sig 2 n x - 2) = ∑ x ∈ B, (sig 2 n x - 2) := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    have hx' : sig 2 n x ≠ 2 * ((2 : ℕ) : ℤ) - 2 := by
      intro h
      apply hx
      show sig 2 n x - 2 = 0
      omega
    have h := hrad x hx'
    rw [hB, Finset.coe_Icc]
    exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  have hcard : B.card = (2 * rad 2 n + 1) ^ 2 := by
    rw [hB, Pi.card_Icc]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  have hle : ∑ x ∈ B, (sig 2 n x - 2) ≤ (B.card : ℤ) := by
    have := Finset.sum_le_card_nsmul B (fun x => sig 2 n x - 2) 1
      (fun x _ => by have := (hR n).1 x; omega)
    simpa using this
  rw [← hBsum, htotal, hcard] at hle
  have hle' : n ≤ (2 * rad 2 n + 1) ^ 2 := by exact_mod_cast hle
  have hmono : (2 * rad 2 n + 1) ^ 2 ≤ (2 * R + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

end DimRed.Later
