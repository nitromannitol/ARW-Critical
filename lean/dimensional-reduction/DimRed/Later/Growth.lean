/-
The growth lemma: if `V_a` decreases somewhere, then `V_b` decreases by more than `T_{b - a}`
somewhere.
-/
module

public import DimRed.Later.PointBasic
public import DimRed.Later.RadFacts

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

/-- `T_{(s - a)_+}` has second differences at most `1`. -/
private theorem growth_second (m : ℤ) :
    tri (max (m - 1) 0) + tri (max (m + 1) 0) - 2 * tri (max m 0) ≤ 1 := by
  rcases lt_trichotomy m 0 with h | h | h
  · rw [max_eq_right (by omega : m - 1 ≤ 0), max_eq_right (by omega : m + 1 ≤ 0),
      max_eq_right (by omega : m ≤ 0), point_tri_zero]
    norm_num
  · subst h
    decide
  · rw [max_eq_left (by omega : 0 ≤ m - 1), max_eq_left (by omega : 0 ≤ m + 1),
      max_eq_left (by omega : 0 ≤ m), point_tri_succ, point_tri_pred]
    omega

private theorem growth_tri_gap {p q : ℕ} (h : p < q) : (q : ℤ) - p ≤ tri q - tri p := by
  have h1 := point_two_tri (p : ℤ)
  have h2 := point_two_tri (q : ℤ)
  have h3 : (p : ℤ) + 1 ≤ q := by exact_mod_cast h
  have h4 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ (q : ℤ) - p) (by omega : (0 : ℤ) ≤ (q : ℤ) + p - 1)]

theorem growth_holds : SourceMonotone → RadFacts → Growth := by
  intro hS hR n a b p q ha hab hbR hpq hpos
  by_contra hcon
  have hcon : ∀ p' q' : ℕ, p' ≤ q' →
      pu n b p' + tri p' - pu n b q' - tri q' ≤ tri ((b : ℤ) - a) := by
    intro p' q' h
    by_contra h'
    exact hcon ⟨p', q', h, by omega⟩
  set R := rad 2 n with hRdef
  set V : ℕ → ℕ → ℤ := fun s j => pu n s j + tri j with hV
  set B : ℕ → ℤ := fun s => tri (max ((s : ℤ) - a) 0) with hB
  set val : ℕ × ℕ × ℕ → ℤ := fun z => V z.1 z.2.1 - V z.1 z.2.2 - B z.1 with hval
  -- a bound for the odometer
  set M : ℤ := ∑ x ∈ Finset.Icc (fun _ : Fin 2 => -(R : ℤ)) (fun _ => (R : ℤ)), pv n x with hM
  have hsupp : ∀ x : Site 2, 0 < pv n x → ∀ i, |x i| < (R : ℤ) := fun x hx => (hR n).2.1 x hx
  have hpvM : ∀ x : Site 2, pv n x ≤ M := by
    intro x
    rcases (point_pv_nonneg n x).lt_or_eq with h | h
    · refine Finset.single_le_sum (fun y _ => point_pv_nonneg n y) (Finset.mem_Icc.2 ⟨?_, ?_⟩)
      · intro i
        exact (abs_lt.1 (hsupp x h i)).1.le
      · intro i
        exact (abs_lt.1 (hsupp x h i)).2.le
    · rw [← h]
      exact Finset.sum_nonneg fun y _ => point_pv_nonneg n y
  set N : ℕ := R + M.toNat with hN
  set F : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (b + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      fun z => z.2.1 ≤ z.2.2 with hF
  have hBnn : ∀ s : ℕ, 0 ≤ B s := by
    intro s
    have h := point_two_tri (max ((s : ℤ) - a) 0)
    have h0 : (0 : ℤ) ≤ max ((s : ℤ) - a) 0 := le_max_right _ _
    have := mul_nonneg h0 (by omega : (0 : ℤ) ≤ max ((s : ℤ) - a) 0 + 1)
    simp only [hB]
    omega
  have hbox : ∀ s i j : ℕ, s ≤ b → i ≤ j → 0 < val (s, i, j) → (s, i, j) ∈ F := by
    intro s i j hs hij h
    have h' : 0 < pu n s i + tri i - (pu n s j + tri j) - B s := h
    have h1 := hBnn s
    have h2 := point_pu_nonneg n s j
    have hij' : i < j := by
      rcases hij.lt_or_eq with h3 | h3
      · exact h3
      · rw [h3] at h'
        omega
    have h3 := growth_tri_gap hij'
    have h4 : pu n s i ≤ M := hpvM _
    have h5 : 0 < pu n s i := by omega
    have h6 := hsupp _ h5 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h6
    rw [abs_of_nonneg (Int.natCast_nonneg i)] at h6
    simp only [hF, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, hij⟩
  have hstart : 0 < val (a, p, q) := by
    have h : B a = 0 := by simp only [hB, sub_self, max_self, point_tri_zero]
    simp only [hval, hV, h]
    omega
  have hmemF := hbox a p q hab.le hpq hstart
  obtain ⟨z0, hz0, hmax⟩ := Finset.exists_max_image F val ⟨_, hmemF⟩
  set C := val z0 with hC
  have hC0 : 0 < C := lt_of_lt_of_le hstart (hmax _ hmemF)
  have hle : ∀ s i j : ℕ, s ≤ b → i ≤ j → val (s, i, j) ≤ C := by
    intro s i j hs hij
    rcases le_or_gt (val (s, i, j)) 0 with h | h
    · omega
    · exact hmax _ (hbox s i j hs hij h)
  -- the first round in which a site reaches its final count
  obtain ⟨⟨T, hT⟩, _, _⟩ := radFacts_stab n
  have hmono : ∀ (t : ℕ) (x : Site 2), Sandpile.podo (source 2 n) t x ≤ pv n x := by
    intro t x
    have h : Monotone fun k => Sandpile.podo (source 2 n) k x :=
      monotone_nat_of_le_succ fun k => Sandpile.podo_mono_step _ k x
    have h1 := h (le_max_left t T)
    simp only at h1
    rwa [hT _ (le_max_right _ _)] at h1
  set site : ℕ × ℕ → Site 2 := fun y => ![(R : ℤ) - y.1, y.2] with hsite
  have hex : ∀ y : ℕ × ℕ, ∃ t : ℕ,
      Sandpile.podo (source 2 n) t (site y) = pv n (site y) :=
    fun y => ⟨T, by rw [hT T le_rfl]⟩
  set τ : ℕ × ℕ → ℕ := fun y => Nat.find (hex y) with hτ
  set Mx := F.filter fun z => val z = C with hMx
  have hz0M : z0 ∈ Mx := Finset.mem_filter.2 ⟨hz0, hC.symm⟩
  obtain ⟨z1, hz1, hmin⟩ := Finset.exists_min_image Mx (fun z => τ (z.1, z.2.1)) ⟨_, hz0M⟩
  set s := z1.1 with hs
  set i0 := z1.2.1 with hi0
  set Q := (Mx.filter fun z => z.1 = s ∧ z.2.1 = i0).image (fun z => z.2.2) with hQ
  have hQne : Q.Nonempty := ⟨z1.2.2, Finset.mem_image.2
    ⟨z1, Finset.mem_filter.2 ⟨hz1, rfl, rfl⟩, rfl⟩⟩
  set j0 := Q.max' hQne with hj0
  obtain ⟨z2, hz2, hz2j⟩ := Finset.mem_image.1 (Q.max'_mem hQne)
  rw [Finset.mem_filter] at hz2
  obtain ⟨hz2M, hz2s, hz2i⟩ := hz2
  have hz2eq : z2 = (s, i0, j0) := by
    obtain ⟨x1, x2, x3⟩ := z2
    simp only at hz2s hz2i hz2j
    rw [hz2s, hz2i, hz2j]
  rw [hz2eq, hMx, Finset.mem_filter] at hz2M
  obtain ⟨hmF, hvalC⟩ := hz2M
  have hmF' := hmF
  simp only [hF, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmF'
  obtain ⟨⟨hsb, _, _⟩, hij⟩ := hmF'
  have hsb : s ≤ b := by omega
  have hVC : pu n s i0 + tri i0 - (pu n s j0 + tri j0) - B s = C := hvalC
  -- the maximizer is interior, and `i0 < j0`
  have hsb' : s < b := by
    rcases hsb.lt_or_eq with h | h
    · exact h
    exfalso
    rw [h] at hVC
    have h1 := hcon i0 j0 hij
    have h2 : B b = tri ((b : ℤ) - a) := by
      simp only [hB]
      rw [max_eq_left (by omega)]
    omega
  have hij' : i0 < j0 := by
    rcases hij.lt_or_eq with h | h
    · exact h
    rw [h] at hVC
    have := hBnn s
    omega
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    swap
    · exact h
    exfalso
    rw [h] at hVC
    simp only [Nat.cast_zero, point_pu_zero hR] at hVC
    have h1 := growth_tri_gap hij'
    have h2 := hBnn 0
    omega
  have hupos : 0 < pu n s i0 := by
    have h1 := growth_tri_gap hij'
    have h2 := point_pu_nonneg n s j0
    have h3 := hBnn s
    omega
  have hτpos : τ (s, i0) ≠ 0 := by
    intro h
    have h1 := Nat.find_spec (hex (s, i0))
    have h2 : Nat.find (hex (s, i0)) = 0 := h
    rw [h2] at h1
    have h3 : pv n (site (s, i0)) = pu n s i0 := rfl
    simp only [Sandpile.podo_zero] at h1
    omega
  obtain ⟨t0, ht0⟩ := Nat.exists_eq_succ_of_ne_zero hτpos
  have hbefore : Sandpile.podo (source 2 n) t0 (site (s, i0)) ≠ pv n (site (s, i0)) := by
    have h : t0 < Nat.find (hex (s, i0)) := by
      have : Nat.find (hex (s, i0)) = t0 + 1 := ht0
      omega
    exact Nat.find_min (hex (s, i0)) h
  have hafter : Sandpile.podo (source 2 n) (t0 + 1) (site (s, i0)) = pv n (site (s, i0)) := by
    have h := Nat.find_spec (hex (s, i0))
    have h2 : Nat.find (hex (s, i0)) = t0 + 1 := ht0
    rwa [h2] at h
  set w : ℤ → ℤ → ℤ := fun c d => Sandpile.podo (source 2 n) t0 ![(R : ℤ) - c, d] with hw
  have hwsp : w s i0 = pu n s i0 - 1
      ∧ 4 ≤ Sandpile.pconf (source 2 n) t0 (site (s, i0)) := by
    have h1 := hafter
    rw [Sandpile.podo_succ] at h1
    have h2 : w s i0 = Sandpile.podo (source 2 n) t0 (site (s, i0)) := rfl
    have h3 : pu n s i0 = pv n (site (s, i0)) := rfl
    have h4 := hmono t0 (site (s, i0))
    split_ifs at h1 with h5
    · refine ⟨by omega, ?_⟩
      norm_num at h5
      exact h5
    · rw [add_zero] at h1
      exact absurd h1 hbefore
  obtain ⟨hwsp, htop⟩ := hwsp
  -- every other value is strictly below
  have hstrict : ∀ i j : ℕ, i ≤ b → j ≤ j0 →
      w i j + tri j ≤ pu n i j0 + tri j0 + B i + C - 1 := by
    intro i j hi hj
    have h1 : pu n i j + tri j - (pu n i j0 + tri j0) - B i ≤ C := hle i j j0 hi hj
    have h2 : w i j ≤ pu n i j := hmono t0 _
    by_contra h
    have h3 : w i j = pu n i j := by omega
    have h4 : val (i, j, j0) = C := by
      change pu n i j + tri j - (pu n i j0 + tri j0) - B i = C
      omega
    have h5 : (i, j, j0) ∈ Mx :=
      Finset.mem_filter.2 ⟨hbox i j j0 hi hj (by omega), h4⟩
    have h6 := hmin _ h5
    have h7 : τ (i, j) ≤ t0 := Nat.find_le (show Sandpile.podo (source 2 n) t0 (site (i, j))
      = pv n (site (i, j)) from h3)
    change τ (s, i0) ≤ τ (i, j) at h6
    omega
  -- the second differences
  have c1 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
  have c2 : ((s + 1 : ℕ) : ℤ) = (s : ℤ) + 1 := by push_cast; ring
  have hsm := hstrict (s - 1) i0 (by omega) hij
  have hsp := hstrict (s + 1) i0 (by omega) hij
  rw [c1] at hsm
  rw [c2] at hsp
  have hBs : B (s - 1) + B (s + 1) - 2 * B s ≤ 1 := by
    simp only [hB]
    rw [c1, c2, show (s : ℤ) - 1 - a = ((s : ℤ) - a) - 1 by ring,
      show (s : ℤ) + 1 - a = ((s : ℤ) - a) + 1 by ring]
    exact growth_second _
  have hzp := hstrict s (i0 + 1) hsb (by omega)
  have ci : ((i0 + 1 : ℕ) : ℤ) = (i0 : ℤ) + 1 := by push_cast; ring
  rw [ci] at hzp
  have hz : w s ((i0 : ℤ) + 1) + w s ((i0 : ℤ) - 1) - 2 * w s i0 ≤ -1 := by
    have t1 := point_tri_succ (i0 : ℤ)
    have t2 := point_tri_pred (i0 : ℤ)
    rcases Nat.eq_zero_or_pos i0 with h0 | h0
    · have hsym : w s (-1) = w s 1 := by
        have h1 : ∀ t : ℕ, Sandpile.podo (source 2 n) t ![(R : ℤ) - s, -1]
            = Sandpile.podo (source 2 n) t ![(R : ℤ) - s, 1] := by
          intro t
          refine le_antisymm (hS n t _ _ 1 fun k => ?_) (hS n t _ _ 1 fun k => ?_) <;>
            fin_cases k <;> simp
        exact h1 t0
      rw [h0] at hzp hwsp ⊢
      simp only [Nat.cast_zero, zero_add, zero_sub, point_tri_one] at hzp hwsp ⊢
      rw [h0] at hVC
      simp only [Nat.cast_zero, point_tri_zero, add_zero] at hVC
      omega
    · have hzm := hstrict s (i0 - 1) hsb (by omega)
      have cm : ((i0 - 1 : ℕ) : ℤ) = (i0 : ℤ) - 1 := by omega
      rw [cm] at hzm
      omega
  have hqlap : 0 ≤ pu n s ((j0 : ℤ) + 1) + pu n s ((j0 : ℤ) - 1) - 2 * pu n s j0 := by
    have t1 := point_tri_succ (j0 : ℤ)
    have t2 := point_tri_pred (j0 : ℤ)
    have cm : ((j0 - 1 : ℕ) : ℤ) = (j0 : ℤ) - 1 := by omega
    have cp : ((j0 + 1 : ℕ) : ℤ) = (j0 : ℤ) + 1 := by push_cast; ring
    have hlow : pu n s i0 + tri i0 - (pu n s ((j0 - 1 : ℕ) : ℤ) + tri ((j0 - 1 : ℕ) : ℤ)) - B s
        ≤ C := hle s i0 (j0 - 1) hsb (by omega)
    rw [cm] at hlow
    have hhigh : pu n s i0 + tri i0 - (pu n s ((j0 + 1 : ℕ) : ℤ) + tri ((j0 + 1 : ℕ) : ℤ)) - B s
        ≤ C := hle s i0 (j0 + 1) hsb (by omega)
    have hne : pu n s i0 + tri i0 - (pu n s ((j0 + 1 : ℕ) : ℤ) + tri ((j0 + 1 : ℕ) : ℤ)) - B s
        ≠ C := by
      intro h
      have h4 : val (s, i0, j0 + 1) = C := h
      have h5 : (s, i0, j0 + 1) ∈ Mx :=
        Finset.mem_filter.2 ⟨hbox s i0 (j0 + 1) hsb (by omega) (by omega), h4⟩
      have h6 : j0 + 1 ∈ Q :=
        Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨h5, rfl, rfl⟩, rfl⟩
      have h7 := Q.le_max' _ h6
      omega
    rw [cp] at hhigh hne
    omega
  have hlapu := point_pu_lap hR n s j0
  have hx0 : site (s, i0) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [hsite] at this
    omega
  have e1 : (R : ℤ) - s + 1 = (R : ℤ) - ((s : ℤ) - 1) := by ring
  have e2 : (R : ℤ) - s - 1 = (R : ℤ) - ((s : ℤ) + 1) := by ring
  have hconf : Sandpile.pconf (source 2 n) t0 (site (s, i0))
      = 2 + (w ((s : ℤ) - 1) i0 + w ((s : ℤ) + 1) i0 + w s ((i0 : ℤ) + 1) + w s ((i0 : ℤ) - 1)
          - 4 * w s i0) := by
    unfold Sandpile.pconf
    rw [point_source_of_ne n hx0]
    simp only [hsite, hw]
    rw [point_lap, e1, e2]
  omega

end DimRed.Later
