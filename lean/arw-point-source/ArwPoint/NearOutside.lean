/-
The odometer is small near points outside the domains. On the cube around a site the odometer,
minus the potential of the noise and minus a barrier, is subharmonic inside the domain. The barrier
is a paraboloid which is large on the boundary of the cube plus a concave function of the distance
to the face of the domain near the site.
-/
import ArwPoint.PiecesB
import ArwPoint.GreenBox
import ArwPoint.OscInteriorSteps
import ArwPoint.NearOutsideBarrier

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

theorem NearOutside_holds : NearOutside := by
  intro hDir _ hRestr hMax d _ hd m A M p hA hM hp s hs
  obtain ⟨hRtop, hR1, hstab, ⟨C1, hT1⟩, hT2⟩ := hs
  obtain ⟨CD0, hCD⟩ := hDir d hd M C1 hM
  set CD := max CD0 0 with hCDdef
  have hCD0 : 0 ≤ CD := le_max_right _ _
  set C := max (2 * CD) (max (8 * d * M) (2 * d * (p + 2))) with hC
  refine ⟨C, fun δ hδ a0 ha0 ha1 => ?_⟩
  set δ' := min 1 (δ / 4) with hδ'def
  have hδ' : 0 < δ' := lt_min one_pos (by linarith)
  have hbig : ∀ᶠ k in atTop, 12 ≤ a0 * (s.R k : ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp hRtop).const_mul_atTop ha0).eventually_ge_atTop 12
  filter_upwards [hbig, hT1, hT2 δ' hδ'] with k hk h1 h2
  intro x z a hxbox hz hzx
  set R := s.R k with hR
  set N := ⌈A * (R : ℝ)⌉₊ with hNdef
  set t := s.t k with ht
  set τ := supNorm (x - z) with hτdef
  have ha : 12 ≤ a := Nat.le_floor (by exact_mod_cast hk)
  have haR : (a : ℝ) ≤ a0 * R := Nat.floor_le (mul_nonneg ha0.le (Nat.cast_nonneg _))
  have hC0 : 0 ≤ C := (mul_nonneg zero_le_two hCD0).trans (le_max_left _ _)
  have ha00 : (0 : ℝ) < a := by
    have : 0 < a := by omega
    exact_mod_cast this
  have hrhs : 0 ≤ (R : ℝ) ^ 2 * (C * a0 ^ 2 + C * Real.sqrt a0 + δ + C * (τ : ℝ) / a) := by
    have h3 : 0 ≤ C * a0 ^ 2 := mul_nonneg hC0 (sq_nonneg _)
    have h4 : 0 ≤ C * Real.sqrt a0 := mul_nonneg hC0 (Real.sqrt_nonneg _)
    have h5 : 0 ≤ C * (τ : ℝ) / a := div_nonneg (mul_nonneg hC0 (Nat.cast_nonneg _)) ha00.le
    exact mul_nonneg (sq_nonneg _) (by linarith)
  by_cases hxV : x ∈ t.V
  swap
  · rw [(hstab k).vanish x hxV, Nat.cast_zero]
    exact hrhs
  -- the face of the domain near `x`
  have hτ : ∀ i, (x i - z i).natAbs ≤ τ := fun i =>
    Finset.le_sup (f := fun j => ((x - z) j).natAbs) (Finset.mem_univ i)
  obtain ⟨j, σ, h, hσ, hside, hdist⟩ : ∃ j : Fin d, ∃ σ h : ℤ, (σ = 1 ∨ σ = -1) ∧
      (∀ y ∈ t.V, 1 ≤ σ * (y j - h)) ∧ σ * (x j - h) ≤ τ := by
    rcases (hstab k).domain with ⟨Q0, ⟨z', m', -, hQ0⟩, hV⟩ | hV
    · have hzQ : z ∉ ArwDensity.shift d z' (cube d m') := by
        rw [← hQ0]
        exact fun hmem => hz (hV ▸ Finset.mem_coe.2 hmem)
      obtain ⟨j, σ, h, hσ, hside, hdist⟩ := cube_face z' x z m' τ hzQ hτ
      refine ⟨j, σ, h, hσ, fun y hy => hside y ?_, hdist⟩
      rw [hV, hQ0] at hy
      exact Finset.mem_coe.1 hy
    · exact absurd (hV ▸ Set.mem_univ z) hz
  -- the cube around `x`
  set r : ℕ := a / 4 with hr
  have hτr : τ ≤ r := by omega
  set z0 : Site d := fun i => x i - r with hz0
  set Q := ArwDensity.shift d z0 (cube d (2 * r + 1)) with hQ
  have hQmem : ∀ y : Site d, y ∈ Q ↔ ∀ i, -(r : ℤ) ≤ y i - x i ∧ y i - x i ≤ r := by
    intro y
    rw [hQ, NetExt.mem_V]
    refine forall_congr' fun i => ?_
    simp only [hz0]
    omega
  have hQbox : ∀ y ∈ Q, ∀ i, -((N : ℤ) - 1) ≤ y i ∧ y i ≤ (N : ℤ) - 1 := by
    intro y hy i
    have h3 := (hQmem y).1 hy i
    have h4 := abs_le.1 (show |x i| ≤ (N : ℤ) - a - 2 by
      have := hxbox i
      omega)
    omega
  have hQn : Q ⊆ nbox (0 : Site d) N := by
    intro y hy
    refine (mem_nbox_zero _ _).2 fun i => ?_
    have := hQbox y hy i
    omega
  have hnbr : ∀ y ∈ Q, ∀ e, nbr y e ∈ nbox (0 : Site d) (N + 1) := by
    intro y hy e
    refine (mem_nbox_zero _ _).2 fun i => ?_
    have := hQbox y hy i
    obtain ⟨l, b⟩ := e
    rw [NetExt.nbr_apply]
    split_ifs with hil
    · subst hil
      cases b
      · rw [NetExt.stp_false]
        omega
      · rw [NetExt.stp_true]
        omega
    · omega
  -- the noise potential
  set v : Site d → ℝ := fun w => ((s.ν0 k w : ℝ) - p) + divE (m.arrow (s.ω k)) t.u w with hv
  set W : Site d → ℝ := ext0 Q (pot d Q fun i => v i) with hWdef
  set Wb : ℝ := (CD * Real.sqrt a0 + 2 * δ') * (R : ℝ) ^ 2 with hWb
  have hWb0 : 0 ≤ Wb :=
    mul_nonneg (add_nonneg (mul_nonneg hCD0 (Real.sqrt_nonneg _)) (by linarith)) (sq_nonneg _)
  have haR2 : ((2 * r + 1 : ℕ) : ℝ) ≤ a0 * R := by
    refine le_trans ?_ haR
    exact_mod_cast (show 2 * r + 1 ≤ a by omega)
  have hW : ∀ w, |W w| ≤ Wb :=
    noise_le hRestr (m.arrow (s.ω k)) t.u (s.ν0 k) N R (2 * r + 1) p δ' a0 CD hδ'.le ha0.le
      (hR1 k) (by omega) haR2 hCD0 z0 hQn
      (fun w => (hCD (m.arrow (s.ω k)) N R (hR1 k) t.u (fun u hu => (hstab k).cap u hu) h1
        (2 * r + 1) (by omega) z0 hQn w).trans (by
          gcongr
          exact le_max_left _ _)) h2
  -- the barrier
  set α : ℝ := M * (R : ℝ) ^ 2 / ((r : ℝ) + 1) ^ 2 with hα
  have hα0 : 0 ≤ α := div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
  set β : ℝ := d * (α + p + 2) with hβ
  have hβ0 : 0 ≤ β := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  set L : ℝ := (r : ℝ) + 1 with hL
  set φ := faceBarrier x j σ h α β L with hφ
  set ψ : Site d → ℝ := fun y => (t.u y : ℝ) - W y - φ y with hψ
  set D : Finset (Site d) := Q.filter (fun y => y ∈ t.V) with hD
  have hsub : ∀ y ∈ D, ψ y ≤ nbrAvg ψ y := by
    intro y hy
    obtain ⟨hyQ, hyV⟩ := Finset.mem_filter.1 hy
    have hWlap : W y - nbrAvg W y = v y := NetExt.ext0_lap Q (fun i => v i) y hyQ
    have hyN : y ∈ nbox (0 : Site d) (N - 1) := by
      refine (mem_nbox_zero _ _).2 fun i => ?_
      have := hQbox y hyQ i
      omega
    have hbal : (t.u y : ℝ) - nbrAvg (fun w => (t.u w : ℝ)) y
        = (input (s.ν0 k) t.S y : ℝ) - (if t.η y then 1 else 0)
          + divE (m.arrow (s.ω k)) t.u y :=
      (hstab k).balance y hyN hyV
    have hin : (input (s.ν0 k) t.S y : ℝ)
        = (s.ν0 k y : ℝ) + if y ∈ t.S then (2 : ℝ) else 0 := by
      unfold input
      push_cast
      rfl
    have havg : nbrAvg ψ y
        = nbrAvg (fun w => (t.u w : ℝ)) y - nbrAvg W y - nbrAvg φ y := by
      unfold nbrAvg
      rw [← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hφavg : nbrAvg φ y = φ y - (p + 2) := by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
      rw [hφ, faceBarrier_avg x j σ h hσ, hβ, mul_div_cancel_left₀ _ hd0]
      ring
    have h3 : (if y ∈ t.S then (2 : ℝ) else 0) ≤ 2 := by split_ifs <;> norm_num
    have h4 : (0 : ℝ) ≤ if t.η y then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    rw [havg, hφavg]
    simp only [hψ]
    simp only [hv] at hWlap
    linarith
  -- the distance to the face on the cube and next to it
  have hSD : ∀ y ∈ Q, y ∈ t.V → 1 ≤ σ * (y j - h) ∧ σ * (y j - h) ≤ τ + r := by
    intro y hy hyV
    have h3 := hside y hyV
    have h4 := (hQmem y).1 hy j
    refine ⟨h3, ?_⟩
    rcases hσ with h5 | h5 <;> rw [h5] at hdist ⊢ <;> omega
  have hbd : ∀ y ∈ D, ∀ e, nbr y e ∉ D → ψ (nbr y e) ≤ Wb := by
    intro y hy e he
    obtain ⟨hyQ, hyV⟩ := Finset.mem_filter.1 hy
    set w := nbr y e with hw
    have hwj : -1 ≤ w j - y j ∧ w j - y j ≤ 1 := by
      obtain ⟨l, b⟩ := e
      rw [hw, NetExt.nbr_apply]
      split_ifs with hil
      · subst hil
        cases b
        · rw [NetExt.stp_false]
          omega
        · rw [NetExt.stp_true]
          omega
      · omega
    have hSw : 0 ≤ σ * (w j - h) ∧ σ * (w j - h) ≤ 2 * ((r : ℤ) + 1) := by
      have h3 := hSD y hyQ hyV
      rcases hσ with h5 | h5 <;> rw [h5] at h3 ⊢ <;> omega
    have hpar : 0 ≤ α * ∑ i, ((w i - x i : ℤ) : ℝ) ^ 2 :=
      mul_nonneg hα0 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hface : 0 ≤ β * (((σ * (w j - h) : ℤ) : ℝ) * (2 * L - ((σ * (w j - h) : ℤ) : ℝ))) := by
      have h3 : (0 : ℝ) ≤ ((σ * (w j - h) : ℤ) : ℝ) := by exact_mod_cast hSw.1
      have h4 : ((σ * (w j - h) : ℤ) : ℝ) ≤ 2 * L := by
        rw [hL]
        exact_mod_cast hSw.2
      exact mul_nonneg hβ0 (mul_nonneg h3 (by linarith))
    have hWw := abs_le.1 (hW w)
    simp only [hψ, hφ, faceBarrier]
    by_cases hwQ : w ∈ Q
    · have hwV : w ∉ t.V := fun hwV => he (Finset.mem_filter.2 ⟨hwQ, hwV⟩)
      rw [(hstab k).vanish w hwV, Nat.cast_zero]
      linarith [hWw.1]
    · have hW0 : W w = 0 := dite_eq_right hwQ
      have hu : (t.u w : ℝ) ≤ M * (R : ℝ) ^ 2 := (hstab k).cap w (hnbr y hyQ e)
      obtain ⟨i, hi⟩ : ∃ i, ¬ (-(r : ℤ) ≤ w i - x i ∧ w i - x i ≤ r) := by
        rw [hQmem, not_forall] at hwQ
        exact hwQ
      have h3 : ((r : ℝ) + 1) ^ 2 ≤ ∑ i, ((w i - x i : ℤ) : ℝ) ^ 2 := by
        refine le_trans ?_ (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i))
        have h4 : (r : ℤ) + 1 ≤ |w i - x i| := by
          rcases abs_cases (w i - x i) with h5 | h5 <;> omega
        rw [← sq_abs ((w i - x i : ℤ) : ℝ), ← Int.cast_abs]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h4) 2
      have h6 : M * (R : ℝ) ^ 2 ≤ α * ∑ i, ((w i - x i : ℤ) : ℝ) ^ 2 := by
        have h7 := mul_le_mul_of_nonneg_left h3 hα0
        rwa [hα, div_mul_cancel₀ _ (by positivity)] at h7
      rw [hW0]
      linarith
  -- the maximum principle and the value at `x`
  have hxQ : x ∈ Q := (hQmem x).2 fun i => by omega
  have hmax := hMax d D ψ Wb hsub hbd x (Finset.mem_filter.2 ⟨hxQ, hxV⟩)
  have hφx : φ x ≤ β * ((τ : ℝ) * (2 * L)) := by
    have h3 : (1 : ℝ) ≤ ((σ * (x j - h) : ℤ) : ℝ) := by exact_mod_cast hside x hxV
    have h4 : ((σ * (x j - h) : ℤ) : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hdist
    have h5 : ∑ i, ((x i - x i : ℤ) : ℝ) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp
    simp only [hφ, faceBarrier]
    rw [h5, mul_zero, zero_add]
    have hL0 : 0 ≤ L := by positivity
    refine mul_le_mul_of_nonneg_left (mul_le_mul h4 (by linarith) ?_ (Nat.cast_nonneg _)) hβ0
    have h6 : (τ : ℝ) ≤ r := by exact_mod_cast hτr
    have h7 : (r : ℝ) ≤ L := by
      rw [hL]
      linarith
    linarith
  have hux : (t.u x : ℝ) ≤ β * ((τ : ℝ) * (2 * L)) + 2 * Wb := by
    have h3 := (abs_le.1 (hW x)).2
    simp only [hψ] at hmax
    linarith
  refine hux.trans ?_
  have h8 : 8 * d * M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h9 : 2 * d * (p + 2) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have h10 : 2 * CD ≤ C := le_max_left _ _
  have hR2 : (0 : ℝ) ≤ (R : ℝ) ^ 2 := sq_nonneg _
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have haL : (a : ℝ) ≤ 4 * L := by
    have : a ≤ 4 * (r + 1) := by omega
    rw [hL]
    exact_mod_cast this
  have hLa : L ≤ a := by
    have : r + 1 ≤ a := by omega
    rw [hL]
    exact_mod_cast this
  have hτa : (τ : ℝ) ≤ a := by
    have : τ ≤ a := by omega
    exact_mod_cast this
  have hL0 : 0 < L := by positivity
  have t1 : 2 * d * α * (τ : ℝ) * L ≤ (R : ℝ) ^ 2 * (C * τ / a) := by
    have h3 : α * L ≤ 4 * M * (R : ℝ) ^ 2 / a := by
      have h4 : α * L = M * (R : ℝ) ^ 2 / L := by
        rw [hα]
        field_simp
      rw [h4, div_le_div_iff₀ hL0 ha00]
      have := mul_le_mul_of_nonneg_left haL (mul_nonneg (show (0 : ℝ) ≤ M by linarith) hR2)
      linarith
    have h5 : 0 ≤ 2 * (d : ℝ) * τ := by positivity
    calc 2 * d * α * (τ : ℝ) * L = 2 * d * τ * (α * L) := by ring
      _ ≤ 2 * d * τ * (4 * M * (R : ℝ) ^ 2 / a) := mul_le_mul_of_nonneg_left h3 h5
      _ = 8 * d * M * ((R : ℝ) ^ 2 * τ / a) := by ring
      _ ≤ C * ((R : ℝ) ^ 2 * τ / a) :=
          mul_le_mul_of_nonneg_right h8 (div_nonneg (mul_nonneg hR2 hτ0) ha00.le)
      _ = (R : ℝ) ^ 2 * (C * τ / a) := by ring
  have t2 : 2 * d * (p + 2) * (τ : ℝ) * L ≤ (R : ℝ) ^ 2 * (C * a0 ^ 2) := by
    have h3 : (τ : ℝ) * L ≤ (a0 * R) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hτa.trans haR) (hLa.trans haR) hL0.le
        (mul_nonneg ha0.le (Nat.cast_nonneg _))
    have h4 : 0 ≤ 2 * (d : ℝ) * (p + 2) := mul_nonneg (by positivity) (by linarith)
    calc 2 * d * (p + 2) * (τ : ℝ) * L = 2 * d * (p + 2) * ((τ : ℝ) * L) := by ring
      _ ≤ C * (a0 * R) ^ 2 :=
          mul_le_mul h9 h3 (mul_nonneg hτ0 hL0.le) (h4.trans h9)
      _ = (R : ℝ) ^ 2 * (C * a0 ^ 2) := by ring
  have t3 : 2 * Wb ≤ (R : ℝ) ^ 2 * (C * Real.sqrt a0 + δ) := by
    have h3 : δ' ≤ δ / 4 := min_le_right _ _
    have h4 : 2 * CD * Real.sqrt a0 ≤ C * Real.sqrt a0 :=
      mul_le_mul_of_nonneg_right h10 (Real.sqrt_nonneg _)
    calc 2 * Wb = (R : ℝ) ^ 2 * (2 * CD * Real.sqrt a0 + 4 * δ') := by rw [hWb]; ring
      _ ≤ (R : ℝ) ^ 2 * (C * Real.sqrt a0 + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) hR2
  have hsplit : β * ((τ : ℝ) * (2 * L))
      = 2 * d * α * (τ : ℝ) * L + 2 * d * (p + 2) * (τ : ℝ) * L := by
    rw [hβ]
    ring
  rw [hsplit]
  linarith

end ArwPoint
