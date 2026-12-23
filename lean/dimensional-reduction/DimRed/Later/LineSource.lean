module

public import DimRed.Later.PointSourceFinite
public import LatticeProb.Sandpile.LeastAction

@[expose] public section

/-!
# The point source on the line

`2r` grains on the empty line leave one grain at each `1 ≤ |x| ≤ r`.
-/

namespace DimRed.Later

open LatticeProb LatticeProb.Sandpile

variable {d : ℕ}

theorem isLegalToppling_podo_source (s₀ : Site d → ℤ) : IsLegalToppling s₀ (podo s₀) := by
  refine ⟨rfl, fun k x => ?_⟩
  rw [podo_succ]
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl (add_zero _)

/-- The odometer of `2r` grains, as a function of the position: `T_{(r - |z|)_+}`. -/
def lineSol (r : ℕ) (z : ℤ) : ℤ := tri (max ((r : ℤ) - |z|) 0)

theorem two_mul_tri (j : ℤ) : 2 * tri j = j * (j + 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_succ_self j).two_dvd

theorem lineSol_nonneg (r : ℕ) (z : ℤ) : 0 ≤ lineSol r z := by
  have h := two_mul_tri (max ((r : ℤ) - |z|) 0)
  have h0 : 0 ≤ max ((r : ℤ) - |z|) 0 := le_max_right _ _
  unfold lineSol
  nlinarith

/-- The second difference of `lineSol`. -/
theorem lineSol_secondDiff (r : ℕ) (z : ℤ) :
    lineSol r (z + 1) + lineSol r (z - 1) - 2 * lineSol r z
      = if z = 0 then -(2 * (r : ℤ)) else if |z| ≤ (r : ℤ) then 1 else 0 := by
  have key : 2 * (lineSol r (z + 1) + lineSol r (z - 1) - 2 * lineSol r z)
      = 2 * (if z = 0 then -(2 * (r : ℤ)) else if |z| ≤ (r : ℤ) then 1 else 0) := by
    have h1 := two_mul_tri (max ((r : ℤ) - |z + 1|) 0)
    have h2 := two_mul_tri (max ((r : ℤ) - |z - 1|) 0)
    have h3 := two_mul_tri (max ((r : ℤ) - |z|) 0)
    have e : 2 * (lineSol r (z + 1) + lineSol r (z - 1) - 2 * lineSol r z)
        = 2 * tri (max ((r : ℤ) - |z + 1|) 0) + 2 * tri (max ((r : ℤ) - |z - 1|) 0)
          - 2 * (2 * tri (max ((r : ℤ) - |z|) 0)) := by
      unfold lineSol
      ring
    rw [e, h1, h2, h3]
    split_ifs with h0 hr
    · subst h0
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0
        simp
      · have a : |(0 : ℤ) + 1| = 1 := by simp
        have b : |(0 : ℤ) - 1| = 1 := by simp
        rw [a, b, abs_zero, max_eq_left (by omega), max_eq_left (by omega)]
        ring
    · rcases lt_or_gt_of_ne h0 with hz | hz
      · have a : |z| = -z := abs_of_neg hz
        have b : |z + 1| = -z - 1 := by rw [abs_of_nonpos (by omega)]; ring
        have c : |z - 1| = -z + 1 := by rw [abs_of_neg (by omega)]; ring
        rcases lt_or_eq_of_le hr with h | h
        · rw [a, b, c, max_eq_left (by omega), max_eq_left (by omega), max_eq_left (by omega)]
          ring
        · rw [a, b, c, max_eq_left (by omega), max_eq_right (by omega),
            max_eq_left (by omega), show (r : ℤ) = -z by omega]
          ring
      · have a : |z| = z := abs_of_pos hz
        have b : |z + 1| = z + 1 := abs_of_pos (by omega)
        have c : |z - 1| = z - 1 := abs_of_nonneg (by omega)
        rcases lt_or_eq_of_le hr with h | h
        · rw [a, b, c, max_eq_left (by omega), max_eq_left (by omega), max_eq_left (by omega)]
          ring
        · rw [a, b, c, max_eq_right (by omega : (r : ℤ) - (z + 1) ≤ 0),
            max_eq_left (by omega), max_eq_left (by omega), show (r : ℤ) = z by omega]
          ring
    · have a : (r : ℤ) < |z| := by omega
      have b : (r : ℤ) ≤ |z + 1| := by
        have := abs_sub_abs_le_abs_sub z (z + 1)
        have e1 : |z - (z + 1)| = 1 := by
          rw [show z - (z + 1) = -1 by ring]
          simp
        omega
      have c : (r : ℤ) ≤ |z - 1| := by
        have := abs_sub_abs_le_abs_sub z (z - 1)
        have e1 : |z - (z - 1)| = 1 := by
          rw [show z - (z - 1) = 1 by ring]
          simp
        omega
      rw [max_eq_right (by omega), max_eq_right (by omega), max_eq_right (by omega)]
      ring
  omega

theorem lineSource_holds : LineSource := by
  intro r x
  obtain ⟨T, hT, hstab, hfin, hsig⟩ := source_stable (d := 1) le_rfl (2 * r)
  set v := podo (source 1 (2 * r)) T with hv
  set w : Site 1 → ℤ := fun y => lineSol r (y 0) with hw
  have hlapw : ∀ y : Site 1, Sandpile.lap w y
      = if y 0 = 0 then -(2 * (r : ℤ)) else if |y 0| ≤ (r : ℤ) then 1 else 0 := by
    intro y
    rw [← lineSol_secondDiff r (y 0), Sandpile.lap_eq_sum_second_diff, Fin.sum_univ_one]
    simp only [hw, unit, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    ring
  have hsrc : ∀ y : Site 1, source 1 (2 * r) y = if y 0 = 0 then 2 * (r : ℤ) else 0 := by
    intro y
    have hiff : y = 0 ↔ y 0 = 0 := by
      constructor
      · intro h
        rw [h]
        rfl
      · intro h
        funext i
        rw [Subsingleton.elim i 0]
        exact h
    simp only [source, dirac, hiff]
    split <;> push_cast <;> ring
  have hsw : ∀ y : Site 1, source 1 (2 * r) y + Sandpile.lap w y
      = if 1 ≤ |y 0| ∧ |y 0| ≤ (r : ℤ) then 1 else 0 := by
    intro y
    rw [hsrc, hlapw]
    by_cases h0 : y 0 = 0
    · simp [h0]
    · have h1 : 1 ≤ |y 0| := Int.one_le_abs h0
      simp [h0, h1]
  have hvw : ∀ y, v y ≤ w y := by
    intro y
    refine le_of_isLegalToppling (w := w) (isLegalToppling_podo_source _)
      (fun z => lineSol_nonneg r (z 0))
      (fun z => ?_) T y
    rw [hsw]
    push_cast
    split <;> omega
  have hwv : ∀ y, w y ≤ v y := by
    by_contra hcon
    rw [not_forall] at hcon
    obtain ⟨y0, hy0⟩ := hcon
    -- the points where the difference is positive
    have hvnn : ∀ y, 0 ≤ v y := fun y =>
      (isLegalToppling_podo_source (source 1 (2 * r))).nonneg T y
    have hwfin : (Function.support w).Finite := by
      refine (Set.finite_Icc (fun _ : Fin 1 => -(r : ℤ)) (fun _ => (r : ℤ))).subset fun y hy => ?_
      have hlt : |y 0| ≤ (r : ℤ) := by
        by_contra h
        apply hy
        show lineSol r (y 0) = 0
        unfold lineSol
        rw [max_eq_right (by omega)]
        rfl
      have h := abs_le.1 hlt
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> rw [Subsingleton.elim i 0]
      · exact h.1
      · exact h.2
    set S : Finset (Site 1) := hwfin.toFinset with hS
    have hmemS : ∀ y, v y < w y → y ∈ S := by
      intro y hy
      rw [hS, hwfin.mem_toFinset]
      intro h
      have := hvnn y
      omega
    have hy0' : v y0 < w y0 := by omega
    obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun y => w y - v y) ⟨y0, hmemS y0 hy0'⟩
    have hmpos : 0 < w m - v m := by
      have := hmax y0 (hmemS y0 hy0')
      omega
    have hglob : ∀ y, w y - v y ≤ w m - v m := by
      intro y
      by_cases h : v y < w y
      · exact hmax y (hmemS y h)
      · omega
    -- the maximizer farthest from the origin
    obtain ⟨p, hp, hpmax⟩ := (S.filter fun y => w y - v y = w m - v m).exists_max_image
      (fun y => |y 0|) ⟨m, Finset.mem_filter.2 ⟨hm, rfl⟩⟩
    have hpval : w p - v p = w m - v m := (Finset.mem_filter.1 hp).2
    have hfar : ∀ y : Site 1, |p 0| < |y 0| → w y - v y < w m - v m := by
      intro y hy
      refine lt_of_le_of_ne (hglob y) fun h => ?_
      have := hpmax y (Finset.mem_filter.2 ⟨hmemS y (by omega), h⟩)
      omega
    have hu : ∀ z : Site 1, (p + unit (0 : Fin 1)) 0 = p 0 + 1 ∧
        (p - unit (0 : Fin 1)) 0 = p 0 - 1 := by
      intro _
      simp [unit]
    obtain ⟨hup, hum⟩ := hu p
    have hstabp := hstab p
    have hswp := hsw p
    have hlapdiff : Sandpile.lap w p - Sandpile.lap v p
        = ((w (p + unit 0) - v (p + unit 0)) - (w p - v p))
          + ((w (p - unit 0) - v (p - unit 0)) - (w p - v p)) := by
      rw [Sandpile.lap_eq_sum_second_diff, Sandpile.lap_eq_sum_second_diff, Fin.sum_univ_one,
        Fin.sum_univ_one]
      ring
    have hle1 := hglob (p + unit 0)
    have hle2 := hglob (p - unit 0)
    have hr : |p 0| ≤ (r : ℤ) := by
      have hpS := (Finset.mem_filter.1 hp).1
      rw [hS, hwfin.mem_toFinset] at hpS
      by_contra h
      apply hpS
      show lineSol r (p 0) = 0
      unfold lineSol
      rw [max_eq_right (by omega)]
      rfl
    push_cast at hstabp
    rcases lt_trichotomy (p 0) 0 with hz | hz | hz
    · have h1 : 1 ≤ |p 0| := by rw [abs_of_neg hz]; omega
      rw [ite_eq_left ⟨h1, hr⟩] at hswp
      have := hfar (p - unit 0) (by rw [hum, abs_of_neg hz, abs_of_neg (by omega)]; omega)
      omega
    · have h0 : ¬ (1 ≤ |p 0| ∧ |p 0| ≤ (r : ℤ)) := by rw [hz]; simp
      rw [ite_eq_right h0] at hswp
      have h1 := hfar (p + unit 0) (by rw [hup, hz]; simp)
      have h2 := hfar (p - unit 0) (by rw [hum, hz]; simp)
      omega
    · have h1 : 1 ≤ |p 0| := by rw [abs_of_pos hz]; omega
      rw [ite_eq_left ⟨h1, hr⟩] at hswp
      have := hfar (p + unit 0) (by rw [hup, abs_of_pos hz, abs_of_pos (by omega)]; omega)
      omega
  have heq : v = w := funext fun y => le_antisymm (hvw y) (hwv y)
  rw [hsig x, heq]
  exact hsw x

end DimRed.Later
