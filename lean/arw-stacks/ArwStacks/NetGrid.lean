/-
The grids near a cube (l.532): their number of points, the corner of the cell of a point, and the
interpolation points of that cell.
-/
import ArwStacks.PotentialNetCut

open ArwMonotonicity ArwDensity

namespace ArwStacks

open PotentialNetCut

private lemma card_multiples (a : ℤ) (R t : ℕ) (ht : 1 ≤ t) :
    (((Finset.Icc (a - 8 * t) (a + R + 8 * t)).filter fun y => (t : ℤ) ∣ y - a).card : ℝ)
      ≤ (R : ℝ) / t + 17 := by
  have ht0 : (0 : ℤ) < t := by exact_mod_cast ht
  have hsub : ((Finset.Icc (a - 8 * t) (a + R + 8 * t)).filter fun y => (t : ℤ) ∣ y - a)
      ⊆ (Finset.Icc (-8 : ℤ) ((R / t : ℕ) + 8)).image fun m => a + t * m := by
    intro y hy
    rw [Finset.mem_filter, Finset.mem_Icc] at hy
    obtain ⟨⟨h1, h2⟩, m, hm⟩ := hy
    refine Finset.mem_image.2 ⟨m, Finset.mem_Icc.2 ⟨?_, ?_⟩, by omega⟩
    · by_contra h
      have : (t : ℤ) * m ≤ t * (-9) := mul_le_mul_of_nonneg_left (by omega) ht0.le
      omega
    · by_contra h
      have hR : (R : ℤ) < t * (((R / t : ℕ) : ℤ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ R (show 0 < t by omega)
      have : (t : ℤ) * (((R / t : ℕ) : ℤ) + 9) ≤ t * m :=
        mul_le_mul_of_nonneg_left (by omega) ht0.le
      rw [mul_add] at hR this
      omega
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  have e : ∀ q : ℕ, ((q : ℤ) + 8 + 1 - -8).toNat = q + 17 := fun q => by omega
  rw [Int.card_Icc, e] at hc
  have := Nat.cast_div_le (α := ℝ) (m := R) (n := t)
  refine (Nat.cast_le.2 hc).trans ?_
  push_cast
  linarith

private lemma corner_bounds (a y : ℤ) (t : ℕ) (ht : 1 ≤ t) :
    a + t * ((y - a) / t) ≤ y ∧ y < a + t * ((y - a) / t) + t := by
  have ht0 : (0 : ℤ) < t := by exact_mod_cast ht
  have h1 := Int.mul_ediv_add_emod (y - a) t
  have h2 := Int.emod_nonneg (y - a) ht0.ne'
  have h3 := Int.emod_lt_of_pos (y - a) ht0
  omega

private lemma corner_mem {d : ℕ} (z y : Site d) (R t : ℕ) (ht : 1 ≤ t)
    (hy : ∀ k, z k - 4 * t ≤ y k ∧ y k ≤ z k + R + 4 * t) (e : Fin d → Fin 3) :
    (corner z t y + fun k => (t : ℤ) * ((e k : ℕ) : ℤ)) ∈ gridPts z R t := by
  unfold gridPts
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun k => ?_, fun k => ⟨(y k - z k) / t + (e k : ℕ), ?_⟩⟩
  · have h := corner_bounds (z k) (y k) t ht
    have he : ((e k : ℕ) : ℤ) ≤ 2 := by
      have := (e k).isLt
      omega
    have h0 : (0 : ℤ) ≤ t * ((e k : ℕ) : ℤ) := by positivity
    have h2 : (t : ℤ) * ((e k : ℕ) : ℤ) ≤ t * 2 := mul_le_mul_of_nonneg_left he (by positivity)
    have := hy k
    simp only [Finset.mem_Icc, Pi.add_apply, corner]
    omega
  · simp only [Pi.add_apply, corner]
    ring

theorem NetGrid_of : NetGrid := by
  intro d z R t ht
  refine ⟨?_, fun y hy => ⟨fun k => corner_bounds (z k) (y k) t ht,
    fun e => corner_mem z y R t ht hy e⟩⟩
  have e : gridPts z R t = Fintype.piFinset fun k =>
      (Finset.Icc (z k - 8 * t) (z k + R + 8 * t)).filter fun y => (t : ℤ) ∣ y - z k := by
    ext y
    simp only [gridPts, Finset.mem_filter, Fintype.mem_piFinset, forall_and]
  rw [e, Fintype.card_piFinset, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k _ =>
    card_multiples (z k) R t ht).trans_eq ?_
  simp

end ArwStacks
