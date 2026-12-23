/-
The transverse differences vanish on a fixed proportion of the radius: otherwise the growth
lemma and the gradient bound make the sum of the logarithmic estimate diverge.
-/
module

public import DimRed.Later.PointBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

private theorem transverse_log {N M : ℕ} (hN : 1 ≤ N) (h : N ≤ M) :
    Real.log M - Real.log N ≤ ∑ t ∈ Finset.Ico N M, 1 / (t : ℝ) := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    rw [Finset.sum_Ico_succ_top h]
    have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((M : ℝ) + 1) / M by positivity)
    rw [Real.log_div (by positivity) hM.ne'] at h1
    have h2 : ((M : ℝ) + 1) / M - 1 = 1 / (M : ℝ) := by
      field_simp
      ring
    push_cast
    linarith

theorem transverse_holds : Growth → Gradient → LogEstimate → SourceMonotone → RadFacts →
    Transverse := by
  intro hGr hGd hL hS hR
  obtain ⟨C0, hC0, hgrad⟩ := hGd
  obtain ⟨C1, hlog⟩ := hL
  set K : ℝ := 64 * C0 ^ 2 * max C1 0 with hK
  set L : ℕ := ⌈64 * C0 ^ 2⌉₊ + 4 with hLdef
  have hL4 : 4 ≤ L := by omega
  have hLC : 64 * C0 ^ 2 ≤ (L : ℝ) := by
    have h := Nat.le_ceil (64 * C0 ^ 2)
    have h' : (⌈64 * C0 ^ 2⌉₊ : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show ⌈64 * C0 ^ 2⌉₊ ≤ L by omega)
    linarith
  have hC0pos : 0 < C0 := by linarith
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (le_max_right _ _)
  have hE1 : (1 : ℝ) ≤ Real.exp K := Real.one_le_exp hK0
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  refine ⟨1 / (24 * L * Real.exp K), by positivity, fun n a p q ha hpq => ?_⟩
  set R := rad 2 n with hRdef
  by_contra hcon
  have hpos : 0 < pu n a p + tri p - pu n a q - tri q := by omega
  have htri : tri p ≤ tri q := by
    have h1 := point_two_tri (p : ℤ)
    have h2 := point_two_tri (q : ℤ)
    have h3 : (p : ℤ) ≤ q := by exact_mod_cast hpq
    have h4 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
    nlinarith
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    swap
    · exact h
    exfalso
    rw [h] at hpos
    simp only [Nat.cast_zero, point_pu_zero hR] at hpos
    omega
  have haR : 24 * (L : ℝ) * Real.exp K * a ≤ R := by
    have h := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 24 * L * Real.exp K by positivity)
    have e : 24 * (L : ℝ) * Real.exp K * (1 / (24 * L * Real.exp K) * R) = R := by
      have : (L : ℝ) ≠ 0 := by positivity
      field_simp
    rwa [e] at h
  set N := L * a with hNdef
  set M := R / 12 with hMdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h24 : 24 * Real.exp K * (N : ℝ) ≤ R := by
    have e : (N : ℝ) = L * a := by rw [hNdef]; push_cast; ring
    rw [e]
    linarith
  have hNM : N ≤ M := by
    have h1 : (12 : ℝ) * N ≤ R := by
      have h2 : (N : ℝ) ≤ Real.exp K * N := le_mul_of_one_le_left (by positivity) hE1
      have h3 : (0 : ℝ) ≤ N := by positivity
      linarith
    have h4 : 12 * N ≤ R := by exact_mod_cast h1
    omega
  set f : ℕ → ℝ := fun t => max ((pu n t 0 - tri t : ℤ) : ℝ) 0 / (t : ℝ) ^ 3 with hf
  have hterm : ∀ t ∈ Finset.Ico N (M + 1), 1 / (t : ℝ) ≤ 64 * C0 ^ 2 * f t := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have h4a : 4 * a ≤ t := le_trans (Nat.mul_le_mul_right a hL4) ht.1
    have h12 : 12 * t ≤ R := by omega
    have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    obtain ⟨p', q', hpq', h⟩ := hGr n a t p q ha1 (by omega) (by omega) hpq hpos
    have hta : (0 : ℤ) ≤ (t : ℤ) - a := by omega
    have htri0 := point_two_tri ((t : ℤ) - a)
    have htri0' : 0 ≤ tri ((t : ℤ) - a) := by
      have := mul_nonneg hta (by omega : (0 : ℤ) ≤ (t : ℤ) - a + 1)
      omega
    have hlt : p' < q' := by
      rcases hpq'.lt_or_eq with h' | h'
      · exact h'
      rw [h'] at h
      omega
    have hg := hgrad n t p' q' (by omega) h12 hlt
    set A : ℤ := pu n t 0
    set U : ℤ := pu n t p' - pu n t q' with hU
    set W : ℤ := tri (q' : ℤ) - tri (p' : ℤ) with hW
    have hUW : tri ((t : ℤ) - a) + W < U := by omega
    have hUA : U ≤ A := by
      have h1 : pu n t p' ≤ pu n t 0 := by
        refine hS n _ _ _ 1 fun i => ?_
        fin_cases i <;> simp
      have h2 := point_pu_nonneg n t q'
      omega
    set D : ℝ := (q' : ℝ) - p' with hD
    have hD0 : 0 < D := by
      have : (p' : ℝ) < q' := by exact_mod_cast hlt
      linarith
    have e1 : 2 * (tri (p' : ℤ) : ℝ) = (p' : ℝ) * (p' + 1) := by
      exact_mod_cast point_two_tri (p' : ℤ)
    have e2 : 2 * (tri (q' : ℤ) : ℝ) = (q' : ℝ) * (q' + 1) := by
      exact_mod_cast point_two_tri (q' : ℤ)
    have e3 : 2 * (tri ((t : ℤ) - a) : ℝ) = ((t : ℝ) - a) * ((t : ℝ) - a + 1) := by
      exact_mod_cast htri0
    have e4 : 2 * (tri (t : ℤ) : ℝ) = (t : ℝ) * (t + 1) := by
      exact_mod_cast point_two_tri (t : ℤ)
    have hWD : D ^ 2 ≤ 2 * (W : ℝ) := by
      have hp0 : (0 : ℝ) ≤ p' := by positivity
      have e : 2 * (W : ℝ) = D ^ 2 + D * (2 * p' + 1) := by
        rw [hW, hD]
        push_cast
        linear_combination e2 - e1
      have := mul_nonneg hD0.le (show (0 : ℝ) ≤ 2 * p' + 1 by linarith)
      linarith
    have hart : 4 * (a : ℝ) ≤ t := by exact_mod_cast h4a
    have har : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hbig : (t : ℝ) ^ 2 / 4 ≤ (tri ((t : ℤ) - a) : ℝ) := by
      have h1 : 3 / 4 * (t : ℝ) ≤ (t : ℝ) - a := by linarith
      have h2 := mul_le_mul h1 h1 (by positivity) (by linarith : (0 : ℝ) ≤ (t : ℝ) - a)
      have e : ((t : ℝ) - a) * ((t : ℝ) - a + 1)
          = ((t : ℝ) - a) * ((t : ℝ) - a) + ((t : ℝ) - a) := by ring
      linarith [sq_nonneg (t : ℝ)]
    have hUWr : (tri ((t : ℤ) - a) : ℝ) + W < U := by exact_mod_cast hUW
    have hW0 : (0 : ℝ) ≤ W := by linarith [sq_nonneg D]
    have hUg : (U : ℝ) ≤ C0 * t * D := hg
    have hd : (t : ℝ) < 4 * C0 * D := by
      have h0 : (t : ℝ) ^ 2 / 4 < C0 * t * D := by linarith
      have h1 : (t : ℝ) * t < t * (4 * C0 * D) := by linarith
      exact lt_of_mul_lt_mul_left h1 htpos.le
    have hd2 : (t : ℝ) ^ 2 ≤ 16 * C0 ^ 2 * D ^ 2 := by
      have h := mul_le_mul hd.le hd.le htpos.le
        (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * C0) hD0.le)
      linarith
    have hdiff : (tri (t : ℤ) : ℝ) - tri ((t : ℤ) - a) ≤ (a : ℝ) * t := by
      have e : 2 * ((tri (t : ℤ) : ℝ) - tri ((t : ℤ) - a)) = (a : ℝ) * (2 * t - a + 1) := by
        linear_combination e4 - e3
      have := mul_nonneg (show (0 : ℝ) ≤ a by linarith) (show (0 : ℝ) ≤ (a : ℝ) - 1 by linarith)
      have e' : (a : ℝ) * (2 * t - a + 1) = 2 * ((a : ℝ) * t) - (a : ℝ) * ((a : ℝ) - 1) := by ring
      linarith
    have hat : 64 * C0 ^ 2 * ((a : ℝ) * t) ≤ (t : ℝ) ^ 2 := by
      have h1 : (L : ℝ) * a ≤ t := by
        have : ((L * a : ℕ) : ℝ) ≤ t := by exact_mod_cast ht.1
        push_cast at this
        exact this
      have h2 : 64 * C0 ^ 2 * (a : ℝ) ≤ t :=
        (mul_le_mul_of_nonneg_right hLC (by positivity)).trans h1
      have h3 := mul_le_mul_of_nonneg_right h2 htpos.le
      linarith
    have hAT : (t : ℝ) ^ 2 ≤ 64 * C0 ^ 2 * ((A - tri (t : ℤ) : ℤ) : ℝ) := by
      have hUAr : (U : ℝ) ≤ A := by exact_mod_cast hUA
      have h1 : (W : ℝ) - (a : ℝ) * t ≤ ((A - tri (t : ℤ) : ℤ) : ℝ) := by
        push_cast
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 64 * C0 ^ 2 by positivity)
      have h3 := mul_le_mul_of_nonneg_left hWD (show (0 : ℝ) ≤ 32 * C0 ^ 2 by positivity)
      linarith
    have hmax : (t : ℝ) ^ 2 ≤ 64 * C0 ^ 2 * max ((A - tri (t : ℤ) : ℤ) : ℝ) 0 :=
      hAT.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    have e : 64 * C0 ^ 2 * f t
        = 64 * C0 ^ 2 * max ((A - tri (t : ℤ) : ℤ) : ℝ) 0 / (t : ℝ) ^ 3 := by
      simp only [hf]
      rw [mul_div_assoc]
    rw [e, div_le_div_iff₀ htpos (by positivity)]
    have h := mul_le_mul_of_nonneg_right hmax htpos.le
    linarith
  have hsub : Finset.Ico N (M + 1) ⊆ Finset.Icc 1 (R / 3) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    rw [Finset.mem_Icc]
    omega
  have hf0 : ∀ t : ℕ, 0 ≤ f t := fun t => div_nonneg (le_max_right _ _) (by positivity)
  have hsum : ∑ t ∈ Finset.Ico N (M + 1), 1 / (t : ℝ) ≤ K := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (le_trans (hlog n) (le_max_left _ _))
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hf0 t
  have hlogle := (transverse_log hN1 (show N ≤ M + 1 by omega)).trans hsum
  have hM12 : (R : ℝ) < 12 * ((M + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show R < 12 * (M + 1) by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : Real.exp K * (2 * N) < ((M + 1 : ℕ) : ℝ) := by linarith
  have h3 := Real.log_lt_log (by positivity) h2
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul (by norm_num) hNpos.ne'] at h3
  have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end DimRed.Later
