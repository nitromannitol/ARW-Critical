/-
The orthogonality estimate, the composition.

The pairing of the true fields with each other is the centre lemma, on the squares of side `4 S₀` and `8 S₀`. The terms
with a trial field are boundary sums, of size `S₀ (2 H³ + |q|²)²`, which is far below `S₀^{15/8}`.
-/
import FinalRotors.I1
import FinalRotors.R12
import FinalRotors.Sc

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace I1Ortho

private theorem abs_const (c : ℂ) (i : Fin 2) (x : Z2) : |constField c i x| ≤ ‖c‖ := by
  unfold constField
  split_ifs
  · exact abs_re_le_norm c
  · exact abs_im_le_norm c

end I1Ortho

theorem i1_ortho_holds : i1_ortho := by
  intro dot stack center bulk system Cs C
  obtain ⟨K1, dot⟩ := dot
  obtain ⟨K2, stack⟩ := stack
  obtain ⟨C1, r1, center⟩ := center Cs
  obtain ⟨r2, bulk⟩ := bulk
  refine ⟨81 * |C1| + 16 * ((|K1| + |K2|) * (2 + |C|) ^ 2), max 1 (max r1 r2), ?_⟩
  intro n A u agg r hr large z ann region shift η η' eta eta'
  have r1le : 1 ≤ r := (le_max_left _ _).trans large
  have h1 : r1 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans large
  have h2 : r2 ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans large
  obtain ⟨m0, hm0, avg⟩ := center n A u agg r hr h1 z ann region shift η η' eta eta'
  refine ⟨m0, hm0, fun q m hq T R Cst σ s one F j hj Ω hΩ => ?_⟩
  have r0 : 0 < r := by linarith
  have z0 : z ≠ 0 := by
    intro h
    have c : 0 < cutInv r := Real.rpow_pos_of_pos r0 _
    have := ann.1
    rw [h, norm_zero] at this
    linarith
  obtain ⟨S1, _, low⟩ := S0_bounds r1le
  set S := S0 r with hS
  have S0pos : 0 < S := by linarith
  set H : ℝ := (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 3 with hH
  have H1 : 1 ≤ H := one_le_pow₀ (Real.one_le_rpow r1le (by norm_num))
  have j48 : (j : ℝ) = 4 ∨ (j : ℝ) = 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num
  have jr : 4 ≤ (j : ℝ) ∧ (j : ℝ) ≤ 8 := by
    rcases j48 with h | h <;> rw [h] <;> norm_num
  set L : ℝ := j * S with hL
  have L4 : 4 * S ≤ L := mul_le_mul_of_nonneg_right jr.1 S0pos.le
  have L8 : L ≤ 8 * S := mul_le_mul_of_nonneg_right jr.2 S0pos.le
  have L1 : 1 ≤ L := by linarith
  have sq1 : S ≤ S ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left S0pos.le S1
  have inbig : boxAt (r * z) (L + 4) ⊆ boxAt (r * z) (20 * S ^ 2) := boxAt_mono _ (by linarith)
  have card : (Ω.card : ℝ) ≤ 81 * S ^ 2 := by
    have h := R1.ncard_boxAt_le (r * z) (show 0 ≤ L by linarith)
    rw [← hΩ, Set.ncard_coe_finset] at h
    refine h.trans ?_
    have := pow_le_pow_left₀ (show 0 ≤ L + 1 by linarith) (show L + 1 ≤ 9 * S by linarith) 2
    linarith
  set P : ℝ := 2 * H + |C| * ‖toC q‖ ^ 2 with hP
  -- the boundary sums are small
  have small : L * P ^ 2 ≤ 16 * (2 + |C|) ^ 2 * (S ^ (-((1 : ℝ) / 8)) * S ^ 2) := by
    set t : ℝ := r ^ ((1 : ℝ) / 250) with ht
    have Ht : H ≤ t := by
      rw [hH, ht, ← Real.rpow_mul_natCast r0.le]
      exact Real.rpow_le_rpow_of_exponent_le r1le (by norm_num)
    have qt : ‖toC q‖ ^ 2 ≤ t := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans (le_of_eq ?_)
      rw [ht, ← Real.rpow_mul_natCast r0.le]
      norm_num
    have Pt : P ≤ (2 + |C|) * t := by
      have := mul_le_mul_of_nonneg_left qt (abs_nonneg C)
      rw [hP]
      linarith
    have t2 : t ^ 2 ≤ 2 * S ^ ((7 : ℝ) / 8) := by
      have a : t ^ 2 ≤ (r ^ ((1 : ℝ) / 20)) ^ ((7 : ℝ) / 8) := by
        rw [ht, ← Real.rpow_mul_natCast r0.le, ← Real.rpow_mul r0.le]
        exact Real.rpow_le_rpow_of_exponent_le r1le (by norm_num)
      have b : (r ^ ((1 : ℝ) / 20)) ^ ((7 : ℝ) / 8) ≤ (2 * S) ^ ((7 : ℝ) / 8) :=
        Real.rpow_le_rpow (Real.rpow_nonneg r0.le _) low (by norm_num)
      have c : (2 : ℝ) ^ ((7 : ℝ) / 8) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (y := 7 / 8) (z := 1) (by norm_num) (by norm_num)
        rwa [Real.rpow_one] at this
      rw [Real.mul_rpow (by norm_num) S0pos.le] at b
      exact (a.trans b).trans (mul_le_mul_of_nonneg_right c (Real.rpow_nonneg S0pos.le _))
    have P0 : 0 ≤ P := by positivity
    have P2 : P ^ 2 ≤ (2 + |C|) ^ 2 * (2 * S ^ ((7 : ℝ) / 8)) := by
      refine (pow_le_pow_left₀ P0 Pt 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left t2 (sq_nonneg _)
    have pow : S * S ^ ((7 : ℝ) / 8) = S ^ (-((1 : ℝ) / 8)) * S ^ 2 := by
      rw [← Real.rpow_natCast S 2, ← Real.rpow_add S0pos]
      nth_rewrite 1 [← Real.rpow_one S]
      rw [← Real.rpow_add S0pos]
      norm_num
    calc L * P ^ 2 ≤ 8 * S * ((2 + |C|) ^ 2 * (2 * S ^ ((7 : ℝ) / 8))) :=
          mul_le_mul L8 P2 (sq_nonneg _) (by linarith)
      _ = 16 * (2 + |C|) ^ 2 * (S * S ^ ((7 : ℝ) / 8)) := by ring
      _ = _ := by rw [pow]
  -- one true field
  have one_field : ∀ (w : (Fin 2 → ℤ) → ℕ), w = u ∨ w = rotCount A u → ∀ ζ : Fin 2 → Z2 → ℝ,
      IsEta (fun x => (w x : ℤ)) (boxAt (r * z) (20 * S ^ 2)) ζ →
      (∀ i x, x ∈ boxAt (r * z) (20 * S ^ 2) → |Efld (fun x => (w x : ℤ)) r z 0 i x| ≤ H) →
      |avgOn (boxAt (r * z) L) (pairingDot (trueSys (fun x => (w x : ℤ)) r z m0 ζ))|
          + |avgOn (boxAt (r * z) L) (pairingStack (trueSys (fun x => (w x : ℤ)) r z m0 ζ))|
            ≤ C1 * S ^ (-((1 : ℝ) / 8)) →
      |F.TsumF (trueSys (fun x => (w x : ℤ)) r z m0 ζ) Ω| + |F.TsumS (trueSys (fun x => (w x : ℤ)) r z m0 ζ) Ω|
        ≤ (81 * |C1| + 16 * ((|K1| + |K2|) * (2 + |C|) ^ 2)) * S ^ (-((1 : ℝ) / 8)) * S ^ 2 := by
    intro w hw ζ hζ bound av
    set X := trueSys (fun x => (w x : ℤ)) r z m0 ζ with hX
    have sys : IsSystem (boxAt (r * z) (20 * S ^ 2)) (lamOf z) (theta0 r z - m0) X :=
      system n A u agg r z m0 z0 _ region w hw ζ hζ
    have E : ∀ i x, x ∈ boxAt (r * z) (L + 4) → |X.E i x| ≤ 2 * H := by
      intro i x hx
      have e : X.E i x = Efld (fun x => (w x : ℤ)) r z 0 i x - constField m0 i x := by
        have z' : constField 0 i x = 0 := abs_nonpos_iff.1 (by simpa using I1Ortho.abs_const 0 i x)
        show Efld (fun x => (w x : ℤ)) r z m0 i x = _
        unfold Efld
        rw [z', sub_zero]
      rw [e]
      have a := bound i x (inbig hx)
      have b := (I1Ortho.abs_const m0 i x).trans hm0
      exact (abs_sub _ _).trans (by linarith)
    have d := dot q m T R Cst σ C s one (lamOf z) (theta0 r z - m0) F _ X sys (r * z) L (2 * H) L1 (by linarith)
      inbig E Ω hΩ
    have t := stack q m T R Cst σ C s one (lamOf z) (theta0 r z - m0) F _ X sys (r * z) L (2 * H) L1 (by linarith)
      inbig E Ω hΩ
    rw [← hP] at d t
    have mean : ∀ f : Z2 → ℝ, |∑ x ∈ Ω, f x| ≤ |avgOn (boxAt (r * z) L) f| * Ω.card := by
      intro f
      unfold avgOn
      rw [← hΩ, finsum_mem_coe_finset, Set.ncard_coe_finset]
      rcases Ω.eq_empty_or_nonempty with h | h
      · simp [h]
      · have c : (0 : ℝ) < Ω.card := by exact_mod_cast h.card_pos
        rw [abs_div, abs_of_pos c, div_mul_cancel₀ _ c.ne']
    have tri : ∀ x y : ℝ, |x| ≤ |x + y| + |y| := fun x y => by
      simpa using abs_sub (x + y) y
    have boundary : ∀ K : ℝ, K * L * P ^ 2 ≤ |K| * (L * P ^ 2) := by
      intro K
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (mul_nonneg (by linarith) (sq_nonneg _))
    have main : |∑ x ∈ Ω, pairingDot X x| + |∑ x ∈ Ω, pairingStack X x|
        ≤ 81 * |C1| * (S ^ (-((1 : ℝ) / 8)) * S ^ 2) := by
      have pos : 0 ≤ S ^ (-((1 : ℝ) / 8)) := Real.rpow_nonneg S0pos.le _
      have av' := av.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) pos)
      refine (add_le_add (mean (pairingDot X)) (mean (pairingStack X))).trans ?_
      rw [← add_mul]
      refine (mul_le_mul av' card (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) pos)).trans (le_of_eq ?_)
      ring
    have rest : (|K1| + |K2|) * (L * P ^ 2)
        ≤ 16 * ((|K1| + |K2|) * (2 + |C|) ^ 2) * (S ^ (-((1 : ℝ) / 8)) * S ^ 2) := by
      refine (mul_le_mul_of_nonneg_left small (by positivity)).trans (le_of_eq ?_)
      ring
    have a := tri (F.TsumF X Ω) (∑ x ∈ Ω, pairingDot X x)
    have b := tri (F.TsumS X Ω) (∑ x ∈ Ω, pairingStack X x)
    have dK := d.trans (boundary K1)
    have tK := t.trans (boundary K2)
    linarith
  have zero : ∀ (w : (Fin 2 → ℤ) → ℕ), (∀ x ∈ boxAt (r * z) (20 * S ^ 2), ∀ i,
        |Efld (fun x => (w x : ℤ)) r z 0 i x| ≤ H) →
      ∀ i x, x ∈ boxAt (r * z) (20 * S ^ 2) → |Efld (fun x => (w x : ℤ)) r z 0 i x| ≤ H :=
    fun w h i x hx => h x hx i
  have both := bulk n A u agg r hr h2 z ann
  have av := avg j (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    omega)
  exact ⟨one_field u (Or.inl rfl) η eta
      (zero u fun x hx i => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (both x hx x hx i i)) av.1,
    one_field (rotCount A u) (Or.inr rfl) η' eta'
      (zero _ fun x hx i => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (both x hx x hx i i)) av.2⟩

end FinalRotors

#print axioms FinalRotors.i1_ortho_holds
