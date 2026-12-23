/-
The translation test of the centre lemma: a field `ξ = E⁰ + ∇g`, with `E⁰` solenoidal and in the fractional class
of `θ + λ conj x`, that satisfies the lower bound against integer solenoidal fields on the averaging
squares, has small square averages.  The expansion of the tested quantity is a premise.

The shifts `y`, `-y`, `Jy`, `-Jy` give the constant fields `t`, `-t`, `-it`, `it`.
-/
import FinalRotors.H3

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex Filter

namespace CenTest

/-- A square of natural side `l` at a lattice point has `l²` points. -/
theorem ncard_lattice (c : Z2) (l : ℕ) : (boxAt (toC c) (l : ℝ)).ncard = l ^ 2 := by
  have e : boxAt (toC c) (l : ℝ) =
      ↑(Fintype.piFinset fun k : Fin 2 => Finset.Ico (c k - (l / 2 : ℕ)) (c k - (l / 2 : ℕ) + l)) := by
    ext x
    have key : ∀ a b : ℤ, ((a : ℝ) - (l : ℝ) / 2 ≤ (b : ℝ) ∧ (b : ℝ) < a + (l : ℝ) / 2)
        ↔ b ∈ Finset.Ico (a - (l / 2 : ℕ)) (a - (l / 2 : ℕ) + l) := by
      intro a b
      have h1 : ((a : ℝ) - (l : ℝ) / 2 ≤ (b : ℝ)) ↔ 2 * a - (l : ℤ) ≤ 2 * b := by
        rw [← Int.cast_le (R := ℝ)]
        push_cast
        constructor <;> intro h <;> linarith
      have h2 : ((b : ℝ) < a + (l : ℝ) / 2) ↔ 2 * b < 2 * a + (l : ℤ) := by
        rw [← Int.cast_lt (R := ℝ)]
        push_cast
        constructor <;> intro h <;> linarith
      rw [h1, h2, Finset.mem_Ico]
      omega
    have r0 : (toC c).re = (c 0 : ℝ) := by simp [toC]
    have r1 : (toC c).im = (c 1 : ℝ) := by simp [toC]
    rw [Finset.mem_coe, Fintype.mem_piFinset, Fin.forall_fin_two, ← key, ← key]
    simp only [boxAt, Set.mem_setOf_eq, r0, r1, and_assoc]
  rw [e, Set.ncard_coe_finset, Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Ico, Int.card_Ico, sq]
  congr 1 <;> omega

/-- A shift enlarges the square by twice its length. -/
theorem box_shift {c : ℂ} {L : ℝ} {x : Z2} (y : Z2) (hx : x ∈ boxAt c L) :
    x + y ∈ boxAt c (L + 2 * ‖toC y‖) := by
  obtain ⟨a, b, d, e⟩ := hx
  have h0 : |(y 0 : ℝ)| ≤ ‖toC y‖ := by
    have h := Complex.abs_re_le_norm (toC y)
    simpa [toC] using h
  have h1 : |(y 1 : ℝ)| ≤ ‖toC y‖ := by
    have h := Complex.abs_im_le_norm (toC y)
    simpa [toC] using h
  have p0 := abs_le.1 h0
  have p1 := abs_le.1 h1
  have q0 : (((x + y) 0 : ℤ) : ℝ) = (x 0 : ℝ) + y 0 := by simp
  have q1 : (((x + y) 1 : ℤ) : ℝ) = (x 1 : ℝ) + y 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0]; linarith [p0.1]
  · rw [q0]; linarith [p0.2]
  · rw [q1]; linarith [p1.1]
  · rw [q1]; linarith [p1.2]

theorem toC_add' (x y : Z2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

/-- The two pairings with `t` and `it` bound both components. -/
theorem components {a b A0 A1 E n : ℝ} (hn : 0 < n) (hsq : a ^ 2 + b ^ 2 = n ^ 2)
    (hP : |a * A0 + b * A1| ≤ E) (hQ : |b * A0 - a * A1| ≤ E) (i : Fin 2) :
    n * |(![A0, A1] : Fin 2 → ℝ) i| ≤ 2 * E := by
  have E0 : 0 ≤ E := (abs_nonneg _).trans hP
  have ha : |a| ≤ n := abs_le_of_sq_le_sq (by linarith [sq_nonneg b]) hn.le
  have hb : |b| ≤ n := abs_le_of_sq_le_sq (by linarith [sq_nonneg a]) hn.le
  have key : ∀ u v P Q A : ℝ, |u| ≤ n → |v| ≤ n → |P| ≤ E → |Q| ≤ E → n ^ 2 * A = u * P + v * Q →
      n * |A| ≤ 2 * E := by
    intro u v P Q A hu hv hp hq h
    have h1 : |n ^ 2 * A| ≤ n * E + n * E := by
      rw [h]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul hu hp (abs_nonneg _) hn.le
      · rw [abs_mul]; exact mul_le_mul hv hq (abs_nonneg _) hn.le
    rw [abs_mul, abs_of_nonneg (sq_nonneg n)] at h1
    refine le_of_mul_le_mul_left ?_ hn
    nlinarith
  fin_cases i
  · exact key a b _ _ A0 ha hb hP hQ (by rw [← hsq]; ring)
  · exact key b (-a) _ _ A1 hb (by rwa [abs_neg]) hP hQ (by rw [← hsq]; ring)

end CenTest

open CenTest

set_option maxHeartbeats 1000000 in
theorem cen_test_of : cen_expand → cen_test := by
  rintro ⟨C, hexp⟩ Cs C0
  set C1 : ℝ := max C 0 with hC1
  set C2 : ℝ := max C0 0 with hC2
  have C10 : 0 ≤ C1 := le_max_right _ _
  have C20 : 0 ≤ C2 := le_max_right _ _
  set K : ℝ := 32 * C1 + 12 * C2 with hK
  have K0 : 0 ≤ K := by positivity
  have ev : ∀ᶠ r : ℝ in atTop, (0 < r ∧ max (0 : ℝ) 100 ≤ S0 r ∧ 10 ≤ (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 3) ∧
      8 * K ≤ (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 2 ∧ Cs ≤ (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 3 := by
    filter_upwards [Cen.large 0, Cen.beats (8 * K) (show (0 : ℝ) < 2 / 10 ^ 6 by norm_num),
      Cen.beats Cs (show (0 : ℝ) < 3 / 10 ^ 6 by norm_num)] with r h h2 h3
    obtain ⟨hr0, hS, hT, -, -⟩ := h
    have pw : ∀ k : ℕ, (r ^ ((1 : ℝ) / 10 ^ 6)) ^ k = r ^ ((k : ℝ) / 10 ^ 6) := fun k => by
      rw [← Real.rpow_natCast (r ^ ((1 : ℝ) / 10 ^ 6)) k, ← Real.rpow_mul hr0.le]
      ring_nf
    rw [Real.rpow_zero, mul_one] at h2 h3
    refine ⟨⟨hr0, hS, hT⟩, ?_, ?_⟩
    · rw [pw 2]; exact_mod_cast h2
    · rw [pw 3]; exact_mod_cast h3
  obtain ⟨r0, hr0⟩ := eventually_atTop.1 ev
  refine ⟨r0, fun r hr z θ lam hsh E0 ξ g hdiv hE hfrac hxi htr c hc i => ?_⟩
  obtain ⟨⟨rpos, hSm, hT3⟩, hT2, hCs⟩ := hr0 r hr
  obtain ⟨y, g', -, hy, hlo, hhi⟩ := hsh
  set S : ℝ := S0 r with hSd
  set T : ℝ := r ^ ((1 : ℝ) / 10 ^ 6) with hTd
  set l : ℕ := avSide r with hld
  set t : ℂ := toC g' - lam * (starRingEnd ℂ) (toC y) with ht
  have S100 : (100 : ℝ) ≤ S := le_trans (le_max_right _ _) hSm
  have S1 : (1 : ℝ) ≤ S := by linarith
  have Sp : (0 : ℝ) < S := by linarith
  have T0 : 0 ≤ T := Real.rpow_nonneg rpos.le _
  have T1 : 1 ≤ T := by
    by_contra h
    have := pow_le_one₀ (n := 3) T0 (not_le.1 h).le
    linarith
  have y1 : (1 : ℝ) ≤ S ^ ((3 : ℝ) / 4) := Real.one_le_rpow S1 (by norm_num)
  have hl2 : (l : ℝ) ≤ S ^ ((3 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hln : 1 ≤ l := Nat.le_floor (by exact_mod_cast y1)
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hln
  have l0 : (0 : ℝ) < l := by linarith
  have hl1 : S ^ ((3 : ℝ) / 4) / 2 ≤ l := by
    have h : S ^ ((3 : ℝ) / 4) < (l : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hlS : (l : ℝ) ≤ S := by
    refine hl2.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le S1 (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have s16 : (1 : ℝ) ≤ S ^ ((1 : ℝ) / 6) := Real.one_le_rpow S1 (by norm_num)
  have hyS : ‖toC y‖ ≤ S := by
    refine hy.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le S1 (show (1 : ℝ) / 6 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have tpos : 0 < ‖t‖ := lt_of_lt_of_le (Real.rpow_pos_of_pos Sp _) hlo
  have Cs0 : 0 ≤ Cs := by
    have h : 0 < Cs * S ^ (-((1 : ℝ) / 6)) := lt_of_lt_of_le tpos hhi
    exact (pos_of_mul_pos_left h (Real.rpow_nonneg Sp.le _)).le
  have tT : ‖t‖ ≤ T ^ 3 := by
    refine hhi.trans (le_trans ?_ hCs)
    refine mul_le_of_le_one_right Cs0 (Real.rpow_le_one_of_one_le_of_nonpos S1 (by norm_num))
  set M : ℝ := 2 * T ^ 3 + ‖t‖ with hM
  have M0 : 0 ≤ M := by positivity
  set num : ℝ := 16 * C1 * T ^ 6 * (1 + ‖toC y‖) + C2 * (M + M ^ 2) with hnum
  set Err : ℝ := num / l with hErr
  -- one shift
  have shiftbound : ∀ (y' g'' : Z2) (s : ℂ), ‖toC y'‖ = ‖toC y‖ → ‖s‖ = ‖t‖ →
      s = toC g'' - lam * (starRingEnd ℂ) (toC y') →
      -(s.re * boxAv l (ξ 0) c + s.im * boxAv l (ξ 1) c) ≤ ‖t‖ ^ 2 / 2 + Err := by
    intro y' g'' s hy' hs hsd
    set F : Fin 2 → Z2 → ℝ := fun i x => E0 i (x + y') - E0 i x + constField s i x with hF
    have big : ∀ x ∈ boxAt (toC c) ((l : ℝ) + 2 * ‖toC y'‖ + 6), x ∈ boxAt (r * z) (15 * S ^ 2) := by
      intro x hx
      refine Cen.box_mono ?_ (Cen.box_box hc hx)
      rw [hy']
      nlinarith
    have ny := norm_nonneg (toC y')
    have near : ∀ x ∈ boxAt (toC c) ((l : ℝ) + 3),
        x ∈ boxAt (r * z) (15 * S ^ 2) ∧ x + y' ∈ boxAt (r * z) (15 * S ^ 2) := fun x hx =>
      ⟨big x (Cen.box_mono (by linarith) hx),
        big _ (Cen.box_mono (by linarith) (box_shift y' hx))⟩
    have hFint : ∀ i, ∀ x ∈ boxAt (toC c) ((l : ℝ) + 3), |F i x| ≤ M ∧ ∃ n : ℤ, F i x = n := by
      intro i x hx
      obtain ⟨h1, h2⟩ := near x hx
      constructor
      · have hc' : |constField s i x| ≤ ‖t‖ := by
          rw [← hs]
          unfold constField
          split
          · exact Complex.abs_re_le_norm s
          · exact Complex.abs_im_le_norm s
        have a := hE i _ h2
        have b := hE i _ h1
        calc |F i x| ≤ |E0 i (x + y') - E0 i x| + |constField s i x| := abs_add_le _ _
          _ ≤ (|E0 i (x + y')| + |E0 i x|) + ‖t‖ := add_le_add (abs_sub _ _) hc'
          _ ≤ M := by rw [hM]; linarith
      · obtain ⟨⟨n1, e1⟩, ⟨m1, f1⟩⟩ := hfrac _ h2
        obtain ⟨⟨n2, e2⟩, ⟨m2, f2⟩⟩ := hfrac _ h1
        rw [toC_add', map_add, mul_add, ← add_assoc, Complex.add_re] at e1
        rw [toC_add', map_add, mul_add, ← add_assoc, Complex.add_im] at f1
        have sre : s.re = (g'' 0 : ℝ) - (lam * (starRingEnd ℂ) (toC y')).re := by
          rw [hsd, Complex.sub_re]
          simp [toC]
        have sim : s.im = (g'' 1 : ℝ) - (lam * (starRingEnd ℂ) (toC y')).im := by
          rw [hsd, Complex.sub_im]
          simp [toC]
        fin_cases i
        · refine ⟨n1 - n2 + g'' 0, ?_⟩
          change E0 0 (x + y') - E0 0 x + s.re = _
          push_cast
          linarith
        · refine ⟨m1 - m2 + g'' 1, ?_⟩
          change E0 1 (x + y') - E0 1 x + s.im = _
          push_cast
          linarith
    have hFdiv : ∀ x ∈ boxAt (toC c) (l : ℝ), divg F x = 0 := by
      intro x hx
      obtain ⟨h1, h2⟩ := near x (Cen.box_mono (by linarith) hx)
      have e : divg F x = divg E0 (x + y') - divg E0 x := by
        unfold divg
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have a : x - unitStep j + y' = x + y' - unitStep j := sub_add_eq_add_sub _ _ _
        have b : constField s j (x - unitStep j) = constField s j x := rfl
        simp only [hF, a, b]
        ring
      rw [e, hdiv _ h2, hdiv _ h1, sub_zero]
    have lower := htr c hc F M hFint hFdiv
    have sub15 : ∀ x ∈ boxAt (toC c) ((l : ℝ) + 2 * ‖toC y'‖ + 6), x ∈ boxAt (r * z) (15 * S ^ 2) := big
    have upper := hexp E0 ξ g y' s c l (T ^ 3) (1 + T ^ 3) (fun x hx => hdiv x (sub15 x hx))
      (fun i x hx => hE i x (sub15 x hx))
      (fun i x hx => by
        have h := hxi i x (sub15 x hx)
        have a := abs_le.1 h.2
        have b := abs_le.1 (hE i x (sub15 x hx))
        rw [abs_le]
        constructor <;> linarith [h.1, a.1, a.2, b.1, b.2])
      (fun i x hx => (hxi i x (sub15 x hx)).1)
    change |(∑ᶠ x ∈ boxAt (toC c) (l : ℝ), ∑ i, (ξ i x * F i x + F i x ^ 2 / 2))
        - ∑ᶠ x ∈ boxAt (toC c) (l : ℝ), ∑ i, (constField s i x * ξ i x + constField s i x ^ 2 / 2)|
      ≤ C * (T ^ 3 + (1 + T ^ 3) + ‖s‖) ^ 2 * (1 + ‖toC y'‖) * l at upper
    -- the constant part is a multiple of the averages
    have fin := Cen.box_finite (toC c) (l : ℝ)
    have Nc : (fin.toFinset.card : ℝ) = (l : ℝ) ^ 2 := by
      rw [← Set.ncard_eq_toFinset_card _ fin, ncard_lattice]
      push_cast
      rfl
    have l20 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
    have av : ∀ i, ∑ x ∈ fin.toFinset, ξ i x = (l : ℝ) ^ 2 * boxAv l (ξ i) c := by
      intro i
      unfold boxAv
      rw [Cen.avg_sum, ncard_lattice]
      push_cast
      rw [mul_div_cancel₀ _ l20.ne']
    have ns : s.re ^ 2 + s.im ^ 2 = ‖t‖ ^ 2 := by
      rw [← hs, Complex.sq_norm, Complex.normSq_apply]
      ring
    have main : ∑ᶠ x ∈ boxAt (toC c) (l : ℝ), ∑ i, (constField s i x * ξ i x + constField s i x ^ 2 / 2)
        = (l : ℝ) ^ 2 * (s.re * boxAv l (ξ 0) c + s.im * boxAv l (ξ 1) c + ‖t‖ ^ 2 / 2) := by
      have e : ∀ x, ∑ i, (constField s i x * ξ i x + constField s i x ^ 2 / 2)
          = s.re * ξ 0 x + s.im * ξ 1 x + ‖t‖ ^ 2 / 2 := fun x => by
        rw [Fin.sum_univ_two, ← ns]
        change s.re * ξ 0 x + s.re ^ 2 / 2 + (s.im * ξ 1 x + s.im ^ 2 / 2) = _
        ring
      rw [finsum_mem_eq_finite_toFinset_sum _ fin]
      simp only [e]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, Nc, av, av]
      ring
    rw [main] at upper
    have errle : C * (T ^ 3 + (1 + T ^ 3) + ‖s‖) ^ 2 * (1 + ‖toC y'‖) * l
        ≤ 16 * C1 * T ^ 6 * (1 + ‖toC y‖) * l := by
      rw [hy', hs]
      have T3 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ T1
      have b : (T ^ 3 + (1 + T ^ 3) + ‖t‖) ^ 2 ≤ 16 * T ^ 6 := by
        have h : T ^ 3 + (1 + T ^ 3) + ‖t‖ ≤ 4 * T ^ 3 := by linarith
        have h' := pow_le_pow_left₀ (by positivity) h 2
        exact h'.trans_eq (by ring)
      have a : C * (T ^ 3 + (1 + T ^ 3) + ‖t‖) ^ 2 ≤ C1 * (16 * T ^ 6) :=
        mul_le_mul (le_max_left _ _) b (sq_nonneg _) C10
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a
        (show 0 ≤ 1 + ‖toC y‖ by positivity)) l0.le
      exact h.trans_eq (by ring)
    have low' : -(C2 * (M + M ^ 2) * l) ≤ ∑ᶠ x ∈ boxAt (toC c) (l : ℝ), ∑ i, (ξ i x * F i x + F i x ^ 2 / 2) := by
      refine le_trans (neg_le_neg ?_) lower
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) l0.le
    have up := (abs_le.1 upper).2
    set P : ℝ := s.re * boxAv l (ξ 0) c + s.im * boxAv l (ξ 1) c with hP
    have tot : (l : ℝ) ^ 2 * (-P - ‖t‖ ^ 2 / 2) ≤ num * l := by
      rw [hnum]
      linear_combination low' + up + errle
    have e : num * l = (l : ℝ) ^ 2 * Err := by
      rw [hErr]
      field_simp
    rw [e] at tot
    have := le_of_mul_le_mul_left tot l20
    linarith
  -- the four shifts
  have nI : ‖(Complex.I : ℂ)‖ = 1 := Complex.norm_I
  have cI : ∀ a : Z2, toC ![-(a 1), a 0] = I * toC a := fun a => by
    apply Complex.ext <;> simp [toC]
  have cI' : ∀ a : Z2, toC ![a 1, -(a 0)] = -(I * toC a) := fun a => by
    apply Complex.ext <;> simp [toC]
  have cneg : ∀ a : Z2, toC (-a) = -toC a := fun a => by
    apply Complex.ext <;> simp [toC]
  have h1 := shiftbound y g' t rfl rfl ht
  have h2 := shiftbound (-y) (-g') (-t) (by rw [cneg, norm_neg]) (norm_neg _) (by
    rw [cneg, cneg, map_neg, ht]; ring)
  have h3 := shiftbound ![-(y 1), y 0] ![g' 1, -(g' 0)] (-(I * t))
    (by rw [cI, norm_mul, nI, one_mul]) (by rw [norm_neg, norm_mul, nI, one_mul]) (by
    rw [cI, cI', map_mul, Complex.conj_I, ht]; ring)
  have h4 := shiftbound ![y 1, -(y 0)] ![-(g' 1), g' 0] (I * t)
    (by rw [cI', norm_neg, norm_mul, nI, one_mul]) (by rw [norm_mul, nI, one_mul]) (by
    rw [cI, cI', map_neg, map_mul, Complex.conj_I, ht]; ring)
  set A0 : ℝ := boxAv l (ξ 0) c with hA0
  set A1 : ℝ := boxAv l (ξ 1) c with hA1
  rw [Complex.neg_re, Complex.neg_im] at h2 h3
  have r3 : (I * t).re = -t.im := by simp
  have i3 : (I * t).im = t.re := by simp
  rw [r3, i3] at h3 h4
  have hsq : t.re ^ 2 + t.im ^ 2 = ‖t‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have comp := components (a := t.re) (b := t.im) (A0 := A0) (A1 := A1) (E := ‖t‖ ^ 2 / 2 + Err) tpos hsq
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) i
  have ei : boxAv l (ξ i) c = (![A0, A1] : Fin 2 → ℝ) i := by fin_cases i <;> rfl
  rw [ei]
  -- the size of the error
  set s14 : ℝ := S ^ (-((1 : ℝ) / 4)) with h14
  set s13 : ℝ := S ^ (-((1 : ℝ) / 3)) with h13
  set s6 : ℝ := S ^ (-((1 : ℝ) / 6)) with h6
  have s130 : 0 ≤ s13 := Real.rpow_nonneg Sp.le _
  have s60 : 0 ≤ s6 := Real.rpow_nonneg Sp.le _
  have T6 : (0 : ℝ) ≤ T ^ 6 := pow_nonneg T0 _
  have numle : num ≤ K * T ^ 6 * S ^ ((1 : ℝ) / 6) := by
    have T36 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ T1 (by norm_num)
    have Mle : M ≤ 3 * T ^ 3 := by rw [hM]; linarith
    have MM : M + M ^ 2 ≤ 12 * T ^ 6 := by
      have h := pow_le_pow_left₀ M0 Mle 2
      have e : (3 * T ^ 3) ^ 2 = 9 * T ^ 6 := by ring
      linarith
    have a : 16 * C1 * T ^ 6 * (1 + ‖toC y‖) ≤ 16 * C1 * T ^ 6 * (2 * S ^ ((1 : ℝ) / 6)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have b : C2 * (M + M ^ 2) ≤ C2 * (12 * T ^ 6 * S ^ ((1 : ℝ) / 6)) :=
      mul_le_mul_of_nonneg_left (MM.trans (le_mul_of_one_le_right (by positivity) s16)) C20
    have e : K * T ^ 6 * S ^ ((1 : ℝ) / 6) = 16 * C1 * T ^ 6 * (2 * S ^ ((1 : ℝ) / 6))
        + C2 * (12 * T ^ 6 * S ^ ((1 : ℝ) / 6)) := by
      rw [hK]; ring
    rw [hnum, e]
    exact add_le_add a b
  have errt : Err ≤ 2 * K * T ^ 6 * s13 * ‖t‖ := by
    have q : S ^ ((1 : ℝ) / 6) = s13 * s14 * S ^ ((3 : ℝ) / 4) := by
      rw [h13, h14, ← Real.rpow_add Sp, ← Real.rpow_add Sp]
      norm_num
    have a : num ≤ (2 * K * T ^ 6 * s13 * s14) * l := by
      refine numle.trans ?_
      rw [q]
      have h : S ^ ((3 : ℝ) / 4) ≤ 2 * l := by linarith
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ K * T ^ 6 * (s13 * s14) by
        have : 0 ≤ s14 := Real.rpow_nonneg Sp.le _
        positivity)
      linear_combination h'
    have b : Err ≤ 2 * K * T ^ 6 * s13 * s14 := by
      rw [hErr, div_le_iff₀ l0]
      exact a
    exact b.trans (mul_le_mul_of_nonneg_left hlo (by positivity))
  have s36 : s13 ≤ s6 := Real.rpow_le_rpow_of_exponent_le S1 (by norm_num)
  have bound : |(![A0, A1] : Fin 2 → ℝ) i| ≤ ‖t‖ + 4 * K * T ^ 6 * s13 := by
    refine le_of_mul_le_mul_left ?_ tpos
    refine comp.trans ?_
    linear_combination 2 * errt
  refine bound.trans ?_
  have T38 : 2 * T ^ 3 ≤ T ^ 8 := by
    have h5 : 2 ≤ T ^ 5 := by
      have := pow_le_pow_right₀ T1 (show 3 ≤ 5 by norm_num)
      linarith
    have h := mul_le_mul_of_nonneg_right h5 (pow_nonneg T0 3)
    exact h.trans_eq (by ring)
  have KT : 8 * K * T ^ 6 ≤ T ^ 8 := by
    have h := mul_le_mul_of_nonneg_right hT2 T6
    exact h.trans_eq (by ring)
  have a : ‖t‖ ≤ (T ^ 8 / 2) * s6 :=
    hhi.trans (mul_le_mul_of_nonneg_right (by linarith) s60)
  have b : 4 * K * T ^ 6 * s13 ≤ (T ^ 8 / 2) * s6 :=
    mul_le_mul (by linarith) s36 s130 (by positivity)
  linarith

end FinalRotors

#print axioms FinalRotors.cen_test_of
