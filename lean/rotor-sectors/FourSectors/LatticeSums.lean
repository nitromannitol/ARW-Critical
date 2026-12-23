import FourSectors.Statements

/-!
Counts and sums over the lattice: disks, annuli and inverse powers of distances.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

namespace LatticeAux

private theorem zdNorm_sq (x : Z2) : zdNorm x ^ 2 = (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 := by
  rw [zdNorm, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]

private theorem zdNorm_nonneg (x : Z2) : 0 ≤ zdNorm x := Real.sqrt_nonneg _

private theorem abs_coord_le (x : Z2) (i : Fin 2) : |(x i : ℝ)| ≤ zdNorm x := by
  refine abs_le_of_sq_le_sq ?_ (zdNorm_nonneg x)
  rw [zdNorm_sq]
  fin_cases i
  · simp [sq_nonneg]
  · simp [sq_nonneg]

/-! ### One slice of an annulus -/

/-- The integers within `D` of a real number. -/
theorem card_Icc_le (c : ℝ) {D : ℝ} (hD : 0 ≤ D) : ((Finset.Icc ⌈c - D⌉ ⌊c + D⌋).card : ℝ) ≤ 2 * D + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 (⌊c + D⌋ + 1 - ⌈c - D⌉) with h | h
  · have h1 : (((⌊c + D⌋ + 1 - ⌈c - D⌉).toNat : ℕ) : ℝ) = ((⌊c + D⌋ + 1 - ⌈c - D⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    rw [h1]
    push_cast
    linarith [Int.floor_le (c + D), Int.le_ceil (c - D)]
  · rw [Int.toNat_of_nonpos h.le, Nat.cast_zero]
    linarith

/-- Integers that are pairwise within `E`. -/
theorem card_le_of_diam (T : Finset ℤ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ a ∈ T, ∀ b ∈ T, (b : ℝ) - a ≤ E) : (T.card : ℝ) ≤ E + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, Nat.cast_zero]
    linarith
  set m := T.min' hne with hm
  have hsub : T ⊆ Finset.Icc m (m + ⌊E⌋) := by
    intro b hb
    rw [Finset.mem_Icc]
    refine ⟨T.min'_le b hb, ?_⟩
    have h1 := h m (T.min'_mem hne) b hb
    have h2 : b - m ≤ ⌊E⌋ := Int.le_floor.2 (by push_cast; exact h1)
    omega
  have h1 := Finset.card_le_card hsub
  rw [Int.card_Icc] at h1
  have h0 : 0 ≤ ⌊E⌋ := Int.floor_nonneg.2 hE
  have h2 : (m + ⌊E⌋ + 1 - m).toNat = ⌊E⌋.toNat + 1 := by omega
  rw [h2] at h1
  have h3 : (T.card : ℝ) ≤ ((⌊E⌋.toNat : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  have h4 : ((⌊E⌋.toNat : ℕ) : ℝ) = (⌊E⌋ : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  linarith [Int.floor_le E]

/-- On the part of the lattice where the coordinate `u` dominates, the norm grows at speed at least `1 / √2`. -/
theorem slice_diff {u v m : ℤ} (hu : |m| ≤ |u|) (huv : |u| ≤ |v|) {a W : ℝ}
    (h1 : a ≤ Real.sqrt ((u : ℝ) ^ 2 + (m : ℝ) ^ 2)) (h2 : Real.sqrt ((v : ℝ) ^ 2 + (m : ℝ) ^ 2) ≤ a + W)
    (hW : 0 ≤ W) : ((|v| : ℤ) : ℝ) - ((|u| : ℤ) : ℝ) ≤ 2 * W := by
  set P := Real.sqrt ((u : ℝ) ^ 2 + (m : ℝ) ^ 2) with hP
  set Q := Real.sqrt ((v : ℝ) ^ 2 + (m : ℝ) ^ 2) with hQ
  have hP2 : P ^ 2 = (u : ℝ) ^ 2 + (m : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have hQ2 : Q ^ 2 = (v : ℝ) ^ 2 + (m : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  set p : ℝ := ((|u| : ℤ) : ℝ) with hp
  set q : ℝ := ((|v| : ℤ) : ℝ) with hq
  set s : ℝ := ((|m| : ℤ) : ℝ) with hs
  have hsp : s ≤ p := by rw [hs, hp]; exact_mod_cast hu
  have hpq : p ≤ q := by rw [hp, hq]; exact_mod_cast huv
  have hs0 : 0 ≤ s := by rw [hs]; exact_mod_cast abs_nonneg m
  have eu : (u : ℝ) ^ 2 = p ^ 2 := by rw [hp, Int.cast_abs, sq_abs]
  have ev : (v : ℝ) ^ 2 = q ^ 2 := by rw [hq, Int.cast_abs, sq_abs]
  have em : (m : ℝ) ^ 2 = s ^ 2 := by rw [hs, Int.cast_abs, sq_abs]
  rw [eu, em] at hP2
  rw [ev, em] at hQ2
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hm2 : s ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hs0 hsp 2
  have hPp : P ≤ 3 / 2 * p := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have : (3 / 2 * p) ^ 2 = 9 / 4 * p ^ 2 := by ring
    linarith [sq_nonneg p]
  have hQq : Q ≤ 3 / 2 * q := by
    have hm3 : s ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hs0 (hsp.trans hpq) 2
    refine le_of_sq_le_sq ?_ (by linarith)
    have : (3 / 2 * q) ^ 2 = 9 / 4 * q ^ 2 := by ring
    linarith [sq_nonneg q]
  have hPQ : P ≤ Q := by
    refine le_of_sq_le_sq ?_ hQ0
    have := pow_le_pow_left₀ (hs0.trans hsp) hpq 2
    linarith
  have hdiff : (q - p) * (q + p) = (Q - P) * (Q + P) := by
    have : (q - p) * (q + p) = q ^ 2 - p ^ 2 := by ring
    have h' : (Q - P) * (Q + P) = Q ^ 2 - P ^ 2 := by ring
    linarith
  rcases eq_or_lt_of_le (show 0 ≤ q + p by linarith) with h0 | h0
  · linarith
  have h3 : (Q - P) * (Q + P) ≤ W * (3 / 2 * (q + p)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hW
  have h4 : (q - p) * (q + p) ≤ (3 / 2 * W) * (q + p) := by
    have : W * (3 / 2 * (q + p)) = (3 / 2 * W) * (q + p) := by ring
    linarith
  have h5 := le_of_mul_le_mul_right h4 h0
  linarith

/-- The class of a site: the dominating coordinate, its sign and the other coordinate. -/
def cls (y : Z2) : Bool × Bool × ℤ :=
  if |y 1| ≤ |y 0| then (true, decide (0 ≤ y 0), y 1) else (false, decide (0 ≤ y 1), y 0)

/-- An annulus of width `W` meets a disk of radius `D` in at most `16 (D + 1) (W + 1)` sites. -/
theorem card_annulus (S : Finset Z2) (p : ℂ) (a W D : ℝ) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (h : ∀ y ∈ S, a ≤ zdNorm y ∧ zdNorm y ≤ a + W ∧ ‖toC y - p‖ ≤ D) :
    (S.card : ℝ) ≤ 16 * (D + 1) * (W + 1) := by
  classical
  have hfib : ∀ c ∈ S.image cls, ((S.filter fun y => cls y = c).card : ℝ) ≤ 2 * W + 1 := by
    rintro ⟨b, s, m⟩ -
    set F := S.filter fun y => cls y = (b, s, m) with hF
    set i : Fin 2 := if b then 0 else 1 with hi
    set j : Fin 2 := if b then 1 else 0 with hj
    have hF' : ∀ y ∈ F, y ∈ S ∧ y j = m ∧ |m| ≤ |y i| ∧ decide (0 ≤ y i) = s := by
      intro y hy
      rw [hF, Finset.mem_filter] at hy
      obtain ⟨hyS, hc⟩ := hy
      unfold cls at hc
      split_ifs at hc with hcase
      · simp only [Prod.mk.injEq] at hc
        obtain ⟨rfl, hs, hm⟩ := hc
        refine ⟨hyS, by simpa [hj] using hm, ?_, by simpa [hi] using hs⟩
        rw [← hm]
        simpa [hi] using hcase
      · simp only [Prod.mk.injEq] at hc
        obtain ⟨rfl, hs, hm⟩ := hc
        refine ⟨hyS, by simpa [hj] using hm, ?_, by simpa [hi] using hs⟩
        rw [← hm]
        simpa [hi] using (not_le.1 hcase).le
    have hnorm : ∀ y ∈ F, zdNorm y = Real.sqrt ((y i : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
      intro y hy
      obtain ⟨-, hm, -, -⟩ := hF' y hy
      rw [← Real.sqrt_sq (zdNorm_nonneg y), zdNorm_sq, ← hm]
      cases b
      · simp [hi, hj, add_comm]
      · simp [hi, hj]
    have hinj : Set.InjOn (fun y : Z2 => |y i|) F := by
      intro y hy z hz hyz
      obtain ⟨-, hym, -, hys⟩ := hF' y hy
      obtain ⟨-, hzm, -, hzs⟩ := hF' z hz
      have hsame : (0 ≤ y i) ↔ (0 ≤ z i) := by
        rw [← decide_eq_decide, hys, hzs]
      have hii : y i = z i := by
        dsimp only at hyz
        rcases le_or_gt 0 (y i) with hy0 | hy0
        · rwa [abs_of_nonneg hy0, abs_of_nonneg (hsame.1 hy0)] at hyz
        · have hz0 : z i < 0 := not_le.1 fun h => absurd (hsame.2 h) (not_le.2 hy0)
          rw [abs_of_neg hy0, abs_of_neg hz0] at hyz
          omega
      have hjj : y j = z j := hym.trans hzm.symm
      funext k
      cases b
      · simp only [hi, hj, Bool.false_eq_true, if_false] at hii hjj
        fin_cases k
        · exact hjj
        · exact hii
      · simp only [hi, hj, if_true] at hii hjj
        fin_cases k
        · exact hii
        · exact hjj
    rw [← Finset.card_image_of_injOn hinj]
    refine card_le_of_diam _ (by linarith) fun u hu v hv => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
    rcases le_or_gt |z i| |y i| with hle | hlt
    · have : ((|z i| : ℤ) : ℝ) ≤ ((|y i| : ℤ) : ℝ) := by exact_mod_cast hle
      linarith
    refine slice_diff (hF' y hy).2.2.1 hlt.le (a := a) ?_ ?_ hW
    · rw [← hnorm y hy]
      exact (h y (hF' y hy).1).1
    · rw [← hnorm z hz]
      exact (h z (hF' z hz).1).2.1
  set I0 := Finset.Icc ⌈p.re - D⌉ ⌊p.re + D⌋ with hI0
  set I1 := Finset.Icc ⌈p.im - D⌉ ⌊p.im + D⌋ with hI1
  have himg : S.image cls ⊆ (({true} : Finset Bool) ×ˢ (Finset.univ : Finset Bool) ×ˢ I1)
      ∪ (({false} : Finset Bool) ×ˢ (Finset.univ : Finset Bool) ×ˢ I0) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    have hp := (h y hy).2.2
    have h0 := abs_le.1 ((Complex.abs_re_le_norm (toC y - p)).trans hp)
    have h1 := abs_le.1 ((Complex.abs_im_le_norm (toC y - p)).trans hp)
    simp only [Complex.sub_re, Complex.sub_im, toC] at h0 h1
    have m0 : y 0 ∈ I0 := by
      rw [hI0, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      constructor <;> linarith [h0.1, h0.2]
    have m1 : y 1 ∈ I1 := by
      rw [hI1, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      constructor <;> linarith [h1.1, h1.2]
    rw [Finset.mem_union]
    unfold cls
    split_ifs
    · left
      simp [m1]
      omega
    · right
      simp [m0]
      omega
  have hcard : ((S.image cls).card : ℝ) ≤ 4 * (2 * D + 1) := by
    have h1 := (Finset.card_le_card himg).trans (Finset.card_union_le _ _)
    simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_bool, one_mul] at h1
    have h2 : ((S.image cls).card : ℝ) ≤ 2 * (I1.card : ℝ) + 2 * (I0.card : ℝ) := by exact_mod_cast h1
    have h3 := card_Icc_le p.re hD
    have h4 := card_Icc_le p.im hD
    rw [← hI0] at h3
    rw [← hI1] at h4
    linarith
  have hsum : (S.card : ℝ) ≤ ((S.image cls).card : ℝ) * (2 * W + 1) := by
    rw [Finset.card_eq_sum_card_image cls S, Nat.cast_sum]
    refine (Finset.sum_le_sum hfib).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := hsum.trans (mul_le_mul_of_nonneg_right hcard (by linarith))
  have h2 : 4 * (2 * D + 1) * (2 * W + 1) ≤ 4 * (2 * (D + 1)) * (2 * (W + 1)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

/-! ### Dyadic shells -/

theorem sum_shells (S : Finset Z2) (t g : Z2 → ℝ) (K : ℕ) (B : ℕ → ℝ) (h1 : ∀ y ∈ S, 1 ≤ t y)
    (hK : ∀ y ∈ S, Nat.log 2 ⌊t y⌋₊ < K)
    (hB : ∀ k < K, ∀ T : Finset Z2, T ⊆ S → (∀ y ∈ T, (2 : ℝ) ^ k ≤ t y ∧ t y < 2 ^ (k + 1)) →
      ∑ y ∈ T, g y ≤ B k) :
    ∑ y ∈ S, g y ≤ ∑ k ∈ Finset.range K, B k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => Nat.log 2 ⌊t y⌋₊) (t := Finset.range K)
    (fun y hy => Finset.mem_range.2 (hK y hy))]
  refine Finset.sum_le_sum fun k hk => hB k (Finset.mem_range.1 hk) _ (Finset.filter_subset _ _) fun y hy => ?_
  rw [Finset.mem_filter] at hy
  obtain ⟨hyS, hlog⟩ := hy
  have ht := h1 y hyS
  have hfl : ⌊t y⌋₊ ≠ 0 := by
    have : 0 < ⌊t y⌋₊ := Nat.floor_pos.2 ht
    omega
  have a1 : 2 ^ k ≤ ⌊t y⌋₊ := hlog ▸ Nat.pow_log_le_self 2 hfl
  have a2 : ⌊t y⌋₊ < 2 ^ (k + 1) := hlog ▸ Nat.lt_pow_succ_log_self one_lt_two ⌊t y⌋₊
  constructor
  · have h2 : ((2 ^ k : ℕ) : ℝ) ≤ (⌊t y⌋₊ : ℝ) := by exact_mod_cast a1
    push_cast at h2
    exact h2.trans (Nat.floor_le (by linarith))
  · have h2 : ((⌊t y⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast a2
    push_cast at h2
    exact (Nat.lt_floor_add_one (t y)).trans_le h2

/-- The number of dyadic shells below `T ≤ M²`. -/
theorem shells_count {T M : ℝ} (hM : 2 ≤ M) (hT : 1 ≤ T) (hTM : T ≤ M ^ 2) :
    ((Nat.log 2 ⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * Real.log M := by
  set k := Nat.log 2 ⌊T⌋₊ with hk
  have hfl : ⌊T⌋₊ ≠ 0 := by
    have : 0 < ⌊T⌋₊ := Nat.floor_pos.2 hT
    omega
  have a1 : 2 ^ k ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 hfl
  have h2 : (2 : ℝ) ^ k ≤ T := by
    have h3 : ((2 ^ k : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast a1
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  have h4 := Real.log_le_log (by positivity) (h2.trans hTM)
  rw [Real.log_pow, Real.log_pow] at h4
  push_cast at h4
  have h5 : Real.log 2 ≤ Real.log M := Real.log_le_log two_pos hM
  have h6 := Real.log_two_gt_d9
  have h7 : ((k : ℝ) + 1) * 0.69 ≤ ((k : ℝ) + 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  push_cast
  linarith

end LatticeAux

open LatticeAux

theorem latticeSums_holds : LatticeSums := by
  refine ⟨1000, by norm_num, ?_, ?_, ?_, ?_⟩
  · -- inverse squares in a disk
    intro S x R hR hS
    have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    set K := Nat.log 2 ⌊1 + R⌋₊ + 1 with hKdef
    have hK : (K : ℝ) ≤ 5 * Real.log R :=
      shells_count hR (by linarith) (by
        have h1 := mul_le_mul_of_nonneg_right hR (show 0 ≤ R by linarith)
        have h2 : R ^ 2 = R * R := sq R
        linarith)
    have h := sum_shells S (fun y => 1 + zdNorm (y - x)) (fun y => ((1 + zdNorm (y - x)) ^ 2)⁻¹) K
      (fun _ => 25) (fun y _ => le_add_of_nonneg_right (zdNorm_nonneg _))
      (fun y hy => Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_le_floor
        (add_le_add le_rfl (hS y hy))))) (fun k _ T _ hT => by
        have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
        have hsub : T ⊆ Harmonic.square x (2 ^ (k + 1)) := by
          intro y hy
          rw [Harmonic.mem_square]
          intro i
          have h1 := abs_coord_le (y - x) i
          have h2 := (hT y hy).2
          have h3 : |((y i - x i : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (k + 1) := by
            rw [Pi.sub_apply] at h1
            linarith
          exact_mod_cast h3
        have hcard : (T.card : ℝ) ≤ (5 * 2 ^ k) ^ 2 := by
          have h1 := Finset.card_le_card hsub
          rw [Harmonic.card_square] at h1
          have h2 : (T.card : ℝ) ≤ (2 * 2 ^ (k + 1) + 1) ^ 2 := by exact_mod_cast h1
          have h3 : (2 : ℝ) * 2 ^ (k + 1) + 1 ≤ 5 * 2 ^ k := by
            rw [pow_succ]
            linarith
          exact h2.trans (pow_le_pow_left₀ (by positivity) h3 2)
        have hterm : ∀ y ∈ T, ((1 + zdNorm (y - x)) ^ 2)⁻¹ ≤ (((2 : ℝ) ^ k) ^ 2)⁻¹ := fun y hy =>
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hT y hy).1 2)
        refine (Finset.sum_le_card_nsmul T _ _ hterm).trans ?_
        rw [nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have e : (5 * (2 : ℝ) ^ k) ^ 2 = 25 * ((2 : ℝ) ^ k) ^ 2 := by ring
        linarith)
    refine h.trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  · -- the count
    intro S p a W D hW hD h
    refine (card_annulus S p a W D hW hD h).trans ?_
    have h1 : 0 ≤ (D + 1) * (W + 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  · -- inverse squares far from a point
    intro S p a W ρ hW hρ h
    have hρ0 : 0 < ρ := by linarith
    set t : Z2 → ℝ := fun y => ‖toC y - p‖ / ρ with ht
    set K := S.sup (fun y => Nat.log 2 ⌊t y⌋₊) + 1 with hKdef
    have hmain := sum_shells S t (fun y => (‖toC y - p‖ ^ 2)⁻¹) K
      (fun k => 48 * (W + 1) / ρ * (1 / 2) ^ k)
      (fun y hy => (one_le_div hρ0).2 (h y hy).2.2)
      (fun y hy => Nat.lt_succ_of_le (Finset.le_sup (f := fun y => Nat.log 2 ⌊t y⌋₊) hy))
      (fun k _ T hTS hT => by
        have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
        have h2kρ : 1 ≤ 2 ^ k * ρ := one_le_mul_of_one_le_of_one_le h2k hρ
        have hcard := card_annulus T p a W (2 ^ (k + 1) * ρ) hW (by positivity) (fun y hy => by
          refine ⟨(h y (hTS hy)).1, (h y (hTS hy)).2.1, ?_⟩
          have := (div_lt_iff₀ hρ0).1 (hT y hy).2
          exact this.le)
        have hcard' : (T.card : ℝ) ≤ 48 * (2 ^ k * ρ) * (W + 1) := by
          have h1 : (2 : ℝ) ^ (k + 1) * ρ + 1 ≤ 3 * (2 ^ k * ρ) := by
            rw [pow_succ]
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 16 * (W + 1) by linarith)
          linarith
        have hterm : ∀ y ∈ T, (‖toC y - p‖ ^ 2)⁻¹ ≤ ((2 ^ k * ρ) ^ 2)⁻¹ := fun y hy =>
          inv_anti₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hρ0).1 (hT y hy).1) 2)
        refine (Finset.sum_le_card_nsmul T _ _ hterm).trans ?_
        rw [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right hcard' (by positivity)).trans_eq ?_
        rw [one_div, inv_pow]
        field_simp)
    refine hmain.trans ?_
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_geometric_two_le K)
      (show 0 ≤ 48 * (W + 1) / ρ by exact div_nonneg (by linarith) hρ0.le)
    refine h1.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hρ0.le
  · -- inverse distances in an annulus
    intro S x a W M hW hM h
    have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    set K := Nat.log 2 ⌊1 + M⌋₊ + 1 with hKdef
    have hK : (K : ℝ) ≤ 5 * Real.log M :=
      shells_count hM (by linarith) (by
        have h1 := mul_le_mul_of_nonneg_right hM (show 0 ≤ M by linarith)
        have h2 : M ^ 2 = M * M := sq M
        linarith)
    have hmain := sum_shells S (fun y => 1 + zdNorm (y - x)) (fun y => (1 + zdNorm (y - x))⁻¹) K
      (fun _ => 48 * (W + 1)) (fun y _ => le_add_of_nonneg_right (zdNorm_nonneg _))
      (fun y hy => Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_le_floor
        (add_le_add le_rfl (h y hy).2.2)))) (fun k _ T hTS hT => by
        have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
        have hcard := card_annulus T (toC x) a W (2 ^ (k + 1)) hW (by positivity) (fun y hy => by
          refine ⟨(h y (hTS hy)).1, (h y (hTS hy)).2.1, ?_⟩
          have e : toC y - toC x = toC (y - x) := by
            apply Complex.ext <;> simp [toC]
          rw [e, WeakEst.norm_toC]
          linarith [(hT y hy).2])
        have hcard' : (T.card : ℝ) ≤ 48 * 2 ^ k * (W + 1) := by
          have h1 : (2 : ℝ) ^ (k + 1) + 1 ≤ 3 * 2 ^ k := by
            rw [pow_succ]
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 16 * (W + 1) by linarith)
          linarith
        have hterm : ∀ y ∈ T, (1 + zdNorm (y - x))⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := fun y hy =>
          inv_anti₀ (by positivity) (hT y hy).1
        refine (Finset.sum_le_card_nsmul T _ _ hterm).trans ?_
        rw [nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith)
    refine hmain.trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right hK (show 0 ≤ 48 * (W + 1) by linarith)
    have h2 : 0 ≤ (W + 1) * Real.log M := mul_nonneg (by linarith) hlog
    linarith

end AlignedRotor.FourSectors
