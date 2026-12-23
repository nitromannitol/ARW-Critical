/-
The centre lemma, ending in `lemCenter` of Interfaces.lean. Six statements as
`def ... : Prop` and the proof that they give it, with `trueSysSystem`, `bulkBound` and `rotCount_bounds`.

  statement    uses                                  kind
  cen_strip    nothing                               counting
  cen_lower    planarObservation                     algebra
  cen_expand   nothing                               algebra
  cen_test     cen_expand                            algebra
  cen_harm     kernelDifferences, harmonicDifferences,
               kernel_representation                 sums and analysis
  cen_pair     nothing                               algebra

The choice of `m0`, the use of these statements for `b`, `b'` and `η`, and the arithmetic of the last line are
proved below, in `lemCenter_of`. The bound `‖m0‖ ≤ T³` is for the complex norm; it uses the sum in `bulkBound`
and `|E⁰' - E⁰| ≤ 7/2`. `planarObservation`, `trueSysSystem`, `bulkBound` and `rotCount_bounds` are proved
in the library.

`T = r^(10⁻⁶)`, `S = S0 r`, the averaging square has side `l = ⌊S^(3/4)⌋` (`avSide`), and `boxAv l f x` is the
hat of the text. `b` is `errField`. `E⁰ = b - ∇(u/4 - P₀)`, so `G = ξ - E⁰` is a gradient for `ξ = b` and for
`ξ = η`. All six statements have finite sums only, except for the kernel in `cen_harm`.
-/
import FinalRotors.Interfaces
import FinalRotors.H2

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex Filter

/-- The side `l` of the averaging square. -/
noncomputable def avSide (r : ℝ) : ℕ := ⌊S0 r ^ ((3 : ℝ) / 4)⌋₊

/-- The moving square average, `f̂ x`. -/
noncomputable def boxAv (l : ℕ) (f : Z2 → ℝ) (x : Z2) : ℝ := avgOn (boxAt (toC x) l) f

/-- The average of a difference of a bounded function is `O(1/l)`. -/
def cen_strip : Prop :=
  ∀ (D : Z2 → ℝ) (B : ℝ) (c : Z2) (l : ℕ), 1 ≤ l → (∀ y ∈ boxAt (toC c) (l + 3), |D y| ≤ B) →
    ∀ i, |boxAv l (fun y => D (y + unitStep i) - D y) c| ≤ 2 * B / l

/-- The lower bound for `b`: the planar observation on the averaging square itself. `F` is an
integer field, solenoidal on the square. -/
def cen_lower : Prop :=
  ∃ C : ℝ, ∀ (u : Z2 → ℤ) (c : Z2) (l : ℕ), 1 ≤ l → AcyclicOn u (boxAt (toC c) l) →
    ∀ (F : Fin 2 → Z2 → ℝ) (M : ℝ),
      (∀ i, ∀ x ∈ boxAt (toC c) (l + 3), |F i x| ≤ M ∧ ∃ n : ℤ, F i x = n) →
      (∀ x ∈ boxAt (toC c) l, divg F x = 0) →
      -(C * (M + M ^ 2) * l) ≤ ∑ᶠ x ∈ boxAt (toC c) l, ∑ i, (errField u i x * F i x + F i x ^ 2 / 2)

/-- The expansion identity, summed over the square, with the two error terms: the boundary strip for `Φ` and the
summation by parts against the shifted `E⁰`. `t` is the constant of the translation test. -/
def cen_expand : Prop :=
  ∃ C : ℝ, ∀ (E0 ξ : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ) (y : Z2) (t : ℂ) (c : Z2) (l : ℕ) (M D : ℝ),
    (∀ x ∈ boxAt (toC c) (l + 2 * ‖toC y‖ + 6), divg E0 x = 0) →
    (∀ i, ∀ x ∈ boxAt (toC c) (l + 2 * ‖toC y‖ + 6), |E0 i x| ≤ M) →
    (∀ i, ∀ x ∈ boxAt (toC c) (l + 2 * ‖toC y‖ + 6), |g (x + unitStep i) - g x| ≤ D) →
    (∀ i, ∀ x ∈ boxAt (toC c) (l + 2 * ‖toC y‖ + 6), ξ i x = E0 i x + (g (x + unitStep i) - g x)) →
    let F : Fin 2 → Z2 → ℝ := fun i x => E0 i (x + y) - E0 i x + constField t i x
    |(∑ᶠ x ∈ boxAt (toC c) l, ∑ i, (ξ i x * F i x + F i x ^ 2 / 2))
        - ∑ᶠ x ∈ boxAt (toC c) l, ∑ i, (constField t i x * ξ i x + constField t i x ^ 2 / 2)|
      ≤ C * (M + D + ‖t‖) ^ 2 * (1 + ‖toC y‖) * l

/-- The test bound, for `ξ = E⁰ + ∇g` with the fractional class of `E⁰`: the lower bound of the
translation test, with the shifts `±y`, `±Jy`, gives that the average of `ξ` is small. -/
def cen_test : Prop :=
  ∀ Cs C0 : ℝ, ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r → ∀ (z θ lam : ℂ), Shift Cs (S0 r) lam →
    ∀ (E0 ξ : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ),
      (∀ x ∈ boxAt (r * z) (15 * S0 r ^ 2), divg E0 x = 0) →
      (∀ i, ∀ x ∈ boxAt (r * z) (15 * S0 r ^ 2), |E0 i x| ≤ (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 3) →
      (∀ x ∈ boxAt (r * z) (15 * S0 r ^ 2),
        (∃ n : ℤ, E0 0 x - (θ + lam * (starRingEnd ℂ) (toC x)).re = n) ∧
        (∃ n : ℤ, E0 1 x - (θ + lam * (starRingEnd ℂ) (toC x)).im = n)) →
      (∀ i, ∀ x ∈ boxAt (r * z) (15 * S0 r ^ 2), ξ i x = E0 i x + (g (x + unitStep i) - g x) ∧ |ξ i x| ≤ 1) →
      (∀ c ∈ boxAt (r * z) (5 * S0 r ^ 2), ∀ (F : Fin 2 → Z2 → ℝ) (M : ℝ),
        (∀ i, ∀ x ∈ boxAt (toC c) (avSide r + 3), |F i x| ≤ M ∧ ∃ n : ℤ, F i x = n) →
        (∀ x ∈ boxAt (toC c) (avSide r), divg F x = 0) →
        -(C0 * (M + M ^ 2) * avSide r)
          ≤ ∑ᶠ x ∈ boxAt (toC c) (avSide r), ∑ i, (ξ i x * F i x + F i x ^ 2 / 2)) →
      ∀ c ∈ boxAt (r * z) (5 * S0 r ^ 2), ∀ i,
        |boxAv (avSide r) (ξ i) c| ≤ (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 8 * S0 r ^ (-((1 : ℝ) / 6))

/-- If `η = E⁰ + ∇g`, `E⁰` is solenoidal and the average of `η` is at most `N` on a square of
side `2 S²`, then the average of `E⁰` varies on `10 B` by `O(N log S + M / S)`. -/
def cen_harm : Prop :=
  ∃ C S₁ : ℝ, ∀ (S : ℝ) (l : ℕ), S₁ ≤ S → (l : ℝ) ≤ S → ∀ (c : ℂ) (E0 η : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ)
    (M N : ℝ),
    (∀ x ∈ boxAt c (5 * S ^ 2), divg E0 x = 0) →
    (∀ i, ∀ x ∈ boxAt c (5 * S ^ 2), |E0 i x| ≤ M) →
    (∀ i, ∀ x ∈ boxAt c (5 * S ^ 2), η i x = E0 i x + (g (x + unitStep i) - g x)) →
    (∀ i, ∀ x ∈ boxAt c (2 * S ^ 2), |boxAv l (η i) x| ≤ N) →
    ∀ i, ∀ x ∈ boxAt c (10 * S), ∀ y ∈ boxAt c (10 * S),
      |boxAv l (E0 i) x - boxAv l (E0 i) y| ≤ C * (N * Real.log S + M / S)

/-- The two pairings on `B`, `2B`, `4B`, `8B`, for a system whose averaged current is at most
`N`. The half-edges are collected into edges, and `E` is replaced by its average against a gradient. -/
def cen_pair : Prop :=
  ∃ C S₁ : ℝ, ∀ (S : ℝ) (l : ℕ), S₁ ≤ S → 1 ≤ l → (l : ℝ) ≤ S →
    ∀ (c lam θ : ℂ) (X : Sys) (M N : ℝ), IsSystem (boxAt c (20 * S ^ 2)) lam θ X → 1 ≤ M → 0 ≤ N →
      (∀ i, ∀ x ∈ boxAt c (20 * S ^ 2), |X.E i x| ≤ M) →
      (∀ i, ∀ x ∈ boxAt c (10 * S), |boxAv l (X.E i) x| ≤ N) →
      ∀ j ∈ ({1, 2, 4, 8} : Finset ℕ),
        |avgOn (boxAt c (j * S)) (pairingDot X)| + |avgOn (boxAt c (j * S)) (pairingStack X)|
          ≤ C * (M ^ 2 * l / S + M * N)

/-! ### The composition -/

namespace Cen

theorem box_mono {c : ℂ} {L L' : ℝ} (h : L ≤ L') : boxAt c L ⊆ boxAt c L' := fun x hx => by
  obtain ⟨a, b, d, e⟩ := hx
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem box_step {c : ℂ} {L : ℝ} {x : Z2} (i : Fin 2) (hx : x ∈ boxAt c L) : x + unitStep i ∈ boxAt c (L + 2) := by
  obtain ⟨a, b, d, e⟩ := hx
  have h : ∀ k, x k ≤ (x + unitStep i) k ∧ (x + unitStep i) k ≤ x k + 1 := fun k => by
    fin_cases i <;> fin_cases k <;> simp [unitStep]
  have h0 : (x 0 : ℝ) ≤ ((x + unitStep i) 0 : ℤ) ∧ (((x + unitStep i) 0 : ℤ) : ℝ) ≤ x 0 + 1 :=
    ⟨by exact_mod_cast (h 0).1, by exact_mod_cast (h 0).2⟩
  have h1 : (x 1 : ℝ) ≤ ((x + unitStep i) 1 : ℤ) ∧ (((x + unitStep i) 1 : ℤ) : ℝ) ≤ x 1 + 1 :=
    ⟨by exact_mod_cast (h 1).1, by exact_mod_cast (h 1).2⟩
  exact ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2]⟩

theorem box_dir {c : ℂ} {L : ℝ} {x : Z2} (d : Fin 4) (hx : x ∈ boxAt c L) : x + step d ∈ boxAt c (L + 2) := by
  obtain ⟨a, b, e, f⟩ := hx
  have h : ∀ k, x k - 1 ≤ (x + step d) k ∧ (x + step d) k ≤ x k + 1 := fun k => by
    rw [Pi.add_apply]
    fin_cases d <;> fin_cases k <;> simp [step] <;> omega
  have h0 : (x 0 : ℝ) - 1 ≤ ((x + step d) 0 : ℤ) ∧ (((x + step d) 0 : ℤ) : ℝ) ≤ x 0 + 1 :=
    ⟨by exact_mod_cast (h 0).1, by exact_mod_cast (h 0).2⟩
  have h1 : (x 1 : ℝ) - 1 ≤ ((x + step d) 1 : ℤ) ∧ (((x + step d) 1 : ℤ) : ℝ) ≤ x 1 + 1 :=
    ⟨by exact_mod_cast (h 1).1, by exact_mod_cast (h 1).2⟩
  exact ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2]⟩

theorem box_box {c : ℂ} {L L' : ℝ} {c' x : Z2} (hc : c' ∈ boxAt c L) (hx : x ∈ boxAt (toC c') L') :
    x ∈ boxAt c (L + L') := by
  obtain ⟨a, b, d, e⟩ := hc
  obtain ⟨a', b', d', e'⟩ := hx
  have r0 : (toC c').re = (c' 0 : ℝ) := by simp [toC]
  have r1 : (toC c').im = (c' 1 : ℝ) := by simp [toC]
  rw [r0] at a' b'
  rw [r1] at d' e'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem box_finite (c : ℂ) (L : ℝ) : (boxAt c L).Finite := by
  refine Set.Finite.subset (Set.finite_Icc (![⌊c.re - L / 2⌋, ⌊c.im - L / 2⌋] : Fin 2 → ℤ)
    ![⌈c.re + L / 2⌉, ⌈c.im + L / 2⌉]) fun x hx => ?_
  obtain ⟨a, b, d, e⟩ := hx
  have h0 : ⌊c.re - L / 2⌋ ≤ x 0 := Int.floor_le_iff.2 (by linarith)
  have h1 : ⌊c.im - L / 2⌋ ≤ x 1 := Int.floor_le_iff.2 (by linarith)
  have h2 : x 0 ≤ ⌈c.re + L / 2⌉ := Int.le_ceil_iff.2 (by linarith)
  have h3 : x 1 ≤ ⌈c.im + L / 2⌉ := Int.le_ceil_iff.2 (by linarith)
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k <;> simpa

theorem box_nonempty (c : ℂ) {L : ℝ} (hL : 1 ≤ L) : (boxAt c L).Nonempty := by
  refine ⟨![⌈c.re - L / 2⌉, ⌈c.im - L / 2⌉], ?_⟩
  have h0 := Int.le_ceil (c.re - L / 2)
  have h1 := Int.ceil_lt_add_one (c.re - L / 2)
  have h2 := Int.le_ceil (c.im - L / 2)
  have h3 := Int.ceil_lt_add_one (c.im - L / 2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith

theorem ncard_pos {c : ℂ} {L : ℝ} (hL : 1 ≤ L) : (0 : ℝ) < (boxAt c L).ncard := by
  exact_mod_cast (box_nonempty c hL).ncard_pos (box_finite c L)

theorem avg_sum (c : ℂ) (L : ℝ) (f : Z2 → ℝ) :
    avgOn (boxAt c L) f = (∑ x ∈ (box_finite c L).toFinset, f x) / (boxAt c L).ncard := by
  unfold avgOn
  rw [finsum_mem_eq_finite_toFinset_sum _ (box_finite c L)]

theorem avg_sub (c : ℂ) (L : ℝ) (f g : Z2 → ℝ) :
    avgOn (boxAt c L) (fun x => f x - g x) = avgOn (boxAt c L) f - avgOn (boxAt c L) g := by
  rw [avg_sum, avg_sum, avg_sum, Finset.sum_sub_distrib, sub_div]

theorem avg_const {c : ℂ} {L : ℝ} (hL : 1 ≤ L) (a : ℝ) : avgOn (boxAt c L) (fun _ => a) = a := by
  rw [avg_sum, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ (box_finite c L),
    mul_div_cancel_left₀ _ (ncard_pos hL).ne']

theorem avg_congr {c : ℂ} {L : ℝ} {f g : Z2 → ℝ} (h : ∀ x ∈ boxAt c L, f x = g x) :
    avgOn (boxAt c L) f = avgOn (boxAt c L) g := by
  rw [avg_sum, avg_sum]
  exact congrArg (· / _) (Finset.sum_congr rfl fun x hx => h x ((box_finite c L).mem_toFinset.1 hx))

theorem abs_avg {c : ℂ} {L B : ℝ} (hL : 1 ≤ L) {f : Z2 → ℝ} (h : ∀ x ∈ boxAt c L, |f x| ≤ B) :
    |avgOn (boxAt c L) f| ≤ B := by
  have hn := ncard_pos (c := c) hL
  rw [avg_sum, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun x hx => h x ((box_finite c L).mem_toFinset.1 hx)).trans_eq ?_
  rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ (box_finite c L), mul_comm]

theorem acyclic_mono {u : Z2 → ℤ} {A B : Set Z2} (h : A ⊆ B) (hu : AcyclicOn u B) : AcyclicOn u A :=
  fun x hx => hu x (Relation.TransGen.mono (fun _ _ k => ⟨h k.1, h k.2.1, k.2.2⟩) x x hx)

/-- `E⁰ = b - ∇(u/4 - P₀)`. -/
theorem efld_eq (W : Z2 → ℤ) (r : ℝ) (z : ℂ) (i : Fin 2) (x : Z2) :
    Efld W r z 0 i x = errField W i x
      - (((W (x + unitStep i) : ℝ) / 4 - P0 r z (x + unitStep i)) - ((W x : ℝ) / 4 - P0 r z x)) := by
  have hc : constField (1 / 2 - I / 2) i x = (![1 / 2, -1 / 2] : Fin 2 → ℝ) i := by
    fin_cases i <;> simp [constField]
    all_goals norm_num
  have h0 : constField 0 i x = 0 := by simp [constField]
  simp only [Efld, errField, hc, h0]
  ring

theorem efld_shift (W : Z2 → ℤ) (r : ℝ) (z m0 : ℂ) (i : Fin 2) (x : Z2) :
    Efld W r z m0 i x = Efld W r z 0 i x - (![m0.re, m0.im] : Fin 2 → ℝ) i := by
  have h0 : constField 0 i x = 0 := by simp [constField]
  have h1 : constField m0 i x = (![m0.re, m0.im] : Fin 2 → ℝ) i := by fin_cases i <;> simp [constField]
  simp only [Efld, h0, h1, sub_zero]

theorem S0_bounds {r : ℝ} (hr : 0 < r) : r ^ ((1 : ℝ) / 20) / 2 ≤ S0 r ∧ S0 r ≤ r ^ ((1 : ℝ) / 20) := by
  have hy : (0 : ℝ) < r ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hr _
  set y := r ^ ((1 : ℝ) / 20) with hyd
  have e : (2 : ℝ) ^ Real.logb 2 y = y := Real.rpow_logb (by norm_num) (by norm_num) hy
  unfold S0
  rw [← hyd, ← Real.rpow_intCast]
  constructor
  · have h : Real.logb 2 y - 1 ≤ (⌊Real.logb 2 y⌋ : ℝ) := (Int.sub_one_lt_floor _).le
    have h' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
    rwa [Real.rpow_sub (by norm_num), e, Real.rpow_one] at h'
  · have h' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Int.floor_le (Real.logb 2 y))
    rwa [e] at h'

theorem beats (K : ℝ) {a b : ℝ} (h : a < b) : ∀ᶠ r : ℝ in atTop, K * r ^ a ≤ r ^ b := by
  have hT : Tendsto (fun r : ℝ => r ^ (b - a)) atTop atTop := tendsto_rpow_atTop (by linarith)
  filter_upwards [hT.eventually_ge_atTop K, eventually_gt_atTop (0 : ℝ)] with r hr h0
  have e : r ^ b = r ^ (b - a) * r ^ a := by
    rw [← Real.rpow_add h0]
    ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg h0.le _)

/-- Everything that is asked of a large radius. -/
theorem large (S₁ : ℝ) : ∀ᶠ r : ℝ in atTop, 0 < r ∧ max S₁ 100 ≤ S0 r ∧ 10 ≤ (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 3 ∧
    4 * (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 6 ≤ S0 r ^ ((1 : ℝ) / 8) ∧
    (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 11 * Real.log (S0 r) ≤ S0 r ^ ((1 : ℝ) / 24) := by
  have h1 := beats (2 * max S₁ 100) (show (0 : ℝ) < 1 / 20 by norm_num)
  have h2 := beats 10 (show (0 : ℝ) < 3 / 10 ^ 6 by norm_num)
  have h3 := beats 8 (show (6 : ℝ) / 10 ^ 6 < 1 / 160 by norm_num)
  have h4 := beats 2 (show (12 : ℝ) / 10 ^ 6 < 1 / 480 by norm_num)
  have hlog : ∀ᶠ r : ℝ in atTop, Real.log r ≤ r ^ ((1 : ℝ) / 10 ^ 6) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 10 ^ 6) (by norm_num)).bound one_pos
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with r hr h1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hr
    exact le_trans (le_abs_self _) hr
  filter_upwards [h1, h2, h3, h4, hlog, eventually_ge_atTop (1 : ℝ)] with r h1 h2 h3 h4 hl hr1
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨lo, hi⟩ := S0_bounds hr0
  have pw : ∀ k : ℕ, (r ^ ((1 : ℝ) / 10 ^ 6)) ^ k = r ^ ((k : ℝ) / 10 ^ 6) := fun k => by
    rw [← Real.rpow_natCast (r ^ ((1 : ℝ) / 10 ^ 6)) k, ← Real.rpow_mul hr0.le]
    ring_nf
  have hS : max S₁ 100 ≤ S0 r := by
    rw [Real.rpow_zero, mul_one] at h1
    linarith
  have hS1 : (1 : ℝ) ≤ S0 r := le_trans (by norm_num) (le_trans (le_max_right _ _) hS)
  have low : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → r ^ ((1 : ℝ) / 20 * b) / 2 ≤ S0 r ^ b := by
    intro b b0 b1
    have h := Real.rpow_le_rpow (by positivity) lo b0
    rw [Real.div_rpow (Real.rpow_nonneg hr0.le _) (by norm_num), ← Real.rpow_mul hr0.le] at h
    refine le_trans ?_ h
    have h2b : (2 : ℝ) ^ b ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) b1
      rwa [Real.rpow_one] at this
    gcongr
  refine ⟨hr0, hS, ?_, ?_, ?_⟩
  · rw [pw 3]
    rw [Real.rpow_zero, mul_one] at h2
    exact_mod_cast h2
  · rw [pw 6]
    have h := low (1 / 8) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 20 * (1 / 8) = 1 / 160 by norm_num] at h
    push_cast
    linarith
  · have h := low (1 / 24) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 20 * (1 / 24) = 1 / 480 by norm_num] at h
    have hlS : Real.log (S0 r) ≤ r ^ ((1 : ℝ) / 10 ^ 6) := by
      refine le_trans (Real.log_le_log (by linarith) (le_trans hi ?_)) hl
      have := Real.rpow_le_rpow_of_exponent_le hr1 (show (1 : ℝ) / 20 ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h11 := mul_le_mul_of_nonneg_left hlS (show 0 ≤ (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 11 by
      exact pow_nonneg (Real.rpow_nonneg hr0.le _) _)
    refine h11.trans ?_
    rw [← pow_succ, pw 12]
    push_cast
    linarith

/-- The arithmetic of the last line of the proof, `T^14 S^(-1/6) = O(S^(-1/8))`. -/
theorem final {S T l Ch Cp : ℝ} (hS : 100 ≤ S) (hT : 1 ≤ T) (hl1 : S ^ ((3 : ℝ) / 4) / 2 ≤ l)
    (hl2 : l ≤ S ^ ((3 : ℝ) / 4)) (hCh : 0 ≤ Ch) (hCp : 0 ≤ Cp) (h6 : 4 * T ^ 6 ≤ S ^ ((1 : ℝ) / 8))
    (h11 : T ^ 11 * Real.log S ≤ S ^ ((1 : ℝ) / 24)) :
    Cp * ((2 * T ^ 3) ^ 2 * l / S + 2 * T ^ 3 * (Ch * (T ^ 8 * S ^ (-((1 : ℝ) / 6)) * Real.log S + T ^ 3 / S)
        + 2 * (T ^ 8 * S ^ (-((1 : ℝ) / 6))) + 2 / l))
      ≤ Cp * (16 + 4 * Ch) * S ^ (-((1 : ℝ) / 8)) := by
  have S0' : (0 : ℝ) < S := by linarith
  have S1 : (1 : ℝ) ≤ S := by linarith
  have T0 : (0 : ℝ) ≤ T := by linarith
  have l0 : 0 < l := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos S0' _) two_pos) hl1
  have logS : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le S0']
    linarith [Real.exp_one_lt_d9]
  set s : ℝ := S ^ (-((1 : ℝ) / 8)) with hs
  have s0 : 0 ≤ s := Real.rpow_nonneg S0'.le _
  have mono : ∀ a b : ℝ, a ≤ b → S ^ a ≤ S ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le S1 h
  have split : ∀ a b : ℝ, S ^ (a + b) = S ^ a * S ^ b := fun a b => Real.rpow_add S0' a b
  have inv : (S : ℝ)⁻¹ = S ^ (-1 : ℝ) := (Real.rpow_neg_one S).symm
  -- the first term
  have a1 : (2 * T ^ 3) ^ 2 * l / S ≤ s := by
    have e : (2 * T ^ 3) ^ 2 * l / S = 4 * T ^ 6 * l * S⁻¹ := by ring
    have h : 4 * T ^ 6 * l * S⁻¹ ≤ S ^ ((1 : ℝ) / 8) * S ^ ((3 : ℝ) / 4) * S⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul h6 hl2 l0.le (Real.rpow_nonneg S0'.le _)) (inv_nonneg.2 S0'.le)
    rw [e]
    refine h.trans ?_
    rw [inv, ← split, ← split]
    exact mono _ _ (by norm_num)
  have T11 : T ^ 11 ≤ S ^ ((1 : ℝ) / 24) := (le_mul_of_one_le_right (pow_nonneg T0 _) logS).trans h11
  have a2 : T ^ 11 * Real.log S * S ^ (-((1 : ℝ) / 6)) ≤ s := by
    refine (mul_le_mul_of_nonneg_right h11 (Real.rpow_nonneg S0'.le _)).trans_eq ?_
    rw [← split, hs]
    norm_num
  have a3 : T ^ 11 * S ^ (-((1 : ℝ) / 6)) ≤ s := by
    refine (mul_le_mul_of_nonneg_right T11 (Real.rpow_nonneg S0'.le _)).trans_eq ?_
    rw [← split, hs]
    norm_num
  have T6 : T ^ 6 ≤ S ^ ((1 : ℝ) / 8) := le_trans (by linarith [pow_nonneg T0 6]) h6
  have a4 : T ^ 6 / S ≤ s := by
    rw [div_eq_mul_inv, inv]
    refine (mul_le_mul_of_nonneg_right T6 (Real.rpow_nonneg S0'.le _)).trans ?_
    rw [← split]
    exact mono _ _ (by norm_num)
  have a5 : T ^ 3 / l ≤ 2 * s := by
    have T3 : T ^ 3 ≤ S ^ ((1 : ℝ) / 8) := (pow_le_pow_right₀ hT (by norm_num)).trans T6
    rw [div_le_iff₀ l0]
    have h : S ^ ((1 : ℝ) / 8) ≤ s * S ^ ((3 : ℝ) / 4) := by
      rw [hs, ← split]
      exact mono _ _ (by norm_num)
    have h' := mul_le_mul_of_nonneg_left hl1 s0
    linarith
  have total : (2 * T ^ 3) ^ 2 * l / S + 2 * T ^ 3 * (Ch * (T ^ 8 * S ^ (-((1 : ℝ) / 6)) * Real.log S + T ^ 3 / S)
        + 2 * (T ^ 8 * S ^ (-((1 : ℝ) / 6))) + 2 / l)
      = (2 * T ^ 3) ^ 2 * l / S + 2 * Ch * (T ^ 11 * Real.log S * S ^ (-((1 : ℝ) / 6)))
        + 2 * Ch * (T ^ 6 / S) + 4 * (T ^ 11 * S ^ (-((1 : ℝ) / 6))) + 4 * (T ^ 3 / l) := by ring
  have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2 * Ch by linarith)
  have b4 := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 2 * Ch by linarith)
  rw [mul_assoc Cp, total]
  refine mul_le_mul_of_nonneg_left ?_ hCp
  nlinarith [mul_nonneg hCh s0]

end Cen

set_option maxHeartbeats 1000000 in
theorem lemCenter_of (hstrip : cen_strip) (hlow : cen_lower) (hexp : cen_expand) (htest : cen_expand → cen_test)
    (hharm : cen_harm) (hpair : cen_pair) (hsys : trueSysSystem) (hbulk : bulkBound) (hrc : rotCount_bounds) :
    lemCenter := by
  intro Cs
  obtain ⟨Cl, hlow⟩ := hlow
  obtain ⟨r1, htest⟩ := htest hexp Cs (max Cl 0)
  obtain ⟨Ch, S1, hharm⟩ := hharm
  obtain ⟨Cp, S2, hpair⟩ := hpair
  obtain ⟨r2, hbulk⟩ := hbulk
  obtain ⟨r3, h3⟩ := eventually_atTop.1 (Cen.large (max S1 S2))
  set Ch' : ℝ := max Ch 0 with hCh'
  set Cp' : ℝ := max Cp 0 with hCp'
  refine ⟨Cp' * (16 + 4 * Ch'), max (max r1 r2) r3, ?_⟩
  intro n A u hagg r hr hrr z hz hreg hshift η η' hη hη'
  have hr1 : r1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hrr
  have hr2 : r2 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hrr
  obtain ⟨hr0, hSm, hT8, h6, h11⟩ := h3 r (le_trans (le_max_right _ _) hrr)
  have hS100 : (100 : ℝ) ≤ S0 r := le_trans (le_max_right _ _) hSm
  have hSS1 : S1 ≤ S0 r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hSm
  have hSS2 : S2 ≤ S0 r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hSm
  have hz0 : z ≠ 0 := fun h => by
    have h1 := hz.1
    rw [h, norm_zero] at h1
    exact absurd h1 (not_le.2 (Real.rpow_pos_of_pos hr0 _))
  set S : ℝ := S0 r with hSd
  set T : ℝ := r ^ ((1 : ℝ) / 10 ^ 6) with hTd
  set l : ℕ := avSide r with hld
  have S1' : (1 : ℝ) ≤ S := by linarith
  have SS : S ≤ S ^ 2 := le_self_pow₀ S1' two_ne_zero
  have hT1 : 1 ≤ T := Real.one_le_rpow (by
    by_contra h
    have h' : T ≤ 1 := Real.rpow_le_one hr0.le (not_le.1 h).le (by norm_num)
    have := pow_le_one₀ (n := 3) (show 0 ≤ T from Real.rpow_nonneg hr0.le _) h'
    linarith) (by norm_num)
  have y1 : (1 : ℝ) ≤ S ^ ((3 : ℝ) / 4) := Real.one_le_rpow S1' (by norm_num)
  have hl2 : (l : ℝ) ≤ S ^ ((3 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hln : 1 ≤ l := Nat.le_floor (by exact_mod_cast y1)
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hln
  have hl1 : S ^ ((3 : ℝ) / 4) / 2 ≤ l := by
    have h : S ^ ((3 : ℝ) / 4) < (l : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hlS : (l : ℝ) ≤ S := by
    refine hl2.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le S1' (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  set B : Set Z2 := boxAt (r * z) (20 * S ^ 2) with hB
  set W : Z2 → ℤ := fun x => (u x : ℤ) with hW
  set W' : Z2 → ℤ := fun x => (rotCount A u x : ℤ) with hW'
  set E0 : Fin 2 → Z2 → ℝ := Efld W r z 0 with hE0
  set E0' : Fin 2 → Z2 → ℝ := Efld W' r z 0 with hE0'
  have sysu : ∀ m : ℂ, IsSystem B (lamOf z) (theta0 r z - m) (trueSys W r z m η) := fun m =>
    hsys n A u hagg r z m hz0 B hreg u (Or.inl rfl) η hη
  have sysv : ∀ m : ℂ, IsSystem B (lamOf z) (theta0 r z - m) (trueSys W' r z m η') := fun m =>
    hsys n A u hagg r z m hz0 B hreg (rotCount A u) (Or.inr rfl) η' hη'
  have bulk : ∀ i, ∀ x ∈ B, ∀ j, ∀ y ∈ B, |E0 i x| + |E0' j y| ≤ T ^ 3 := fun i x hx j y hy =>
    hbulk n A u hagg r hr hr2 z hz x hx y hy i j
  have bu : ∀ i, ∀ x ∈ B, |E0 i x| ≤ T ^ 3 := fun i x hx =>
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) (bulk i x hx i x hx)
  have bv : ∀ i, ∀ x ∈ B, |E0' i x| ≤ T ^ 3 := fun i x hx =>
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (bulk i x hx i x hx)
  -- smaller squares inside `B`
  have inB : ∀ L : ℝ, L ≤ 20 * S ^ 2 → boxAt (r * z) L ⊆ B := fun L h => Cen.box_mono h
  have edge : ∀ i, ∀ x ∈ boxAt (r * z) (15 * S ^ 2), x ∈ B ∧ x + unitStep i ∈ B := fun i x hx =>
    ⟨inB _ (by nlinarith) hx, inB _ (by nlinarith) (Cen.box_step i hx)⟩
  have av_box : ∀ c ∈ boxAt (r * z) (5 * S ^ 2), ∀ x ∈ boxAt (toC c) ((l : ℝ) + 3),
      x ∈ boxAt (r * z) (15 * S ^ 2) := fun c hc x hx =>
    Cen.box_mono (by nlinarith) (Cen.box_box hc hx)
  -- the test bound for `b`, `b'` and `η`
  have test_b : ∀ (V : Z2 → ℤ) (η₀ : Fin 2 → Z2 → ℝ), AcyclicOn V B →
      (∀ m, IsSystem B (lamOf z) (theta0 r z - m) (trueSys V r z m η₀)) →
      (∀ i, ∀ x ∈ B, |Efld V r z 0 i x| ≤ T ^ 3) →
      ∀ c ∈ boxAt (r * z) (5 * S ^ 2), ∀ i, |boxAv l (errField V i) c| ≤ T ^ 8 * S ^ (-((1 : ℝ) / 6)) := by
    intro V η₀ hac hs hb
    have s0 := hs 0
    refine htest r hr1 z (theta0 r z - 0) (lamOf z) hshift (Efld V r z 0) (errField V)
      (fun x => (V x : ℝ) / 4 - P0 r z x) (fun x hx => ?_) (fun i x hx => hb i x (edge 0 x hx).1)
      (fun x hx => s0.frac x (edge 0 x hx).1) (fun i x hx => ⟨?_, ?_⟩) (fun c hc F M hF hdiv => ?_)
    · exact s0.solenoidal x (inB _ (by nlinarith) hx) fun d =>
        inB (15 * S ^ 2 + 2) (by nlinarith) (Cen.box_dir d hx)
    · rw [Cen.efld_eq]
      ring
    · exact (abs_errField_le_three_quarters _ _ _).trans (by norm_num)
    · have hsub : boxAt (toC c) (l : ℝ) ⊆ B := fun x hx =>
        inB _ (by nlinarith) (av_box c hc x (Cen.box_mono (by linarith) hx))
      have h := hlow V c l hln (Cen.acyclic_mono hsub hac) F M hF hdiv
      refine le_trans (neg_le_neg ?_) h
      obtain ⟨x, hx⟩ := Cen.box_nonempty (toC c) (show (1 : ℝ) ≤ (l : ℝ) + 3 by linarith)
      have M0 : 0 ≤ M := le_trans (abs_nonneg _) (hF 0 x hx).1
      have hM : 0 ≤ M + M ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) (Nat.cast_nonneg _)
  have test_η : ∀ c ∈ boxAt (r * z) (5 * S ^ 2), ∀ i, |boxAv l (η i) c| ≤ T ^ 8 * S ^ (-((1 : ℝ) / 6)) := by
    have s0 := sysu 0
    obtain ⟨g, hg⟩ := s0.al_grad
    have half : ∀ i, ∀ x ∈ boxAt (r * z) (15 * S ^ 2), |η i x| = 1 / 2 := fun i x hx => by
      rcases s0.half i x (edge i x hx).1 (edge i x hx).2 with h | h
      · change η i x = 1 / 2 at h
        rw [h]
        norm_num
      · change η i x = -(1 / 2) at h
        rw [h]
        norm_num
    refine htest r hr1 z (theta0 r z - 0) (lamOf z) hshift E0 η g (fun x hx => ?_)
      (fun i x hx => bu i x (edge 0 x hx).1) (fun x hx => s0.frac x (edge 0 x hx).1)
      (fun i x hx => ⟨?_, (half i x hx).le.trans (by norm_num)⟩) (fun c hc F M hF hdiv => ?_)
    · exact s0.solenoidal x (inB _ (by nlinarith) hx) fun d =>
        inB (15 * S ^ 2 + 2) (by nlinarith) (Cen.box_dir d hx)
    · have h := hg i x (edge i x hx).1 (edge i x hx).2
      change η i x - E0 i x = _ at h
      linarith
    · obtain ⟨y, hy⟩ := Cen.box_nonempty (toC c) (show (1 : ℝ) ≤ (l : ℝ) + 3 by linarith)
      have M0 : 0 ≤ M := le_trans (abs_nonneg _) (hF 0 y hy).1
      have pos : 0 ≤ ∑ᶠ x ∈ boxAt (toC c) (l : ℝ), ∑ i, (η i x * F i x + F i x ^ 2 / 2) := by
        refine finsum_nonneg fun x => finsum_nonneg fun hx => Finset.sum_nonneg fun i _ => ?_
        have hx3 : x ∈ boxAt (toC c) ((l : ℝ) + 3) := Cen.box_mono (by linarith) hx
        obtain ⟨k, hk⟩ := (hF i x hx3).2
        have he := half i x (av_box c hc x hx3)
        have hkk : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
          have : |k| ≤ k ^ 2 := by
            by_cases h0 : k = 0
            · rw [h0]
              decide
            · have h1 : 1 ≤ |k| := Int.one_le_abs h0
              nlinarith [sq_abs k]
          exact_mod_cast this
        have hm : |η i x * F i x| = |(k : ℝ)| / 2 := by
          rw [abs_mul, he, hk]
          ring
        rw [hk] at hm ⊢
        linarith [(abs_le.1 hm.le).1]
      refine le_trans (neg_nonpos.2 ?_) pos
      exact mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) (Nat.cast_nonneg _)
  have hacu : AcyclicOn W B := hreg.2.1
  have hacv : AcyclicOn W' B := hreg.2.2
  have tb := test_b W η hacu sysu bu
  have tb' := test_b W' η' hacv sysv bv
  -- the harmonic remainder
  obtain ⟨g, hg⟩ := (sysu 0).al_grad
  set N0 : ℝ := T ^ 8 * S ^ (-((1 : ℝ) / 6)) with hN0
  have N00 : 0 ≤ N0 := mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have in5 : ∀ x ∈ boxAt (r * z) (5 * S ^ 2), x ∈ boxAt (r * z) (15 * S ^ 2) := fun x hx =>
    Cen.box_mono (by nlinarith) hx
  have osc := hharm S l hSS1 hlS (r * z) E0 η g (T ^ 3) N0
    (fun x hx => (sysu 0).solenoidal x (inB _ (by nlinarith) hx) fun d =>
      inB (5 * S ^ 2 + 2) (by nlinarith) (Cen.box_dir d hx))
    (fun i x hx => bu i x (edge 0 x (in5 x hx)).1)
    (fun i x hx => by
      have h := hg i x (edge i x (in5 x hx)).1 (edge i x (in5 x hx)).2
      change η i x - E0 i x = _ at h
      linarith)
    (fun i x hx => test_η x (Cen.box_mono (by nlinarith) hx) i)
  set ω : ℝ := Ch' * (N0 * Real.log S + T ^ 3 / S) with hω
  have logS0 : 0 ≤ Real.log S := Real.log_nonneg S1'
  have inner0 : 0 ≤ N0 * Real.log S + T ^ 3 / S :=
    add_nonneg (mul_nonneg N00 logS0) (div_nonneg (pow_nonneg (by linarith) _) (by linarith))
  have osc' : ∀ i, ∀ x ∈ boxAt (r * z) (10 * S), ∀ y ∈ boxAt (r * z) (10 * S),
      |boxAv l (E0 i) x - boxAv l (E0 i) y| ≤ ω := fun i x hx y hy =>
    (osc i x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) inner0)
  -- the centering
  set c0 : Z2 := ![⌈r * z.re - 1 / 2⌉, ⌈r * z.im - 1 / 2⌉] with hc0
  have re : ((r : ℂ) * z).re = r * z.re := by simp
  have im : ((r : ℂ) * z).im = r * z.im := by simp
  have hc0m : c0 ∈ boxAt (r * z) 2 := by
    have h0 := Int.le_ceil (r * z.re - 1 / 2)
    have h1 := Int.ceil_lt_add_one (r * z.re - 1 / 2)
    have h2 := Int.le_ceil (r * z.im - 1 / 2)
    have h3 := Int.ceil_lt_add_one (r * z.im - 1 / 2)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hc0, re, im, Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
  have hc010 : c0 ∈ boxAt (r * z) (10 * S) := Cen.box_mono (by linarith) hc0m
  set m0 : ℂ := ⟨boxAv l (E0 0) c0, boxAv l (E0 1) c0⟩ with hm0
  have near : ∀ x ∈ boxAt (r * z) (10 * S), ∀ y ∈ boxAt (toC x) ((l : ℝ) + 3), y ∈ B := fun x hx y hy =>
    inB _ (by nlinarith) (Cen.box_box hx hy)
  have lbox : ∀ x : Z2, boxAt (toC x) (l : ℝ) ⊆ boxAt (toC x) ((l : ℝ) + 3) := fun x =>
    Cen.box_mono (by linarith)
  have diff : ∀ i, ∀ x ∈ B, |E0' i x - E0 i x| ≤ 7 / 2 → |E0 i x| ≤ (T ^ 3 + 7 / 2) / 2 := by
    intro i x hx h
    have h1 := bulk i x hx i x hx
    have h2 := abs_sub_abs_le_abs_sub (E0 i x) (E0' i x)
    rw [abs_sub_comm] at h2
    linarith
  have hD : ∀ x, 0 ≤ (W' x : ℝ) - W x ∧ (W' x : ℝ) - W x ≤ 4 := fun x => by
    obtain ⟨h1, h2⟩ := (hrc n A u hagg).1 x
    have a1 : (u x : ℝ) ≤ (rotCount A u x : ℝ) := by exact_mod_cast h1
    have a2 : (rotCount A u x : ℝ) ≤ (u x : ℝ) + 4 := by exact_mod_cast h2
    simp only [hW, hW', Int.cast_natCast]
    exact ⟨by linarith, by linarith⟩
  have dE : ∀ i x, E0' i x - E0 i x = (errField W' i x - errField W i x)
      - (((W' (x + unitStep i) : ℝ) - W (x + unitStep i)) / 4 - ((W' x : ℝ) - W x) / 4) := fun i x => by
    simp only [hE0, hE0', Cen.efld_eq]
    ring
  have small : ∀ i, ∀ x, |E0' i x - E0 i x| ≤ 7 / 2 := fun i x => by
    rw [dE]
    have a1 := abs_le.1 (abs_errField_le_three_quarters W' i x)
    have a2 := abs_le.1 (abs_errField_le_three_quarters W i x)
    have a3 := hD x
    have a4 := hD (x + unitStep i)
    exact abs_le.2 ⟨by linarith [a3.1, a4.2], by linarith [a3.2, a4.1]⟩
  have mi : ∀ i : Fin 2, |(![m0.re, m0.im] : Fin 2 → ℝ) i| ≤ (T ^ 3 + 7 / 2) / 2 := fun i => by
    have e : (![m0.re, m0.im] : Fin 2 → ℝ) i = boxAv l (E0 i) c0 := by fin_cases i <;> rfl
    rw [e]
    refine Cen.abs_avg hlR fun y hy => ?_
    have hyB : y ∈ B := near c0 hc010 y (lbox _ hy)
    exact diff i y hyB (small i y)
  have mT : ∀ i : Fin 2, |(![m0.re, m0.im] : Fin 2 → ℝ) i| ≤ T ^ 3 := fun i => (mi i).trans (by linarith)
  have hm : ‖m0‖ ≤ T ^ 3 := by
    have a : |m0.re| ≤ (T ^ 3 + 7 / 2) / 2 := mi 0
    have b : |m0.im| ≤ (T ^ 3 + 7 / 2) / 2 := mi 1
    have h2 : Real.sqrt 2 ≤ 29 / 20 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    refine (Complex.norm_le_sqrt_two_mul_max m0).trans ?_
    refine (mul_le_mul h2 (max_le a b) (le_max_of_le_left (abs_nonneg _)) (by norm_num)).trans ?_
    linarith
  refine ⟨m0, hm, fun j hj => ?_⟩
  set N : ℝ := ω + 2 * N0 + 2 / l with hN
  have l0 : (0 : ℝ) < l := by linarith
  have N0' : 0 ≤ N := by
    have : 0 ≤ ω := mul_nonneg (le_max_right _ _) inner0
    have : (0 : ℝ) ≤ 2 / l := div_nonneg (by norm_num) l0.le
    linarith
  have ME : ∀ V : Z2 → ℤ, (∀ i, ∀ x ∈ B, |Efld V r z 0 i x| ≤ T ^ 3) →
      ∀ i, ∀ x ∈ B, |Efld V r z m0 i x| ≤ 2 * T ^ 3 := fun V hV i x hx => by
    rw [Cen.efld_shift]
    exact (abs_sub _ _).trans (by linarith [hV i x hx, mT i])
  have avm : ∀ V : Z2 → ℤ, ∀ i, ∀ x : Z2, boxAv l (Efld V r z m0 i) x
      = boxAv l (Efld V r z 0 i) x - (![m0.re, m0.im] : Fin 2 → ℝ) i := fun V i x => by
    unfold boxAv
    rw [Cen.avg_congr fun y _ => Cen.efld_shift V r z m0 i y, Cen.avg_sub, Cen.avg_const hlR]
  have mid : ∀ i, ∀ x ∈ boxAt (r * z) (10 * S),
      |boxAv l (E0 i) x - (![m0.re, m0.im] : Fin 2 → ℝ) i| ≤ ω := fun i x hx => by
    have e : (![m0.re, m0.im] : Fin 2 → ℝ) i = boxAv l (E0 i) c0 := by fin_cases i <;> rfl
    rw [e]
    exact osc' i x hx c0 hc010
  have Nu : ∀ i, ∀ x ∈ boxAt (r * z) (10 * S), |boxAv l (Efld W r z m0 i) x| ≤ N := fun i x hx => by
    rw [avm]
    refine (mid i x hx).trans ?_
    have : (0 : ℝ) ≤ 2 / l := div_nonneg (by norm_num) l0.le
    linarith
  have Nv : ∀ i, ∀ x ∈ boxAt (r * z) (10 * S), |boxAv l (Efld W' r z m0 i) x| ≤ N := fun i x hx => by
    have x5 : x ∈ boxAt (r * z) (5 * S ^ 2) := Cen.box_mono (by nlinarith) hx
    set D : Z2 → ℝ := fun y => ((W' y : ℝ) - W y) / 4 with hDd
    have e : boxAv l (E0' i) x - boxAv l (E0 i) x = boxAv l (errField W' i) x - boxAv l (errField W i) x
        - boxAv l (fun y => D (y + unitStep i) - D y) x := by
      unfold boxAv
      rw [← Cen.avg_sub, ← Cen.avg_sub, ← Cen.avg_sub]
      exact Cen.avg_congr fun y _ => by rw [dE]
    have s := hstrip D 1 x l hln (fun y _ => by
      have h := hD y
      rw [hDd]
      exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩) i
    rw [mul_one] at s
    have a1 := abs_le.1 (tb' x x5 i)
    have a2 := abs_le.1 (tb x x5 i)
    have a3 := abs_le.1 s
    have a4 := abs_le.1 (mid i x hx)
    rw [avm]
    change |boxAv l (E0' i) x - _| ≤ N
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2, a4.1], by linarith [a1.2, a2.1, a3.1, a4.2]⟩
  have hM : (1 : ℝ) ≤ 2 * T ^ 3 := by
    have := one_le_pow₀ (n := 3) hT1
    linarith
  have last := Cen.final (S := S) (T := T) (l := l) (Ch := Ch') (Cp := Cp') hS100 hT1 hl1 hl2
    (le_max_right _ _) (le_max_right _ _) h6 h11
  have pair : ∀ (V : Z2 → ℤ) (η₀ : Fin 2 → Z2 → ℝ),
      (∀ m, IsSystem B (lamOf z) (theta0 r z - m) (trueSys V r z m η₀)) →
      (∀ i, ∀ x ∈ B, |Efld V r z 0 i x| ≤ T ^ 3) →
      (∀ i, ∀ x ∈ boxAt (r * z) (10 * S), |boxAv l (Efld V r z m0 i) x| ≤ N) →
      |avgOn (boxAt (r * z) (j * S)) (pairingDot (trueSys V r z m0 η₀))|
        + |avgOn (boxAt (r * z) (j * S)) (pairingStack (trueSys V r z m0 η₀))|
        ≤ Cp' * (16 + 4 * Ch') * S ^ (-((1 : ℝ) / 8)) := by
    intro V η₀ hs hb hN'
    have h := hpair S l hSS2 hln hlS (r * z) (lamOf z) (theta0 r z - m0) (trueSys V r z m0 η₀) (2 * T ^ 3) N
      (hs m0) hM N0' (ME V hb) hN' j hj
    refine h.trans (le_trans (mul_le_mul_of_nonneg_right (le_max_left Cp 0) ?_) ?_)
    · exact add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) l0.le) (by linarith))
        (mul_nonneg (by linarith) N0')
    · exact last
  exact ⟨pair W η sysu bu Nu, pair W' η' sysv bv Nv⟩

end FinalRotors
