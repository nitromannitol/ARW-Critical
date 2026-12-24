/-
The first clause of `IdentBound` (lines 294-299) from the forest and the tree for one seed.

`A_h = -a₀` and `a₁` solve `eq:aug` for `(f, c) = (0, 1)` and `(1, 0)`. The function
`A_* - A_h + ((1 - p) / p) (a₁ - A_h)` is `O(ε_N^q)` on `[1/16, 1/8]` (one added particle, and the
tree with lookback `h` against the tree with the full history) and close to a Laurent polynomial of
bounded degree on `[1/16, 1]`. Interpolation gives it at `p = 1`.
-/
import LongRange.StageBIdent
import LongRange.Ident.InterpolatePiece
import LongRange.Tree.TorusLimitCore
import LongRange.Tree.RealOps
import LongRange.Tree.StrongKillingPiece

open MeasureTheory ArwMonotonicity Filter Polynomial
open scoped Topology

namespace ArwLongrange
namespace StageB
namespace SeedIdent

open TorusLimit

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

/-! ## Real parameters -/

/-- A real solution of `eq:aug` is a complex one. -/
private lemma sol_cast {P : G → ℝ} {s r p c a : ℝ} {f V : TState G h → ℝ}
    (hsol : IsSol P s r p f c V a) :
    IsSol P s (r : ℂ) (p : ℂ) (fun t => (f t : ℂ)) (c : ℂ) (fun t => (V t : ℂ)) (a : ℂ) := by
  obtain ⟨⟨B, hB⟩, heq, hnu⟩ := hsol
  refine ⟨⟨B, fun t => ?_⟩, fun t => ?_, ?_⟩
  · rw [Complex.norm_real]
    exact hB t
  · have hF : (Ffun t : ℂ) = ((Ffun t : ℝ) : ℂ) := by
      unfold Ffun
      split <;> simp
    rw [meanOp_cast, hF]
    have H := congrArg ((↑) : ℝ → ℂ) (heq t)
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] at H
    exact H
  · rw [nu_cast, hnu]

/-- Existence at real parameters for real data, by taking real parts. -/
private lemma real_part_sol {P : G → ℝ} {δ s r p c a₀ B : ℝ} {f : TState G h → ℝ}
    {W : TState G h → ℂ} {a : ℂ} (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hc : c = a₀) (hW : ∀ t, ‖W t‖ ≤ B)
    (hsol : IsSol P s (r : ℂ) (p : ℂ) (fun t => (f t : ℂ)) (c : ℂ) W a) :
    IsSol P s r p f a₀ (fun t => (W t).re) a.re := by
  subst hc
  obtain ⟨-, heq, hnu⟩ := hsol
  refine ⟨⟨B, fun t => (Complex.abs_re_le_norm _).trans (hW t)⟩, fun t => ?_, ?_⟩
  · have hM : (meanOp P s (r : ℂ) (p : ℂ) W t).re = meanOp P s r p (fun t => (W t).re) t := by
      have e := re_visits (P := P) (s := s) (r := r) (p := p) hP hs hr hp
        (List.range' (2 ^ h) (2 ^ h)) (g := kidSum W) (norm_kidSum_le (𝕜 := ℂ) hW) t.tree
      have ek : (fun u => (kidSum W u).re) = kidSum (fun v => (W v).re) :=
        funext fun u => kidSum_re u
      rw [ek] at e
      exact e
    have hF : (Ffun t : ℂ) = ((Ffun t : ℝ) : ℂ) := by
      unfold Ffun
      split <;> simp
    have H := congrArg Complex.re (heq t)
    rw [hF] at H
    simpa [hM] using H
  · have hN : (nu P s (r : ℂ) (p : ℂ) W).re = nu P s r p (fun t => (W t).re) := by
      unfold nu rootMean
      rw [re_oldSum]
      congr 1
      funext x _
      rw [re_emitSum]
      congr 1
      funext b k
      exact re_visits (P := P) (s := s) (r := r) (p := p) hP hs hr hp _ (B := B)
        (g := fun T => W fun i => T i) (fun _ => hW _) _
    rw [← hN, hnu, Complex.ofReal_re]

/-! ## The bound of `LaurentPiece` at real parameters -/

private lemma laurent_real {P : G → ℝ} {s r lam ρ E : ℝ} {n : ℕ} (hρ : 0 ≤ ρ)
    (hrs : |r - sOf lam| ≤ ρ) {f : TState G h → ℝ} {c : ℝ} (hf : ∀ t, ‖f t‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hL : ∀ (F : ℕ → TState G h → ℂ) (C : ℕ → ℂ) (B : ℝ), (∀ i, Bdd B (F i)) → (∀ i, ‖C i‖ ≤ B) →
      ∃ (Vk : ℤ → TState G h → ℂ) (ak : ℤ → ℂ), ∀ p : ℂ, NearPar lam ρ (r : ℂ) p →
        ∀ V a, IsSol P s (r : ℂ) p (fun t => ∑ i ∈ Finset.range (0 + 1), F i t * p ^ i)
            (∑ i ∈ Finset.range (0 + 1), C i * p ^ i) V a →
          (∀ t, ‖V t - ∑ k ∈ Finset.Icc (-(n : ℤ)) n, Vk k t * p ^ k‖ ≤ E * B) ∧
          ‖a - ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ak k * p ^ k‖ ≤ E * B) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ 2 * n ∧ ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1,
      ∀ (V : TState G h → ℝ) (a : ℝ), IsSol P s r p f c V a → |a - Q.eval p / p ^ n| ≤ E := by
  obtain ⟨Vk, ak, H⟩ := hL (fun _ t => (f t : ℂ)) (fun _ => (c : ℂ)) 1
    (fun _ t => by rw [Complex.norm_real]; exact hf t)
    (fun _ => by rw [Complex.norm_real]; exact hc)
  refine ⟨∑ k ∈ Finset.Icc (-(n : ℤ)) n, Polynomial.C (ak k).re * X ^ (k + n).toNat, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [Finset.mem_Icc] at hk
    omega
  intro p hp V a hsol
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hnear : NearPar lam ρ (r : ℂ) (p : ℂ) := by
    refine ⟨?_, p, hp, by simpa using hρ⟩
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact hrs
  have hb := (H p hnear (fun t => (V t : ℂ)) (a : ℂ)
    (by simpa using sol_cast hsol)).2
  rw [mul_one] at hb
  have e : (∑ k ∈ Finset.Icc (-(n : ℤ)) n, Polynomial.C (ak k).re * X ^ (k + n).toNat).eval p
      / p ^ n = (∑ k ∈ Finset.Icc (-(n : ℤ)) n, ak k * (p : ℂ) ^ k).re := by
    rw [eval_finsetSum, Finset.sum_div, Complex.re_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [← Complex.ofReal_zpow, Complex.re_mul_ofReal, eval_mul, eval_C, eval_pow, eval_X,
      mul_div_assoc]
    congr 1
    rw [div_eq_iff (pow_ne_zero _ hp0.ne'), ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ hp0.ne', Int.toNat_of_nonneg (by omega)]
  have := (Complex.abs_re_le_norm _).trans hb
  rw [Complex.sub_re, Complex.ofReal_re, ← e] at this
  exact this

/-! ## The tree with lookback `h` against the tree with the full history -/

private lemma visitsBack_lookback (P : G → ℝ) (s r p : ℝ) {m h h' : ℕ} (hm : m ≤ h) (hm' : m ≤ h') :
    ∀ (l : List ℕ), (∀ j ∈ l, j < 2 ^ (m + 1)) → ∀ g,
      visitsBack P s r p h l g = visitsBack P s r p h' l g := by
  have key : ∀ k, m ≤ k → ∀ j < 2 ^ (m + 1), j / 2 ^ k ≤ 1 := by
    intro k hk j hj
    have : j / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
      exact hj.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    omega
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons j l ih =>
    intro hl g
    simp only [visitsBack]
    rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))]
    have h1 := key h hm j (hl j List.mem_cons_self)
    have h2 := key h' hm' j (hl j List.mem_cons_self)
    funext t
    unfold visitBack lastBitBack
    rw [Nat.max_eq_left h1, Nat.max_eq_left h2]

private lemma mem_range'_lt (m : ℕ) : ∀ j ∈ List.range' 2 (2 ^ (m + 1) - 2), j < 2 ^ (m + 1) := by
  intro j hj
  rw [List.mem_range'_1] at hj
  have : 2 ≤ 2 ^ (m + 1) := by
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right _ (by positivity)
  omega

/-- A uniform bound on the partial sums of the two lookbacks passes to the two series. -/
private lemma abs_sub_le_of_window {f g : ℕ → ℝ} {F : ℕ → ℕ → ℝ} {T T' e : ℝ} {h : ℕ}
    (hf : HasSum f T) (hg : HasSum g T') (hdiag : ∀ n m, m < n → F n m = g m)
    (hw : ∀ n, h ≤ n → |∑ m ∈ Finset.range n, f m - ∑ m ∈ Finset.range n, F n m| ≤ e) :
    |T - T'| ≤ e := by
  refine le_of_tendsto ((hf.tendsto_sum_nat.sub hg.tendsto_sum_nat).abs) ?_
  filter_upwards [eventually_ge_atTop h] with n hn
  have : ∑ m ∈ Finset.range n, F n m = ∑ m ∈ Finset.range n, g m :=
    Finset.sum_congr rfl fun m hm => hdiag n m (Finset.mem_range.1 hm)
  rw [← this]
  exact hw n hn

private lemma seed_close (hTN : TreeNewPiece) (hTA : TreeAllPiece) (hW : WindowPiece)
    [Countable G] {P : G → ℝ} {δ κ s r p T D : ℝ} (hP : IsStepLaw P δ) (hh : 1 ≤ h)
    (hκ : ∀ x, convPow P (h + 1) x ≤ κ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8))
    (hT : HasSum (fun m => newDepthMean P s r p m m) T)
    (hD : HasSum (fun m => depthMean P s r p m m) D)
    (hsT : Summable fun j => nu P s r p ((meanOp P s r p)^[j] (Ffun (G := G) (h := h))))
    (hsD : Summable fun j => nu (h := h) P s r p ((meanOp P s r p)^[j] fun _ => 1)) :
    |(∑' j, nu P s r p ((meanOp P s r p)^[j] (Ffun (G := G) (h := h)))) - T| ≤ 6 * κ ∧
      |(∑' j, nu (h := h) P s r p ((meanOp P s r p)^[j] fun _ => 1)) - D| ≤ 6 * κ ∧
      ∑' j, nu (h := h) P s r p ((meanOp P s r p)^[j] fun _ => 1) ≤ 4 / 3 := by
  have eN : ∀ j, nu P s r p ((meanOp P s r p)^[j] (Ffun (G := G) (h := h)))
      = newDepthMean P s r p h j := fun j => hTN G P δ hP ℝ s r p h hh j
  have eA : ∀ j, nu (h := h) P s r p ((meanOp P s r p)^[j] fun _ => 1)
      = depthMean P s r p h j := fun j => hTA G P δ hP ℝ s r p h hh j
  simp only [eN] at hsT ⊢
  simp only [eA] at hsD ⊢
  have W := fun n (hn : h ≤ n) => hW G P δ hP h n κ hn hκ s hs r hr p hp n
  refine ⟨?_, ?_, ?_⟩
  · refine abs_sub_le_of_window (h := h) (F := fun n m => newDepthMean P s r p n m)
      hsT.hasSum hT (fun n m hm => ?_) fun n hn => (W n hn).1
    unfold newDepthMean
    simp only [visitsBack_lookback P s r p hm.le le_rfl _ (mem_range'_lt m)]
  · refine abs_sub_le_of_window (h := h) (F := fun n m => depthMean P s r p n m)
      hsD.hasSum hD (fun n m hm => ?_) fun n hn => (W n hn).2.1
    unfold depthMean
    simp only [visitsBack_lookback P s r p hm.le le_rfl _ (mem_range'_lt m)]
  · refine le_of_tendsto hsD.hasSum.tendsto_sum_nat ?_
    filter_upwards [eventually_ge_atTop h] with n hn
    exact (W n hn).2.2

/-! ## The algebra of one seed -/

private lemma ratio_bound {p T Th D Dh A c e : ℝ} (hp : 1 / 16 ≤ p) (hp' : p ≤ 1 / 8) (hTh : 1 ≤ Th)
    (hT : |Th - T| ≤ e) (hD : |Dh - D| ≤ e) (hDh : Dh ≤ 4 / 3) (hD1 : 1 ≤ D) (he : e ≤ 1 / 2)
    (hc : 0 ≤ c) (hX : |(1 - (1 - p) * (D - 1) / p) - A * T| ≤ c * T) :
    |A - (1 - (1 - p) * (Dh - 1) / p) / Th| ≤ 2 * c + 47 * e := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have he0 : 0 ≤ e := (abs_nonneg _).trans hT
  have hw0 : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
  have hw : (1 - p) / p ≤ 15 := by
    rw [div_le_iff₀ hp0]
    linarith
  have hTT := abs_le.1 hT
  have hDD := abs_le.1 hD
  have hT0 : 1 / 2 ≤ T := by linarith [hTT.2]
  have hD2 : D - 1 ≤ 1 := by linarith [hDD.1]
  set U := 1 - (1 - p) * (D - 1) / p with hU
  set Uh := 1 - (1 - p) * (Dh - 1) / p with hUh
  have eU : U = 1 - (1 - p) / p * (D - 1) := by
    rw [hU]
    ring
  have hUb : |U| ≤ 16 := by
    have h1 : (1 - p) / p * (D - 1) ≤ 15 * 1 := mul_le_mul hw hD2 (by linarith) (by norm_num)
    have h2 : 0 ≤ (1 - p) / p * (D - 1) := mul_nonneg hw0 (by linarith)
    rw [eU, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hUU : |U - Uh| ≤ 15 * e := by
    have : U - Uh = (1 - p) / p * (Dh - D) := by
      rw [hU, hUh]
      ring
    rw [this, abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul hw hD (abs_nonneg _) (by norm_num)
  have hA : |A| ≤ 32 + c := by
    have h1 : |A * T| ≤ |U| + c * T := by
      have h2 := abs_sub_abs_le_abs_sub (A * T) U
      have h3 : |A * T - U| ≤ c * T := by
        rw [abs_sub_comm]
        exact hX
      linarith
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)] at h1
    have h3 : (|A| - c) * T ≤ 16 := by linarith
    rcases le_or_gt (|A| - c) 0 with h4 | h4
    · linarith
    · have := mul_le_mul_of_nonneg_left hT0 h4.le
      linarith
  have hTh0 : (0 : ℝ) < Th := by linarith
  have key : |A * Th - Uh| ≤ (2 * c + 47 * e) * Th := by
    have h1 : A * Th - Uh = (A * T - U) + A * (Th - T) + (U - Uh) := by ring
    have h2 : |A * T - U| ≤ c * (Th + e) := by
      rw [abs_sub_comm]
      exact hX.trans (mul_le_mul_of_nonneg_left (by linarith [hTT.1]) hc)
    have h3 : |A * (Th - T)| ≤ (32 + c) * e := by
      rw [abs_mul]
      exact mul_le_mul hA hT (abs_nonneg _) (by linarith)
    have h4 : |A * Th - Uh| ≤ c * (Th + e) + (32 + c) * e + 15 * e := by
      rw [h1]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 h3)) hUU)
    have h5 : c * e ≤ c * (1 / 2) := mul_le_mul_of_nonneg_left he hc
    have h6 : c * 1 ≤ c * Th := mul_le_mul_of_nonneg_left hTh hc
    have h7 : e * 1 ≤ e * Th := mul_le_mul_of_nonneg_left hTh he0
    nlinarith [h4, h5, h6, h7]
  have : A - Uh / Th = (A * Th - Uh) / Th := by
    field_simp
  rw [this, abs_div, abs_of_pos hTh0, div_le_iff₀ hTh0]
  exact key

end SeedIdent

open SeedIdent TorusLimit

/-- `SeedIdentEnd` from the interpolation in the killing parameter. -/
theorem seedIdent_of (hInt : Forest.InterpolatePiece) : SeedIdentEnd := by
  intro hAug hAh hCE hTN hTA hW hSL hWM hWT d hd lam hlam q h hq hqh C₀ hC₀
  have hh : 1 ≤ h := by omega
  obtain ⟨C₁, α₁, K₁, hC₁, hα₁, HC⟩ := hCE d hd lam hlam q hq C₀ hC₀
  obtain ⟨δS, ρS, CS, hδS, hρS, -, HS⟩ := hAug.1 h hh lam hlam
  obtain ⟨δL, ρL, CL, hδL, hρL, hCL, HL⟩ := hAug.2 h hh lam hlam 0
  obtain ⟨n, HLn⟩ := HL q (by omega)
  obtain ⟨δK, ρK, hδK, hρK, HK⟩ := hAh.2.2.2.1 h hh lam hlam
  obtain ⟨-, c₁, c₂, hc₁, hc₁₂, HM⟩ := hWM d hd
  obtain ⟨hN, hconv⟩ := hWT hWM d hd
  obtain ⟨Cw, hCw, Hw⟩ := hconv (h + 1) (by omega)
  obtain ⟨CI, hCI, HI⟩ := hInt (2 * K₁ + 2 * n + 2) (K₁ + n + 1)
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set δ₁ := min δS (min δL δK) with hδ₁
  set ρ₁ := min ρS (min ρL ρK) with hρ₁
  set τ := min 1 (min δ₁ (min (ρ₁ / C₀) (1 / (12 * Cw)))) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (lt_min (lt_min hδS (lt_min hδL hδK))
    (lt_min (div_pos (lt_min hρS (lt_min hρL hρK)) hC₀) (by positivity)))
  set Cη := C₁ + 31 * CL ^ q + (2 * C₁ + 282 * Cw) with hCη
  have hCη0 : 0 ≤ Cη := by positivity
  set C := C₁ + CI * Cη with hC
  have hCC : C₁ ≤ C := le_add_of_nonneg_right (mul_nonneg hCI hCη0)
  refine ⟨C, min α₁ (min (1 / 4) (τ / (2 * c₂))), K₁, hC₁.trans_le hCC,
    lt_min hα₁ (lt_min (by norm_num) (div_pos hτ0 (by positivity))), fun α hα => ?_⟩
  have hα0 : 0 < α := hα.1
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) :=
    ⟨hα0, hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hατ : α ≤ τ / (2 * c₂) := hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N₁, HC1⟩ := HC α ⟨hα0, hα.2.trans (min_le_left _ _)⟩
  obtain ⟨N₂, HN⟩ := hN α hα4
  refine ⟨max N₁ (max N₂ 3), fun N _ hNN hodd r hr hrs => ?_⟩
  obtain ⟨Astar, ⟨Q₁, M, hQ₁, hM, hLa⟩, -, hlow⟩ :=
    HC1 N ((le_max_left _ _).trans hNN) hodd r hr hrs
  obtain ⟨hε1, hε2, hsum⟩ := HN N ((le_max_left _ _).trans ((le_max_right _ _).trans hNN)) hodd
  have hN1 : 1 < N := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hNN)
    omega
  obtain ⟨hceps, hepsc, hstep, -⟩ := HM α hα4
  set ε := torusEps d N α with hε
  set P : Torus d N → ℝ := fun x => torusStep α x with hPdef
  have heps : 0 < eps d α := lt_of_lt_of_le (mul_pos hc₁ hα0) hceps
  have hε0 : 0 < ε := heps.trans_le hε1
  have hετ : ε ≤ τ := by
    have h1 : α * (2 * c₂) ≤ τ := (le_div_iff₀ (by positivity)).1 hατ
    linarith
  have hε11 : ε ≤ 1 := hετ.trans (min_le_left _ _)
  have hεδ : ε ≤ δ₁ := hετ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεS : ε ≤ δS := hεδ.trans (min_le_left _ _)
  have hεL : ε ≤ δL := hεδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεK : ε ≤ δK := hεδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hw01 : ∀ x : Site d, 0 ≤ weight α x ∧ weight α x ≤ 1 := by
    intro x
    obtain ⟨h0, h1, -⟩ := hstep x
    unfold stepP at h0 h1
    exact ⟨nonneg_of_mul_nonneg_right h0 heps,
      le_of_mul_le_mul_left (by rwa [mul_one]) heps⟩
  have hP : IsStepLaw P ε := by
    refine ⟨fun x => mul_nonneg hε0.le (hw01 _).1, ?_, fun x => ?_⟩
    · rw [← hsum]
      exact hasSum_fintype _
    · exact mul_le_of_le_one_right hε0.le (hw01 _).2
  have hrρ : |r - sOf lam| ≤ ρ₁ := by
    have h1 : ε ≤ ρ₁ / C₀ :=
      hετ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : ε ^ 2 ≤ ε := by
      rw [pow_two]
      exact mul_le_of_le_one_left hε0.le hε11
    refine hrs.trans ?_
    rw [le_div_iff₀ hC₀] at h1
    exact (mul_le_mul_of_nonneg_left h2 hC₀.le).trans (by linarith)
  have hrS : |r - sOf lam| ≤ ρS := hrρ.trans (min_le_left _ _)
  have hrL : |r - sOf lam| ≤ ρL := hrρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrK : |r - sOf lam| ≤ ρK := hrρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold sOf
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  -- the two solutions of `eq:aug`
  have sys0 := fun p (hp : p ∈ Set.Icc (1 / 16 : ℝ) 1) =>
    real_system (h := h) HS hρS.le hP hεS hs hr hrS hp
  have sys1 : ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1, ∃ (V : TState (Torus d N) h → ℝ) (a : ℝ),
      IsSol P (sOf lam) r p (fun _ => 1) 0 V a := by
    intro p hp
    have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hp.1, hp.2⟩
    have hnear : NearPar lam ρS (r : ℂ) (p : ℂ) := by
      refine ⟨?_, p, hp, by simpa using hρS.le⟩
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact hrS
    obtain ⟨W, a, hsol, hWb, -⟩ := HS _ P ε hP hεS r p hnear
      (fun _ => ((1 : ℝ) : ℂ)) ((0 : ℝ) : ℂ) 1 (fun _ => by simp)
    exact ⟨_, _, real_part_sol hP hs hr hp01 rfl hWb hsol⟩
  -- their Laurent polynomials
  have HLr := fun (f : ℕ → TState (Torus d N) h → ℂ) c B hf hc => HLn (Torus d N) P ε hP hεL (r : ℂ)
    (by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hrL) f c B hf hc
  obtain ⟨Pa, hPa, Ha⟩ := laurent_real (n := n) (E := (CL * ε) ^ q) hρL.le hrL
    (f := fun _ => 0) (c := 1) (by simp) (by simp) HLr
  obtain ⟨Pb, hPb, Hb⟩ := laurent_real (n := n) (E := (CL * ε) ^ q) hρL.le hrL
    (f := fun _ => 1) (c := 0) (by simp) (by simp) HLr
  set A : ℝ → ℝ := fun p => branchA P (sOf lam) r p h with hAdef
  have hsolA : ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1, ∃ V : TState (Torus d N) h → ℝ,
      IsSol P (sOf lam) r p (fun _ => 0) 1 V (-A p) := by
    intro p hp
    obtain ⟨V, a, hsol, -, -, huniq⟩ := sys0 p hp
    refine ⟨V, ?_⟩
    have : A p = -a := branchA_eq hsol huniq
    rwa [this, neg_neg]
  choose! bv b hb using sys1
  set F : ℝ → ℝ := fun p => Astar p - A p + (1 - p) / p * (b p - A p) with hF
  have hQF : ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1, |F p -
      (Q₁ * X ^ (K₁ - M) * X ^ (n + 1) + Pa * X ^ (K₁ + 1) + (1 - X) * (Pa + Pb) * X ^ K₁).eval p
        / p ^ (K₁ + n + 1)| ≤ Cη * ε ^ q := by
    intro p hp
    have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
    have hw0 : 0 ≤ (1 - p) / p := div_nonneg (by linarith [hp.2]) hp0.le
    have hw : (1 - p) / p ≤ 15 := by
      rw [div_le_iff₀ hp0]
      linarith [hp.1]
    obtain ⟨V, hV⟩ := hsolA p hp
    have h1 := Ha p hp V _ hV
    have h2 := Hb p hp _ _ (hb p hp)
    have h3 := hLa p hp
    have e : (Q₁ * X ^ (K₁ - M) * X ^ (n + 1) + Pa * X ^ (K₁ + 1)
          + (1 - X) * (Pa + Pb) * X ^ K₁).eval p / p ^ (K₁ + n + 1)
        = Q₁.eval p / p ^ M + Pa.eval p / p ^ n
          + (1 - p) / p * (Pa.eval p / p ^ n + Pb.eval p / p ^ n) := by
      have eK : p ^ K₁ = p ^ (K₁ - M) * p ^ M := by rw [← pow_add, Nat.sub_add_cancel hM]
      have := pow_ne_zero (K₁ - M) hp0.ne'
      have := pow_ne_zero M hp0.ne'
      have := pow_ne_zero n hp0.ne'
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_one, pow_add, pow_one, eK]
      field_simp
    have e' : F p - (Q₁.eval p / p ^ M + Pa.eval p / p ^ n
          + (1 - p) / p * (Pa.eval p / p ^ n + Pb.eval p / p ^ n))
        = (Astar p - Q₁.eval p / p ^ M) + (-A p - Pa.eval p / p ^ n)
          + (1 - p) / p * ((b p - Pb.eval p / p ^ n) + (-A p - Pa.eval p / p ^ n)) := by
      simp only [hF]
      ring
    rw [e, e']
    have h4 : |(1 - p) / p * ((b p - Pb.eval p / p ^ n) + (-A p - Pa.eval p / p ^ n))|
        ≤ 15 * ((CL * ε) ^ q + (CL * ε) ^ q) := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul hw ((abs_add_le _ _).trans (add_le_add h2 h1)) (abs_nonneg _) (by norm_num)
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h3 h1))
      h4)).trans ?_
    have h5 : 0 ≤ (2 * C₁ + 282 * Cw) * ε ^ q := by positivity
    rw [hCη, mul_pow]
    linear_combination h5
  have hFs : ∀ p ∈ Set.Icc (1 / 16 : ℝ) (1 / 8), |F p| ≤ Cη * ε ^ q := by
    intro p hp
    have hp1 : p ∈ Set.Icc (1 / 16 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
    have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
    have hp8 : p ∈ Set.Icc (0 : ℝ) (1 / 8) := ⟨hp0.le, hp.2⟩
    have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.2⟩
    obtain ⟨hsT, hT1, Hsys⟩ := HK (Torus d N) P ε hP hεK r p hrK hp
    obtain ⟨V, hV⟩ := hsolA p hp1
    have hbsol := hb p hp1
    have e0 := (Hsys (fun _ => 0) 1 _ _ ⟨0, fun _ => by simp⟩ hV).2
    obtain ⟨hsD, e1⟩ := Hsys (fun _ => 1) 0 _ _ ⟨1, fun _ => by simp⟩ hbsol
    have z : ∀ j, nu P (sOf lam) r p ((meanOp P (sOf lam) r p)^[j]
        fun _ : TState (Torus d N) h => (0 : ℝ)) = 0 := by
      intro j
      have h0 : ∀ t : TState (Torus d N) h, ‖(0 : ℝ)‖ ≤ 0 := fun _ => by simp
      have e : (fun _ : TState (Torus d N) h => (-1 : ℝ) * 0 + 0) = fun _ => 0 := by simp
      have h1 := StrongKill.iterate_lin hP hs hr hp01 hh h0 h0 (-1) j
      rw [e] at h1
      have h2 : (meanOp P (sOf lam) r p)^[j] (fun _ : TState (Torus d N) h => (0 : ℝ))
          = fun _ => 0 := by
        rw [h1]
        funext t
        ring
      have h3 := (StrongKill.lin hP hs hr hp01 hh h0 h0 (-1)).2
      rw [e] at h3
      rw [h2]
      linarith
    simp only [z, tsum_zero] at e0
    obtain ⟨hsum1, hsum2⟩ := hSL d hd lam hlam α hα4 N hodd hN1 r hr p hp8
    have hconvκ : ∀ x, convPow P (h + 1) x ≤ Cw * ε ^ (h + 1) := fun x =>
      ((Hw α hα4 N hodd hε2).1 x).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ heps.le hε1 _) hCw.le)
    obtain ⟨cT, cD, hD43⟩ := seed_close hTN hTA hW hP hh hconvκ hs hr hp8 hsum1 hsum2 hsT hsD
    set Th := ∑' j, nu P (sOf lam) r p
      ((meanOp P (sOf lam) r p)^[j] (Ffun (G := Torus d N) (h := h))) with hTh
    set Dh := ∑' j, nu (h := h) P (sOf lam) r p ((meanOp P (sOf lam) r p)^[j] fun _ => 1) with hDh
    set E := ∫ ω, (torusJumps (Pi.single (0 : Torus d N) 1) ω : ℝ) ∂(torusLaw d N lam α r p) with hE
    have hE0 : 0 ≤ E := integral_nonneg fun _ => Nat.cast_nonneg _
    have hD1 : 1 ≤ 1 + p * E := le_add_of_nonneg_right (mul_nonneg hp0.le hE0)
    have hpow : ε ^ (h + 1) ≤ ε ^ q := pow_le_pow_of_le_one hε0.le hε11 (by omega)
    have he : 6 * (Cw * ε ^ (h + 1)) ≤ 1 / 2 := by
      have h1 : ε ≤ 1 / (12 * Cw) :=
        hετ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 : ε ^ (h + 1) ≤ ε := by
        simpa using pow_le_pow_of_le_one hε0.le hε11 (show 1 ≤ h + 1 by omega)
      rw [le_div_iff₀ (by positivity)] at h1
      have := mul_le_mul_of_nonneg_left h2 hCw.le
      linarith
    -- the two bounds of `CombinedEnd` for one added particle
    have hβ : (Pi.single (0 : Torus d N) 1 : Torus d N → ℕ) ≠ 0 := fun h0 => by
      simpa using congrFun h0 0
    have hex : excess d N lam α r p (Pi.single (0 : Torus d N) 1)
        = 1 - (1 - p) * (1 + p * E - 1) / p := by
      have h1 : ∑ x : Torus d N, ((Pi.single (0 : Torus d N) 1 : Torus d N → ℕ) x : ℝ) = 1 := by
        rw [Finset.sum_eq_single (0 : Torus d N)]
        · simp
        · intro x _ hx
          simp [hx]
        · simp
      unfold excess
      rw [h1, ← hE]
      field_simp
      ring
    have hX := hlow p ⟨hp.1, lt_of_le_of_lt hp.2 (by norm_num)⟩ _ hβ
    simp only at hX
    have hX' := hX.2 trivial hp.2
    have hX1 := hX.1
    rw [hex] at hX1 hX'
    have hR := ratio_bound (c := C₁ * ε ^ q) (A := Astar p) hp.1 hp.2 hT1 cT cD hD43 hD1 he
      (by positivity) (abs_le.2 ⟨hX1, hX'⟩)
    have hTh0 : Th ≠ 0 := (lt_of_lt_of_le one_pos hT1).ne'
    have hAp : A p = 1 / Th := by
      rw [eq_div_iff hTh0]
      linarith
    have hbp : b p = Dh / Th := by
      rw [eq_div_iff hTh0]
      linarith
    have eF : F p = Astar p - (1 - (1 - p) * (Dh - 1) / p) / Th := by
      simp only [hF, hAp, hbp]
      field_simp
      ring
    rw [eF]
    refine hR.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hpow hCw.le
    have h2 : 0 ≤ (C₁ + 31 * CL ^ q) * ε ^ q := by positivity
    rw [hCη]
    linear_combination h2 + 282 * h1
  have hdeg : (Q₁ * X ^ (K₁ - M) * X ^ (n + 1) + Pa * X ^ (K₁ + 1)
      + (1 - X) * (Pa + Pb) * X ^ K₁).natDegree ≤ 2 * K₁ + 2 * n + 2 := by
    have h1 : (1 - X : Polynomial ℝ).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have h2 : (Pa + Pb).natDegree ≤ 2 * n := (natDegree_add_le _ _).trans (max_le hPa hPb)
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le hQ₁ (natDegree_X_pow_le _))
        (natDegree_X_pow_le _)).trans (by omega)
    · exact (natDegree_mul_le_of_le hPa (natDegree_X_pow_le _)).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le h1 h2)
        (natDegree_X_pow_le _)).trans (by omega)
  have hone := HI F _ (Cη * ε ^ q) hdeg (mul_nonneg hCη0 (pow_nonneg hε0.le _)) hQF hFs
  have hF1 : F 1 = Astar 1 - A 1 := by simp [hF]
  have hmono : C₁ * ε ^ q ≤ C * ε ^ q := mul_le_mul_of_nonneg_right hCC (pow_nonneg hε0.le _)
  refine ⟨Astar, ⟨Q₁, M, hQ₁, hM, fun p hp => (hLa p hp).trans hmono⟩, fun p hp β hβ => ?_, ?_⟩
  · have hT0 : 0 ≤ reachMean d N lam α r p β :=
      Finset.sum_nonneg fun _ _ => measureReal_nonneg
    have h1 := (hlow p hp β hβ).1
    have h2 := mul_le_mul_of_nonneg_right hmono hT0
    rw [sub_mul]
    linarith
  · rw [hF1] at hone
    refine hone.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (pow_nonneg hε0.le _)

theorem SeedIdentEnd_holds : SeedIdentEnd := seedIdent_of Forest.InterpolatePiece_holds

end StageB
end ArwLongrange
