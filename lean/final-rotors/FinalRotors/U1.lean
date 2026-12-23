/-
The uniform bounds, ending in `uniformBounds` of Interfaces.lean. Six statements as
`def ... : Prop` and the proof that they give it, with `torusBasics` and `lemHeat`.

  statement      uses                        kind
  uni_strips     AlternateLines              topology
  uni_field      uni_strips, torusBasics     algebra
  uni_levelE     nothing                     topology
  uni_longE      CrossCount                  counting
  uni_levelAl    nothing                     topology
  uni_longAl     CrossCount                  counting

None of these is sums and analysis; the analysis is in `lemHeat`.

The index. The label `ℓ` of the text is `toC ℓ + (1+i)/2` here, so the choice `ℓ = k + (h,h)` is the
same pair `k, k` of labels in Lean, and the changes `k + e_j`, `ℓ - e_j` are `flipK k k j`, `flipL k k j`.

Signs. `f_j` jumps on `C_j` and `g_j` on `D_j`, with
  `f_j = H' - H - linS q j`  (streams of `E0 k` and `E0 (k+e_j)`, on faces; a face is its lower left corner),
  `g_j = P' - P - linP q j`  (potentials of `al0 ℓ` and `al0 (ℓ-e_j)`, on sites).
The linear parts cancel in the two combinations.
-/
import FinalRotors.C
import FinalRotors.G5b
import FinalRotors.X8

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

/-- `(J e_j / q̄) · x`, the linear part of `f_j`. -/
noncomputable def linS (q : Z2) (j : Fin 2) (x : Z2) : ℝ :=
  (I * toC (unitStep j) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC x)).re

/-- `(e_j / q̄) · x`, the linear part of `g_j`. -/
noncomputable def linP (q : Z2) (j : Fin 2) (x : Z2) : ℝ :=
  (toC (unitStep j) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC x)).re

/-- The two combinations take two values separated by one. The face with lower left corner `x` is
the dual site `x* = x + (h,h)`. -/
def uni_strips : Prop :=
  ∀ (q m : Z2), 5 ≤ ‖toC q‖ → ∀ (T : TorusFields q m) (k : Z2) (H H0 H1 P P0 P1 : Z2 → ℝ),
    IsStream q (T.E0 k) H → IsStream q (T.E0 (k + unitStep 0)) H0 → IsStream q (T.E0 (k + unitStep 1)) H1 →
    IsPot q (T.al0 k) P → IsPot q (T.al0 (k - unitStep 0)) P0 → IsPot q (T.al0 (k - unitStep 1)) P1 →
    (∃ c : ℝ, ∀ x, (H0 x - H x) - (P1 x - P x) = c ∨ (H0 x - H x) - (P1 x - P x) = c + 1) ∧
    (∃ d : ℝ, ∀ x, (H1 x - H x) + (P0 x - P x) = d ∨ (H1 x - H x) + (P0 x - P x) = d + 1)

/-- The reindexing `x = v_q ā` and the reciprocal field. `v` is the inverse of `m̄` modulo `q` of
`Dioph`, `g` is `h(a) = H_k(x*)`, `A` is `(∇₂⁻ p, -∇₁⁻ p)` minus constants, `p(a) = P_k(x)`, and the torus of
`a` is `ℤ²/q̄ℤ[i]`. The first clause says that `a ↦ v ā` meets every class modulo `q`. -/
def uni_field : Prop :=
  ∀ c0 : ℝ, 0 < c0 → ∀ q m : Z2, 5 ≤ ‖toC q‖ → IsCoprime (gi m) (star (gi q)) → Dioph c0 q m →
    ∀ T : TorusFields q m, FieldsCovariant T →
    ∃ v : Z2, (∀ f, ∃ a z : Z2, f = mulG v ![a 0, -a 1] + mulG q z) ∧
      ∀ k, ∃ (γ θ : ℂ) (A : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ), HeatData ![q 0, -q 1] γ θ (min c0 1) A g ∧
        (∀ j H H', IsStream q (T.E0 k) H → IsStream q (T.E0 (k + unitStep j)) H' →
          ∀ a, gradF g j a = H' (mulG v ![a 0, -a 1]) - H (mulG v ![a 0, -a 1])) ∧
        (∀ j P P', IsPot q (T.al0 k) P → IsPot q (T.al0 (k - unitStep j)) P' →
          ∃ κ : ℝ, ∀ a, |P' (mulG v ![a 0, -a 1]) - P (mulG v ![a 0, -a 1]) - κ| = |A (Fin.rev j) a|)

/-- On one lift of `C_j`, the faces at its vertices have level `κ` or a neighbour of it. -/
def uni_levelE : Prop :=
  ∀ (q m : Z2), 5 ≤ ‖toC q‖ → ∀ (T : TorusFields q m) (k : Z2) (j : Fin 2) (c : TorusCycle q (-unitStep j)),
    (∀ i x, T.E0 (k + unitStep j) i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x
      - T.E0 k i x = c.flow i x) →
    ∀ H H', IsStream q (T.E0 k) H → IsStream q (T.E0 (k + unitStep j)) H' →
      ∃ κ : ℝ, ∀ n, |H' (c.x n) - H (c.x n) - linS q j (c.x n) - κ| ≤ 1

/-- Along at most one period of `C_j` the index `g_j` changes at most once. -/
def uni_longE : Prop :=
  ∀ (q m : Z2), 5 ≤ ‖toC q‖ → ∀ (T : TorusFields q m) (k : Z2) (j : Fin 2) (c : TorusCycle q (-unitStep j)),
    (∀ i x, T.E0 (k + unitStep j) i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x
      - T.E0 k i x = c.flow i x) →
    ∀ P P', IsPot q (T.al0 k) P → IsPot q (T.al0 (k - unitStep j)) P' →
      ∀ n l, l ≤ c.len →
        |(P' (c.x (n + l)) - P (c.x (n + l)) - linP q j (c.x (n + l)))
          - (P' (c.x n) - P (c.x n) - linP q j (c.x n))| ≤ 2

/-- With the roles interchanged: on one lift of `D_j`, the sites at its dual vertices have level `κ`
or a neighbour of it. -/
def uni_levelAl : Prop :=
  ∀ (q m : Z2), 5 ≤ ‖toC q‖ → ∀ (T : TorusFields q m) (ℓ : Z2) (j : Fin 2)
    (c : TorusCycle q (mulG ![0, 1] (unitStep j))),
    (∀ i x, dualRot (fun i x => T.al0 (ℓ + unitStep j) i x
      + constField (toC (unitStep j) / (starRingEnd ℂ) (toC q)) i x - T.al0 ℓ i x) i x = c.flow i x) →
    ∀ P P', IsPot q (T.al0 (ℓ + unitStep j)) P → IsPot q (T.al0 ℓ) P' →
      ∃ κ : ℝ, ∀ n, |P' (c.x n) - P (c.x n) - linP q j (c.x n) - κ| ≤ 1

/-- Along at most one period of `D_j` the index `f_j` changes at most once. -/
def uni_longAl : Prop :=
  ∀ (q m : Z2), 5 ≤ ‖toC q‖ → ∀ (T : TorusFields q m) (ℓ : Z2) (j : Fin 2)
    (c : TorusCycle q (mulG ![0, 1] (unitStep j))),
    (∀ i x, dualRot (fun i x => T.al0 (ℓ + unitStep j) i x
      + constField (toC (unitStep j) / (starRingEnd ℂ) (toC q)) i x - T.al0 ℓ i x) i x = c.flow i x) →
    ∀ (H H' : Z2 → ℝ), IsStream q (T.E0 ℓ) H → IsStream q (T.E0 (ℓ + unitStep j)) H' →
      ∀ n l, l ≤ c.len →
        |(H' (c.x (n + l)) - H (c.x (n + l)) - linS q j (c.x (n + l)))
          - (H' (c.x n) - H (c.x n) - linS q j (c.x n))| ≤ 2

/-! ### The composition -/

namespace Uni

theorem ne_zero_of {q : Z2} (h : 5 ≤ ‖toC q‖) : q ≠ 0 := by
  rintro rfl
  have : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
  rw [this, norm_zero] at h
  norm_num at h

theorem zero_mem_fund {q : Z2} (h : 5 ≤ ‖toC q‖) : (0 : Z2) ∈ fund q := by
  have hN : 0 < NN q := Complex.normSq_pos.2 (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h))
  have : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
  simp [fund, this, hN]

/-- A periodic function can be shifted to sum zero over the classes. -/
theorem sum_shift (hb : torusBasics) {q : Z2} (h5 : 5 ≤ ‖toC q‖) (F : Z2 → ℝ) :
    ∃ c : ℝ, ∑ᶠ x ∈ fund q, (F x - c) = 0 := by
  obtain ⟨hfin, -⟩ := hb q (ne_zero_of h5)
  have hne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.2 (zero_mem_fund h5)⟩
  have hc : (hfin.toFinset.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  refine ⟨(∑ x ∈ hfin.toFinset, F x) / hfin.toFinset.card, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ hc, sub_self]

theorem stream_exists (hb : torusBasics) {q m : Z2} (h5 : 5 ≤ ‖toC q‖) (T : TorusFields q m) (k : Z2) :
    ∃ H, IsStream q (T.E0 k) H := by
  obtain ⟨H, hper, hgrad⟩ := (hb q (ne_zero_of h5)).2.2.2.2 _ (T.E0_per k) (T.E0_div k) (T.E0_mean k)
  obtain ⟨c, hc⟩ := sum_shift hb h5 H
  refine ⟨fun f => H f - c, fun f z => by simp only [hper f z], fun i f => ?_, hc⟩
  have e := congrFun (congrFun hgrad i) f
  simp only [gradF] at e
  rw [← e]
  ring

theorem pot_exists (hb : torusBasics) {q m : Z2} (h5 : 5 ≤ ‖toC q‖) (T : TorusFields q m) (ℓ : Z2) :
    ∃ P, IsPot q (T.al0 ℓ) P := by
  obtain ⟨P, hper, hgrad⟩ := T.al0_grad ℓ
  obtain ⟨c, hc⟩ := sum_shift hb h5 P
  refine ⟨fun x => P x - c, fun x z => by simp only [hper x z], fun i x => ?_, hc⟩
  rw [hgrad i x]
  ring

/-- The constant of `uni_field` is bounded by taking means. -/
theorem abs_le_of_mean (hb : torusBasics) {q : Z2} (h5 : 5 ≤ ‖toC q‖) {D : Z2 → ℝ} {κ M : ℝ}
    (hs : ∑ᶠ x ∈ fund q, D x = 0) (hD : ∀ x, |D x - κ| ≤ M) : ∀ x, |D x| ≤ 2 * M := by
  obtain ⟨hfin, -⟩ := hb q (ne_zero_of h5)
  have hne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.2 (zero_mem_fund h5)⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hs
  have hκ : |κ| ≤ M := by
    refine abs_le.2 ⟨?_, ?_⟩
    · by_contra h
      push Not at h
      have : ∑ x ∈ hfin.toFinset, D x < 0 :=
        Finset.sum_neg (fun x _ => by linarith [(abs_le.1 (hD x)).2]) hne
      linarith
    · by_contra h
      push Not at h
      have : 0 < ∑ x ∈ hfin.toFinset, D x :=
        Finset.sum_pos (fun x _ => by linarith [(abs_le.1 (hD x)).1]) hne
      linarith
  intro x
  have h1 := abs_le.1 (hD x)
  have h2 := abs_le.1 hκ
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Both coordinates of a segment bounded in units of `|q|`. -/
theorem norm_le_of_lin {q : Z2} (h5 : 5 ≤ ‖toC q‖) {j : Fin 2} {x y : Z2} {K : ℝ}
    (hS : |linS q j x - linS q j y| ≤ K) (hP : |linP q j x - linP q j y| ≤ K) :
    ‖toC x - toC y‖ ≤ 2 * K * ‖toC q‖ := by
  set w : ℂ := toC (unitStep j) / (starRingEnd ℂ) (toC q) with hw
  set z : ℂ := w * (starRingEnd ℂ) (toC x - toC y) with hz
  have hP' : |z.re| ≤ K := by
    have e : z.re = linP q j x - linP q j y := by
      simp only [hz, hw, linP, map_sub, mul_sub, Complex.sub_re]
    rwa [e]
  have hS' : |z.im| ≤ K := by
    have e : (I * z).re = linS q j x - linS q j y := by
      have : I * z = I * toC (unitStep j) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC x)
          - I * toC (unitStep j) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC y) := by
        rw [hz, hw, map_sub]
        ring
      rw [this, Complex.sub_re]
      rfl
    rw [← e, Complex.I_mul_re, abs_neg] at hS
    exact hS
  have hu : ‖toC (unitStep j)‖ = 1 := by
    fin_cases j <;> simp [toC, unitStep, Complex.norm_def, Complex.normSq_apply]
  have hq : 0 < ‖toC q‖ := lt_of_lt_of_le (by norm_num) h5
  have hn : ‖z‖ = ‖toC x - toC y‖ / ‖toC q‖ := by
    rw [hz, hw, norm_mul, norm_div, Complex.norm_conj, Complex.norm_conj, hu]
    ring
  have h := (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hP' hS')
  rw [hn, div_le_iff₀ hq] at h
  linarith

end Uni

theorem uniformBounds_of (hb : torusBasics) (hs : uni_field) (hheat : lemHeat) (h1 : uni_levelE)
    (h2 : uni_longE) (h3 : uni_levelAl) (h4 : uni_longAl) : uniformBounds := by
  intro c0 hc0
  obtain ⟨C, hC⟩ := hheat
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C * Real.log (2 / min c0 1) := ⟨_, rfl⟩
  refine ⟨max (2 * M) (8 * M + 4), fun q m h5 hco hD T hT => ?_⟩
  obtain ⟨v, hsur, hf⟩ := hs c0 hc0 q m h5 hco hD T hT
  have hbound : ∀ (γ θ : ℂ) (A : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ), HeatData ![q 0, -q 1] γ θ (min c0 1) A g →
      (∀ i x, |A i x| ≤ M) ∧ (∀ j y, |gradF g j y| ≤ M) := fun γ θ A g d => by
    have h := hC _ γ θ _ A g d
    rw [← hM] at h
    exact ⟨fun i x => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (h i 0 x 0),
      fun j y => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (h 0 j 0 y)⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨γ, θ, A, g, d, -⟩ := hf 0
    exact le_trans (abs_nonneg _) ((hbound γ θ A g d).1 0 0)
  -- the two increments
  have stream : ∀ k j H H', IsStream q (T.E0 k) H → IsStream q (T.E0 (k + unitStep j)) H' →
      ∀ f, |H' f - H f| ≤ 2 * M := fun k j H H' hH hH' f => by
    obtain ⟨γ, θ, A, g, d, hg, -⟩ := hf k
    obtain ⟨a, z, rfl⟩ := hsur f
    rw [hH'.1, hH.1, ← hg j H H' hH hH' a]
    exact ((hbound γ θ A g d).2 j a).trans (by linarith)
  have pot' : ∀ k j P P', IsPot q (T.al0 k) P → IsPot q (T.al0 (k - unitStep j)) P' →
      ∀ x, |P' x - P x| ≤ 2 * M := fun k j P P' hP hP' => by
    obtain ⟨γ, θ, A, g, d, -, hp⟩ := hf k
    obtain ⟨κ, hκ⟩ := hp j P P' hP hP'
    have hfin := (hb q (Uni.ne_zero_of h5)).1
    refine Uni.abs_le_of_mean hb h5 (D := fun x => P' x - P x) (κ := κ) ?_ (fun f => ?_)
    · rw [finsum_mem_sub_distrib _ _ hfin, hP'.2.2, hP.2.2, sub_zero]
    · obtain ⟨a, z, rfl⟩ := hsur f
      rw [hP'.1, hP.1, hκ a]
      exact (hbound γ θ A g d).1 _ a
  have pot : ∀ ℓ j P P', IsPot q (T.al0 ℓ) P → IsPot q (T.al0 (ℓ + unitStep j)) P' →
      ∀ x, |P' x - P x| ≤ 2 * M := fun ℓ j P P' hP hP' x => by
    have h := pot' (ℓ + unitStep j) j P' P hP' (by rwa [add_sub_cancel_right]) x
    rwa [abs_sub_comm] at h
  -- the segments
  have key : ∀ (j : Fin 2) (x y : Z2), |linS q j x - linS q j y| ≤ 4 * M + 2 →
      |linP q j x - linP q j y| ≤ 4 * M + 2 → ‖toC x - toC y‖ ≤ max (2 * M) (8 * M + 4) * ‖toC q‖ :=
    fun j x y hS hP => (Uni.norm_le_of_lin h5 hS hP).trans
      (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (norm_nonneg _))
  refine ⟨fun k j H H' hH hH' f => (stream k j H H' hH hH' f).trans (le_max_left _ _),
    fun ℓ j P P' hP hP' x => (pot ℓ j P P' hP hP' x).trans (le_max_left _ _), ?_, ?_⟩
  · intro k j c hc n l hl
    obtain ⟨H, hH⟩ := Uni.stream_exists hb h5 T k
    obtain ⟨H', hH'⟩ := Uni.stream_exists hb h5 T (k + unitStep j)
    obtain ⟨P, hP⟩ := Uni.pot_exists hb h5 T k
    obtain ⟨P', hP'⟩ := Uni.pot_exists hb h5 T (k - unitStep j)
    obtain ⟨κ, hκ⟩ := h1 q m h5 T k j c hc H H' hH hH'
    have hg := h2 q m h5 T k j c hc P P' hP hP' n l hl
    refine key j _ _ ?_ ?_
    · have a1 := abs_le.1 (hκ (n + l))
      have a2 := abs_le.1 (hκ n)
      have a3 := abs_le.1 (stream k j H H' hH hH' (c.x (n + l)))
      have a4 := abs_le.1 (stream k j H H' hH hH' (c.x n))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have a1 := abs_le.1 hg
      have a3 := abs_le.1 (pot' k j P P' hP hP' (c.x (n + l)))
      have a4 := abs_le.1 (pot' k j P P' hP hP' (c.x n))
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro ℓ j c hc n l hl
    obtain ⟨H, hH⟩ := Uni.stream_exists hb h5 T ℓ
    obtain ⟨H', hH'⟩ := Uni.stream_exists hb h5 T (ℓ + unitStep j)
    obtain ⟨P, hP⟩ := Uni.pot_exists hb h5 T (ℓ + unitStep j)
    obtain ⟨P', hP'⟩ := Uni.pot_exists hb h5 T ℓ
    obtain ⟨κ, hκ⟩ := h3 q m h5 T ℓ j c hc P P' hP hP'
    have hg := h4 q m h5 T ℓ j c hc H H' hH hH' n l hl
    have hPP : ∀ x, |P' x - P x| ≤ 2 * M := fun x =>
      pot' (ℓ + unitStep j) j P P' hP (by rwa [add_sub_cancel_right]) x
    refine key j _ _ ?_ ?_
    · have a1 := abs_le.1 hg
      have a3 := abs_le.1 (stream ℓ j H H' hH hH' (c.x (n + l)))
      have a4 := abs_le.1 (stream ℓ j H H' hH hH' (c.x n))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have a1 := abs_le.1 (hκ (n + l))
      have a2 := abs_le.1 (hκ n)
      have a3 := abs_le.1 (hPP (c.x (n + l)))
      have a4 := abs_le.1 (hPP (c.x n))
      exact abs_le.2 ⟨by linarith, by linarith⟩

end FinalRotors
