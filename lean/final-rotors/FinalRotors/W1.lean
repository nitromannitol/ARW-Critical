/-
Symmetry in final rotors: the window step. Five statements and the composition, which
ends in `WindowBound` of R0.lean. The rest of the window argument is used as it stands: the function `w`
(`wPassage`) and the lines (`unitPass`, `squareShift`).

  `w1_weight`  the three tests and their weights
  `w1_cover`   a failure serves O(Q²) sites
  `w1_sum`     counting of failures
  `x23_grid`   the grid surrounds the square (topological)
  `x23_flow`   a nonzero difference edge would close a directed circuit
-/
import FinalRotors.Interfaces
import FinalRotors.X24
import FinalRotors.M2
import FinalRotors.H2
import FinalRotors.D0

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

/-! ### The three tests -/

/-- The two coordinates of a point of the plane. -/
def zco (ζ : ℂ) : Fin 2 → ℝ := ![ζ.re, ζ.im]

/-- The most probable `k` of the unsmoothed rule. -/
noncomputable def probK (one : Bool) (ζ : ℂ) : Z2 := fun i =>
  if one then round (zco ζ i)
  else if (⌊zco ζ i⌋ : ℝ) + 1 / 2 ≤ zco ζ i then ⌊zco ζ i⌋ + 1 else ⌊zco ζ i⌋

/-- The most probable `ℓ`. -/
noncomputable def probL (one : Bool) (ζ : ℂ) : Z2 := fun i =>
  if one then (if (round (zco ζ i) : ℝ) ≤ zco ζ i then round (zco ζ i) else round (zco ζ i) - 1)
  else ⌊zco ζ i⌋

/-- The most probable pair (`none`) and its neighbour in the coordinate `j` (`some j`): case I changes
`ℓ`, case II changes `k`. -/
noncomputable def testPair (one : Bool) (ζ : ℂ) : Option (Fin 2) → Z2 × Z2
  | none => (probK one ζ, probL one ζ)
  | some j =>
    if one then (probK one ζ, Function.update (probL one ζ) j (2 * probK one ζ j - 1 - probL one ζ j))
    else (Function.update (probK one ζ) j (2 * probL one ζ j + 1 - probK one ζ j), probL one ζ)

theorem prob_compatible (one : Bool) (ζ : ℂ) : Compatible (probK one ζ) (probL one ζ) := by
  intro i
  cases one <;> simp only [probK, probL, Bool.false_eq_true, if_false, if_true] <;> split <;> omega

/-! ### The statements -/

/-- Away from the wall strips at the centre, each of
the three pairs keeps a weight of order `σ` wherever the phase has moved by at most `σ / 4`. Route: the integral
over `u` with both coordinates at most `σ / 4`, where `kern` is at least half of `kern0 σ` (`kern1_formula`). -/
def w1_weight : Prop :=
  ∃ c σ₀ : ℝ, 0 < c ∧ 0 < σ₀ ∧ ∀ Cst σ : ℝ, 0 ≤ Cst → 0 < σ → σ ≤ σ₀ → Cst * σ ^ 2 ≤ 1 / 2 →
    ∀ (one : Bool) (ζ ζ' : ℂ), ¬ NearWall σ ζ → ‖ζ' - ζ‖ ≤ σ / 4 → ∀ a : Option (Fin 2),
      c * σ ≤ wt_a Cst σ .sharp one ζ' (testPair one ζ a).1 (testPair one ζ a).2

/-- If every bad site has a failure within distance `R`, where
`g` counts the failures, then one failure serves at most `(2R+1)²` sites. -/
def w1_cover : Prop :=
  ∀ (B Bad : Set Z2) (R : ℝ) (g : Z2 → ℝ≥0∞), 0 ≤ R →
    (∀ x ∈ Bad, ∃ y ∈ B, (∀ i, |(y i : ℝ) - x i| ≤ R) ∧ 1 ≤ g y) →
    (Bad.ncard : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * R + 1) ^ 2) * ∑' y : B, g y

/-- The sites of `B` at which the tests fail: a wall strip at the centre, or a
positive ordinary loss in the first window, or a positive stack loss in the second, for either system. -/
def failSet {q₁ m₁ q₂ m₂ : Z2} (T₁ : TorusFields q₁ m₁) (T₂ : TorusFields q₂ m₂) (R₂ : RotorFields T₂)
    (X X' : Sys) (lam θ : ℂ) (σ K : ℝ) (B : Set Z2) : Set Z2 :=
  {x | x ∈ B ∧ (NearWall σ (zetaAt T₁ lam θ x) ∨ NearWall σ (zetaAt T₂ lam θ x) ∨
    ∃ Y : Sys, (Y = X ∨ Y = X') ∧ ∃ a : Option (Fin 2),
      (∃ y ∈ win K q₁ x, lossF T₁ Y lam (zetaAt T₁ lam θ y) y
        (testPair true (zetaAt T₁ lam θ x) a).1 (testPair true (zetaAt T₁ lam θ x) a).2 ≠ 0) ∨
      ∃ y ∈ win K q₂ x, lossS T₂ R₂ Y lam (zetaAt T₂ lam θ y) y
        (testPair false (zetaAt T₂ lam θ x) a).1 (testPair false (zetaAt T₂ lam θ x) a).2 ≠ 0)}

/-- The sharp window bound for two abstract systems; `K` is the radius `K_w` of the windows. `C` does not depend on
`σ` or `K0`. -/
def w1_count : Prop :=
  ∀ c0 Cu Cst K : ℝ, 0 < c0 → 0 ≤ Cst → 1 ≤ K → ∃ C σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
    ∀ K0 : ℝ, 1 ≤ K0 → ∀ Cs : ℝ, ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r → ∀ (lam θ : ℂ) (q₁ m₁ q₂ m₂ : Z2),
    GoodPair σ K0 c0 Cs r lam q₁ m₁ q₂ m₂ →
    ∀ (c : ℂ) (T₁ : TorusFields q₁ m₁) (R₁ : RotorFields T₁) (T₂ : TorusFields q₂ m₂) (R₂ : RotorFields T₂),
      UniformRefs Cu T₁ R₁ → UniformRefs Cu T₂ R₂ →
    ∀ X X' : Sys, IsSystem (boxAt c (2 * S0 r)) lam θ X → IsSystem (boxAt c (2 * S0 r)) lam θ X' →
      ENNReal.ofReal (failSet T₁ T₂ R₂ X X' lam θ σ K (boxAt c (S0 r))).ncard
        ≤ ENNReal.ofReal (C * σ * S0 r ^ 2) + ENNReal.ofReal (C / σ) *
          (ENNReal.ofReal (‖toC q₁‖ ^ 2) *
              (Asum T₁ R₁ X Cst σ true lam θ (boxAt c (2 * S0 r))
                + Asum T₁ R₁ X' Cst σ true lam θ (boxAt c (2 * S0 r)))
            + ENNReal.ofReal (‖toC q₂‖ ^ 2) *
              (Asum T₂ R₂ X Cst σ false lam θ (boxAt c (2 * S0 r))
                + Asum T₂ R₂ X' Cst σ false lam θ (boxAt c (2 * S0 r))))

/-- Counting of failures. The last conjunct of `costAverage` counts the wall
strips, on every square and so uniformly in the translate; `edgeFacts` and `stackFacts` give that a positive
loss is at least `1/2`. The sites of the windows lie in `boxAt c (2 * S0 r)` by `W1.le_S0`. -/
def w1_sum : Prop := costAverage → w1_weight → w1_cover → edgeFacts → stackFacts → w1_count

/-- The topological statement on the grid. The dual cycles of the unit
changes of `ℓ` have winding `i e_j`, so `c 1`, and `c 0` run backwards, have the windings `-e_0`, `-e_1` that
`fourLines` takes. The conclusion: a finite set of sites about the square of radius `|q|` that is left only
across edges on which one of the two changes of `α` is not zero. Route: `fourLines` on the dual lattice about
`x - (1,1)`; `S` is the set of faces inside, moved by `(1,1)`. -/
def x23_grid : Prop :=
  ∀ C : ℝ, ∃ K : ℝ, 1 ≤ K ∧ ∀ q x : Z2, 5 ≤ ‖toC q‖ →
    ∀ c : ∀ j : Fin 2, TorusCycle q (mulG ![0, 1] (unitStep j)), (∀ j, ShortCycle C (c j)) →
    ∀ Δ : Fin 2 → Fin 2 → Z2 → ℝ, (∀ j i f, dualRot (Δ j) i f = (c j).flow i f) →
    ∃ S : Finset Z2, (∀ y ∈ win 1 q x, y ∈ S) ∧ (∀ y ∈ S, y ∈ win K q x) ∧
      ∀ y ∈ S, ∀ d, y + step d ∉ S → ∃ j, stepVal (Δ j) y d ≠ 0

/-- An integer flow without divergence at the sites of a finite
set, zero on the edges that leave it and without a directed circuit in it, is zero there. -/
def x23_flow : Prop :=
  ∀ (S : Finset Z2) (A : Fin 2 → Z2 → ℤ), (∀ v ∈ S, ∑ d : Fin 4, flowZ A v d = 0) →
    (∀ v ∈ S, ∀ d, v + step d ∉ S → flowZ A v d = 0) → ¬ HasDirIn (↑S) A → ∀ v ∈ S, ∀ d, flowZ A v d = 0

/-! ### Small facts for the compositions -/

namespace W1

theorem stepVal_sub' (F G : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (fun i y => F i y - G i y) x d = stepVal F x d - stepVal G x d := by
  unfold stepVal
  split_ifs <;> ring

theorem win_mono {K K' : ℝ} {q q' x : Z2} (h : K * ‖toC q‖ ≤ K' * ‖toC q'‖) : win K q x ⊆ win K' q' x :=
  fun _ hy i => (hy i).trans h

theorem win_eq_Icc (K : ℝ) (q x : Z2) : win K q x
    = Set.Icc (fun i => ⌈(x i : ℝ) - K * ‖toC q‖⌉) (fun i => ⌊(x i : ℝ) + K * ‖toC q‖⌋) := by
  ext y
  simp only [win, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, Int.ceil_le, Int.le_floor, ← forall_and, abs_le]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The largest power of two at most `r^{1/20}` beats every multiple of `r^{1/500}`. -/
theorem le_S0 (C : ℝ) : ∀ᶠ r : ℝ in Filter.atTop, C * r ^ ((1 : ℝ) / 500) + C ≤ S0 r := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20 - 1 / 500)).eventually_ge_atTop (4 * |C|),
    Filter.eventually_ge_atTop (1 : ℝ)] with r h1 h2
  have hr : 0 < r := by linarith
  have ha : 1 ≤ r ^ ((1 : ℝ) / 500) := Real.one_le_rpow h2 (by norm_num)
  have hy : 0 < r ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hr _
  have hS : r ^ ((1 : ℝ) / 20) / 2 ≤ S0 r := by
    have hfl := Int.sub_one_lt_floor (Real.logb 2 (r ^ ((1 : ℝ) / 20)))
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hfl.le
    rw [Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hy, Real.rpow_one, Real.rpow_intCast] at this
    exact this
  have hsplit : r ^ ((1 : ℝ) / 20) = r ^ ((1 : ℝ) / 500) * r ^ ((1 : ℝ) / 20 - 1 / 500) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have h3 : r ^ ((1 : ℝ) / 500) * (4 * |C|) ≤ r ^ ((1 : ℝ) / 20) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : C * r ^ ((1 : ℝ) / 500) + C ≤ 2 * |C| * r ^ ((1 : ℝ) / 500) := by
    have e1 : C * r ^ ((1 : ℝ) / 500) ≤ |C| * r ^ ((1 : ℝ) / 500) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    have e2 : |C| * 1 ≤ |C| * r ^ ((1 : ℝ) / 500) := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    have e3 := le_abs_self C
    linarith
  linarith

theorem near_box {c : ℂ} {L L' t : ℝ} {x y : Z2} (hx : x ∈ boxAt c L) (h : ∀ i, |(y i : ℝ) - x i| ≤ t)
    (hL : L + 2 * t ≤ L') : y ∈ boxAt c L' := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have a := abs_le.1 (h 0)
  have b := abs_le.1 (h 1)
  exact ⟨by linarith [a.1], by linarith [a.2], by linarith [b.1], by linarith [b.2]⟩

theorem step_coord (d : Fin 4) (i : Fin 2) : |((step d i : ℤ) : ℝ)| ≤ 1 := by
  have h : ∀ (d : Fin 4) (i : Fin 2), |step d i| ≤ 1 := by decide
  exact_mod_cast h d i

theorem isEta_mono {u : Z2 → ℤ} {B B' : Set Z2} {η : Fin 2 → Z2 → ℝ} (hs : B ⊆ B') (h : IsEta u B' η) :
    IsEta u B η := by
  obtain ⟨h1, ⟨g, h2⟩, h3, h4⟩ := h
  refine ⟨fun i x hx hx' => h1 i x (hs hx) (hs hx'), ⟨g, fun i x hx hx' => h2 i x (hs hx) (hs hx')⟩, ?_, ?_⟩
  · rintro ⟨n, l, hl, hp⟩
    exact h3 ⟨n, l, fun k => hs (hl k), hp⟩
  · rintro ⟨n, l, hl, hp⟩
    refine h4 ⟨n, l, fun k => ?_, hp⟩
    obtain ⟨a, b, c, d⟩ := hl k
    exact ⟨hs a, hs b, hs c, hs d⟩

theorem acyclic_mono {u : Z2 → ℤ} {B B' : Set Z2} (hs : B ⊆ B') (h : AcyclicOn u B') : AcyclicOn u B :=
  fun x hx => h x (Relation.TransGen.mono (fun _ _ hab => ⟨hs hab.1, hs hab.2.1, hab.2.2⟩) _ _ hx)

theorem lossF_edges {q m : Z2} (T : TorusFields q m) (X : Sys) (lam ζ : ℂ) (x k ℓ : Z2) :
    lossF T X lam ζ x k ℓ = (∑ d : Fin 4, edgeLoss T X lam ζ x k ℓ d) / 2 := by
  unfold lossF edgeLoss
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem lossS_congr {q m : Z2} (T : TorusFields q m) (R : RotorFields T) {E E' η η' : Fin 2 → Z2 → ℝ}
    (a : Z2 → Fin 4) (lam ζ : ℂ) (y k ℓ : Z2) (h : ∀ d, stepVal E y d = stepVal E' y d) :
    lossS T R ⟨E, η, a⟩ lam ζ y k ℓ = lossS T R ⟨E', η', a⟩ lam ζ y k ℓ := by
  unfold lossS
  simp only [h]

/-- The difference of two reference currents does not depend on the phase. -/
theorem E_diff {q m : Z2} (T : TorusFields q m) (ζ ζ' : ℂ) (k k' x : Z2) (d : Fin 4) :
    stepVal (T.E ζ k') x d - stepVal (T.E ζ k) x d = stepVal (T.E ζ' k') x d - stepVal (T.E ζ' k) x d := by
  rw [← stepVal_sub', ← stepVal_sub']
  congr 1
  funext i y
  unfold TorusFields.E constField
  split <;> simp only [sub_div, Complex.sub_re, Complex.sub_im] <;> ring

/-- Equal currents out of every site of `W` make `wOf` agree at the two ends of an edge of `W`. -/
theorem wOf_consistent (u v : Z2 → ℤ) (W : Set Z2) (h : ∀ y ∈ W, ∀ i, cur u i y = cur v i y) :
    ∀ y ∈ W, ∀ d, y + step d ∈ W → wOf u v y d = wOf u v (y + step d) (d + 2) := by
  have key : ∀ y ∈ W, ∀ i : Fin 2,
      wOf u v y (![0, 1] i) = wOf u v (y + step (![0, 1] i)) (![2, 3] i) := by
    intro y hy i
    have hs : step (![0, 1] i) = unitStep i := by
      revert i
      decide
    have := h y hy i
    unfold cur at this
    unfold wOf
    rw [hs]
    omega
  have h2 : ∀ y : Z2, y + step 2 + step 0 = y := fun y => by
    rw [add_assoc, show step 2 + step 0 = (0 : Z2) by decide, add_zero]
  have h3 : ∀ y : Z2, y + step 3 + step 1 = y := fun y => by
    rw [add_assoc, show step 3 + step 1 = (0 : Z2) by decide, add_zero]
  intro y hy d hyd
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · exact key y hy 0
  · exact key y hy 1
  · have e : wOf u v (y + step 2) 0 = wOf u v (y + step 2 + step 0) 2 := key _ hyd 0
    rw [h2] at e
    exact e.symm
  · have e : wOf u v (y + step 3) 1 = wOf u v (y + step 3 + step 1) 3 := key _ hyd 1
    rw [h3] at e
    exact e.symm

/-- The two tests that differ in the coordinate `j` are the two ends of a unit change of `ℓ`. -/
theorem unit_l (ζ : ℂ) (j : Fin 2) (ℓ : Z2)
    (h : ℓ = Function.update (probL true ζ) j (probK true ζ j - 1) ∨
      ℓ = Function.update (probL true ζ) j (probK true ζ j - 1) + unitStep j) :
    ∃ a, testPair true ζ a = (probK true ζ, ℓ) := by
  have hc := prob_compatible true ζ j
  have hadd : Function.update (probL true ζ) j (probK true ζ j - 1) + unitStep j
      = Function.update (probL true ζ) j (probK true ζ j) := by
    funext i
    rcases eq_or_ne i j with rfl | hij
    · simp [unitStep]
    · simp [unitStep, hij]
  rw [hadd] at h
  rcases hc with hc | hc
  · have e : probL true ζ j = probK true ζ j := by omega
    rcases h with h | h
    · refine ⟨some j, ?_⟩
      simp only [testPair, if_true]
      rw [h, show 2 * probK true ζ j - 1 - probL true ζ j = probK true ζ j - 1 by omega]
    · refine ⟨none, ?_⟩
      rw [h, ← e, Function.update_eq_self]
      rfl
  · have e : probL true ζ j = probK true ζ j - 1 := by omega
    rcases h with h | h
    · refine ⟨none, ?_⟩
      rw [h, ← e, Function.update_eq_self]
      rfl
    · refine ⟨some j, ?_⟩
      simp only [testPair, if_true]
      rw [h, show 2 * probK true ζ j - 1 - probL true ζ j = probK true ζ j by omega]

/-- The same for `k` in case II. -/
theorem unit_k (ζ : ℂ) (j : Fin 2) (k : Z2)
    (h : k = Function.update (probK false ζ) j (probL false ζ j) ∨
      k = Function.update (probK false ζ) j (probL false ζ j) + unitStep j) :
    ∃ a, testPair false ζ a = (k, probL false ζ) := by
  have hc := prob_compatible false ζ j
  have hadd : Function.update (probK false ζ) j (probL false ζ j) + unitStep j
      = Function.update (probK false ζ) j (probL false ζ j + 1) := by
    funext i
    rcases eq_or_ne i j with rfl | hij
    · simp [unitStep]
    · simp [unitStep, hij]
  rw [hadd] at h
  rcases hc with hc | hc
  · have e : probK false ζ j = probL false ζ j := by omega
    rcases h with h | h
    · refine ⟨none, ?_⟩
      rw [h, ← e, Function.update_eq_self]
      rfl
    · refine ⟨some j, ?_⟩
      simp only [testPair, Bool.false_eq_true, if_false]
      rw [h, show 2 * probL false ζ j + 1 - probK false ζ j = probL false ζ j + 1 by omega]
  · have e : probK false ζ j = probL false ζ j + 1 := by omega
    rcases h with h | h
    · refine ⟨some j, ?_⟩
      simp only [testPair, Bool.false_eq_true, if_false]
      rw [h, show 2 * probL false ζ j + 1 - probK false ζ j = probL false ζ j by omega]
    · refine ⟨none, ?_⟩
      rw [h, ← e, Function.update_eq_self]
      rfl

end W1

open W1

/-! ### The currents -/

/-- Zero ordinary loss for the three tests on the first window makes the current the reference current on the
square of radius `|q|`. -/
theorem currents_of (hgrid : x23_grid) (hflow : x23_flow) (hj1 : j1_true) (hpay : edgeFacts) (Cu : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q m : Z2, 5 ≤ ‖toC q‖ → ∀ (T : TorusFields q m) (R : RotorFields T), UniformRefs Cu T R →
      ∀ (lam θ ζ : ℂ) (B : Set Z2) (X : Sys), IsSystem B lam θ X → ∀ x : Z2,
        (∀ y ∈ win K q x, y ∈ B ∧ ∀ d, y + step d ∈ B) →
        (∀ a, ∀ y ∈ win K q x,
          lossF T X lam (zetaAt T lam θ y) y (testPair true ζ a).1 (testPair true ζ a).2 = 0) →
        ∀ y ∈ win 1 q x, ∀ d, stepVal X.E y d = Eref T lam (zetaAt T lam θ y) y (probK true ζ) d := by
  obtain ⟨K, hK, H⟩ := hgrid Cu
  refine ⟨K, hK, fun q m hq T R hU lam θ ζ B X hX x hwin hzero y hy d => ?_⟩
  have hq0 : 0 < ‖toC q‖ := by linarith
  have hqne : q ≠ 0 := by
    rintro rfl
    rw [show toC 0 = 0 by simp [toC, Complex.ext_iff], norm_zero] at hq0
    exact lt_irrefl _ hq0
  set k := probK true ζ with hk
  set ℓ0 : Fin 2 → Z2 := fun j => Function.update (probL true ζ) j (k j - 1) with hl0
  choose c hc using fun j => T.unit_al (ℓ0 j) j
  set Δ : Fin 2 → Fin 2 → Z2 → ℝ := fun j i x =>
    T.al0 (ℓ0 j + unitStep j) i x + constField (toC (unitStep j) / (starRingEnd ℂ) (toC q)) i x
      - T.al0 (ℓ0 j) i x with hΔ
  obtain ⟨S, hsq, hSw, hbd⟩ := H q x hq c (fun j => hU.cycle_al (ℓ0 j) j (c j) (hc j)) Δ hc
  obtain ⟨_, hflowE, hsum, hnd⟩ := hj1 q m T hq0 lam θ B X hX _ _
    (fun v hv => hwin v (by rw [win_eq_Icc]; exact hv)) k
  have hSI : ∀ v ∈ S, v ∈ Set.Icc (fun i => ⌈(x i : ℝ) - K * ‖toC q‖⌉)
      (fun i => ⌊(x i : ℝ) + K * ‖toC q‖⌋) := fun v hv => by
    rw [← win_eq_Icc]
    exact hSw v hv
  have hbdA : ∀ v ∈ S, ∀ e, v + step e ∉ S → flowZ (ATrue T X lam θ k) v e = 0 := by
    intro v hv e he
    obtain ⟨j, hne⟩ := hbd v hv e he
    have hvw := hSw v hv
    have hvB := (hwin v hvw).1
    have hz : ∀ ℓ, ℓ = ℓ0 j ∨ ℓ = ℓ0 j + unitStep j →
        Compatible k ℓ ∧ edgeLoss T X lam (zetaAt T lam θ v) v k ℓ e = 0 := by
      intro ℓ hℓ
      obtain ⟨a, ha⟩ := unit_l ζ j ℓ hℓ
      have hcomp : Compatible k ℓ := by
        have : Compatible (testPair true ζ a).1 (testPair true ζ a).2 := by
          have hp := prob_compatible true ζ
          rcases a with _ | i
          · exact hp
          · intro i'
            have h1 := hp i'
            have h2 := hp i
            simp only [testPair, if_true, Function.update_apply]
            split
            · subst_vars
              omega
            · exact h1
        rw [ha] at this
        exact this
      refine ⟨hcomp, ?_⟩
      have hl := hzero a v hvw
      rw [ha, lossF_edges] at hl
      have hnn : ∀ e' ∈ Finset.univ, 0 ≤ edgeLoss T X lam (zetaAt T lam θ v) v k ℓ e' := fun e' _ => by
        obtain ⟨n, hn⟩ := (hpay q m hqne T B lam θ X hX v e' hvB ((hwin v hvw).2 e') k ℓ hcomp).1
        rw [hn]
        exact n.cast_nonneg
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith) e (Finset.mem_univ _)
    obtain ⟨hc0, he0⟩ := hz _ (Or.inl rfl)
    obtain ⟨hc1, he1⟩ := hz _ (Or.inr rfl)
    have hne' : stepVal (T.al (zetaAt T lam θ v) (ℓ0 j)) v e
        ≠ stepVal (T.al (zetaAt T lam θ v) (ℓ0 j + unitStep j)) v e := by
      intro h
      apply hne
      have : Δ j = fun i y => T.al (zetaAt T lam θ v) (ℓ0 j + unitStep j) i y
          - T.al (zetaAt T lam θ v) (ℓ0 j) i y := by
        funext i y
        have ht : toC (ℓ0 j + unitStep j) = toC (ℓ0 j) + toC (unitStep j) := by
          simp [toC, Complex.ext_iff]
        simp only [hΔ, TorusFields.al, constField, ht]
        split <;> simp only [add_div, sub_div, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im] <;> ring
      rw [this, stepVal_sub', h, sub_self]
    have := (hpay q m hqne T B lam θ X hX v e hvB ((hwin v hvw).2 e) k (ℓ0 j) hc0).2.1 _ hc1 hne'
    rw [he0, he1, add_zero] at this
    have h0 := abs_nonpos_iff.1 this
    rw [← hflowE v (hSI v hv) e] at h0
    exact_mod_cast h0
  have hA := hflow S (ATrue T X lam θ k) (fun v hv => hsum v (hSI v hv)) hbdA (by
    rintro ⟨n, l, hl, hs⟩
    exact hnd ⟨n, l, fun i => hSI _ (hl i), hs⟩) y (hsq y hy) d
  have := hflowE y (hSI y (hsq y hy)) d
  rw [hA, Int.cast_zero] at this
  linarith

/-! ### The window step -/

/-- The composition. All premises after `x23_flow` are stated elsewhere. -/
theorem windowBound_of (Cst c0 Cs Cu : ℝ) (hc0 : 0 < c0) (hCst : 0 ≤ Cst)
    (hw : w1_weight) (hcov : w1_cover) (hsum : w1_sum) (hgrid : x23_grid) (hflow : x23_flow)
    (hwall : costAverage) (hedge : edgeFacts) (hstack : stackFacts) (hsys : trueSysSystem) (hj1 : j1_true)
    (hrc : rotCount_bounds) (hex : mem_exceptional_iff) (hwp : wPassage) (hup : unitPass) (hss : squareShift) :
    WindowBound Cst c0 Cs Cu := by
  obtain ⟨Kg, hKg, Hcur⟩ := currents_of hgrid hflow hj1 hedge Cu
  obtain ⟨Ks, hKs, Hsq⟩ := hss Cu
  set K := max Kg Ks with hKdef
  have hK1 : 1 ≤ K := hKg.trans (le_max_left _ _)
  have hKgK : Kg ≤ K := le_max_left _ _
  have hKsK : Ks ≤ K := le_max_right _ _
  obtain ⟨C, σ₀, hσ₀, Hcnt⟩ := hsum hwall hw hcov hedge hstack c0 Cu Cst K hc0 hCst hK1
  refine ⟨C, σ₀, 0, hσ₀, fun σ hσ hσσ => ⟨K, fun K0 hK0 => ?_⟩⟩
  obtain ⟨r₀, Hr⟩ := Hcnt σ hσ hσσ K0 (hK1.trans hK0) Cs
  obtain ⟨r₁, H1⟩ := Filter.eventually_atTop.1 (le_S0 (2 * K + 2))
  refine ⟨max (max r₀ r₁) 1, ?_⟩
  intro n A u hA r hr hrr z hz q₁ m₁ q₂ m₂ hG hReg m0 η η' hη hη' T₁ R₁ T₂ R₂ hU1 hU2
  have hr1 : (1 : ℝ) ≤ r := (le_max_right _ _).trans hrr
  have hS := H1 r ((le_max_right _ _).trans ((le_max_left _ _).trans hrr))
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : 0 < cutInv r := Real.rpow_pos_of_pos (by linarith) _
    have h' := hz.1
    rw [norm_zero] at h'
    linarith
  have hapx1 := hG.1
  have hapx2 := hG.2.1
  have hq1r : ‖toC q₁‖ ≤ r ^ ((1 : ℝ) / 500) := hG.2.2.2.1
  have hq21 : K0 * ‖toC q₂‖ ≤ ‖toC q₁‖ := hG.2.2.2.2.1
  have hq2n := norm_nonneg (toC q₂)
  have hKq : Ks * ‖toC q₂‖ ≤ ‖toC q₁‖ := (mul_le_mul_of_nonneg_right (hKsK.trans hK0) hq2n).trans hq21
  have h21 : ‖toC q₂‖ ≤ ‖toC q₁‖ := (le_mul_of_one_le_left hq2n hKs).trans hKq
  have ha : 1 ≤ r ^ ((1 : ℝ) / 500) := Real.one_le_rpow hr1 (by norm_num)
  have hS1 : 1 ≤ S0 r := by
    have : 0 ≤ (2 * K + 2) * r ^ ((1 : ℝ) / 500) := mul_nonneg (by linarith) (by linarith)
    linarith
  set B := boxAt ((r : ℂ) * z) (2 * S0 r) with hB
  have hRegB : Region A u B :=
    region_mono hReg (boxAt_mono _ (by rw [zero_mul, add_zero]))
  have hBig : B ⊆ boxAt ((r : ℂ) * z) (20 * S0 r ^ 2) := boxAt_mono _ (by nlinarith)
  set X := trueSys (fun x => (u x : ℤ)) r z m0 η with hXdef
  set X' := trueSys (fun x => (rotCount A u x : ℤ)) r z m0 η' with hX'def
  have hX : IsSystem B (lamOf z) (theta0 r z - m0) X :=
    hsys n A u hA r z m0 hz0 B hRegB u (Or.inl rfl) η (isEta_mono hBig hη)
  have hX' : IsSystem B (lamOf z) (theta0 r z - m0) X' :=
    hsys n A u hA r z m0 hz0 B hRegB _ (Or.inr rfl) η' (isEta_mono hBig hη')
  have hcount := Hr r ((le_max_left _ _).trans ((le_max_left _ _).trans hrr)) (lamOf z) (theta0 r z - m0)
    q₁ m₁ q₂ m₂ hG ((r : ℂ) * z) T₁ R₁ T₂ R₂ hU1 hU2 X X' hX hX'
  refine le_trans (ENNReal.ofReal_le_ofReal (Nat.cast_le.2 (Set.ncard_le_ncard ?_
    ((boxAt_finite _ _).subset (fun x hx => hx.1))))) hcount
  rintro x ⟨hxB, y, hy, hyx⟩
  refine ⟨hxB, ?_⟩
  by_contra hgood
  set lam := lamOf z with hlam
  set θ := theta0 r z - m0 with hθ
  have hF : ∀ Y, Y = X ∨ Y = X' → ∀ a, ∀ v ∈ win K q₁ x, lossF T₁ Y lam (zetaAt T₁ lam θ v) v
      (testPair true (zetaAt T₁ lam θ x) a).1 (testPair true (zetaAt T₁ lam θ x) a).2 = 0 := by
    intro Y hY a v hv
    by_contra h
    exact hgood (Or.inr (Or.inr ⟨Y, hY, a, Or.inl ⟨v, hv, h⟩⟩))
  have hSt : ∀ Y, Y = X ∨ Y = X' → ∀ a, ∀ v ∈ win K q₂ x, lossS T₂ R₂ Y lam (zetaAt T₂ lam θ v) v
      (testPair false (zetaAt T₂ lam θ x) a).1 (testPair false (zetaAt T₂ lam θ x) a).2 = 0 := by
    intro Y hY a v hv
    by_contra h
    exact hgood (Or.inr (Or.inr ⟨Y, hY, a, Or.inr ⟨v, hv, h⟩⟩))
  have hin : ∀ v ∈ win K q₁ x, v ∈ B ∧ ∀ d, v + step d ∈ B := by
    intro v hv
    have hKr : K * ‖toC q₁‖ ≤ K * r ^ ((1 : ℝ) / 500) := mul_le_mul_of_nonneg_left hq1r (by linarith)
    have hKa : 0 ≤ K * r ^ ((1 : ℝ) / 500) := mul_nonneg (by linarith) (by linarith)
    refine ⟨near_box hxB hv (by linarith), fun d => ?_⟩
    refine near_box (t := K * ‖toC q₁‖ + 1) hxB (fun i => ?_) (by linarith)
    rw [Pi.add_apply, Int.cast_add, add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add (hv i) (step_coord d i))
  -- the currents of both systems are the reference current on the square of radius `|q₁|`
  have hcur : ∀ Y, (Y = X ∨ Y = X') → IsSystem B lam θ Y → ∀ v ∈ win 1 q₁ x, ∀ d,
      stepVal Y.E v d = Eref T₁ lam (zetaAt T₁ lam θ v) v (probK true (zetaAt T₁ lam θ x)) d := by
    intro Y hY hYs
    have hsub : win Kg q₁ x ⊆ win K q₁ x := win_mono (mul_le_mul_of_nonneg_right hKgK (norm_nonneg _))
    exact Hcur q₁ m₁ hapx1.1 T₁ R₁ hU1 lam θ (zetaAt T₁ lam θ x) B Y hYs x (fun v hv => hin v (hsub hv))
      (fun a v hv => hF Y hY a v (hsub hv))
  set W := win Ks q₂ x with hW
  have hW1 : W ⊆ win 1 q₁ x := win_mono (by rwa [one_mul])
  have hWK : W ⊆ win K q₂ x := win_mono (mul_le_mul_of_nonneg_right hKsK hq2n)
  have h1K : win 1 q₁ x ⊆ win K q₁ x := win_mono (mul_le_mul_of_nonneg_right hK1 (norm_nonneg _))
  have hE : ∀ v ∈ W, ∀ d, stepVal X.E v d = stepVal X'.E v d := fun v hv d => by
    rw [hcur X (Or.inl rfl) hX v (hW1 hv) d, hcur X' (Or.inr rfl) hX' v (hW1 hv) d]
  have hWB : W ⊆ B := fun v hv => (hin v (h1K (hW1 hv))).1
  set U : Z2 → ℤ := fun x => (u x : ℤ) with hU
  set V : Z2 → ℤ := fun x => (rotCount A u x : ℤ) with hV
  have hj : ∀ v ∈ W, ∀ i, cur U i v = cur V i v := by
    intro v hv i
    have h := hE v hv (![0, 1] i)
    have hs : ∀ F : Fin 2 → Z2 → ℝ, stepVal F v (![0, 1] i) = F i v := fun F => by
      fin_cases i <;> simp [stepVal]
    rw [hs, hs] at h
    have h' : (cur U i v : ℝ) = (cur V i v : ℝ) := by
      simp only [hXdef, hX'def, trueSys, Efld] at h
      linarith
    exact_mod_cast h'
  set k0 : Fin 2 → Z2 := fun j => Function.update (probK false (zetaAt T₂ lam θ x)) j
    (probL false (zetaAt T₂ lam θ x) j) with hk0
  choose c hc using fun j => T₂.unit_E (k0 j) j
  have hpass : ∀ j, PassAgree W (wOf U V) (c j) := by
    intro j
    refine hup q₂ m₂ T₂ (k0 j) j (c j) (hc j) 0 W (wOf U V) (fun v hv => ?_)
    have hvin := hin v (h1K (hW1 hv))
    have hz : ∀ Y, Y = X ∨ Y = X' → ∀ k, k = k0 j ∨ k = k0 j + unitStep j →
        lossS T₂ R₂ Y lam (zetaAt T₂ lam θ v) v k (probL false (zetaAt T₂ lam θ x)) = 0 := by
      intro Y hY k hk
      obtain ⟨a, ha⟩ := unit_k (zetaAt T₂ lam θ x) j k hk
      have := hSt Y hY a v (hWK hv)
      rwa [ha] at this
    have hX'z : ∀ k, k = k0 j ∨ k = k0 j + unitStep j → lossS T₂ R₂ ⟨X.E, η', fun x => topDir (V x)⟩ lam
        (zetaAt T₂ lam θ v) v k (probL false (zetaAt T₂ lam θ x)) = 0 := fun k hk => by
      rw [lossS_congr (E' := X'.E) (η' := η') T₂ R₂ _ _ _ _ _ _ (hE v hv)]
      exact hz X' (Or.inr rfl) k hk
    have := hwp q₂ m₂ T₂ R₂ U V X.E η η' lam (zetaAt T₂ lam θ v) v (k0 j)
      (probL false (zetaAt T₂ lam θ x)) (k0 j + unitStep j) (probL false (zetaAt T₂ lam θ x))
      (hX.solenoidal v hvin.1 hvin.2) (hz X (Or.inl rfl) _ (Or.inl rfl)) (hX'z _ (Or.inl rfl))
      (hz X (Or.inl rfl) _ (Or.inr rfl)) (hX'z _ (Or.inr rfl))
    rw [← this]
    exact Finset.sum_congr rfl fun d _ => by rw [E_diff T₂ 0 (zetaAt T₂ lam θ v)]
  obtain ⟨k, hk⟩ := Hsq q₂ x hapx2.1 c (fun j => hU2.cycle_E (k0 j) j (c j) (hc j)) U V
    (fun v _ => by
      have := (hrc n A u hA).1 v
      simp only [hU, hV]
      omega)
    (wOf_consistent U V W hj) hpass (acyclic_mono hWB hRegB.2.1) (acyclic_mono hWB hRegB.2.2)
  have hy1 : y ∈ win 1 q₂ x := fun i => by
    rw [one_mul]
    exact hyx i
  have hyq : y ∈ win K q₁ x := h1K (win_mono (by rwa [one_mul, one_mul]) hy1)
  have hmul : mulI y ∈ A := by
    have := (hRegB.1 _ ((hin y hyq).2 0)).2.2.2
    rwa [show step 0 = ![1, 0] by decide, add_sub_cancel_right] at this
  rcases (hex n A u hA y hy.1).1 hy with h | h
  · exact h hmul
  · have := hk y hy1
    simp only [hU, hV] at this
    omega

end FinalRotors
