/-
Almost surely, for every rational interval and every bound on the boundary values, the
cut-and-extend profiles fit together into genuine paths with a uniformly bounded derivative,
and that derivative is Hölder continuous of every order below the decay exponent of the
scale function.

The proof fixes the dyadic cells of each rational interval. By the tail bound, with a random
confidence level the residual on every dyadic cell of generation `j` is controlled by the scale
function times a logarithmic factor with confidence level growing linearly in `j`; the number
of cells per generation is beaten by the exponential tail. A dyadic induction bounds the values
of the profile at all dyadic points, the dyadic interpolation statement turns the slope bounds
into a continuously differentiable path, and the same tail bounds on the intervals from a
rational point to the nearby dyadic points show that the path agrees with the profile at every
rational point. The parameter `κ` and all fields of the base structure other than positivity and
small-scale decay of the scale function are not used.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Semifield

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-- The rational dyadic points of an interval. -/
private def dyq (x y : ℚ) (j i : ℕ) : ℚ := x + (y - x) * i / 2 ^ j

/-- The first dyadic point of generation `j` strictly to the right of `r`. -/
private noncomputable def nxt (x y r : ℚ) (j : ℕ) : ℚ :=
  dyq x y j (⌊(r - x) * 2 ^ j / (y - x)⌋₊ + 1)

/-- The tail threshold at confidence level `T` on an interval of length `h`. -/
private noncomputable def tb (C : ℝ) (q : ℝ → ℝ) (T h α β : ℝ) : ℝ :=
  C * q h * (T + Real.log (2 + (|α| + |β|) / (h * q h)))

/-- Consecutive dyadic points are increasing. -/
private lemma dyq_lt {x y : ℚ} (hxy : x < y) (j i : ℕ) : dyq x y j i < dyq x y j (i + 1) := by
  have h : (0 : ℚ) < (y - x) / 2 ^ j := div_pos (sub_pos.2 hxy) (by positivity)
  have e : dyq x y j (i + 1) = dyq x y j i + (y - x) / 2 ^ j := by
    unfold dyq; push_cast; ring
  rw [e]; linarith

/-- The next dyadic point lies to the right of `r`, within one cell length of it. -/
private lemma nxt_spec {x y r : ℚ} (hxr : x ≤ r) (hry : r < y) (j : ℕ) :
    r < nxt x y r j ∧ ((nxt x y r j : ℚ) : ℝ) - r ≤ ((y : ℝ) - x) / 2 ^ j ∧
      ⌊(r - x) * 2 ^ j / (y - x)⌋₊ + 1 ≤ 2 ^ j := by
  have hyx : (0 : ℚ) < y - x := sub_pos.2 (hxr.trans_lt hry)
  have h2 : (0 : ℚ) < 2 ^ j := by positivity
  obtain ⟨k, hk⟩ : ∃ k, ⌊(r - x) * 2 ^ j / (y - x)⌋₊ = k := ⟨_, rfl⟩
  have hu0 : 0 ≤ (r - x) * 2 ^ j / (y - x) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hxr) h2.le) hyx.le
  have hk1 : (k : ℚ) ≤ (r - x) * 2 ^ j / (y - x) := hk ▸ Nat.floor_le hu0
  have hk2 : (r - x) * 2 ^ j / (y - x) < k + 1 := hk ▸ Nat.lt_floor_add_one _
  rw [le_div_iff₀ hyx] at hk1
  rw [div_lt_iff₀ hyx] at hk2
  have hn : nxt x y r j = x + (k + 1) * (y - x) / 2 ^ j := by
    simp only [nxt, dyq, hk]; push_cast; ring
  rw [hk, hn]
  have i1 : r - x < (k + 1) * (y - x) / 2 ^ j := by rw [lt_div_iff₀ h2]; linarith
  have i2 : k * (y - x) / 2 ^ j ≤ r - x := by rw [div_le_iff₀ h2]; linarith
  have e : x + (k + 1) * (y - x) / 2 ^ j = x + k * (y - x) / 2 ^ j + (y - x) / 2 ^ j := by
    ring
  have i3 : x + (k + 1) * (y - x) / 2 ^ j - r ≤ (y - x) / 2 ^ j := by rw [e]; linarith
  have i5 : (k : ℚ) * (y - x) < 2 ^ j * (y - x) := by
    nlinarith [mul_lt_mul_of_pos_right (sub_lt_sub_right hry x) h2]
  have i4 : (k : ℚ) < 2 ^ j := lt_of_mul_lt_mul_right i5 hyx.le
  refine ⟨by linarith, by exact_mod_cast i3, Nat.succ_le_of_lt (by exact_mod_cast i4)⟩

/-- With probability one, a single random confidence level controls the residuals on a
countable family of intervals indexed by a generation and a position, with confidence growing
linearly in the generation. -/
private lemma tail_family {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {q : ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hT : ∀ x y : ℚ, x < y → ∀ t : ℝ, 1 ≤ t →
      P {ω | ∃ a c : ℝ, tb C q t ((y : ℝ) - x) a c < bigger (resid F G x y a c ω)}
        ≤ ENNReal.ofReal (C * Real.exp (-t)))
    (I : ℕ → ℕ → ℚ × ℚ) (hI : ∀ j i, (I j i).1 < (I j i).2) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ j i : ℕ, i < 2 ^ j → ∀ a c : ℝ,
      bigger (resid F G (I j i).1 (I j i).2 a c ω)
        ≤ tb C q (N + 1 + 2 * j) ((I j i).2 - (I j i).1 : ℝ) a c := by
  set V : ℕ → ℕ → ℕ → Set Ω := fun N j i => {ω | ∃ a c : ℝ,
    tb C q (N + 1 + 2 * j) ((I j i).2 - (I j i).1 : ℝ) a c
      < bigger (resid F G (I j i).1 (I j i).2 a c ω)} with hVdef
  have hV : ∀ N j i, P (V N j i) ≤ ENNReal.ofReal (C * Real.exp (-(N + 1 + 2 * j))) := by
    intro N j i
    have h0 : (0 : ℝ) ≤ N := by positivity
    have h1 : (0 : ℝ) ≤ j := by positivity
    exact hT _ _ (hI j i) _ (by linarith)
  set ρ : ℝ := 2 * Real.exp (-2) with hρ
  have e3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 2 / 3 := by
    rw [hρ, Real.exp_neg, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hf : ∀ N j : ℕ, ((2 ^ j : ℕ) : ℝ) * (C * Real.exp (-(N + 1 + 2 * j)))
      = C * Real.exp (-1) * Real.exp (-N) * ρ ^ j := by
    intro N j
    rw [show -((N : ℝ) + 1 + 2 * j) = -1 + -N + j * (-2) by ring, Real.exp_add, Real.exp_add,
      Real.exp_nat_mul, hρ]
    push_cast; ring
  have hB : ∀ N : ℕ, P (⋃ j, ⋃ i ∈ Finset.range (2 ^ j), V N j i)
      ≤ ENNReal.ofReal (3 * C * Real.exp (-1) * Real.exp (-N)) := by
    intro N
    have hsum : Summable fun j : ℕ => C * Real.exp (-1) * Real.exp (-N) * ρ ^ j :=
      (summable_geometric_of_lt_one hρ0 (by linarith)).mul_left _
    calc P (⋃ j, ⋃ i ∈ Finset.range (2 ^ j), V N j i)
        ≤ ∑' j, P (⋃ i ∈ Finset.range (2 ^ j), V N j i) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (C * Real.exp (-1) * Real.exp (-N) * ρ ^ j) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          refine (measure_biUnion_finset_le _ _).trans ?_
          refine (Finset.sum_le_sum fun i _ => hV N j i).trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hf N j,
            ENNReal.ofReal_mul (p := ((2 ^ j : ℕ) : ℝ)) (by positivity),
            ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (∑' j : ℕ, C * Real.exp (-1) * Real.exp (-N) * ρ ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
      _ ≤ ENNReal.ofReal (3 * C * Real.exp (-1) * Real.exp (-N)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 (by linarith)]
          have hk : 0 ≤ C * Real.exp (-1) * Real.exp (-N) := by positivity
          have hi : (1 - ρ)⁻¹ ≤ 3 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          nlinarith
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (3 * C * Real.exp (-1) * Real.exp (-N)))
      atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => 3 * C * Real.exp (-1) * Real.exp (-(N : ℝ))) atTop
        (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (3 * C * Real.exp (-1))
      rw [mul_zero] at this
      exact this
    have := ENNReal.tendsto_ofReal h
    rwa [ENNReal.ofReal_zero] at this
  refine ae_iff.2 (nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun N => ?_))
  refine (measure_mono fun ω hω => ?_).trans (hB N)
  simp only [mem_ofPred_eq, not_exists] at hω
  by_contra hn
  refine hω N fun j i hi a c => not_lt.1 fun hlt => hn ?_
  refine mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, ?_⟩⟩
  simp only [hVdef, mem_ofPred_eq]
  exact ⟨a, c, hlt⟩

/-- The scale of the slope error on a cell of length `h` in generation `j`. -/
private noncomputable def unit (q : ℝ → ℝ) (N : ℕ) (h : ℝ) (j : ℕ) : ℝ :=
  q h * (N + 2 + 2 * j + Real.log (1 + 1 / (h * q h)))

/-- Extension of a function on the rationals to the reals by zero. -/
private noncomputable def extQ (f : ℚ → ℝ) (u : ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℚ, (r : ℝ) = u then f h.choose else 0

private lemma extQ_cast (f : ℚ → ℝ) (r : ℚ) : extQ f r = f r := by
  unfold extQ
  split_ifs with h
  · congr 1
    exact_mod_cast h.choose_spec
  · exact absurd ⟨r, rfl⟩ h

private lemma dyq_cast (x y : ℚ) (j i : ℕ) : ((dyq x y j i : ℚ) : ℝ) = dy (x : ℝ) y j i := by
  simp only [dyq, dy]; push_cast; ring

private lemma dyq_sub (x y : ℚ) (j i : ℕ) :
    ((dyq x y j (i + 1) : ℚ) : ℝ) - dyq x y j i = ((y : ℝ) - x) / 2 ^ j := by
  simp only [dyq]; push_cast; ring

/-- Dyadic points of index at most `2 ^ j` lie in the interval. -/
private lemma dyq_mem {x y : ℚ} (hxy : x < y) {j i : ℕ} (hi : i ≤ 2 ^ j) :
    x ≤ dyq x y j i ∧ dyq x y j i ≤ y := by
  have h2 : (0 : ℚ) < 2 ^ j := by positivity
  have hi' : (i : ℚ) ≤ 2 ^ j := by exact_mod_cast hi
  have hyx : 0 < y - x := sub_pos.2 hxy
  have h3 : 0 ≤ (y - x) * i / 2 ^ j := div_nonneg (mul_nonneg hyx.le (Nat.cast_nonneg _)) h2.le
  have h4 : (y - x) * i / 2 ^ j ≤ y - x := by rw [div_le_iff₀ h2]; nlinarith
  simp only [dyq]
  constructor <;> linarith

private lemma dy_zero (x y : ℝ) : dy x y 0 0 = x ∧ dy x y 0 1 = y := by
  simp [dy]

private lemma dy_even (x y : ℝ) (j i : ℕ) : dy x y (j + 1) (2 * i) = dy x y j i := by
  simp only [dy, pow_succ]; push_cast; ring

/-- Basic facts about the scale of the slope error. -/
private lemma unit_ge {q : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hq : 0 < q h) (N j : ℕ) :
    0 ≤ Real.log (1 + 1 / (h * q h)) ∧ q h ≤ unit q N h j := by
  have hl : 0 ≤ Real.log (1 + 1 / (h * q h)) :=
    Real.log_nonneg (by have := one_div_pos.2 (mul_pos hh hq); linarith)
  refine ⟨hl, ?_⟩
  have hN : (0 : ℝ) ≤ N := by positivity
  have hj : (0 : ℝ) ≤ j := by positivity
  unfold unit
  nlinarith [mul_nonneg hq.le
    (by linarith : (0 : ℝ) ≤ N + 1 + 2 * j + Real.log (1 + 1 / (h * q h)))]

/-- The tail threshold is continuous in the boundary values. -/
private lemma tb_cont (C : ℝ) {q : ℝ → ℝ} (T : ℝ) {h : ℝ} (hh : 0 < h) (hq : 0 < q h) :
    Continuous fun w : ℝ × ℝ => tb C q T h w.1 w.2 := by
  unfold tb
  refine continuous_const.mul (continuous_const.add (Continuous.log ?_ fun w => ?_))
  · fun_prop
  · have : 0 ≤ (|w.1| + |w.2|) / (h * q h) :=
      div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_pos hh hq).le
    exact (by linarith : (0 : ℝ) < 2 + (|w.1| + |w.2|) / (h * q h)).ne'

/-- Splitting a logarithm of a large ratio into a scale part and a size part. -/
private lemma log_split {L Y W a : ℝ} (hL : 0 < L) (ha : 0 < a) (hY : 0 ≤ Y)
    (hYW : Y ≤ 2 * W) :
    Real.log (a + Y / L) ≤ Real.log (1 + 1 / L) + Real.log (a + 2 * W) := by
  have h1 : 0 < 1 + 1 / L := by have := one_div_pos.2 hL; linarith
  have h2 : 0 < a + 2 * W := by linarith
  rw [← Real.log_mul h1.ne' h2.ne']
  refine Real.log_le_log (by have := div_nonneg hY hL.le; linarith) ?_
  have e : (1 + 1 / L) * (a + 2 * W) = a + 2 * W + (a + 2 * W) / L := by ring
  have : Y / L ≤ (a + 2 * W) / L := div_le_div_of_nonneg_right (by linarith) hL.le
  rw [e]; linarith

/-- The tail threshold for boundary values of size at most `W` is at most a constant
multiple of the scale of the slope error. -/
private lemma tb_le {C : ℝ} (hC : 0 ≤ C) {q : ℝ → ℝ} {h W α β : ℝ} (hh : 0 < h)
    (hq : 0 < q h) (hW : 0 ≤ W) (hα : |α| ≤ W) (hβ : |β| ≤ W) (N j : ℕ) :
    tb C q (N + 1 + 2 * j) h α β ≤ C * (1 + Real.log (2 + 2 * W)) * unit q N h j := by
  unfold tb unit
  have hL : 0 < h * q h := mul_pos hh hq
  have hΛ := (unit_ge hh hq N j).1
  have hl : 0 ≤ Real.log (2 + 2 * W) := Real.log_nonneg (by linarith)
  have hs := log_split hL two_pos (add_nonneg (abs_nonneg α) (abs_nonneg β))
    (by linarith : |α| + |β| ≤ 2 * W)
  have hN : (0 : ℝ) ≤ N := by positivity
  have hj : (0 : ℝ) ≤ j := by positivity
  have hCq : 0 ≤ C * q h := mul_nonneg hC hq.le
  have key : (N : ℝ) + 1 + 2 * j + Real.log (2 + (|α| + |β|) / (h * q h))
      ≤ (1 + Real.log (2 + 2 * W)) * (N + 2 + 2 * j + Real.log (1 + 1 / (h * q h))) := by
    nlinarith [mul_nonneg hl
      (by linarith : (0 : ℝ) ≤ N + 1 + 2 * j + Real.log (1 + 1 / (h * q h)))]
  calc C * q h * (N + 1 + 2 * j + Real.log (2 + (|α| + |β|) / (h * q h)))
      ≤ C * q h * ((1 + Real.log (2 + 2 * W))
          * (N + 2 + 2 * j + Real.log (1 + 1 / (h * q h)))) :=
        mul_le_mul_of_nonneg_left key hCq
    _ = _ := by ring

/-- The path inequalities on an interval, together with a continuous bound on the residual,
bound the deviation of both endpoint slopes from the secant slope. -/
private lemma slope_of_path {Ω : Type} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {ω : Ω} {s t : ℚ}
    {α β u v : ℝ} (hP : PathIneq F G ω s t α β u v) {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ)
    (hb : ∀ a c : ℝ, bigger (resid F G s t a c ω) ≤ Φ (a, c)) :
    |u - (β - α) / ((t : ℝ) - s)| ≤ Φ (α, β) ∧ |v - (β - α) / ((t : ℝ) - s)| ≤ Φ (α, β) := by
  have hF : ∀ a c : ℝ, |F s t a c ω - (a - c) / ((t : ℝ) - s)| ≤ Φ (a, c) := by
    intro a c
    have := hb a c
    simp only [bigger, resid] at this
    exact (le_max_left _ _).trans this
  have hG : ∀ a c : ℝ, |G s t a c ω - (c - a) / ((t : ℝ) - s)| ≤ Φ (a, c) := by
    intro a c
    have := hb a c
    simp only [bigger, resid] at this
    exact (le_max_right _ _).trans this
  have : (𝓝[Ioi α ×ˢ Ioi β] (α, β)).NeBot := by rw [nhdsWithin_prod_eq]; infer_instance
  have e : (α - β) / ((t : ℝ) - s) = -((β - α) / ((t : ℝ) - s)) := by ring
  have hg1 : Tendsto (fun w : ℝ × ℝ => (w.1 - w.2) / ((t : ℝ) - s) - Φ w)
      (𝓝[Ioi α ×ˢ Ioi β] (α, β)) (𝓝 ((α - β) / ((t : ℝ) - s) - Φ (α, β))) :=
    ((((continuous_fst.sub continuous_snd).div_const _).sub hΦ).tendsto (α, β)).mono_left
      nhdsWithin_le_nhds
  have hg2 : Tendsto (fun w : ℝ × ℝ => (w.2 - w.1) / ((t : ℝ) - s) - Φ w)
      (𝓝[Ioi α ×ˢ Ioi β] (α, β)) (𝓝 ((β - α) / ((t : ℝ) - s) - Φ (α, β))) :=
    ((((continuous_snd.sub continuous_fst).div_const _).sub hΦ).tendsto (α, β)).mono_left
      nhdsWithin_le_nhds
  have hu1 := hP.lowF
  have hFab := abs_le.1 (hF α β)
  have hGab := abs_le.1 (hG α β)
  have hv2 := hP.highG
  have hu2 : u ≤ (β - α) / ((t : ℝ) - s) + Φ (α, β) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ w in 𝓝[Ioi α ×ˢ Ioi β] (α, β),
        (w.1 - w.2) / ((t : ℝ) - s) - Φ w ≤ -u + ε :=
      (hP.highF ε hε).mono fun w hw => by
        obtain ⟨w1, w2⟩ := w
        dsimp only at hw ⊢
        have := (abs_le.1 (hF w1 w2)).1
        linarith
    have := le_of_tendsto hg1 hev
    linarith
  have hv1 : (β - α) / ((t : ℝ) - s) - Φ (α, β) ≤ v := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ w in 𝓝[Ioi α ×ˢ Ioi β] (α, β),
        (w.2 - w.1) / ((t : ℝ) - s) - Φ w ≤ v + ε :=
      (hP.lowG ε hε).mono fun w hw => by
        obtain ⟨w1, w2⟩ := w
        dsimp only at hw ⊢
        have := (abs_le.1 (hG w1 w2)).1
        linarith
    exact le_of_tendsto hg2 hev
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The midpoint estimate: the slope bounds on a cell and on its left half bound the value at
the midpoint by the bound at the endpoints plus a small multiple of it. -/
private lemma midpoint {C : ℝ} (hC : 0 < C) {q : ℝ → ℝ} {h0 h1 W zs zt zm vs : ℝ}
    (h1p : 0 < h1) (he : h0 = 2 * h1) (hq0 : 0 < q h0) (hq1 : 0 < q h1) (hW : 0 ≤ W)
    (hs : |zs| ≤ W) (ht : |zt| ≤ W) (N j : ℕ)
    (H0 : |vs - (zt - zs) / h0| ≤ tb C q (N + 1 + 2 * j) h0 zs zt)
    (H1 : |vs - (zm - zs) / h1| ≤ tb C q (N + 1 + 2 * (j + 1 : ℕ)) h1 zs zm) :
    |zm| ≤ W + h1 * (2 * C * (3 + 2 * C)) * (unit q N h0 j + unit q N h1 (j + 1)) * (W + 1) := by
  have h0p : 0 < h0 := by rw [he]; linarith
  have h1ne : h1 ≠ 0 := h1p.ne'
  obtain ⟨τ0, hτ0⟩ : ∃ τ, τ = tb C q (N + 1 + 2 * j) h0 zs zt := ⟨_, rfl⟩
  obtain ⟨ψ0, hψ0⟩ : ∃ ψ, ψ = unit q N h0 j := ⟨_, rfl⟩
  obtain ⟨ψ1, hψ1⟩ : ∃ ψ, ψ = unit q N h1 (j + 1) := ⟨_, rfl⟩
  rw [← hτ0] at H0
  rw [← hψ0, ← hψ1]
  have hψ0n : 0 ≤ ψ0 := by rw [hψ0]; exact hq0.le.trans (unit_ge h0p hq0 N j).2
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  obtain ⟨H0a, H0b⟩ := abs_le.1 H0
  -- The value at the midpoint differs from the average of the endpoint values by at most
  -- the half length times the sum of the two slope errors.
  have hX1 : |zm| ≤ W + h1 * τ0 + h1 * |vs - (zm - zs) / h1| := by
    have e : zm - (zs + zt) / 2 = h1 * ((vs - (zt - zs) / h0) - (vs - (zm - zs) / h1)) := by
      rw [he]; field_simp; ring
    have hd : |zm - (zs + zt) / 2| ≤ h1 * τ0 + h1 * |vs - (zm - zs) / h1| := by
      rw [e, abs_mul, abs_of_pos h1p, ← mul_add]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) h1p.le
      · linarith [le_abs_self (vs - (zm - zs) / h1)]
      · linarith [neg_abs_le (vs - (zm - zs) / h1)]
    obtain ⟨hd1, hd2⟩ := abs_le.1 hd
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- The slope error of the whole cell is controlled by the bound at the endpoints.
  have hl : Real.log (2 + 2 * W) ≤ 1 + 2 * W := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 + 2 * W); linarith
  have hτ0b : h1 * τ0 ≤ h1 * (C * (2 + 2 * W) * ψ0) := by
    have := tb_le hC.le h0p hq0 hW hs ht N j
    rw [← hτ0, ← hψ0] at this
    refine mul_le_mul_of_nonneg_left (this.trans ?_) h1p.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le) hψ0n
  have hτ0n : 0 ≤ τ0 := (abs_nonneg _).trans H0
  -- The slope error of the left half is absorbed.
  have hΛ1 := (unit_ge h1p hq1 N (j + 1)).1
  have hψ1' : ψ1 = q h1 * (N + 2 + 2 * ((j + 1 : ℕ) : ℝ) + Real.log (1 + 1 / (h1 * q h1))) := by
    rw [hψ1]; rfl
  unfold tb at H1
  obtain ⟨L, hLdef⟩ : ∃ L, L = h1 * q h1 := ⟨_, rfl⟩
  rw [← hLdef] at H1 hΛ1 hψ1'
  have hLp : 0 < L := by rw [hLdef]; exact mul_pos h1p hq1
  have hLne : L ≠ 0 := hLp.ne'
  obtain ⟨w, hw⟩ : ∃ w, w = W / L := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = |zm| / L := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; exact div_nonneg hW hLp.le
  have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg (abs_nonneg _) hLp.le
  have hwL : W = L * w := by rw [eq_div_iff hLne] at hw; linarith
  have hxL : |zm| = L * x := by rw [eq_div_iff hLne] at hx; linarith
  obtain ⟨d, hd⟩ : ∃ d, d = w + 2 * C + 1 := ⟨_, rfl⟩
  have hdp : 0 < d := by linarith
  have hlog : Real.log (2 + (|zs| + |zm|) / L) ≤ Real.log (2 + 2 * C + w) + x / d := by
    have i1 : (|zs| + |zm|) / L ≤ w + x := by
      rw [div_le_iff₀ hLp]; linarith
    have i2 : x ≤ x * (2 + 2 * C + w) / d := by
      rw [le_div_iff₀ hdp, hd]; linarith
    have i3 : 0 < 2 + 2 * C + w := by linarith
    have i4 : 0 < 1 + x / d := by have := div_nonneg hx0 hdp.le; linarith
    have i5 : 0 < 2 + (|zs| + |zm|) / L := by
      have := div_nonneg (add_nonneg (abs_nonneg zs) (abs_nonneg zm)) hLp.le; linarith
    have e : (2 + 2 * C + w) * (1 + x / d) = 2 + 2 * C + w + x * (2 + 2 * C + w) / d := by
      ring
    calc Real.log (2 + (|zs| + |zm|) / L)
        ≤ Real.log ((2 + 2 * C + w) * (1 + x / d)) :=
          Real.log_le_log i5 (by rw [e]; linarith)
      _ = Real.log (2 + 2 * C + w) + Real.log (1 + x / d) := Real.log_mul i3.ne' i4.ne'
      _ ≤ Real.log (2 + 2 * C + w) + x / d := by
          have := Real.log_le_sub_one_of_pos i4; linarith
  have hB0 : 0 ≤ Real.log (2 + 2 * C + w) := Real.log_nonneg (by linarith)
  have hT1n : (0 : ℝ) ≤ N + 1 + 2 * ((j + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨B, hB⟩ : ∃ B, B = C * L * (N + 1 + 2 * ((j + 1 : ℕ) : ℝ)
      + Real.log (2 + 2 * C + w)) := ⟨_, rfl⟩
  have hτ1 : h1 * |vs - (zm - zs) / h1| ≤ B + C / d * |zm| := by
    calc h1 * |vs - (zm - zs) / h1|
        ≤ h1 * (C * q h1 * (N + 1 + 2 * ((j + 1 : ℕ) : ℝ)
            + Real.log (2 + (|zs| + |zm|) / L))) := mul_le_mul_of_nonneg_left H1 h1p.le
      _ = C * L * (N + 1 + 2 * ((j + 1 : ℕ) : ℝ) + Real.log (2 + (|zs| + |zm|) / L)) := by
          rw [hLdef]; ring
      _ ≤ C * L * (N + 1 + 2 * ((j + 1 : ℕ) : ℝ) + (Real.log (2 + 2 * C + w) + x / d)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_pos hC hLp).le
      _ = B + C / d * |zm| := by rw [hB, hxL]; ring
  have hε0 : 0 ≤ C / d := div_nonneg hC.le hdp.le
  have hε1 : C / d ≤ 1 / 2 := by rw [div_le_iff₀ hdp]; linarith
  have hεW : C / d * W ≤ C * L := by
    rw [hwL]
    have : w / d ≤ 1 := by rw [div_le_iff₀ hdp]; linarith
    calc C / d * (L * w) = C * L * (w / d) := by ring
      _ ≤ C * L * 1 := mul_le_mul_of_nonneg_left this (mul_pos hC hLp).le
      _ = C * L := mul_one _
  have hBn : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_pos hC hLp).le (by linarith)
  have hX2 : |zm| ≤ (W + h1 * τ0 + B) * (1 + 2 * (C / d)) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * (C / d))
        (by linarith : 0 ≤ W + h1 * τ0 + B - |zm| + C / d * |zm|),
      mul_nonneg (mul_nonneg (abs_nonneg zm) hε0) (by linarith : (0 : ℝ) ≤ 1 - 2 * (C / d))]
  have hX3 : |zm| ≤ W + 2 * (C * L) + 2 * (h1 * τ0) + 2 * B := by
    have a1 : C / d * (h1 * τ0) ≤ 1 / 2 * (h1 * τ0) :=
      mul_le_mul_of_nonneg_right hε1 (mul_nonneg h1p.le hτ0n)
    have a2 : C / d * B ≤ 1 / 2 * B := mul_le_mul_of_nonneg_right hε1 hBn
    linarith
  -- Bounding the absorbed terms by the scale of the slope error of the left half.
  have hΛ1' : Real.log (2 + 2 * C + w)
      ≤ Real.log (1 + 1 / L) + Real.log (2 + 2 * C + 2 * W) := by
    rw [hw]; exact log_split hLp (by linarith) hW (by linarith)
  have hl2 : Real.log (2 + 2 * C + 2 * W) ≤ 1 + 2 * C + 2 * W := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 + 2 * C + 2 * W); linarith
  obtain ⟨S, hS⟩ : ∃ S, S = (N : ℝ) + 2 + 2 * ((j + 1 : ℕ) : ℝ) + Real.log (1 + 1 / L) :=
    ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  have inner : (N : ℝ) + 1 + 2 * ((j + 1 : ℕ) : ℝ) + Real.log (2 + 2 * C + w)
      ≤ S * (1 + 2 * C + 2 * W) := by
    linarith [mul_nonneg (by linarith : 0 ≤ S - 1) (by linarith : 0 ≤ 2 * C + 2 * W)]
  have hψ1S : C * h1 * ψ1 = C * L * S := by rw [hψ1', hS, hLdef]; ring
  have hB2 : B ≤ C * h1 * ψ1 * (1 + 2 * C + 2 * W) := by
    rw [hB, hψ1S, mul_assoc (C * L)]
    exact mul_le_mul_of_nonneg_left inner (mul_pos hC hLp).le
  have hCL : C * L ≤ C * h1 * ψ1 := by
    rw [hψ1S]; linarith [mul_nonneg (mul_pos hC hLp).le (by linarith : 0 ≤ S - 1)]
  have hp0 : 0 ≤ C * h1 * ψ0 := mul_nonneg (mul_nonneg hC.le h1p.le) hψ0n
  have hp1 : 0 ≤ C * h1 * ψ1 := by
    rw [hψ1S]; exact mul_nonneg (mul_pos hC hLp).le (by linarith)
  calc |zm| ≤ W + 2 * (C * h1 * ψ1) + 2 * (h1 * (C * (2 + 2 * W) * ψ0))
        + 2 * (C * h1 * ψ1 * (1 + 2 * C + 2 * W)) := by linarith
    _ = W + C * h1 * ψ0 * (4 + 4 * W) + C * h1 * ψ1 * (4 + 4 * C + 4 * W) := by ring
    _ ≤ W + h1 * (2 * C * (3 + 2 * C)) * (ψ0 + ψ1) * (W + 1) := by
        linarith [mul_nonneg hp0
            (by linarith [mul_nonneg hC.le hW] : (0 : ℝ) ≤ 2 * W + 2 + 4 * C * W + 4 * C),
          mul_nonneg hp1 (by linarith [mul_nonneg hC.le hW] : (0 : ℝ) ≤ 2 * W + 2 + 4 * C * W)]

/-- Dyadic induction: slope bounds of tail-threshold type on all dyadic cells bound the values
at all dyadic points, uniformly in the boundary values up to a given size, provided the scales
of the slope errors are summable over the generations. -/
private lemma zbound {q : ℝ → ℝ} (hq : ∀ r : ℝ, 0 < r → 0 < q r) {x y C M : ℝ} (hxy : x < y)
    (hC : 0 < C) (hM : 0 ≤ M) (N : ℕ)
    (hs : Summable fun j : ℕ => unit q N ((y - x) / 2 ^ j) j) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ z v : ℝ → ℝ, |z x| ≤ M → |z y| ≤ M →
      (∀ j i : ℕ, i < 2 ^ j →
        |v (dy x y j i) - (z (dy x y j (i + 1)) - z (dy x y j i)) / ((y - x) / 2 ^ j)|
          ≤ tb C q (N + 1 + 2 * j) ((y - x) / 2 ^ j) (z (dy x y j i))
            (z (dy x y j (i + 1)))) →
      ∀ j i : ℕ, i ≤ 2 ^ j → |z (dy x y j i)| ≤ Z := by
  set l := y - x
  have hlp : 0 < l := sub_pos.2 hxy
  have hpos : ∀ j : ℕ, 0 < l / 2 ^ j := fun j => div_pos hlp (by positivity)
  have hψn : ∀ j : ℕ, 0 ≤ unit q N (l / 2 ^ j) j := fun j =>
    (hq _ (hpos j)).le.trans (unit_ge (hpos j) (hq _ (hpos j)) N j).2
  have hK0 : 0 ≤ 2 * C * (3 + 2 * C) := mul_nonneg (mul_nonneg zero_le_two hC.le) (by linarith)
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun j => l * (2 * C * (3 + 2 * C))
      * (unit q N (l / 2 ^ j) j + unit q N (l / 2 ^ (j + 1)) (j + 1)) := ⟨_, rfl⟩
  have hen : ∀ j, 0 ≤ e j := fun j => by
    rw [he]; exact mul_nonneg (mul_nonneg hlp.le hK0) (add_nonneg (hψn j) (hψn (j + 1)))
  have hes : Summable e := by
    rw [he]; exact (hs.add ((summable_nat_add_iff 1).2 hs)).mul_left _
  refine ⟨(M + 1) * Real.exp (∑' k, e k), mul_nonneg (by linarith) (Real.exp_pos _).le,
    fun z v hzx hzy hcell => ?_⟩
  have key : ∀ j i : ℕ, i ≤ 2 ^ j →
      |z (dy x y j i)| + 1 ≤ (M + 1) * Real.exp (∑ k ∈ Finset.range j, e k) := by
    intro j
    induction j with
    | zero =>
      intro i hi
      have hi1 : i ≤ 1 := by simpa using hi
      simp only [Finset.range_zero, Finset.sum_empty, Real.exp_zero, mul_one]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [(dy_zero x y).1]; linarith
      · rw [(dy_zero x y).2]; linarith
    | succ j ih =>
      intro i hi
      have hS0 : 0 ≤ ∑ k ∈ Finset.range j, e k := Finset.sum_nonneg fun k _ => hen k
      have hE1 : 1 ≤ Real.exp (∑ k ∈ Finset.range j, e k) := Real.one_le_exp hS0
      have hA : 0 ≤ (M + 1) * Real.exp (∑ k ∈ Finset.range j, e k) :=
        mul_nonneg (by linarith) (Real.exp_pos _).le
      rw [Finset.sum_range_succ, Real.exp_add]
      have hej : e j + 1 ≤ Real.exp (e j) := Real.add_one_le_exp _
      have hexp := mul_le_mul_of_nonneg_left hej hA
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [dy_even]
        have hk : k ≤ 2 ^ j := by
          rw [pow_succ] at hi
          obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ j := ⟨_, rfl⟩
          rw [← hm] at hi ⊢; omega
        have := ih k hk
        nlinarith [hen j]
      · have hk : k < 2 ^ j := by
          rw [pow_succ] at hi
          obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ j := ⟨_, rfl⟩
          rw [← hm] at hi ⊢; omega
        have hk2 : 2 * k < 2 ^ (j + 1) := by
          rw [pow_succ]
          obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ j := ⟨_, rfl⟩
          rw [← hm] at hk ⊢; omega
        have hW : 0 ≤ (M + 1) * Real.exp (∑ k ∈ Finset.range j, e k) - 1 := by nlinarith
        have hzs := ih k hk.le
        have hzt := ih (k + 1) hk
        have H0 := hcell j k hk
        have H1 := hcell (j + 1) (2 * k) hk2
        rw [dy_even] at H1
        have he2 : l / 2 ^ j = 2 * (l / 2 ^ (j + 1)) := by rw [pow_succ]; ring
        have hm := midpoint hC (hpos (j + 1)) he2 (hq _ (hpos j)) (hq _ (hpos (j + 1))) hW
          (by linarith) (by linarith) N j H0 H1
        have hh : l / 2 ^ (j + 1) ≤ l := div_le_self hlp.le (one_le_pow₀ one_le_two)
        have hP : 0 ≤ (2 * C * (3 + 2 * C))
            * (unit q N (l / 2 ^ j) j + unit q N (l / 2 ^ (j + 1)) (j + 1))
            * ((M + 1) * Real.exp (∑ k ∈ Finset.range j, e k) - 1 + 1) :=
          mul_nonneg (mul_nonneg hK0 (add_nonneg (hψn j) (hψn (j + 1)))) (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hh hP
        have hej' : e j = l * (2 * C * (3 + 2 * C))
            * (unit q N (l / 2 ^ j) j + unit q N (l / 2 ^ (j + 1)) (j + 1)) := by rw [he]
        rw [hej'] at hexp ⊢
        linarith
  intro j i hi
  have h1 := key j i hi
  have hS : ∑ k ∈ Finset.range j, e k ≤ ∑' k, e k :=
    hes.sum_le_tsum (Finset.range j) (fun k _ => hen k)
  have h2 := Real.exp_le_exp.2 hS
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ M + 1)]

/-- Powers of dyadic lengths form a geometric sequence. -/
private lemma rpow_geom {l : ℝ} (hl : 0 < l) (γ : ℝ) (j : ℕ) :
    (l / 2 ^ j) ^ γ = l ^ γ * ((1 / 2 : ℝ) ^ γ) ^ j := by
  have e1 : ((2 : ℝ) ^ j)⁻¹ = (1 / 2 : ℝ) ^ j := by rw [one_div, inv_pow]
  rw [div_eq_mul_inv l ((2 : ℝ) ^ j), Real.mul_rpow hl.le (by positivity : (0 : ℝ) ≤ (2 ^ j)⁻¹),
    e1, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm (j : ℝ) γ,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- A Hölder bound on the real line stated with absolute values. -/
private lemma holder_of_dist {f : ℝ → ℝ} {s : Set ℝ} {C β : ℝ≥0}
    (h : ∀ u ∈ s, ∀ w ∈ s, |f u - f w| ≤ C * |u - w| ^ (β : ℝ)) : HolderOnWith C β f s := by
  intro u hu w hw
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) β.coe_nonneg, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h u hu w hw)

/-- A bounded function whose oscillation over distances `X / 2 ^ n` is at most a fixed multiple
of `(X / 2 ^ n) ^ β` is Hölder continuous of order `β`. -/
private lemma holder_of_modulus {f : ℝ → ℝ} {x y K B X : ℝ} {β : ℝ≥0} (hX : 0 < X)
    (hK0 : 0 ≤ K) (hK : ∀ u ∈ Icc x y, |f u| ≤ K) (hB : 0 ≤ B)
    (hmod : ∀ n : ℕ, ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, |s - t| ≤ X / 2 ^ n →
      |f s - f t| ≤ B * (X / 2 ^ n) ^ (β : ℝ)) :
    HolderOnWith (B * 2 ^ (β : ℝ) + 2 * K / X ^ (β : ℝ)).toNNReal β f (Icc x y) := by
  have hXβ : 0 < X ^ (β : ℝ) := Real.rpow_pos_of_pos hX _
  have hβ0 : (0 : ℝ) ≤ β := β.coe_nonneg
  have h2β : (0 : ℝ) ≤ 2 ^ (β : ℝ) := Real.rpow_nonneg zero_le_two _
  have hA0 : 0 ≤ 2 * K / X ^ (β : ℝ) := div_nonneg (by linarith) hXβ.le
  have hC0 : 0 ≤ B * 2 ^ (β : ℝ) + 2 * K / X ^ (β : ℝ) := add_nonneg (mul_nonneg hB h2β) hA0
  refine holder_of_dist fun s hs t ht => ?_
  rw [Real.coe_toNNReal _ hC0]
  obtain ⟨d, hd⟩ : ∃ d, d = |s - t| := ⟨_, rfl⟩
  rw [← hd]
  have hd0 : 0 ≤ d := by rw [hd]; exact abs_nonneg _
  have hdβ : 0 ≤ d ^ (β : ℝ) := Real.rpow_nonneg hd0 _
  have hA2 : 0 ≤ 2 * K / X ^ (β : ℝ) * d ^ (β : ℝ) := mul_nonneg hA0 hdβ
  have hB2 : 0 ≤ B * 2 ^ (β : ℝ) * d ^ (β : ℝ) := mul_nonneg (mul_nonneg hB h2β) hdβ
  rcases le_or_gt d X with hdX | hdX
  · rcases eq_or_lt_of_le hd0 with hd0' | hdp
    · -- Equal points.
      have hst : s - t = 0 := abs_eq_zero.1 (hd0'.trans hd).symm
      rw [show s = t by linarith, sub_self, abs_zero]
      exact mul_nonneg hC0 hdβ
    · -- Nearby points: compare with the dyadic distance just above.
      have h1 : 1 ≤ X / d := by rw [le_div_iff₀ hdp]; linarith
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      rw [le_div_iff₀ hdp] at hn1
      rw [div_lt_iff₀ hdp, pow_succ] at hn2
      have e1 : d ≤ X / 2 ^ n := by rw [le_div_iff₀ h2n]; linarith
      have e2 : X / 2 ^ n ≤ 2 * d := by rw [div_le_iff₀ h2n]; linarith
      have hm := hmod n s hs t ht (by rw [← hd]; exact e1)
      have hp : (X / 2 ^ n) ^ (β : ℝ) ≤ 2 ^ (β : ℝ) * d ^ (β : ℝ) := by
        rw [← Real.mul_rpow zero_le_two hd0]
        exact Real.rpow_le_rpow (div_pos hX h2n).le e2 hβ0
      have hm2 : B * (X / 2 ^ n) ^ (β : ℝ) ≤ B * (2 ^ (β : ℝ) * d ^ (β : ℝ)) :=
        mul_le_mul_of_nonneg_left hp hB
      linarith
  · -- Distant points: use the bound on the function.
    obtain ⟨h1, h2⟩ := abs_le.1 (hK s hs)
    obtain ⟨h3, h4⟩ := abs_le.1 (hK t ht)
    have hb : |f s - f t| ≤ 2 * K := abs_le.2 ⟨by linarith, by linarith⟩
    have hp : X ^ (β : ℝ) ≤ d ^ (β : ℝ) := Real.rpow_le_rpow hX.le hdX.le hβ0
    have h5 : 2 * K ≤ 2 * K / X ^ (β : ℝ) * d ^ (β : ℝ) :=
      calc 2 * K = 2 * K / X ^ (β : ℝ) * X ^ (β : ℝ) := (div_mul_cancel₀ _ hXβ.ne').symm
        _ ≤ 2 * K / X ^ (β : ℝ) * d ^ (β : ℝ) := mul_le_mul_of_nonneg_left hp hA0
    linarith

/-- Below unit scale, the scale of the slope error on an interval of length `h` inside a cell of
generation `j` is at most a constant multiple of `h ^ γ`, for every positive `γ` below the decay
exponent of the scale function. -/
private lemma unit_decay {q : ℝ → ℝ} (hq : ∀ r : ℝ, 0 < r → 0 < q r) {e c γ : ℝ} (hγ : 0 < γ)
    (hγe : γ < e) (hc : ∀ r : ℝ, 0 < r → r ≤ 1 → q r ≤ c * r ^ e) {l : ℝ} (hl : 0 < l)
    (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (j : ℕ) (h : ℝ), 0 < h → h ≤ l / 2 ^ j → h ≤ 1 →
      unit q N h j ≤ A * h ^ γ := by
  have he : 0 < e := hγ.trans hγe
  have hc0 : 0 ≤ c := by
    have h1 := hc 1 one_pos le_rfl
    rw [Real.one_rpow, mul_one] at h1
    exact (hq 1 one_pos).le.trans h1
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℝ, a0 = N + 2 + 3 * |Real.log l| := ⟨_, rfl⟩
  have ha00 : 0 ≤ a0 := by rw [ha0]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = e - γ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = γ / e := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos hγ he
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one he]; exact hγe
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 - κ := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  refine ⟨a0 * c + c * c + 4 * (c / δ) + c ^ κ / θ, ?_, fun j h hp hhl hh1 => ?_⟩
  · have := div_nonneg hc0 hδ0.le
    have := div_nonneg (Real.rpow_nonneg hc0 κ) hθ0.le
    have := mul_nonneg ha00 hc0
    have := mul_nonneg hc0 hc0
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q h := ⟨_, rfl⟩
  have hQp : 0 < Q := by rw [hQ]; exact hq h hp
  have hQc : Q ≤ c * h ^ e := by rw [hQ]; exact hc h hp hh1
  have hhγ : h ^ e ≤ h ^ γ := Real.rpow_le_rpow_of_exponent_ge hp hh1 hγe.le
  have hhe1 : h ^ e ≤ 1 := Real.rpow_le_one hp.le hh1 he.le
  have hQγ : Q ≤ c * h ^ γ := hQc.trans (mul_le_mul_of_nonneg_left hhγ hc0)
  have hQ1 : Q ≤ c := hQc.trans (mul_le_of_le_one_right hc0 hhe1)
  have hlogh : Real.log h ≤ 0 := Real.log_nonpos hp.le hh1
  -- The generation is controlled by the logarithm of the length.
  have hj2 : 2 * (j : ℝ) ≤ 3 * |Real.log l| + 3 * (-Real.log h) := by
    have e1 := Real.log_le_log hp hhl
    rw [Real.log_div hl.ne' (by positivity : (2 : ℝ) ^ j ≠ 0), Real.log_pow] at e1
    have h2 := Real.log_two_gt_d9
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have := le_abs_self (Real.log l)
    linarith [mul_le_mul_of_nonneg_left h2.le hj0]
  -- The logarithmic factor splits into the logarithms of the length and of the scale.
  have hL : 0 < h * Q := mul_pos hp hQp
  have hL1 : 0 < h * Q + 1 := by linarith
  have hlog1 : Real.log (1 + 1 / (h * Q)) ≤ h * Q - Real.log h - Real.log Q := by
    have e2 : 1 + 1 / (h * Q) = (h * Q + 1) / (h * Q) := by rw [add_div, div_self hL.ne']
    rw [e2, Real.log_div hL1.ne' hL.ne', Real.log_mul hp.ne' hQp.ne']
    have := Real.log_le_sub_one_of_pos hL1
    linarith
  -- Each logarithm is beaten by a small power.
  have hlh : -Real.log h ≤ h ^ (-δ) / δ := by
    have := Real.log_le_rpow_div (inv_nonneg.2 hp.le) hδ0
    rwa [Real.log_inv, Real.inv_rpow hp.le, ← Real.rpow_neg hp.le] at this
  have hlQ : -Real.log Q ≤ Q ^ (-θ) / θ := by
    have := Real.log_le_rpow_div (inv_nonneg.2 hQp.le) hθ0
    rwa [Real.log_inv, Real.inv_rpow hQp.le, ← Real.rpow_neg hQp.le] at this
  have hmix : h ^ e * h ^ (-δ) = h ^ γ := by
    rw [← Real.rpow_add hp]; congr 1; rw [hδ]; ring
  have hmixQ : Q * Q ^ (-θ) = Q ^ κ := by
    rw [show κ = 1 + -θ by rw [hθ]; ring, Real.rpow_add hQp, Real.rpow_one]
  have hT3 : Q * (-Real.log h) ≤ c / δ * h ^ γ := by
    calc Q * (-Real.log h) ≤ c * h ^ e * (h ^ (-δ) / δ) :=
          mul_le_mul hQc hlh (by linarith) (mul_nonneg hc0 (Real.rpow_nonneg hp.le _))
      _ = c / δ * (h ^ e * h ^ (-δ)) := by ring
      _ = c / δ * h ^ γ := by rw [hmix]
  have hQκ : Q ^ κ ≤ c ^ κ * h ^ γ := by
    calc Q ^ κ ≤ (c * h ^ e) ^ κ := Real.rpow_le_rpow hQp.le hQc hκ0.le
      _ = c ^ κ * (h ^ e) ^ κ := Real.mul_rpow hc0 (Real.rpow_nonneg hp.le _)
      _ = c ^ κ * h ^ γ := by
          rw [← Real.rpow_mul hp.le, hκ, mul_div_assoc', mul_div_cancel_left₀ γ he.ne']
  have hT4 : Q * (-Real.log Q) ≤ c ^ κ / θ * h ^ γ := by
    calc Q * (-Real.log Q) ≤ Q * (Q ^ (-θ) / θ) := mul_le_mul_of_nonneg_left hlQ hQp.le
      _ = Q ^ κ / θ := by rw [← hmixQ]; ring
      _ ≤ c ^ κ * h ^ γ / θ := div_le_div_of_nonneg_right hQκ hθ0.le
      _ = c ^ κ / θ * h ^ γ := by ring
  have hT2 : h * Q * Q ≤ c * (c * h ^ γ) := by
    have i1 : h * Q * Q ≤ Q * Q := by
      have := mul_le_mul_of_nonneg_right hh1 (mul_nonneg hQp.le hQp.le)
      linarith
    have i2 : Q * Q ≤ c * Q := mul_le_mul_of_nonneg_right hQ1 hQp.le
    have i3 : c * Q ≤ c * (c * h ^ γ) := mul_le_mul_of_nonneg_left hQγ hc0
    linarith
  have hinner : (N : ℝ) + 2 + 2 * j + Real.log (1 + 1 / (h * Q))
      ≤ a0 + h * Q + 4 * (-Real.log h) + (-Real.log Q) := by
    rw [ha0]; linarith
  unfold unit
  rw [← hQ]
  calc Q * ((N : ℝ) + 2 + 2 * j + Real.log (1 + 1 / (h * Q)))
      ≤ Q * (a0 + h * Q + 4 * (-Real.log h) + (-Real.log Q)) :=
        mul_le_mul_of_nonneg_left hinner hQp.le
    _ = a0 * Q + h * Q * Q + 4 * (Q * (-Real.log h)) + Q * (-Real.log Q) := by ring
    _ ≤ a0 * (c * h ^ γ) + c * (c * h ^ γ) + 4 * (c / δ * h ^ γ) + c ^ κ / θ * h ^ γ := by
        have := mul_le_mul_of_nonneg_left hQγ ha00
        linarith
    _ = (a0 * c + c * c + 4 * (c / δ) + c ^ κ / θ) * h ^ γ := by ring

/-- The scales of the slope errors are summable over the generations, and their tail sums decay
like a power of the cell length. -/
private lemma unit_tail {q : ℝ → ℝ} (hq : ∀ r : ℝ, 0 < r → 0 < q r) {e c γ : ℝ} (hγ : 0 < γ)
    (hγe : γ < e) (hc : ∀ r : ℝ, 0 < r → r ≤ 1 → q r ≤ c * r ^ e) {l : ℝ} (hl : 0 < l)
    (N : ℕ) : Summable (fun j : ℕ => unit q N (l / 2 ^ j) j) ∧ ∃ j0 : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      l / 2 ^ j0 ≤ 1 ∧ ∀ j : ℕ, j0 ≤ j →
        ∑' k : ℕ, unit q N (l / 2 ^ (j + k)) (j + k) ≤ A * (l / 2 ^ j) ^ γ := by
  obtain ⟨A, hA, hdec⟩ := unit_decay hq hγ hγe hc hl N
  have hpos : ∀ j : ℕ, 0 < l / 2 ^ j := fun j => div_pos hl (by positivity)
  have hψn : ∀ j : ℕ, 0 ≤ unit q N (l / 2 ^ j) j := fun j =>
    (hq _ (hpos j)).le.trans (unit_ge (hpos j) (hq _ (hpos j)) N j).2
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, l < 2 ^ j0 := pow_unbounded_of_one_lt l one_lt_two
  have hsmall : ∀ j : ℕ, j0 ≤ j → l / 2 ^ j ≤ 1 := fun j hj => by
    rw [div_le_one (by positivity : (0 : ℝ) < 2 ^ j)]
    exact hj0.le.trans (pow_le_pow_right₀ one_le_two hj)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 / 2 : ℝ) ^ γ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rw [hρ]; exact Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have hgeo := summable_geometric_of_lt_one hρ0 hρ1
  have hb : ∀ j : ℕ, j0 ≤ j → unit q N (l / 2 ^ j) j ≤ A * l ^ γ * ρ ^ j := fun j hj => by
    rw [mul_assoc, hρ, ← rpow_geom hl γ j]
    exact hdec j _ (hpos j) le_rfl (hsmall j hj)
  have hsum : Summable (fun j : ℕ => unit q N (l / 2 ^ j) j) := by
    refine Summable.of_norm_bounded_eventually_nat (hgeo.mul_left (A * l ^ γ)) ?_
    filter_upwards [eventually_ge_atTop j0] with j hj
    rw [Real.norm_eq_abs, abs_of_nonneg (hψn j)]
    exact hb j hj
  refine ⟨hsum, j0, A * (1 - ρ)⁻¹, mul_nonneg hA (inv_nonneg.2 (by linarith)),
    hsmall j0 le_rfl, fun j hj => ?_⟩
  have hs2 : Summable (fun k : ℕ => unit q N (l / 2 ^ (j + k)) (j + k)) :=
    ((summable_nat_add_iff j).2 hsum).congr fun k => by rw [Nat.add_comm k j]
  calc ∑' k : ℕ, unit q N (l / 2 ^ (j + k)) (j + k)
      ≤ ∑' k : ℕ, A * (l / 2 ^ j) ^ γ * ρ ^ k := by
        refine hs2.tsum_le_tsum (fun k => ?_) (hgeo.mul_left _)
        have e : A * l ^ γ * ρ ^ (j + k) = A * (l / 2 ^ j) ^ γ * ρ ^ k := by
          rw [rpow_geom hl γ j, ← hρ, pow_add]; ring
        exact (hb (j + k) (hj.trans (Nat.le_add_right j k))).trans e.le
    _ = A * (1 - ρ)⁻¹ * (l / 2 ^ j) ^ γ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]; ring

/-- A sequence converging to `a` and staying within errors tending to zero of `b` forces
`a = b`. -/
private lemma lim_eq {u ε : ℕ → ℝ} {a b : ℝ} (hu : Tendsto u atTop (𝓝 a))
    (hε : Tendsto ε atTop (𝓝 0)) (hb : ∀ᶠ j in atTop, |u j - b| ≤ ε j) : a = b := by
  have h1 : Tendsto (fun j => |u j - b|) atTop (𝓝 |a - b|) := (hu.sub_const b).abs
  have h2 : Tendsto (fun j => |u j - b|) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun j => abs_nonneg _) hb hε
  have h3 := abs_eq_zero.1 (tendsto_nhds_unique h1 h2)
  linarith

/-- Agreement at a rational point: if the path matches the profile at the dyadic points just to
the right of a rational point `r`, then the path inequalities on the intervals from `r` to these
points, together with the tail bounds there, force the path and its derivative to match the
profile at `r`. -/
private lemma agree {Ω : Type} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {ω : Ω} {q : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C) (hq : ∀ r : ℝ, 0 < r → 0 < q r) {x y r : ℚ} (hxr : x ≤ r) (hry : r < y)
    {N : ℕ} {A γ : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ)
    (hdec : ∀ (j : ℕ) (h : ℝ), 0 < h → h ≤ ((y : ℝ) - x) / 2 ^ j → h ≤ 1 →
      unit q N h j ≤ A * h ^ γ)
    (hN : ∀ j : ℕ, ∀ a c : ℝ, bigger (resid F G r (nxt x y r j) a c ω)
      ≤ tb C q (N + 1 + 2 * j) ((nxt x y r j : ℝ) - r) a c)
    {α v Z : ℝ} {zf vf : ℚ → ℝ}
    (hP : ∀ j : ℕ, PathIneq F G ω r (nxt x y r j) α (zf (nxt x y r j)) v (vf (nxt x y r j)))
    (hZ : ∀ j : ℕ, |zf (nxt x y r j)| ≤ Z) {p p' : ℝ → ℝ}
    (hp : ContinuousWithinAt p (Icc (x : ℝ) y) r)
    (hp' : ContinuousWithinAt p' (Icc (x : ℝ) y) r)
    (hpz : ∀ j : ℕ, p (nxt x y r j) = zf (nxt x y r j))
    (hpv : ∀ j : ℕ, p' (nxt x y r j) = vf (nxt x y r j)) :
    p r = α ∧ p' r = v := by
  have hxy : x < y := hxr.trans_lt hry
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℚ, t = nxt x y r := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (y : ℝ) - x := ⟨_, rfl⟩
  rw [← ht] at hN hP hZ hpz hpv
  rw [← hl] at hdec
  have hlp : 0 < l := by rw [hl]; exact sub_pos.2 (by exact_mod_cast hxy)
  have hpos : ∀ j : ℕ, 0 < l / 2 ^ j := fun j => div_pos hlp (by positivity)
  have hs : ∀ j : ℕ, r < t j ∧ ((t j : ℚ) : ℝ) - r ≤ l / 2 ^ j ∧ x ≤ t j ∧ t j ≤ y := by
    intro j
    obtain ⟨h1, h2, h3⟩ := nxt_spec hxr hry j
    have hm : x ≤ nxt x y r j ∧ nxt x y r j ≤ y := dyq_mem hxy h3
    rw [ht, hl]
    exact ⟨h1, h2, hm.1, hm.2⟩
  have hhp : ∀ j : ℕ, 0 < ((t j : ℚ) : ℝ) - r := fun j =>
    sub_pos.2 (by exact_mod_cast (hs j).1)
  have htI : ∀ j : ℕ, ((t j : ℚ) : ℝ) ∈ Icc (x : ℝ) y := fun j =>
    ⟨by exact_mod_cast (hs j).2.2.1, by exact_mod_cast (hs j).2.2.2⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = max |α| Z := ⟨_, rfl⟩
  have hαW : |α| ≤ W := by rw [hW]; exact le_max_left _ _
  have hZW : ∀ j : ℕ, |zf (t j)| ≤ W := fun j =>
    (hZ j).trans (by rw [hW]; exact le_max_right _ _)
  have hW0 : 0 ≤ W := (abs_nonneg α).trans hαW
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = C * (1 + Real.log (2 + 2 * W)) := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by
    rw [hK1]
    exact mul_nonneg hC.le (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + 2 * W)])
  -- The dyadic lengths and their powers tend to zero.
  have hg : Tendsto (fun j : ℕ => l / 2 ^ j) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul l
    rw [mul_zero] at this
    refine this.congr fun j => ?_
    rw [one_div, inv_pow, div_eq_mul_inv l]
  have hgγ : Tendsto (fun j : ℕ => (l / 2 ^ j) ^ γ) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) γ)
      (Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hγ)).const_mul (l ^ γ)
    rw [mul_zero] at this
    exact this.congr fun j => (rpow_geom hlp γ j).symm
  have hev : ∀ᶠ j in atTop, l / 2 ^ j ≤ 1 :=
    (hg.eventually (eventually_lt_nhds one_pos)).mono fun j hj => hj.le
  -- Below unit scale, both endpoint slopes are close to the secant slope.
  have hτ : ∀ j : ℕ, l / 2 ^ j ≤ 1 →
      |v - (zf (t j) - α) / (((t j : ℚ) : ℝ) - r)| ≤ K1 * A * (l / 2 ^ j) ^ γ ∧
      |vf (t j) - (zf (t j) - α) / (((t j : ℚ) : ℝ) - r)| ≤ K1 * A * (l / 2 ^ j) ^ γ := by
    intro j hj
    have hqj := hq _ (hhp j)
    obtain ⟨h1, h2⟩ := slope_of_path
      (Φ := fun w : ℝ × ℝ => tb C q (N + 1 + 2 * j) (((t j : ℚ) : ℝ) - r) w.1 w.2)
      (hP j) (tb_cont C _ (hhp j) hqj) (hN j)
    have h3 := tb_le hC.le (hhp j) hqj hW0 hαW (hZW j) N j
    rw [← hK1] at h3
    have h4 := hdec j _ (hhp j) (hs j).2.1 ((hs j).2.1.trans hj)
    have h5 : (((t j : ℚ) : ℝ) - r) ^ γ ≤ (l / 2 ^ j) ^ γ :=
      Real.rpow_le_rpow (hhp j).le (hs j).2.1 hγ.le
    have h6 : tb C q (N + 1 + 2 * j) (((t j : ℚ) : ℝ) - r) α (zf (t j))
        ≤ K1 * A * (l / 2 ^ j) ^ γ :=
      calc _ ≤ K1 * unit q N (((t j : ℚ) : ℝ) - r) j := h3
        _ ≤ K1 * (A * (l / 2 ^ j) ^ γ) :=
          mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hA)) hK10
        _ = K1 * A * (l / 2 ^ j) ^ γ := by ring
    exact ⟨h1.trans h6, h2.trans h6⟩
  -- The dyadic points converge to `r` inside the interval.
  have htr : Tendsto (fun j => ((t j : ℚ) : ℝ)) atTop (𝓝[Icc (x : ℝ) y] (r : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall htI⟩
    have hup := hg.const_add (r : ℝ)
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun j => ?_) (fun j => ?_)
    · show (r : ℝ) ≤ t j
      exact_mod_cast (hs j).1.le
    · show ((t j : ℚ) : ℝ) ≤ r + l / 2 ^ j
      linarith [(hs j).2.1]
  have hp'l : Tendsto (fun j => vf (t j)) atTop (𝓝 (p' r)) :=
    (hp'.tendsto.comp htr).congr fun j => hpv j
  have hpl : Tendsto (fun j => zf (t j)) atTop (𝓝 (p r)) :=
    (hp.tendsto.comp htr).congr fun j => hpz j
  refine ⟨lim_eq hpl (ε := fun j => l / 2 ^ j * (|v| + K1 * A * (l / 2 ^ j) ^ γ)) ?_ ?_,
    lim_eq hp'l (ε := fun j => 2 * (K1 * A * (l / 2 ^ j) ^ γ)) ?_ ?_⟩
  · have := hg.mul ((hgγ.const_mul (K1 * A)).const_add |v|)
    simp only [mul_zero, add_zero, zero_mul] at this
    exact this
  · filter_upwards [hev] with j hj
    show |zf (t j) - α| ≤ l / 2 ^ j * (|v| + K1 * A * (l / 2 ^ j) ^ γ)
    obtain ⟨h1, -⟩ := hτ j hj
    have hne := (hhp j).ne'
    have e : zf (t j) - α
        = (((t j : ℚ) : ℝ) - r) * ((zf (t j) - α) / (((t j : ℚ) : ℝ) - r)) := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hne]
    have hS : |(zf (t j) - α) / (((t j : ℚ) : ℝ) - r)| ≤ |v| + K1 * A * (l / 2 ^ j) ^ γ := by
      obtain ⟨a1, a2⟩ := abs_le.1 h1
      exact abs_le.2 ⟨by linarith [neg_abs_le v], by linarith [le_abs_self v]⟩
    rw [e, abs_mul, abs_of_pos (hhp j)]
    exact mul_le_mul (hs j).2.1 hS (abs_nonneg _) (hpos j).le
  · have := (hgγ.const_mul (K1 * A)).const_mul 2
    simp only [mul_zero] at this
    exact this
  · filter_upwards [hev] with j hj
    show |vf (t j) - v| ≤ 2 * (K1 * A * (l / 2 ^ j) ^ γ)
    obtain ⟨h1, h2⟩ := hτ j hj
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The deterministic core: for a fixed sample and a fixed rational interval, the bounds on
the dyadic cells and on the intervals from rational points to dyadic points give the paths. -/
private lemma paths_xy {Ω : Type} (hD : DyadicStmt) {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ}
    {R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {q : ℝ → ℝ} {C : ℝ} {ω : Ω}
    (hq : ∀ r : ℝ, 0 < r → 0 < q r)
    (hqs : ∃ e C : ℝ, 0 < e ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → q r ≤ C * r ^ e)
    (hC : 0 < C) {x y : ℚ} (hxy : x < y)
    (hpath : ∀ a c : ℚ, ∀ s t : ℚ, x ≤ s → s < t → t ≤ y →
      PathIneq F G ω s t (cutIn R x y a c s ω) (cutIn R x y a c t ω)
        (cutVal F G R x y a c s ω) (cutVal F G R x y a c t ω))
    (hcell : ∃ N : ℕ, ∀ j i : ℕ, i < 2 ^ j → ∀ a c : ℝ,
      bigger (resid F G (dyq x y j i) (dyq x y j (i + 1)) a c ω)
        ≤ tb C q (N + 1 + 2 * j) ((dyq x y j (i + 1) : ℝ) - dyq x y j i) a c)
    (hrat : ∀ r : ℚ, x ≤ r → r < y → ∃ N : ℕ, ∀ j : ℕ, ∀ a c : ℝ,
      bigger (resid F G r (nxt x y r j) a c ω)
        ≤ tb C q (N + 1 + 2 * j) ((nxt x y r j : ℝ) - r) a c) (M : ℝ) :
    ∃ (p p' : ℚ → ℚ → ℝ → ℝ) (K : ℝ),
      (∀ a c : ℚ, |(a : ℝ)| ≤ M → |(c : ℝ)| ≤ M →
        IsPath F G ω x y a c (p a c) (p' a c) ∧ ∀ u ∈ Icc (x : ℝ) y, |p' a c u| ≤ K) ∧
      ∀ β e : ℝ≥0, β < e → (∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → q r ≤ C * r ^ (e : ℝ)) →
        ∃ C : ℝ≥0, ∀ a c : ℚ, |(a : ℝ)| ≤ M → |(c : ℝ)| ≤ M →
          HolderOnWith C β (p' a c) (Icc (x : ℝ) y) := by
  obtain ⟨N0, hN0⟩ := hcell
  obtain ⟨e0, c0, he0, hc0⟩ := hqs
  have hxy' : (x : ℝ) < y := by exact_mod_cast hxy
  have hlp : 0 < (y : ℝ) - x := sub_pos.2 hxy'
  have hpos : ∀ j : ℕ, 0 < ((y : ℝ) - x) / 2 ^ j := fun j => div_pos hlp (by positivity)
  have hsum := (unit_tail hq (half_pos he0) (by linarith) hc0 hlp N0).1
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 0 := ⟨_, rfl⟩
  have hM'0 : 0 ≤ M' := by rw [hM']; exact le_max_right _ _
  have hMM' : M ≤ M' := by rw [hM']; exact le_max_left _ _
  obtain ⟨Z, hZ0, hZ⟩ := zbound hq hxy' hC hM'0 N0 hsum
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = C * (1 + Real.log (2 + 2 * Z)) := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by
    rw [hK1]
    exact mul_nonneg hC.le (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + 2 * Z)])
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℝ, η = fun j => K1 * unit q N0 (((y : ℝ) - x) / 2 ^ j) j :=
    ⟨_, rfl⟩
  have hψn : ∀ j : ℕ, 0 ≤ unit q N0 (((y : ℝ) - x) / 2 ^ j) j := fun j =>
    (hq _ (hpos j)).le.trans (unit_ge (hpos j) (hq _ (hpos j)) N0 j).2
  have hηj : ∀ j : ℕ, η j = K1 * unit q N0 (((y : ℝ) - x) / 2 ^ j) j := fun j => by rw [hη]
  have hηn : ∀ j : ℕ, 0 ≤ η j := fun j => by rw [hηj]; exact mul_nonneg hK10 (hψn j)
  have hηs : Summable η := by rw [hη]; exact hsum.mul_left K1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * M' / ((y : ℝ) - x) + η 0 + 8 * ∑' k, η k := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    have := div_nonneg (by linarith : (0 : ℝ) ≤ 2 * M') hlp.le
    have := hηn 0
    have : 0 ≤ ∑' k, η k := tsum_nonneg hηn
    linarith
  have hd00 : dyq x y 0 0 = x := by simp [dyq]
  have hd01 : dyq x y 0 1 = y := by simp [dyq]
  -- For each pair of bounded boundary values, build the path from the dyadic statement.
  have main : ∀ a c : ℚ, ∃ p p' : ℝ → ℝ, |(a : ℝ)| ≤ M → |(c : ℝ)| ≤ M →
      IsPath F G ω x y a c p p' ∧ (∀ u ∈ Icc (x : ℝ) y, |p' u| ≤ K) ∧
      ∀ j : ℕ, ∀ s ∈ Icc (x : ℝ) y, ∀ t ∈ Icc (x : ℝ) y, |s - t| ≤ ((y : ℝ) - x) / 2 ^ j →
        |p' s - p' t| ≤ 8 * ∑' k, η (j + k) := by
    intro a c
    by_cases hb : |(a : ℝ)| ≤ M ∧ |(c : ℝ)| ≤ M
    swap
    · exact ⟨fun _ => 0, fun _ => 0, fun ha hc => absurd ⟨ha, hc⟩ hb⟩
    obtain ⟨ha, hc⟩ := hb
    obtain ⟨zf, hzf⟩ : ∃ zf : ℚ → ℝ, zf = fun w => cutIn R x y a c w ω := ⟨_, rfl⟩
    obtain ⟨vf, hvf⟩ : ∃ vf : ℚ → ℝ, vf = fun w => cutVal F G R x y a c w ω := ⟨_, rfl⟩
    have hP : ∀ s t : ℚ, x ≤ s → s < t → t ≤ y →
        PathIneq F G ω s t (zf s) (zf t) (vf s) (vf t) := by
      intro s t h1 h2 h3
      rw [hzf, hvf]
      exact hpath a c s t h1 h2 h3
    have hzx : zf x = a := by rw [hzf]; simp [cutIn]
    have hzy : zf y = c := by rw [hzf]; simp [cutIn, not_le.2 hxy]
    have hvx : vf x = -F x y a c ω := by rw [hvf]; simp [cutVal]
    have hvy : vf y = G x y a c ω := by rw [hvf]; simp [cutVal, not_le.2 hxy]
    -- The slope bounds on the dyadic cells.
    have hcellv : ∀ j i : ℕ, i < 2 ^ j →
        |vf (dyq x y j i) - (zf (dyq x y j (i + 1)) - zf (dyq x y j i)) / (((y : ℝ) - x) / 2 ^ j)|
          ≤ tb C q (N0 + 1 + 2 * j) (((y : ℝ) - x) / 2 ^ j) (zf (dyq x y j i))
            (zf (dyq x y j (i + 1))) ∧
        |vf (dyq x y j (i + 1))
            - (zf (dyq x y j (i + 1)) - zf (dyq x y j i)) / (((y : ℝ) - x) / 2 ^ j)|
          ≤ tb C q (N0 + 1 + 2 * j) (((y : ℝ) - x) / 2 ^ j) (zf (dyq x y j i))
            (zf (dyq x y j (i + 1))) := by
      intro j i hi
      have hm1 := dyq_mem hxy hi.le
      have hm2 := dyq_mem hxy (Nat.succ_le_of_lt hi)
      have hh : 0 < ((dyq x y j (i + 1) : ℚ) : ℝ) - dyq x y j i := by
        rw [dyq_sub]; exact hpos j
      have h := slope_of_path
        (Φ := fun w : ℝ × ℝ =>
          tb C q (N0 + 1 + 2 * j) (((dyq x y j (i + 1) : ℚ) : ℝ) - dyq x y j i) w.1 w.2)
        (hP _ _ hm1.1 (dyq_lt hxy j i) hm2.2) (tb_cont C _ hh (hq _ hh)) (hN0 j i hi)
      rw [dyq_sub] at h
      exact h
    have hz_dy : ∀ j i : ℕ, extQ zf (dy (x : ℝ) y j i) = zf (dyq x y j i) := fun j i => by
      rw [← dyq_cast, extQ_cast]
    have hv_dy : ∀ j i : ℕ, extQ vf (dy (x : ℝ) y j i) = vf (dyq x y j i) := fun j i => by
      rw [← dyq_cast, extQ_cast]
    -- The values at the dyadic points are bounded.
    have hax : |extQ zf (x : ℝ)| ≤ M' := by rw [extQ_cast, hzx]; exact ha.trans hMM'
    have hcy : |extQ zf (y : ℝ)| ≤ M' := by rw [extQ_cast, hzy]; exact hc.trans hMM'
    have hzb := hZ (extQ zf) (extQ vf) hax hcy (fun j i hi => by
      simp only [hz_dy, hv_dy]; exact (hcellv j i hi).1)
    have hZ' : ∀ j i : ℕ, i ≤ 2 ^ j → |zf (dyq x y j i)| ≤ Z := fun j i hi => by
      rw [← hz_dy]; exact hzb j i hi
    have hcellη : ∀ j i : ℕ, i < 2 ^ j →
        |vf (dyq x y j i) - (zf (dyq x y j (i + 1)) - zf (dyq x y j i)) / (((y : ℝ) - x) / 2 ^ j)|
          ≤ η j ∧
        |vf (dyq x y j (i + 1))
            - (zf (dyq x y j (i + 1)) - zf (dyq x y j i)) / (((y : ℝ) - x) / 2 ^ j)|
          ≤ η j := by
      intro j i hi
      have h3 := tb_le hC.le (hpos j) (hq _ (hpos j)) hZ0 (hZ' j i hi.le)
        (hZ' j (i + 1) (Nat.succ_le_of_lt hi)) N0 j
      rw [← hK1] at h3
      obtain ⟨h1, h2⟩ := hcellv j i hi
      rw [hηj]
      exact ⟨h1.trans h3, h2.trans h3⟩
    -- The dyadic interpolation statement gives the path.
    obtain ⟨p, p', hderiv, hcont, hagr, hmod⟩ := hD (x : ℝ) y hxy' (extQ zf) (extQ vf) η hηn hηs
      (fun j i hi => by simp only [hz_dy, hv_dy]; exact hcellη j i hi)
    have hpq : ∀ j i : ℕ, i ≤ 2 ^ j →
        p (dyq x y j i) = zf (dyq x y j i) ∧ p' (dyq x y j i) = vf (dyq x y j i) := by
      intro j i hi
      rw [dyq_cast, ← hz_dy, ← hv_dy]
      exact hagr j i hi
    -- The path agrees with the profile at every rational point of the interval.
    have hag : ∀ r : ℚ, x ≤ r → r ≤ y → p r = zf r ∧ p' r = vf r := by
      intro r hxr hry
      rcases eq_or_lt_of_le hry with hr | hr
      · rw [hr, ← hd01]
        exact hpq 0 1 (by norm_num)
      · obtain ⟨N, hN⟩ := hrat r hxr hr
        obtain ⟨A, hA, hdec⟩ := unit_decay hq (half_pos he0) (by linarith) hc0 hlp N
        have hrI : (r : ℝ) ∈ Icc (x : ℝ) y := ⟨by exact_mod_cast hxr, by exact_mod_cast hry⟩
        exact agree hC hq hxr hr hA (half_pos he0) hdec hN
          (fun j => hP r (nxt x y r j) hxr (nxt_spec hxr hr j).1
            (dyq_mem hxy (nxt_spec hxr hr j).2.2).2)
          (fun j => hZ' j _ (nxt_spec hxr hr j).2.2)
          (hderiv r hrI).continuousWithinAt (hcont r hrI)
          (fun j => (hpq j _ (nxt_spec hxr hr j).2.2).1)
          (fun j => (hpq j _ (nxt_spec hxr hr j).2.2).2)
    have hx0 := hag x le_rfl hxy.le
    have hy0 := hag y hxy.le le_rfl
    have hst : ∀ s t : ℚ, x ≤ s → s < t → t ≤ y →
        p s = zf s ∧ p' s = vf s ∧ p t = zf t ∧ p' t = vf t := by
      intro s t h1 h2 h3
      obtain ⟨e1, e2⟩ := hag s h1 (h2.le.trans h3)
      obtain ⟨e3, e4⟩ := hag t (h1.trans h2.le) h3
      exact ⟨e1, e2, e3, e4⟩
    have hpath' : IsPath F G ω x y a c p p' :=
      { deriv := hderiv
        cont := hcont
        left := hx0.1.trans hzx
        right := hy0.1.trans hzy
        derivLeft := hx0.2.trans hvx
        derivRight := hy0.2.trans hvy
        lowF := fun s t h1 h2 h3 => by
          obtain ⟨e1, e2, e3, -⟩ := hst s t h1 h2 h3
          rw [e1, e2, e3]
          exact (hP s t h1 h2 h3).lowF
        highF := fun s t h1 h2 h3 => by
          obtain ⟨e1, e2, e3, -⟩ := hst s t h1 h2 h3
          rw [e1, e2, e3]
          exact (hP s t h1 h2 h3).highF
        lowG := fun s t h1 h2 h3 => by
          obtain ⟨e1, -, e3, e4⟩ := hst s t h1 h2 h3
          rw [e1, e3, e4]
          exact (hP s t h1 h2 h3).lowG
        highG := fun s t h1 h2 h3 => by
          obtain ⟨e1, -, e3, e4⟩ := hst s t h1 h2 h3
          rw [e1, e3, e4]
          exact (hP s t h1 h2 h3).highG }
    -- The derivative is bounded by its value at the left end plus its oscillation.
    have hK' : ∀ u ∈ Icc (x : ℝ) y, |p' u| ≤ K := by
      intro u hu
      have hxI : (x : ℝ) ∈ Icc (x : ℝ) y := ⟨le_rfl, hxy'.le⟩
      have h1 := hmod 0 u hu x hxI (by
        rw [pow_zero, div_one, abs_le]
        constructor <;> linarith [hu.1, hu.2])
      simp only [zero_add] at h1
      have h2 := (hcellη 0 0 (by norm_num)).1
      rw [zero_add, hd00, hd01, pow_zero, div_one, hzx, hzy, ← hx0.2] at h2
      have h3 : |((c : ℝ) - a) / ((y : ℝ) - x)| ≤ 2 * M' / ((y : ℝ) - x) := by
        rw [abs_div, abs_of_pos hlp]
        refine div_le_div_of_nonneg_right ?_ hlp.le
        obtain ⟨a1, a2⟩ := abs_le.1 (ha.trans hMM')
        obtain ⟨c1, c2⟩ := abs_le.1 (hc.trans hMM')
        exact abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨b1, b2⟩ := abs_le.1 h1
      obtain ⟨b3, b4⟩ := abs_le.1 h2
      obtain ⟨b5, b6⟩ := abs_le.1 h3
      rw [hK]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨p, p', fun _ _ => ⟨hpath', hK', hmod⟩⟩
  choose pf pf' hpp using main
  refine ⟨pf, pf', K, fun a c ha hc => ⟨(hpp a c ha hc).1, (hpp a c ha hc).2.1⟩, ?_⟩
  -- Hölder continuity of every order below the decay exponent.
  rintro β e hβe ⟨C', hC'⟩
  have hβe' : (β : ℝ) < e := NNReal.coe_lt_coe.2 hβe
  have hβ0 : (0 : ℝ) ≤ β := β.coe_nonneg
  have hγ0 : (0 : ℝ) < ((β : ℝ) + e) / 2 := by linarith
  have hγe : ((β : ℝ) + e) / 2 < e := by linarith
  have hβγ : (β : ℝ) ≤ ((β : ℝ) + e) / 2 := by linarith
  obtain ⟨-, j0, A, hA, hj0, htail⟩ := unit_tail hq hγ0 hγe hC' hlp N0
  have hsmall : ∀ j : ℕ, j0 ≤ j → ((y : ℝ) - x) / 2 ^ j ≤ 1 := fun j hj =>
    (div_le_div_of_nonneg_left hlp.le (by positivity) (pow_le_pow_right₀ one_le_two hj)).trans
      hj0
  have hmodβ : ∀ j : ℕ, j0 ≤ j →
      8 * ∑' k, η (j + k) ≤ 8 * (K1 * A) * (((y : ℝ) - x) / 2 ^ j) ^ (β : ℝ) := by
    intro j hj
    have h1 : ∑' k, η (j + k)
        = K1 * ∑' k, unit q N0 (((y : ℝ) - x) / 2 ^ (j + k)) (j + k) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k => hηj (j + k)
    have h3 : (((y : ℝ) - x) / 2 ^ j) ^ (((β : ℝ) + e) / 2)
        ≤ (((y : ℝ) - x) / 2 ^ j) ^ (β : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (hpos j) (hsmall j hj) hβγ
    have h4 := mul_le_mul_of_nonneg_left ((htail j hj).trans (mul_le_mul_of_nonneg_left h3 hA))
      hK10
    rw [h1]
    linarith
  refine ⟨(8 * (K1 * A) * 2 ^ (β : ℝ) + 2 * K / (((y : ℝ) - x) / 2 ^ j0) ^ (β : ℝ)).toNNReal,
    fun a c ha hc => ?_⟩
  refine holder_of_modulus (hpos j0) hK0 (hpp a c ha hc).2.1
    (mul_nonneg (by norm_num) (mul_nonneg hK10 hA)) fun n s hs t ht hst => ?_
  rw [div_div, ← pow_add] at hst ⊢
  exact ((hpp a c ha hc).2.2 (j0 + n) s hs t ht hst).trans (hmodβ _ (Nat.le_add_right j0 n))

/-- The rational paths exist almost surely. -/
theorem RatPathsPiece_holds : RatPathsPiece := by
  intro hD Ω _ P _ F G R q _ hbase hT hpath
  obtain ⟨C, hC, hTC⟩ := hT
  have hT0 : ∀ x y : ℚ, x < y → ∀ t : ℝ, 1 ≤ t →
      P {ω | ∃ a c : ℝ, tb C q t ((y : ℝ) - x) a c < bigger (resid F G x y a c ω)}
        ≤ ENNReal.ofReal (C * Real.exp (-t)) := by
    intro x y hxy t ht
    simpa only [tb, sub_zero] using hTC x y hxy 0 0 t ht
  have hcell : ∀ᵐ ω ∂P, ∀ x y : ℚ, x < y → ∃ N : ℕ, ∀ j i : ℕ, i < 2 ^ j → ∀ a c : ℝ,
      bigger (resid F G (dyq x y j i) (dyq x y j (i + 1)) a c ω)
        ≤ tb C q (N + 1 + 2 * j) ((dyq x y j (i + 1) : ℝ) - dyq x y j i) a c := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
      eventually_imp_distrib_left.2 fun hxy => ?_
    exact tail_family hC.le hT0 (fun j i => (dyq x y j i, dyq x y j (i + 1)))
      fun j i => dyq_lt hxy j i
  have hrat : ∀ᵐ ω ∂P, ∀ x y r : ℚ, x ≤ r → r < y → ∃ N : ℕ, ∀ j : ℕ, ∀ a c : ℝ,
      bigger (resid F G r (nxt x y r j) a c ω)
        ≤ tb C q (N + 1 + 2 * j) ((nxt x y r j : ℝ) - r) a c := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun r =>
      eventually_imp_distrib_left.2 fun hxr => eventually_imp_distrib_left.2 fun hry => ?_
    filter_upwards [tail_family hC.le hT0 (fun j _ => (r, nxt x y r j))
      fun j _ => (nxt_spec hxr hry j).1] with ω ⟨N, hN⟩
    exact ⟨N, fun j => hN j 0 (by positivity)⟩
  filter_upwards [hpath, hcell, hrat] with ω hω h1 h2 x y hxy M
  exact paths_xy hD hbase.q_pos hbase.q_small hC hxy (fun a c => hω x y a c hxy)
    (h1 x y hxy) (h2 x y) M

end ArwHyper.Paths
