import Hyperuniformity.ProjSteps
import Hyperuniformity.RevPast

/-!
# Step e of the bound on the damped rewards

`(I - P) D (x) = s_x ⟨ℓ_x, q_x μ⟩` (l.601-610). With `f(y) = ∑_j q_j y_j`, conservation writes the
left side as `⟨f, (A_x - B_x) μ⟩`, where `A_x` adds a particle at `x` and `B_x` sends one on a jump
from `x`. The identity `(A - B)(I - Q) = 0` moves `μ` to `q_x μ`, which lives on vacancies, and on a
vacancy `A_x` fills `x` with probability `s_x` and is `B_x` otherwise.
-/

open MeasureTheory
open scoped ENNReal NNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys)

/-- `f(y) = ∑_j q_j y_j`. -/
private noncomputable def bitReward (v : ∀ k, S.A k → ℝ≥0) (y : S.V → Bool) : ℝ :=
  ∑ j, S.walkReward v j * Sys.num (y j)

/-- A particle added at `x` to the bits `y`, ending in the bits `z`. -/
private noncomputable def addKer (x : S.V) (y z : S.V → Bool) : ℝ :=
  stab (S.aug fun _ _ => 1) S.onV (S.ind z) (addParticle (S.liftC (ofPattern y)) (some x))

/-- A particle sent on a jump from `x` into the bits `y`, ending in the bits `z`. -/
private noncomputable def sendKer (x : S.V) (y z : S.V → Bool) : ℝ :=
  sendOut (S.aug fun _ _ => 1) (some x) (stab (S.aug fun _ _ => 1) S.onV (S.ind z))
    (S.liftC (ofPattern y))

private noncomputable def addVal (v : ∀ k, S.A k → ℝ≥0) (x : S.V) (y : S.V → Bool) : ℝ :=
  ∑ z, S.addKer x y z * S.bitReward v z

private noncomputable def sendVal (v : ∀ k, S.A k → ℝ≥0) (x : S.V) (y : S.V → Bool) : ℝ :=
  ∑ z, S.sendKer x y z * S.bitReward v z

private lemma liftC_start (y : S.V → Bool) (k : S.V) :
    S.liftC (S.start y (S.unit k)) = addParticle (S.liftC (ofPattern y)) (some k) := by
  funext i
  cases i with
  | none => simp [liftC, addParticle]
  | some j =>
    by_cases h : j = k
    · subst h
      cases hy : y j <;> simp [liftC, addParticle, start, Sys.unit, ofPattern, arrive, hy]
    · simp [liftC, addParticle, start, Sys.unit, ofPattern, h]

/-- The law of the bits after one particle, given the bits before it. -/
private lemma law_inter_final (hReal : LabelledRealizes) (hWeight : WeightFacts) (k : S.V)
    (y z : S.V → Bool) :
    S.law.real (S.finalBits (S.unit k) ⁻¹' {z} ∩ {ω | bits0 ω = y})
      = S.law.real {ω | bits0 ω = y} * S.addKer k y z := by
  have h1 : ∀ (i : S.V) (a : S.A i), (1 : ℝ≥0∞) ≤ 1 := fun _ _ => le_rfl
  have h := hReal S (fun _ _ => 1) h1 y z (S.unit k)
  simp only [one_pow, Finset.prod_const_one, setLIntegral_one] at h
  have e : S.finalBits (S.unit k) ⁻¹' {z} ∩ {ω | bits0 ω = y}
      = {ω | bits0 ω = y ∧ S.finalBits (S.unit k) ω = z} := by
    ext ω
    exact and_comm
  have h0 : 0 ≤ S.addKer k y z := by
    refine stab_nonneg (hWeight.1 S _ h1) (fun ζ _ => ?_) _
    unfold ind
    split_ifs <;> norm_num
  rw [e, measureReal_def, h, hWeight.2.1 S _ h1, liftC_start, ENNReal.toReal_mul,
    ← measureReal_def]
  exact congrArg _ (ENNReal.toReal_ofReal h0)

/-- Conservation: `F_k(y) = q_k + f(y) - ⟨f, A_k δ_y⟩` where the law charges `y`. -/
private lemma freshReward_eq (hShared : SharedUsed) (hRest : RestUsed)
    (hReal : LabelledRealizes) (hWeight : WeightFacts) (v : ∀ k, S.A k → ℝ≥0) (k : S.V)
    (y : S.V → Bool) (hy : 0 < S.law.real {ω | bits0 ω = y}) :
    S.freshReward v k y ≠ ⊤ ∧
      (S.freshReward v k y).toReal = S.walkReward v k + S.bitReward v y - S.addVal v k y := by
  have := S.law_prob
  obtain ⟨hint, -, heq⟩ := integral_addReward_fixed hShared hRest S v k y
  have htop : ∀ ω, S.addReward v k ω ≠ ⊤ := fun ω =>
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun a _ =>
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)
  have h1 : S.law {ω | bits0 ω = y} * S.freshReward v k y
      = ENNReal.ofReal (∫ ω in {ω | bits0 ω = y}, (S.addReward v k ω).toReal ∂S.law) := by
    rw [← S.setLIntegral_addReward hShared hRest,
      ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun ω => (ENNReal.ofReal_toReal (htop ω)).symm
  have hπ : S.law {ω | bits0 ω = y} ≠ 0 := fun h => by
    rw [measureReal_def, h, ENNReal.toReal_zero] at hy
    exact lt_irrefl _ hy
  have hF : S.freshReward v k y ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top hπ] at h1
    exact ENNReal.ofReal_ne_top h1.symm
  refine ⟨hF, mul_left_cancel₀ hy.ne' ?_⟩
  have h2 : ∫ ω in {ω | bits0 ω = y}, S.bitReward v (S.finalBits (S.unit k) ω) ∂S.law
      = S.law.real {ω | bits0 ω = y} * S.addVal v k y := by
    have hm := S.measurable_finalBits (S.unit k)
    rw [← integral_map hm.aemeasurable (Measurable.of_discrete.aestronglyMeasurable),
      integral_fintype (Integrable.of_finite), addVal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_measureReal_apply hm (measurableSet_singleton z),
      measureReal_restrict_apply (hm (measurableSet_singleton z)),
      S.law_inter_final hReal hWeight, smul_eq_mul, mul_assoc]
  have h3 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_ofReal
    (integral_nonneg fun _ => ENNReal.toReal_nonneg), heq] at h3
  change _ = (S.walkReward v k + S.bitReward v y) * _
    - ∫ ω in {ω | bits0 ω = y}, S.bitReward v (S.finalBits (S.unit k) ω) ∂S.law at h3
  rw [h3, h2]
  ring

private lemma row_sum (x : S.V) (z : S.V → Bool) (y : S.V → Bool) :
    S.sendKer x y z = ∑ k, S.net.P x k * S.addKer k y z
      + (1 - ∑ k, S.net.P x k) * (if y = z then 1 else 0) := by
  have hP : ∀ k, S.wP (fun _ _ => 1) x k = S.net.P x k := fun k => by
    simp only [wP, Net.P, Matrix.of_apply, mul_one]
  have hrow : ∑ k, S.net.P x k + S.wSink (fun _ _ => 1) x = 1 := by
    simp only [Net.P, wSink, Matrix.of_apply, mul_one]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    have e : ∀ a, (∑ k, if S.net.head x a = some k then (S.net.p x a).toReal else 0)
        + (if S.net.head x a = none then (S.net.p x a).toReal else 0) = (S.net.p x a).toReal := by
      intro a
      cases S.net.head x a <;> simp
    rw [Finset.sum_congr rfl fun a _ => e a,
      ← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top (S.net.p x) a,
      ← tsum_fintype (L := .unconditional _), PMF.tsum_coe, ENNReal.toReal_one]
  have hstab : stab (S.aug fun _ _ => 1) S.onV (S.ind z) (S.liftC (ofPattern y))
      = if y = z then 1 else 0 := by
    rw [stab_of_stable]
    · have hp : pattern (fun i => ofPattern y i) = y := by
        funext i
        cases hi : y i <;> simp [pattern, ofPattern, hi]
      simp [ind, liftC, hp]
    · intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      cases hj : y j <;> simp [liftC, ofPattern, actives, hj]
  have hin : ∀ k, (S.aug fun _ _ => 1).P (some x) (some k) = S.net.P x k := hP
  have h0 : (S.aug fun _ _ => 1).P (some x) none = 0 := by
    have e : (S.aug fun _ _ => 1).P (some x) none
        = 1 - ∑ k, S.wP (fun _ _ => 1) x k - S.wSink (fun _ _ => 1) x := rfl
    simp only [e, hP]
    linarith
  have hsum : ∑ j, (S.aug fun _ _ => 1).P (some x) j = ∑ k, S.net.P x k := by
    rw [Fintype.sum_option, h0, zero_add]
    exact Finset.sum_congr rfl fun k _ => hin k
  unfold sendKer sendOut
  rw [hsum, hstab, Fintype.sum_option, h0, zero_mul, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [hin]; rfl

private lemma sendVal_eq (v : ∀ k, S.A k → ℝ≥0) (x : S.V) (y : S.V → Bool) :
    S.sendVal v x y = ∑ k, S.net.P x k * S.addVal v k y
      + (1 - ∑ k, S.net.P x k) * S.bitReward v y := by
  unfold sendVal addVal
  simp only [S.row_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by ring
  · simp

/-- `ℓ_x - F_x = ⟨f, (A_x - B_x) δ_y⟩` where the law charges `y`. -/
private lemma ell_sub (hShared : SharedUsed) (hRest : RestUsed) (hReal : LabelledRealizes)
    (hWeight : WeightFacts) (v : ∀ k, S.A k → ℝ≥0) (x : S.V) (y : S.V → Bool)
    (hy : 0 < S.law.real {ω | bits0 ω = y}) :
    (S.ell v x y).toReal - (S.freshReward v x y).toReal = S.addVal v x y - S.sendVal v x y := by
  have hF := fun k => S.freshReward_eq hShared hRest hReal hWeight v k y hy
  have helim : ∀ a : S.A x, ((S.net.head x a).elim 0 fun k => S.freshReward v k y) ≠ ⊤ := by
    intro a
    cases S.net.head x a with
    | none => exact ENNReal.zero_ne_top
    | some k => exact (hF k).1
  have h1 : (S.ell v x y).toReal = ∑ a, (S.net.p x a).toReal * (v x a : ℝ)
      + ∑ k, S.net.P x k * (S.freshReward v k y).toReal := by
    have e : ∀ k, S.net.P x k * (S.freshReward v k y).toReal = ∑ a,
        if S.net.head x a = some k then
          (S.net.p x a).toReal * (S.freshReward v k y).toReal else 0 := by
      intro k
      simp only [Net.P, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
    simp only [e]
    rw [ell, ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top (S.net.p x) a)
        (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, helim a⟩), Finset.sum_comm,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.coe_ne_top (helim a), mul_add,
      ENNReal.coe_toReal]
    congr 1
    cases S.net.head x a <;> simp
  rw [h1, walkReward_step, S.sendVal_eq, (hF x).2,
    Finset.sum_congr rfl fun k _ => congrArg (S.net.P x k * ·) (hF k).2]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- On a vacancy `⟨f, (A_x - B_x) δ_y⟩ = s_x ℓ_x(y)`. -/
private lemma vacancy (hShared : SharedUsed) (hRest : RestUsed) (hReal : LabelledRealizes)
    (hWeight : WeightFacts) (v : ∀ k, S.A k → ℝ≥0) (x : S.V) (y : S.V → Bool) (hx : y x = false)
    (hy : 0 < S.law.real {ω | bits0 ω = y}) :
    S.addVal v x y - S.sendVal v x y = S.s x * (S.ell v x y).toReal := by
  have h1 : ∀ (i : S.V) (a : S.A i), (1 : ℝ≥0∞) ≤ 1 := fun _ _ => le_rfl
  have hFill : FillW := hWeight.2.2.2.2.2.2.2.2.2.2
  set δ : (S.V → Bool) → ℝ := Pi.single y 1 with hδ
  have hA : ∀ z, S.Aop (fun _ _ => 1) x δ z = S.addKer x y z := fun z => by
    simp [Aop, colF, hδ, addKer, Pi.single_apply]
  have hB : ∀ z, S.Bop (fun _ _ => 1) x δ z = S.sendKer x y z := fun z => by
    simp [Bop, colF, hδ, sendKer, Pi.single_apply]
  have hker : ∀ z, S.addKer x y z = S.s x * (if z = Function.update y x true then 1 else 0)
      + (1 - S.s x) * S.sendKer x y z := by
    intro z
    have h := hFill S _ h1 x δ (fun w hw => by
      rw [hδ, Pi.single_eq_of_ne]
      rintro rfl
      rw [hx] at hw
      exact Bool.false_ne_true hw) z
    have e : (if z x then δ (Function.update z x false) else 0)
        = if z = Function.update y x true then 1 else 0 := by
      by_cases h : z = Function.update y x true
      · subst h
        have : Function.update y x false = y := by rw [← hx, Function.update_eq_self]
        simp [hδ, this]
      · rw [ite_eq_right h]
        split_ifs with hz
        swap
        · rfl
        rw [hδ, Pi.single_eq_of_ne]
        intro c
        refine h ?_
        rw [← c, Function.update_idem, ← hz, Function.update_eq_self]
    rw [e] at h
    unfold Rop at h
    rw [hA, hB] at h
    have hs := (S.s_pos x).ne'
    rw [← h]
    field_simp
    ring
  have hf : S.bitReward v (Function.update y x true) = S.bitReward v y + S.walkReward v x := by
    have e : ∀ j, S.walkReward v j * Sys.num (Function.update y x true j)
        = S.walkReward v j * Sys.num (y j) + if j = x then S.walkReward v j else 0 := by
      intro j
      by_cases h : j = x
      · subst h
        simp [Sys.num, hx]
      · simp [h]
    simp only [bitReward, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hadd : S.addVal v x y = S.s x * S.bitReward v (Function.update y x true)
      + (1 - S.s x) * S.sendVal v x y := by
    unfold addVal sendVal
    simp only [hker, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 := S.ell_sub hShared hRest hReal hWeight v x y hy
  rw [(S.freshReward_eq hShared hRest hReal hWeight v x y hy).2] at h2
  have h3 : (S.ell v x y).toReal
      = S.walkReward v x + S.bitReward v y - S.sendVal v x y := by linarith
  rw [h3, hadd, hf]
  ring

end Sys

open Sys

/-- N3, step e. -/
theorem PenaltyStep_holds (hShared : SharedUsed) (hRest : RestUsed) (_ : TimeZeroLaw)
    (hReal : LabelledRealizes) (hWeight : WeightFacts) (hColumn : DampColumn)
    (hReward : DampReward) : PenaltyStep := by
  intro S w v h t x
  have := S.law_prob
  obtain ⟨hμ0, hμ, -⟩ := hColumn S w h t
  set μ := S.dampCol w h t with hμdef
  have h1 : ∀ (i : S.V) (a : S.A i), (1 : ℝ≥0∞) ≤ 1 := fun _ _ => le_rfl
  have hA : AugAdmissible := hWeight.1
  -- the mass of the damped column
  have hfin := S.measurable_finalBits h
  have hdm : Measurable (S.damp w h t) := by
    refine Real.measurable_exp.comp (measurable_const.mul (Measurable.ennreal_toReal ?_))
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun a _ => ?_
    exact measurable_const.mul ((measurable_of_countable fun n : ℤ => (n.toNat : ℝ≥0∞)).comp
      (measurable_outCount_at (S.measurable_arrivals h) i a))
  have hdi : Integrable (S.damp w h t) S.law := by
    refine Integrable.of_bound hdm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, damp, Real.abs_exp]
    exact Real.exp_le_one_iff.2 (by
      rw [neg_mul]
      exact neg_nonpos.2 (mul_nonneg t.2 ENNReal.toReal_nonneg))
  have hmass : ∫ ω, S.damp w h t ω ∂S.law = ∑ y, μ y := by
    have e : ∀ ω, S.damp w h t ω
        = ∑ y, (S.finalBits h ⁻¹' {y}).indicator (S.damp w h t) ω := fun ω => by
      simp [Set.indicator_apply]
    rw [integral_congr_ae (ae_of_all _ e),
      integral_finsetSum _ fun y _ => hdi.indicator (hfin (measurableSet_singleton y))]
    exact Finset.sum_congr rfl fun y _ => integral_indicator (hfin (measurableSet_singleton y))
  have hD : ∀ k, S.penD w v h t k
      = ∑ y, μ y * (S.walkReward v k - (S.freshReward v k y).toReal) := by
    intro k
    rw [penD, hmass, (hReward S w v h t k).2.2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [← hμdef]; ring
  -- `(I - P) D` is `⟨f, (A - B) μ⟩`
  have hstep : S.penD w v h t x - ∑ k, S.net.P x k * S.penD w v h t k
      = ∑ y, μ y * (S.addVal v x y - S.sendVal v x y) := by
    simp only [hD, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases (hμ0 y).eq_or_lt with h0 | h0
    · simp [← h0]
    have hy := h0.trans_le (hμ y)
    rw [← S.ell_sub hShared hRest hReal hWeight v x y hy]
    have h2 : (S.ell v x y).toReal = S.walkReward v x - ∑ k, S.net.P x k * S.walkReward v k
        + ∑ k, S.net.P x k * (S.freshReward v k y).toReal := by
      have h3 := S.ell_sub hShared hRest hReal hWeight v x y hy
      have hF := fun k => (S.freshReward_eq hShared hRest hReal hWeight v k y hy).2
      rw [S.sendVal_eq] at h3
      simp only [hF, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul] at h3 ⊢
      linarith
    have h4 : ∑ k, S.net.P x k * (μ y * (S.walkReward v k - (S.freshReward v k y).toReal))
        = μ y * (∑ k, S.net.P x k * S.walkReward v k
          - ∑ k, S.net.P x k * (S.freshReward v k y).toReal) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h4, h2]
    ring
  -- move `μ` to `q_x μ`
  set ν : (S.V → Bool) → ℝ := S.Qop (fun _ _ => 1) x μ with hν
  have hmove : ∑ y, μ y * (S.addVal v x y - S.sendVal v x y)
      = ∑ y, ν y * (S.addVal v x y - S.sendVal v x y) := by
    have hG : GainW := hWeight.2.2.2.2.2.2.2.2.1
    have e : ∀ ρ : (S.V → Bool) → ℝ, ∑ y, ρ y * (S.addVal v x y - S.sendVal v x y)
        = ∑ z, (S.Aop (fun _ _ => 1) x ρ z - S.Bop (fun _ _ => 1) x ρ z) * S.bitReward v z := by
      intro ρ
      have hA' : ∀ z, S.Aop (fun _ _ => 1) x ρ z = ∑ y, ρ y * S.addKer x y z := fun _ => rfl
      have hB' : ∀ z, S.Bop (fun _ _ => 1) x ρ z = ∑ y, ρ y * S.sendKer x y z := fun _ => rfl
      simp only [hA', hB', addVal, sendVal, ← Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
    have hlin : ∀ (g : (S.V → Bool) → Conf (Option S.V) → ℝ) z,
        S.colF (μ - ν) (g z) = S.colF μ (g z) - S.colF ν (g z) := by
      intro g z
      simp only [colF, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [e, e]
    refine Finset.sum_congr rfl fun z _ => congrArg (· * _) ?_
    have h2 := congrFun (hG S _ h1 x μ) z
    rw [← hν] at h2
    unfold Aop Bop at h2 ⊢
    rw [hlin (fun z η => stab (S.aug fun _ _ => 1) S.onV (S.ind z) (addParticle η (some x))),
      hlin (fun z => sendOut (S.aug fun _ _ => 1) (some x)
        (stab (S.aug fun _ _ => 1) S.onV (S.ind z)))] at h2
    linarith
  -- `q_x μ` lives on vacancies which the law charges
  have hsupp : ∀ y, ν y * (S.addVal v x y - S.sendVal v x y)
      = S.s x * ((S.ell v x y).toReal * ν y) := by
    intro y
    by_cases h0 : ν y = 0
    · rw [h0, zero_mul, mul_zero, mul_zero]
    have hQ := S.Qop_eq_sleeperColumn hA _ h1 x μ y
    rw [← hν] at hQ
    have hx : y x = false := by
      by_contra hx
      rw [Bool.not_eq_false] at hx
      refine h0 ?_
      have hC : S.sleeperColumn (fun _ _ => 1) x μ y = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        split_ifs
        swap
        · rfl
        simp [S.killedTest_of_true hA _ h1 x y hx]
      rw [hQ, ite_eq_left hx, hC, mul_zero, sub_zero]
    have hy : 0 < S.law.real {ω | bits0 ω = y} := by
      refine measureReal_nonneg.lt_of_ne fun hπ => h0 ?_
      have hK : S.Kz (fun _ _ => 1) S.piCol := hWeight.2.2.2.2.1 S _ h1
      have hπ' : ∀ z, S.law.real {ω | bits0 ω = z} = S.piCol z := fun z => by
        rw [measureReal_def, S.law_bits_eq_piCol hA, ENNReal.toReal_ofReal (hK.nonneg z)]
      have hC := S.sleeperColumn_eq_zero hWeight x μ hμ0 (fun z => (hμ z).trans_eq (hπ' z)) y
        (by rw [← hπ', ← hπ])
      have hμy : μ y = 0 := le_antisymm ((hμ y).trans_eq hπ.symm) (hμ0 y)
      rw [hQ, hC, hμy, ite_self, mul_zero, sub_zero]
    rw [S.vacancy hShared hRest hReal hWeight v x y hx hy]
    ring
  rw [hstep, hmove, Finset.sum_congr rfl fun y _ => hsupp y, ← Finset.mul_sum]

end ArwLower
