/-
`eq:iter` and the bound for the mass of `M_γ(z) A_h(z) π_V`: take the mass in `eq:AM`, iterate
along the walk, and bound the remainder by the survival of the walk (l.415-429).
-/
import Hyperuniformity.PenaltySteps

open MeasureTheory Filter
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-! ### The column after `h` particles -/

/-- `A_h(z) π_V`. -/
noncomputable def muh (r : ∀ i, S.A i → ℝ≥0∞) (h : S.V → ℕ) (ξ : S.V → Bool) : ℝ :=
  ∑ x, S.piCol x * stab (S.aug r) S.onV (S.ind ξ) (S.liftC (S.start x h))

private lemma weight_one : ∀ (i : S.V) (a : S.A i), (fun _ _ => 1 : ∀ i, S.A i → ℝ≥0∞) i a ≤ 1 :=
  fun _ _ => le_rfl

private lemma ind_ge (y : S.V → Bool) (ζ : Conf (Option S.V)) : 0 ≤ S.ind y ζ := by
  unfold ind
  split_ifs <;> norm_num

private lemma piCol_ge (hA : AugAdmissible) (y : S.V → Bool) : 0 ≤ S.piCol y :=
  stab_nonneg (hA S _ S.weight_one) (fun ζ _ => S.ind_ge y ζ) _

private lemma muh_ge (hA : AugAdmissible) {r : ∀ i, S.A i → ℝ≥0∞} (hr : ∀ i a, r i a ≤ 1)
    (h : S.V → ℕ) (ξ : S.V → Bool) : 0 ≤ S.muh r h ξ :=
  Finset.sum_nonneg fun x _ => mul_nonneg (S.piCol_ge hA x)
    (stab_nonneg (hA S r hr) (fun ζ _ => S.ind_ge ξ ζ) _)

private lemma start_zero (x : S.V → Bool) : S.start x 0 = ofPattern x := by
  funext i
  simp [start, ofPattern]

private lemma start_stable (x : S.V → Bool) : StableOn S.onV (S.liftC (ofPattern x)) := by
  intro k hk
  cases k with
  | none => simp [onV] at hk
  | some j =>
    change actives (if x j then none else some 0) = 0
    split_ifs <;> rfl

private lemma lift_start_add (x : S.V → Bool) (h : S.V → ℕ) (j : S.V) :
    S.liftC (S.start x (h + S.unit j)) = addParticle (S.liftC (S.start x h)) (some j) := by
  funext k
  cases k with
  | none => rw [addParticle_apply_ne _ (Option.some_ne_none j).symm]; rfl
  | some l =>
    by_cases e : l = j
    · subst e
      rw [addParticle_apply_self]
      change S.start x (h + S.unit l) l = arrive (S.start x h l)
      have hu : (h + S.unit l) l = h l + 1 := by simp [unit]
      unfold start
      rw [hu, ite_eq_right (Nat.succ_ne_zero _)]
      by_cases h0 : h l = 0
      · rw [ite_eq_left h0, h0]
        cases x l <;> rfl
      · rw [ite_eq_right h0]
        change some _ = some _
        congr 1
        omega
    · rw [addParticle_apply_ne _ (fun c => e (Option.some.inj c))]
      change S.start x (h + S.unit j) l = S.start x h l
      have hu : (h + S.unit j) l = h l := by simp [unit, e]
      unfold start
      rw [hu]

/-- A test which vanishes unless the held site is empty stabilizes to zero from a state with the
held site occupied. -/
private lemma stab_vanish {r : ∀ i, S.A i → ℝ≥0∞} (hN : Admissible (S.aug r))
    {g : Conf (Option S.V) → ℝ} (hg : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → g ζ = 0)
    {ξ : Conf (Option S.V)} (h : ξ none ≠ some 0) : stab (S.aug r) S.onV g ξ = 0 := by
  have e : avoid (S.aug r) S.onV S.cem g = stab (S.aug r) S.onV g := by
    unfold avoid
    refine congrArg (stab (S.aug r) S.onV) (funext fun ζ => ?_)
    split_ifs with c
    · rfl
    · exact (hg ζ fun d => c fun k hk => by rwa [Finset.mem_singleton.1 hk]).symm
  rw [← e]
  exact avoid_eq_zero hN _ (Finset.mem_singleton_self _) (by simp [onV]) h

private lemma ind_cem (y : S.V → Bool) (ζ : Conf (Option S.V)) (h : ζ none ≠ some 0) :
    S.ind y ζ = 0 :=
  ite_eq_right fun c => h c.1

private lemma sum_ind (g : Conf (Option S.V) → ℝ)
    (hg : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → g ζ = 0)
    (ζ : Conf (Option S.V)) (hs : StableOn S.onV ζ) :
    ∑ y, g (S.liftC (ofPattern y)) * S.ind y ζ = g ζ := by
  by_cases hc : ζ none = some 0
  swap
  · rw [hg ζ hc]
    exact Finset.sum_eq_zero fun y _ => by rw [S.ind_cem y ζ hc, mul_zero]
  have hp : S.liftC (ofPattern (pattern fun i => ζ (some i))) = ζ := by
    funext k
    cases k with
    | none => exact hc.symm
    | some j =>
      have ha : actives (ζ (some j)) = 0 := hs (some j) (by simp [onV])
      change (if (ζ (some j)).isNone then none else some 0) = ζ (some j)
      cases e : ζ (some j) with
      | none => rfl
      | some n =>
        rw [e] at ha
        change n = 0 at ha
        rw [ha]
        rfl
  rw [Finset.sum_eq_single (pattern fun i => ζ (some i))]
  · rw [hp, ind, ite_eq_left ⟨hc, rfl⟩, mul_one]
  · intro y _ hy
    rw [ind, ite_eq_right (fun c => hy c.2.symm), mul_zero]
  · exact fun c => absurd (Finset.mem_univ _) c

private lemma colF_muh {r : ∀ i, S.A i → ℝ≥0∞} (hN : Admissible (S.aug r)) (h : S.V → ℕ)
    (g : Conf (Option S.V) → ℝ) (hg : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → g ζ = 0) :
    S.colF (S.muh r h) g
      = ∑ x, S.piCol x * stab (S.aug r) S.onV g (S.liftC (S.start x h)) := by
  have e : ∀ η, stab (S.aug r) S.onV g η
      = ∑ y, g (S.liftC (ofPattern y)) * stab (S.aug r) S.onV (S.ind y) η := fun η => by
    rw [← stab_congr (fun ζ hs => S.sum_ind g hg ζ hs) η, stab_sum hN]
    exact Finset.sum_congr rfl fun y _ => stab_smul hN _ _ _
  unfold colF muh
  simp only [e, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private lemma muh_add {r : ∀ i, S.A i → ℝ≥0∞} (hN : Admissible (S.aug r)) (h : S.V → ℕ)
    (j : S.V) : S.muh r (h + S.unit j) = S.Aop r j (S.muh r h) := by
  funext y
  unfold Aop
  rw [S.colF_muh hN h]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [S.lift_start_add]
    exact congrArg (S.piCol x * ·) (congrFun (stab_addParticle hN (some j) (S.ind y)) _)
  · intro ζ hζ
    exact S.stab_vanish hN (S.ind_cem y)
      (by rwa [addParticle_apply_ne _ (Option.some_ne_none j).symm])

private lemma muh_zero (r : ∀ i, S.A i → ℝ≥0∞) : S.muh r 0 = S.piCol := by
  funext y
  unfold muh
  have e : ∀ x, stab (S.aug r) S.onV (S.ind y) (S.liftC (S.start x 0))
      = if x = y then 1 else 0 := fun x => by
    rw [start_zero, stab_of_stable (S.start_stable x)]
    have hp : pattern (fun i => S.liftC (ofPattern x) (some i)) = x := by
      funext i
      change (if x i then (none : Option ℕ) else some 0).isNone = x i
      cases x i <;> rfl
    unfold ind
    rw [hp]
    exact if_congr (and_iff_right rfl) rfl rfl
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The column after `h` particles lies in the cone. -/
lemma muh_cone (w : WeightFacts) {r : ∀ i, S.A i → ℝ≥0∞} (hr : ∀ i a, r i a ≤ 1)
    (h : S.V → ℕ) : S.Kz r (S.muh r h) := by
  obtain ⟨adm, -, -, keep, pi, -⟩ := w
  induction hn : ∑ i, h i using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    by_cases h0 : h = 0
    · rw [h0, muh_zero]
      exact pi S r hr
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    have e : h = (h - S.unit j) + S.unit j := by
      funext k
      by_cases c : k = j
      · subst c
        simp only [Pi.add_apply, Pi.sub_apply, unit, Pi.single_eq_same]
        simp only [Pi.zero_apply] at hj
        omega
      · simp [unit, c]
    have hlt : ∑ i, (h - S.unit j) i < n := by
      rw [← hn]
      conv_rhs => rw [e]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      simp [unit]
    rw [e, S.muh_add (adm S r hr)]
    exact keep S r hr _ (ih _ hlt _ rfl) j

/-! ### One site -/

private lemma Aop_ge {r : ∀ i, S.A i → ℝ≥0∞} (hN : Admissible (S.aug r)) (j : S.V)
    {μ : (S.V → Bool) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (y : S.V → Bool) : 0 ≤ S.Aop r j μ y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x)
    (stab_nonneg hN (fun ζ _ => S.ind_ge y ζ) _)

private lemma Aop_mass {r : ∀ i, S.A i → ℝ≥0∞} (hN : Admissible (S.aug r)) (j : S.V)
    {μ : (S.V → Bool) → ℝ} (hμ : ∀ x, 0 ≤ μ x) : ∑ y, S.Aop r j μ y ≤ ∑ x, μ x := by
  unfold Aop colF
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum, ← stab_sum hN]
  refine mul_le_of_le_one_right (hμ x) ?_
  refine (stab_mono hN (g := fun _ => 1) (fun ζ _ => ?_) _).trans_eq (stab_const hN 1 _)
  unfold ind
  by_cases hc : ζ none = some 0
  · simp only [hc, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, le_refl]
  · simp only [hc, false_and, ite_false, Finset.sum_const_zero, zero_le_one]

/-- `Q_i μ` puts no mass on the patterns with a sleeper at `i`. -/
private lemma Qop_asleep {r : ∀ i, S.A i → ℝ≥0∞} (hN : Admissible (S.aug r)) (i : S.V)
    (μ : (S.V → Bool) → ℝ) (y : S.V → Bool) (hy : y i = true) : S.Qop r i μ y = 0 := by
  have h0 : avoid (S.aug r) (S.onV.erase (some i)) (insert (some i) S.cem) (S.ind y)
      = fun _ => 0 := by
    have e : (fun ζ : Conf (Option S.V) =>
        if ∀ d ∈ insert (some i) S.cem, ζ d = some 0 then S.ind y ζ else 0) = fun _ => 0 := by
      funext ζ
      split_ifs with c
      · refine ite_eq_right fun d => ?_
        have h1 := congrFun d.2 i
        rw [hy] at h1
        change (ζ (some i)).isNone = true at h1
        rw [c _ (Finset.mem_insert_self _ _)] at h1
        exact absurd h1 (by decide)
      · rfl
    funext η
    unfold avoid
    rw [e]
    exact stab_const hN 0 η
  refine Finset.sum_eq_zero fun x _ => ?_
  refine mul_eq_zero_of_right _ ?_
  unfold proj
  rw [h0]
  simp [sendOut]

/-- The mass of `R_i μ`, for `μ` with no mass on the sleepers at `i`. -/
private lemma Rop_mass (w : WeightFacts) {r : ∀ i, S.A i → ℝ≥0∞} (hr : ∀ i a, r i a ≤ 1)
    (i : S.V) (μ : (S.V → Bool) → ℝ) (hμ : ∀ x, x i = true → μ x = 0) :
    ∑ y, S.Rop r i μ y = ∑ x, μ x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, fill⟩ := w
  simp only [fill S r hr i μ hμ]
  rw [← Finset.sum_filter,
    ← Finset.sum_filter_of_ne (s := Finset.univ) (f := μ) (p := fun x => x i = false)
      (fun x _ hx => by
        cases e : x i with
        | false => rfl
        | true => exact absurd (hμ x e) hx)]
  refine Finset.sum_nbij' (fun y => Function.update y i false)
    (fun x => Function.update x i true) (fun y _ => by simp) (fun x _ => by simp)
    (fun y hy => ?_) (fun x hx => ?_) (fun _ _ => rfl)
  · rw [Function.update_idem, ← (Finset.mem_filter.1 hy).2, Function.update_eq_self]
  · rw [Function.update_idem, ← (Finset.mem_filter.1 hx).2, Function.update_eq_self]

private lemma aug_sum' (r : ∀ i, S.A i → ℝ≥0∞) (i : S.V) (F : Option S.V → ℝ) (c : ℝ) :
    ∑ x, (S.aug r).P (some i) x * F x + (1 - ∑ x, (S.aug r).P (some i) x) * c
      = (S.aug r).P (some i) none * F none + ∑ j, S.wP r i j * F (some j)
        + S.wSink r i * c := by
  have h1 : ∀ j, (S.aug r).P (some i) (some j) = S.wP r i j := fun _ => rfl
  have h2 : (S.aug r).P (some i) none = 1 - ∑ j, S.wP r i j - S.wSink r i := rfl
  simp only [Fintype.sum_option, h1, h2]
  ring

private lemma Bop_mass {r : ∀ i, S.A i → ℝ≥0∞} (hN : Admissible (S.aug r)) (i : S.V)
    (ν : (S.V → Bool) → ℝ) :
    ∑ y, S.Bop r i ν y
      = ∑ j, S.wP r i j * ∑ y, S.Aop r j ν y + S.wSink r i * ∑ x, ν x := by
  have key : ∀ x y, sendOut (S.aug r) (some i) (stab (S.aug r) S.onV (S.ind y))
        (S.liftC (ofPattern x))
      = ∑ j, S.wP r i j * stab (S.aug r) S.onV (S.ind y)
          (addParticle (S.liftC (ofPattern x)) (some j))
        + S.wSink r i * (if x = y then 1 else 0) := fun x y => by
    unfold sendOut
    rw [S.aug_sum']
    have h0 : stab (S.aug r) S.onV (S.ind y)
        (addParticle (S.liftC (ofPattern x)) none) = 0 := by
      refine S.stab_vanish hN (S.ind_cem y) ?_
      rw [addParticle_apply_self]
      change arrive (some 0) ≠ some 0
      decide
    have h1 : stab (S.aug r) S.onV (S.ind y) (S.liftC (ofPattern x))
        = if x = y then 1 else 0 := by
      rw [stab_of_stable (S.start_stable x)]
      have hp : pattern (fun i => S.liftC (ofPattern x) (some i)) = x := by
        funext i
        change (if x i then (none : Option ℕ) else some 0).isNone = x i
        cases x i <;> rfl
      unfold ind
      rw [hp]
      exact if_congr (and_iff_right rfl) rfl rfl
    rw [h0, h1, mul_zero, zero_add]
  unfold Bop Aop colF
  simp only [key, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

/-! ### The weights of a marked network -/

private lemma markW_le (mark : ∀ i, Finset (S.A i)) {z : ℝ≥0∞} (hz : z ≤ 1) (i : S.V)
    (a : S.A i) : S.markW mark z i a ≤ 1 := by
  unfold markW
  split_ifs
  exacts [hz, le_rfl]

private lemma wP_mark {mark : ∀ i, Finset (S.A i)} (hm : S.SinkMarks mark) (z : ℝ≥0∞)
    (i j : S.V) : S.wP (S.markW mark z) i j = S.net.P i j := by
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases c : S.net.head i a = some j
  · have ha : a ∉ mark i := fun h => by simp [hm i a h] at c
    rw [ite_eq_left c, ite_eq_left c, markW, ite_eq_right ha, mul_one]
  · rw [ite_eq_right c, ite_eq_right c]

private lemma wSink_mark {mark : ∀ i, Finset (S.A i)} (hm : S.SinkMarks mark) {z : ℝ≥0∞}
    (i : S.V) :
    S.wSink (S.markW mark z) i
      = 1 - ∑ j, S.net.P i j - (1 - z.toReal) * (S.p1 mark i).toReal := by
  have htot : ∑ a, (S.net.p i a).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => (S.net.p i).apply_ne_top a,
      ← tsum_fintype (L := .unconditional _), (S.net.p i).tsum_coe, ENNReal.toReal_one]
  have hP : ∑ j, S.net.P i j
      = ∑ a, if S.net.head i a = none then 0 else (S.net.p i a).toReal := by
    unfold Net.P
    simp only [Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases e : S.net.head i a with
    | none => simp
    | some k => simp
  have hp1 : (S.p1 mark i).toReal = ∑ a, if a ∈ mark i then (S.net.p i a).toReal else 0 := by
    rw [p1, ENNReal.toReal_sum fun a _ => (S.net.p i).apply_ne_top a, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [hP, hp1, Finset.mul_sum]
  nth_rewrite 1 [← htot]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ mark i
  · have c := hm i a ha
    rw [ite_eq_left c, ite_eq_left c, ite_eq_left ha, markW, ite_eq_left ha,
      ENNReal.toReal_mul]
    ring
  · rw [ite_eq_right ha, mul_zero, sub_zero, markW, ite_eq_right ha, mul_one]
    split_ifs <;> ring

/-- The identity of l.415. -/
private lemma site_mass (w : WeightFacts) {mark : ∀ i, Finset (S.A i)} (hm : S.SinkMarks mark)
    {z : ℝ≥0∞} (hz : z ≤ 1) (i : S.V) (μ : (S.V → Bool) → ℝ) :
    let ν := S.Mz (S.markW mark z) i μ
    ∑ x, μ x - ∑ y, S.Aop (S.markW mark z) i μ y
      = (1 - z.toReal) * (S.p1 mark i).toReal * ∑ x, ν x
        + ∑ j, S.net.P i j * (∑ x, ν x - ∑ y, S.Aop (S.markW mark z) j ν y) := by
  intro ν
  have hr := S.markW_le mark hz
  have hN := w.1 S _ hr
  have am := w.2.2.2.2.2.2.2.2.2.1 S _ hr i μ
  have h1 : ∑ y, S.Aop (S.markW mark z) i μ y
      = S.s i * ∑ y, S.Qop (S.markW mark z) i μ y + ∑ y, S.Bop (S.markW mark z) i ν y := by
    rw [am]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [S.Rop_mass w hr i _ (S.Qop_asleep hN i μ)]
  have h2 : ∑ x, ν x = ∑ x, μ x - S.s i * ∑ y, S.Qop (S.markW mark z) i μ y := by
    simp only [ν, Mz, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, S.Bop_mass hN, S.wSink_mark hm]
  simp only [S.wP_mark hm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linear_combination -h2

/-! ### The columns of Inner.lean -/

private lemma mass_ofReal {μ : (S.V → Bool) → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    S.mass (fun x => ENNReal.ofReal (μ x)) = ENNReal.ofReal (∑ x, μ x) :=
  (ENNReal.ofReal_sum_of_nonneg fun x _ => hμ x).symm

private lemma vec_eq (col : ColumnIsMop) (w : WeightFacts) {mark : ∀ i, Finset (S.A i)}
    (hm : S.SinkMarks mark) {z : ℝ≥0∞} (hz0 : 0 < z) (hz : z ≤ 1) (h : S.V → ℕ) :
    S.vec mark z h = fun ξ => ENNReal.ofReal (S.muh (S.markW mark z) h ξ) := by
  funext ξ
  have hr := S.markW_le mark hz
  rw [(col S mark hm z hz0 hz h).1 ξ, muh, ENNReal.ofReal_sum_of_nonneg fun x _ =>
    mul_nonneg (S.piCol_ge w.1 x) (stab_nonneg (w.1 S _ hr) (fun ζ _ => S.ind_ge ξ ζ) _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [w.2.1 S _ hr, ENNReal.ofReal_mul (S.piCol_ge w.1 x)]

private lemma mass_vec (sh : SharedUsed) (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞)
    (h : S.V → ℕ) : S.mass (S.vec mark z h) = S.gen mark z h := by
  have hm := (sh.1 S 0).1
  have hf : Measurable (S.finalBits h) := Measurable.of_eval fun i => by
    have hev : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
      measurable_from_prod_countable_left fun n => measurable_pi_apply n
    exact hev.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (hm.2.2.2.1 (S.int h))))
  unfold mass vec gen
  rw [← tsum_fintype (L := .unconditional _), ← lintegral_iUnion]
  · have e : ⋃ ξ, {ω | S.finalBits h ω = ξ} = Set.univ :=
      Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨_, rfl⟩
    rw [e, setLIntegral_univ]
  · exact fun ξ => hf (measurableSet_singleton ξ)
  · exact fun a b hab => Set.disjoint_left.2 fun ω ha hb => hab (ha.symm.trans hb)

/-- Applying `M_γ` to a column of the cone: the result is below the column. -/
private lemma path_mass (col : ColumnIsMop) (w : WeightFacts) {mark : ∀ i, Finset (S.A i)}
    (hm : S.SinkMarks mark) {z : ℝ≥0∞} (hz0 : 0 < z) (hz : z ≤ 1) (γ : List S.V) :
    ∀ μ, S.Kz (S.markW mark z) μ →
      S.mass (S.Mpath mark z γ (fun x => ENNReal.ofReal (μ x)))
        ≤ ENNReal.ofReal (∑ x, μ x) := by
  have hr := S.markW_le mark hz
  induction γ with
  | nil => exact fun μ hμ => (S.mass_ofReal hμ.nonneg).le
  | cons i γ ih =>
    intro μ hμ
    have kk := w.2.2.2.2.2.2.2.1 S _ hr μ hμ i
    have e : S.Mop mark z i (fun x => ENNReal.ofReal (μ x))
        = fun x => ENNReal.ofReal (S.Mz (S.markW mark z) i μ x) :=
      funext fun η => (col S mark hm z hz0 hz 0).2 μ hμ.nonneg i η
    change S.mass (S.Mpath mark z γ (S.Mop mark z i fun x => ENNReal.ofReal (μ x))) ≤ _
    rw [e]
    exact (ih _ kk.1).trans
      (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun y _ => kk.2 y))

/-! ### The mean over the walk -/

/-- The part of `markedMean` from the walks with at most `n` sites. -/
private noncomputable def trunc (mark : ∀ i, Finset (S.A i)) (n : ℕ) (x : S.V)
    (F : List S.V → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' l : List S.V, if l.length < n then S.walkW mark (x :: l) * F (x :: l) else 0

private lemma tsum_list (g : List S.V → ℝ≥0∞) :
    ∑' l, g l = g [] + ∑ j, ∑' l, g (j :: l) := by
  rw [ENNReal.tsum_eq_add_tsum_ite []]
  congr 1
  have inj : Function.Injective fun p : S.V × List S.V => p.1 :: p.2 := fun a b h => by
    injection h with h1 h2
    exact Prod.ext h1 h2
  rw [← inj.tsum_eq]
  · rw [ENNReal.tsum_prod', tsum_fintype]
    exact Finset.sum_congr rfl fun j _ => tsum_congr fun l => ite_eq_right (List.cons_ne_nil _ _)
  · intro l hl
    cases l with
    | nil => exact absurd (ite_eq_left rfl) hl
    | cons a t => exact ⟨(a, t), rfl⟩

private lemma trunc_succ (mark : ∀ i, Finset (S.A i)) (n : ℕ) (x : S.V)
    (F : List S.V → ℝ≥0∞) :
    S.trunc mark (n + 1) x F = S.p1 mark x * F [x]
      + ∑ j, ENNReal.ofReal (S.net.P x j) * S.trunc mark n j (fun γ => F (x :: γ)) := by
  unfold trunc
  rw [S.tsum_list]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  simp only [List.length_cons, Nat.add_lt_add_iff_right, mul_ite, mul_zero]
  split_ifs
  · exact mul_assoc _ _ _
  · rfl

private lemma trunc_mono (mark : ∀ i, Finset (S.A i)) (x : S.V) (F : List S.V → ℝ≥0∞) :
    Monotone fun n => S.trunc mark n x F := fun a b hab => by
  refine ENNReal.tsum_le_tsum fun l => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_le hab) h2
  all_goals exact zero_le

private lemma markedMean_eq (mark : ∀ i, Finset (S.A i)) (x : S.V) (F : List S.V → ℝ≥0∞) :
    S.markedMean mark x F = ⨆ n, S.trunc mark n x F := by
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
    refine le_iSup_of_le (s.sup List.length + 1) ?_
    refine le_trans (Finset.sum_le_sum fun l hl => ?_) (ENNReal.sum_le_tsum s)
    rw [ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hl))]
  · refine ENNReal.tsum_le_tsum fun l => ?_
    split_ifs
    exacts [le_rfl, zero_le]

/-- The same sum over the real columns. -/
private noncomputable def tr (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) :
    ℕ → S.V → ((S.V → Bool) → ℝ) → ℝ
  | 0, _, _ => 0
  | n + 1, x, μ =>
    (S.p1 mark x).toReal * ∑ y, S.Mz (S.markW mark z) x μ y
      + ∑ j, S.net.P x j * tr mark z n j (S.Mz (S.markW mark z) x μ)

private lemma P_ge (i j : S.V) : 0 ≤ S.net.P i j :=
  Finset.sum_nonneg fun a _ => by
    split_ifs
    exacts [ENNReal.toReal_nonneg, le_rfl]

private lemma trunc_eq (col : ColumnIsMop) (w : WeightFacts) {mark : ∀ i, Finset (S.A i)}
    (hm : S.SinkMarks mark) {z : ℝ≥0∞} (hz0 : 0 < z) (hz : z ≤ 1) (n : ℕ) :
    ∀ x μ, S.Kz (S.markW mark z) μ →
      0 ≤ S.tr mark z n x μ ∧
      S.trunc mark n x (fun γ => S.mass (S.Mpath mark z γ (fun y => ENNReal.ofReal (μ y))))
        = ENNReal.ofReal (S.tr mark z n x μ) := by
  have hr := S.markW_le mark hz
  induction n with
  | zero =>
    intro x μ _
    simp [tr, trunc]
  | succ n ih =>
    intro x μ hμ
    have kk := (w.2.2.2.2.2.2.2.1 S _ hr μ hμ x).1
    set ν := S.Mz (S.markW mark z) x μ with hν
    have e : S.Mop mark z x (fun y => ENNReal.ofReal (μ y))
        = fun y => ENNReal.ofReal (ν y) :=
      funext fun η => (col S mark hm z hz0 hz 0).2 μ hμ.nonneg x η
    have hp : S.p1 mark x ≠ ∞ := ENNReal.sum_ne_top.2 fun a _ => (S.net.p x).apply_ne_top a
    have h1 : 0 ≤ (S.p1 mark x).toReal * ∑ y, ν y :=
      mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun y _ => kk.nonneg y)
    have h2 : ∀ j, 0 ≤ S.net.P x j * S.tr mark z n j ν := fun j =>
      mul_nonneg (S.P_ge x j) (ih j ν kk).1
    have ht : S.tr mark z (n + 1) x μ
        = (S.p1 mark x).toReal * ∑ y, ν y + ∑ j, S.net.P x j * S.tr mark z n j ν := rfl
    refine ⟨ht ▸ add_nonneg h1 (Finset.sum_nonneg fun j _ => h2 j), ?_⟩
    have hF : ∀ γ, S.mass (S.Mpath mark z (x :: γ) (fun y => ENNReal.ofReal (μ y)))
        = S.mass (S.Mpath mark z γ (fun y => ENNReal.ofReal (ν y))) := fun γ => by
      rw [← e]
      rfl
    rw [S.trunc_succ, ht, ENNReal.ofReal_add h1 (Finset.sum_nonneg fun j _ => h2 j),
      ENNReal.ofReal_sum_of_nonneg fun j _ => h2 j, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hp]
    simp only [hF]
    congr 1
    · exact congrArg (S.p1 mark x * ·) (S.mass_ofReal kk.nonneg)
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [(ih j ν kk).2, ENNReal.ofReal_mul (S.P_ge x j)]

/-- The remainder after `n` steps is bounded by the mass times the survival of the walk. -/
private lemma rest_le (w : WeightFacts) {mark : ∀ i, Finset (S.A i)} (hm : S.SinkMarks mark)
    {z : ℝ≥0∞} (hz : z ≤ 1) (n : ℕ) :
    ∀ x μ, S.Kz (S.markW mark z) μ →
      |∑ y, μ y - ∑ y, S.Aop (S.markW mark z) x μ y - (1 - z.toReal) * S.tr mark z n x μ|
        ≤ (∑ y, (S.net.P ^ n) x y) * ∑ y, μ y := by
  have hr := S.markW_le mark hz
  have hN := w.1 S _ hr
  induction n with
  | zero =>
    intro x μ hμ
    have h1 : ∑ y, (S.net.P ^ 0) x y = 1 := by
      simp [Matrix.one_apply]
    have h2 := S.Aop_mass hN x hμ.nonneg
    have h3 : 0 ≤ ∑ y, S.Aop (S.markW mark z) x μ y :=
      Finset.sum_nonneg fun y _ => S.Aop_ge hN x hμ.nonneg y
    rw [h1, one_mul, tr, mul_zero, sub_zero, abs_of_nonneg (by linarith)]
    linarith
  | succ n ih =>
    intro x μ hμ
    have kk := w.2.2.2.2.2.2.2.1 S _ hr μ hμ x
    set ν := S.Mz (S.markW mark z) x μ with hν
    have hmass : ∑ y, ν y ≤ ∑ y, μ y := Finset.sum_le_sum fun y _ => kk.2 y
    have e : ∑ y, μ y - ∑ y, S.Aop (S.markW mark z) x μ y
          - (1 - z.toReal) * S.tr mark z (n + 1) x μ
        = ∑ j, S.net.P x j * (∑ y, ν y - ∑ y, S.Aop (S.markW mark z) j ν y
          - (1 - z.toReal) * S.tr mark z n j ν) := by
      have ht : S.tr mark z (n + 1) x μ
          = (S.p1 mark x).toReal * ∑ y, ν y + ∑ j, S.net.P x j * S.tr mark z n j ν := rfl
      have hs : ∑ j, S.net.P x j * (∑ y, ν y - ∑ y, S.Aop (S.markW mark z) j ν y
            - (1 - z.toReal) * S.tr mark z n j ν)
          = ∑ j, S.net.P x j * (∑ y, ν y - ∑ y, S.Aop (S.markW mark z) j ν y)
            - (1 - z.toReal) * ∑ j, S.net.P x j * S.tr mark z n j ν := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [ht, hs, S.site_mass w hm hz x μ, ← hν]
      ring
    have hP : ∑ j, S.net.P x j * ∑ y, (S.net.P ^ n) j y = ∑ y, (S.net.P ^ (n + 1)) x y := by
      simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e, ← hP, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (S.P_ge x j), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((ih j ν kk.1).trans ?_) (S.P_ge x j)
    refine mul_le_mul_of_nonneg_left hmass (Finset.sum_nonneg fun y _ => ?_)
    exact Matrix.pow_apply_nonneg (fun a b => S.P_ge a b) n j y

private lemma eqIter (sh : SharedUsed) (col : ColumnIsMop) (w : WeightFacts)
    {mark : ∀ i, Finset (S.A i)} (hm : S.SinkMarks mark) {z : ℝ≥0∞} (hz0 : 0 < z) (hz : z ≤ 1)
    (h : S.V → ℕ) (x : S.V) :
    S.gen mark z (h + S.unit x)
        + (1 - z) * S.markedMean mark x (fun γ => S.mass (S.Mpath mark z γ (S.vec mark z h)))
      = S.gen mark z h := by
  have hr := S.markW_le mark hz
  have hN := w.1 S _ hr
  set μ := S.muh (S.markW mark z) h with hμdef
  have hμ : S.Kz (S.markW mark z) μ := S.muh_cone w hr h
  set d := ∑ y, μ y - ∑ y, S.Aop (S.markW mark z) x μ y with hd
  have hA0 : ∀ y, 0 ≤ S.Aop (S.markW mark z) x μ y := S.Aop_ge hN x hμ.nonneg
  have hd0 : 0 ≤ d := sub_nonneg.2 (S.Aop_mass hN x hμ.nonneg)
  have hz1 : z.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hz)
  have hsub : (1 : ℝ≥0∞) - z = ENNReal.ofReal (1 - z.toReal) := by
    rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hz)]
  have hg : S.gen mark z h = ENNReal.ofReal (∑ y, μ y) := by
    rw [← S.mass_vec sh, S.vec_eq col w hm hz0 hz]
    exact S.mass_ofReal hμ.nonneg
  have hgx : S.gen mark z (h + S.unit x)
      = ENNReal.ofReal (∑ y, S.Aop (S.markW mark z) x μ y) := by
    rw [← S.mass_vec sh, S.vec_eq col w hm hz0 hz, S.muh_add hN, ← hμdef]
    exact S.mass_ofReal hA0
  have hvec : S.vec mark z h = fun y => ENNReal.ofReal (μ y) := S.vec_eq col w hm hz0 hz h
  have hlim : Tendsto (fun n => (1 - z.toReal) * S.tr mark z n x μ) atTop (𝓝 d) := by
    have h0 : Tendsto (fun n => (∑ y, (S.net.P ^ n) x y) * ∑ y, μ y) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ∑ y, (S.net.P ^ n) x y) atTop (𝓝 0) := by
        have h2 : ∀ y, Tendsto (fun n => (S.net.P ^ n) x y) atTop (𝓝 0) := fun y =>
          tendsto_pi_nhds.1 (tendsto_pi_nhds.1 S.transient x) y
        simpa using tendsto_finsetSum Finset.univ fun y _ => h2 y
      simpa using h1.mul_const (∑ y, μ y)
    have h3 : Tendsto (fun n => d - (1 - z.toReal) * S.tr mark z n x μ) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => S.rest_le w hm hz n x μ hμ) h0
    have h4 := h3.const_sub d
    simp only [sub_sub_cancel, sub_zero] at h4
    exact h4
  have hsum : (1 - z) * S.markedMean mark x
        (fun γ => S.mass (S.Mpath mark z γ (S.vec mark z h)))
      = ENNReal.ofReal d := by
    rw [S.markedMean_eq, ENNReal.mul_iSup]
    have hmono : Monotone fun n => (1 - z) * S.trunc mark n x
        (fun γ => S.mass (S.Mpath mark z γ (S.vec mark z h))) := fun a b hab =>
      mul_le_mul_right (S.trunc_mono mark x _ hab) _
    refine tendsto_nhds_unique (tendsto_atTop_iSup hmono) ?_
    refine (ENNReal.tendsto_ofReal hlim).congr fun n => ?_
    rw [hvec, (S.trunc_eq col w hm hz0 hz n x μ hμ).2, hsub,
      ENNReal.ofReal_mul (sub_nonneg.2 hz1)]
  rw [hsum, hgx, hg, ← ENNReal.ofReal_add (Finset.sum_nonneg fun y _ => hA0 y) hd0, hd]
  congr 1
  ring

end Sys

open Sys

/-- `eq:iter` and the bound for the mass of `M_γ(z) A_h(z) π_V`. -/
theorem pieceI5_holds : pI5 := by
  intro sh _ col w
  refine ⟨fun S mark hm z hz0 hz h x => S.eqIter sh col w hm hz0 hz h x,
    fun S mark hm z hz0 hz h γ => ?_⟩
  have hr := S.markW_le mark hz
  have hμ := S.muh_cone w hr h
  rw [← S.mass_vec sh, S.vec_eq col w hm hz0 hz]
  exact (S.path_mass col w hm hz0 hz γ _ hμ).trans_eq (S.mass_ofReal hμ.nonneg).symm

end ArwLower
