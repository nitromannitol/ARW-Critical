/-
The lower bound for one added particle: the generating function of the number of marked exits drops
by at least `θ p_x exp(-4 θ H_x)` times its value.  The one-step identity, the comparison along a
path and the ratio bound are premises; here the sum over the paths of the walk is estimated by
Jensen's inequality.
-/
import Hyperuniformity.Inner
import ArwStacks.LeastExists

open MeasureTheory
open scoped ENNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys)

/-! ### Sums over lists -/

private lemma list_split {α : Type*} [Fintype α] (g : List α → ℝ≥0∞) :
    ∑' l, g l = g [] + ∑ a, ∑' l, g (a :: l) := by
  let e : Option (α × List α) ≃ List α :=
    { toFun := fun o => o.elim [] fun p => p.1 :: p.2
      invFun := fun l => match l with
        | [] => none
        | a :: l => some (a, l)
      left_inv := fun o => by rcases o with _ | ⟨a, l⟩ <;> rfl
      right_inv := fun l => by cases l <;> rfl }
  have h : ∑' o : Option (α × List α), g (e o) = g [] + ∑' p : α × List α, g (p.1 :: p.2) := by
    rw [← (Equiv.optionEquivSumPUnit.{0} (α × List α)).symm.tsum_eq,
      Summable.tsum_sum ENNReal.summable ENNReal.summable, add_comm]
    congr 1
    exact (tsum_eq_single PUnit.unit fun b hb => absurd (Subsingleton.elim b _) hb).trans rfl
  rw [← e.tsum_eq, h, ENNReal.tsum_prod' (f := fun p : α × List α => g (p.1 :: p.2)),
    tsum_fintype]

/-! ### The Green function -/

private lemma green_right : (1 - S.net.P) * S.net.green = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (Stops.det_ne_zero S.net S.transient))

private lemma green_left : S.net.green * (1 - S.net.P) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Stops.det_ne_zero S.net S.transient))

private lemma green_pos (i j : S.V) : 0 ≤ S.net.green i j :=
  Least.green_nonneg S.net S.transient i j

private lemma green_step (b : S.V → ℝ) (x : S.V) :
    (S.net.green.mulVec b) x = b x + ∑ j, S.net.P x j * (S.net.green.mulVec b) j := by
  have h : (1 - S.net.P).mulVec (S.net.green.mulVec b) = b := by
    rw [Matrix.mulVec_mulVec, S.green_right, Matrix.one_mulVec]
  have h1 := congrFun h x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h1
  have h2 : (S.net.P.mulVec (S.net.green.mulVec b)) x
      = ∑ j, S.net.P x j * (S.net.green.mulVec b) j := rfl
  linarith

/-- A sum over paths which obeys the one-step recursion is `G` applied to its source term. -/
private lemma path_sum (g : S.V → List S.V → ℝ≥0∞) (a0 : S.V → ℝ≥0∞)
    (r : S.V → S.V → List S.V → ℝ≥0∞) (b : S.V → ℝ) (hb : ∀ x, 0 ≤ b x)
    (h0 : ∀ x, g x [] = a0 x)
    (h1 : ∀ x j l, g x (j :: l) = ENNReal.ofReal (S.net.P x j) * g j l + r x j l)
    (hab : ∀ x, a0 x + ∑ j, ∑' l, r x j l = ENNReal.ofReal (b x)) (x : S.V) :
    ∑' l, g x l = ENNReal.ofReal ((S.net.green.mulVec b) x) := by
  set B := S.net.green.mulVec b with hB
  have hB0 : ∀ i, 0 ≤ B i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (S.green_pos i j) (hb j)
  have hP0 : ∀ i j, 0 ≤ S.net.P i j := Least.P_nonneg S.net
  have htr : ∀ n : ℕ, ∀ i, ∑' l : List S.V, (if l.length < n then g i l else 0)
      ≤ ENNReal.ofReal (B i) := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [list_split]
      simp only [List.length_nil, List.length_cons, Nat.succ_pos, Nat.succ_lt_succ_iff, ite_true, h0]
      have hle : ∀ j, ∑' l : List S.V, (if l.length < n then g i (j :: l) else 0)
          ≤ ENNReal.ofReal (S.net.P i j * B j) + ∑' l, r i j l := by
        intro j
        calc ∑' l : List S.V, (if l.length < n then g i (j :: l) else 0)
            ≤ ∑' l : List S.V, (ENNReal.ofReal (S.net.P i j) * (if l.length < n then g j l else 0)
                + r i j l) := by
              refine ENNReal.tsum_le_tsum fun l => ?_
              split_ifs
              · rw [h1]
              · exact zero_le
          _ ≤ ENNReal.ofReal (S.net.P i j * B j) + ∑' l, r i j l := by
              rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.ofReal_mul (hP0 i j)]
              exact add_le_add (mul_le_mul_right (ih j) _) le_rfl
      refine (add_le_add le_rfl (Finset.sum_le_sum fun j _ => hle j)).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, add_left_comm, hab,
        ← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hP0 i j) (hB0 j),
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => mul_nonneg (hP0 i j) (hB0 j)) (hb i),
        add_comm (∑ j, _), ← S.green_step b i]
  have hle : ∀ i, ∑' l, g i l ≤ ENNReal.ofReal (B i) := by
    intro i
    refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
    refine le_trans ?_ (htr (s.sup List.length + 1) i)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l hl => ?_)) (ENNReal.sum_le_tsum s)
    rw [ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hl))]
  have hfin : ∀ i, ∑' l, g i l ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle i)
  have heq : ∀ i, ∑' l, g i l
      = ENNReal.ofReal (b i) + ∑ j, ENNReal.ofReal (S.net.P i j) * ∑' l, g j l := by
    intro i
    rw [list_split, h0, ← hab, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ENNReal.tsum_mul_left, add_comm, ← ENNReal.tsum_add]
    exact tsum_congr fun l => h1 i j l
  set w : S.V → ℝ := fun i => (∑' l, g i l).toReal with hw
  have hwrec : (1 - S.net.P).mulVec w = b := by
    funext i
    have h2 := congrArg ENNReal.toReal (heq i)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin j)),
      ENNReal.toReal_ofReal (hb i),
      ENNReal.toReal_sum fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin j)] at h2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP0 i _)] at h2
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    have h3 : (S.net.P.mulVec w) i = ∑ j, S.net.P i j * w j := rfl
    simp only [hw] at h3 ⊢
    linarith
  have hwB : w = B := by
    rw [hB, ← hwrec, Matrix.mulVec_mulVec, S.green_left, Matrix.one_mulVec]
  rw [← hwB]
  exact (ENNReal.ofReal_toReal (hfin x)).symm

/-! ### The probability of a marked exit -/

private lemma p1_ne_top (mark : ∀ i, Finset (S.A i)) (i : S.V) : S.p1 mark i ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun a _ => (S.net.p i).apply_ne_top a

private lemma pm_eq (mark : ∀ i, Finset (S.A i)) :
    S.pm mark = S.net.green.mulVec fun i => (S.p1 mark i).toReal := rfl

private lemma pm_nonneg (mark : ∀ i, Finset (S.A i)) (j : S.V) : 0 ≤ S.pm mark j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (S.green_pos j i) ENNReal.toReal_nonneg

private lemma pm_step (mark : ∀ i, Finset (S.A i)) (x : S.V) :
    S.pm mark x = (S.p1 mark x).toReal + ∑ j, S.net.P x j * S.pm mark j :=
  S.green_step (fun i => (S.p1 mark i).toReal) x

/-- A marked edge leads to the sink, so one jump from `i` marks or stays inside, not both. -/
private lemma p1_add_row (mark : ∀ i, Finset (S.A i)) (hm : S.SinkMarks mark) (i : S.V) :
    (S.p1 mark i).toReal + ∑ j, S.net.P i j ≤ 1 := by
  have h1 : ∑ a, (S.net.p i a).toReal = 1 := by
    have h2 : ∑ a, S.net.p i a = 1 := by
      rw [← (S.net.p i).tsum_coe]
      exact (tsum_eq_sum fun a ha => absurd (Finset.mem_univ a) ha).symm
    rw [← ENNReal.toReal_sum fun a _ => (S.net.p i).apply_ne_top a, h2, ENNReal.toReal_one]
  have h3 : (S.p1 mark i).toReal = ∑ a, if a ∈ mark i then (S.net.p i a).toReal else 0 := by
    rw [p1, ENNReal.toReal_sum fun a _ => (S.net.p i).apply_ne_top a, Finset.sum_ite_mem,
      Finset.univ_inter]
  have h4 : ∑ j, S.net.P i j
      = ∑ a, ∑ j, if S.net.head i a = some j then (S.net.p i a).toReal else 0 := by
    simp only [Net.P, Matrix.of_apply]
    exact Finset.sum_comm
  rw [h3, h4, ← Finset.sum_add_distrib, ← h1]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ mark i
  · simp [ha, hm i a ha]
  · rw [ite_eq_right ha, zero_add]
    cases h : S.net.head i a with
    | none => simp
    | some k => simp

private lemma pm_le_one (mark : ∀ i, Finset (S.A i)) (hm : S.SinkMarks mark) (j : S.V) :
    S.pm mark j ≤ 1 := by
  set e : S.V → ℝ := (1 - S.net.P).mulVec fun _ => 1 with he
  have h1 : S.net.green.mulVec e = fun _ => 1 := by
    rw [he, Matrix.mulVec_mulVec, S.green_left, Matrix.one_mulVec]
  have h2 : ∀ i, (S.p1 mark i).toReal ≤ e i := by
    intro i
    have h3 : e i = 1 - ∑ k, S.net.P i k := by
      rw [he, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      simp [Matrix.mulVec, dotProduct]
    have := S.p1_add_row mark hm i
    linarith
  calc S.pm mark j = ∑ i, S.net.green j i * (S.p1 mark i).toReal := rfl
    _ ≤ ∑ i, S.net.green j i * e i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (S.green_pos j i)
    _ = 1 := congrFun h1 j

/-! ### The two sums over the paths -/

private lemma sum_walk (mark : ∀ i, Finset (S.A i)) (x : S.V) :
    ∑' l, S.walkW mark (x :: l) = ENNReal.ofReal (S.pm mark x) := by
  refine S.path_sum (fun x l => S.walkW mark (x :: l)) (S.p1 mark) (fun _ _ _ => 0)
    (fun i => (S.p1 mark i).toReal) (fun _ => ENNReal.toReal_nonneg) (fun _ => rfl)
    (fun _ _ _ => (add_zero _).symm) (fun i => ?_) x
  simp [ENNReal.ofReal_toReal (S.p1_ne_top mark i)]

private lemma sum_walk_weight (mark : ∀ i, Finset (S.A i)) (x : S.V) :
    ∑' l, S.walkW mark (x :: l) * ENNReal.ofReal (((x :: l).map (S.pm mark)).sum)
      = ENNReal.ofReal ((S.net.green.mulVec fun j => S.pm mark j ^ 2) x) := by
  have hS : ∀ l : List S.V, 0 ≤ (l.map (S.pm mark)).sum := fun l =>
    List.sum_nonneg fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact S.pm_nonneg mark j
  refine S.path_sum
    (fun x l => S.walkW mark (x :: l) * ENNReal.ofReal (((x :: l).map (S.pm mark)).sum))
    (fun i => S.p1 mark i * ENNReal.ofReal (S.pm mark i))
    (fun i j l => ENNReal.ofReal (S.pm mark i)
      * (ENNReal.ofReal (S.net.P i j) * S.walkW mark (j :: l)))
    (fun i => S.pm mark i ^ 2) (fun _ => sq_nonneg _) (fun i => by simp [walkW])
    (fun i j l => ?_) (fun i => ?_) x
  · simp only [walkW]
    rw [List.map_cons, List.sum_cons, ENNReal.ofReal_add (S.pm_nonneg mark i) (hS _)]
    ring
  · have h1 : S.p1 mark i + ∑ j, ENNReal.ofReal (S.net.P i j) * ENNReal.ofReal (S.pm mark j)
        = ENNReal.ofReal (S.pm mark i) := by
      have hP0 := Least.P_nonneg S.net
      conv_rhs => rw [S.pm_step mark i]
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun j _ => mul_nonneg (hP0 i j) (S.pm_nonneg mark j)),
        ENNReal.ofReal_toReal (S.p1_ne_top mark i),
        ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hP0 i j) (S.pm_nonneg mark j)]
      simp only [ENNReal.ofReal_mul (hP0 i _)]
    have h2 : ∀ j, ∑' l, ENNReal.ofReal (S.pm mark i)
          * (ENNReal.ofReal (S.net.P i j) * S.walkW mark (j :: l))
        = ENNReal.ofReal (S.pm mark i)
          * (ENNReal.ofReal (S.net.P i j) * ENNReal.ofReal (S.pm mark j)) := fun j => by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, S.sum_walk mark j]
    rw [Finset.sum_congr rfl fun j _ => h2 j, ← Finset.mul_sum, mul_comm (S.p1 mark i), ← mul_add,
      h1, sq, ENNReal.ofReal_mul (S.pm_nonneg mark i)]

/-! ### Jensen's inequality over the paths -/

private lemma jensen_walk (mark : ∀ i, Finset (S.A i)) (x : S.V) (hx : 0 < S.pm mark x)
    (c : ℝ) (hc : 0 ≤ c) :
    ENNReal.ofReal (S.pm mark x * Real.exp (-c * S.Hx mark x))
      ≤ ∑' l, S.walkW mark (x :: l)
          * ENNReal.ofReal (Real.exp (-c * ((x :: l).map (S.pm mark)).sum)) := by
  set s : List S.V → ℝ := fun l => ((x :: l).map (S.pm mark)).sum with hs
  set w : List S.V → ℝ := fun l => (S.walkW mark (x :: l)).toReal with hw
  have hs0 : ∀ l, 0 ≤ s l := fun l => List.sum_nonneg fun a ha => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    exact S.pm_nonneg mark j
  have hw0 : ∀ l, 0 ≤ w l := fun l => ENNReal.toReal_nonneg
  have hfin : ∀ l, S.walkW mark (x :: l) ≠ ⊤ := fun l =>
    ne_top_of_le_ne_top (S.sum_walk mark x ▸ ENNReal.ofReal_ne_top)
      (ENNReal.le_tsum (f := fun l => S.walkW mark (x :: l)) l)
  have hsum : HasSum w (S.pm mark x) := by
    have h := ENNReal.hasSum_toReal (f := fun l => S.walkW mark (x :: l))
      (S.sum_walk mark x ▸ ENNReal.ofReal_ne_top)
    rwa [← ENNReal.tsum_toReal_eq hfin, S.sum_walk mark x,
      ENNReal.toReal_ofReal hx.le] at h
  have hH : S.Hx mark x * S.pm mark x = (S.net.green.mulVec fun j => S.pm mark j ^ 2) x :=
    div_mul_cancel₀ _ hx.ne'
  have hH0 : 0 ≤ (S.net.green.mulVec fun j => S.pm mark j ^ 2) x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (S.green_pos x j) (sq_nonneg _)
  have hsum2 : HasSum (fun l => w l * s l) (S.Hx mark x * S.pm mark x) := by
    have hf : ∑' l, S.walkW mark (x :: l) * ENNReal.ofReal (s l) ≠ ⊤ := by
      rw [S.sum_walk_weight mark x]; exact ENNReal.ofReal_ne_top
    have h := ENNReal.hasSum_toReal hf
    rw [← ENNReal.tsum_toReal_eq fun l => ENNReal.mul_ne_top (hfin l) ENNReal.ofReal_ne_top,
      S.sum_walk_weight mark x, ENNReal.toReal_ofReal hH0, ← hH] at h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hs0 _)] using h
  set m := S.Hx mark x with hm
  have htan : ∀ l, Real.exp (-c * m) * ((1 + c * m) * w l - c * (w l * s l))
      ≤ w l * Real.exp (-c * s l) := by
    intro l
    have h1 : Real.exp (-c * m) * (-c * (s l - m) + 1) ≤ Real.exp (-c * s l) := by
      have h2 := Real.add_one_le_exp (-c * (s l - m))
      have h3 : Real.exp (-c * s l) = Real.exp (-c * m) * Real.exp (-c * (s l - m)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h3]
      exact mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (hw0 l))
    ring
  have hsl : Summable fun l => w l * Real.exp (-c * s l) :=
    Summable.of_nonneg_of_le (fun l => mul_nonneg (hw0 l) (Real.exp_nonneg _))
      (fun l => mul_le_of_le_one_right (hw0 l) (Real.exp_le_one_iff.2 (by
        rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg hc (hs0 l))))) hsum.summable
  have hL := ((hsum.mul_left (1 + c * m)).sub (hsum2.mul_left c)).mul_left (Real.exp (-c * m))
  have hle := hL.tsum_eq ▸ hL.summable.tsum_le_tsum htan hsl
  have hval : Real.exp (-c * m) * ((1 + c * m) * S.pm mark x - c * (m * S.pm mark x))
      = S.pm mark x * Real.exp (-c * m) := by ring
  rw [hval] at hle
  refine (ENNReal.ofReal_le_ofReal hle).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (hw0 l) (Real.exp_nonneg _)) hsl]
  refine tsum_congr fun l => ?_
  rw [ENNReal.ofReal_mul (hw0 l), ENNReal.ofReal_toReal (hfin l)]

/-! ### The product along a path -/

private lemma exp_le_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.exp (-(2 * t)) ≤ 1 - t := by
  rw [Real.exp_neg]
  have h2 : 2 * t + 1 ≤ Real.exp (2 * t) := Real.add_one_le_exp _
  refine (inv_anti₀ (by linarith) h2).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

private lemma prod_bound (mark : ∀ i, Finset (S.A i)) (hm : S.SinkMarks mark) (θ : ℝ)
    (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) (γ : List S.V) :
    ENNReal.ofReal (Real.exp (-(4 * θ) * (γ.map (S.pm mark)).sum))
      ≤ ∏ j, (1 - ENNReal.ofReal θ * ENNReal.ofReal (S.pm mark j))
          ^ ((fun i => if i ∈ γ then 2 else 0 : S.V → ℕ) j) := by
  have hle : ∑ j ∈ γ.toFinset, S.pm mark j ≤ (γ.map (S.pm mark)).sum := by
    rw [Finset.sum_list_map_count]
    refine Finset.sum_le_sum fun j hj => ?_
    have hc : 1 ≤ γ.count j := List.count_pos_iff.2 (List.mem_toFinset.1 hj)
    rw [nsmul_eq_mul]
    exact le_mul_of_one_le_left (S.pm_nonneg mark j) (by exact_mod_cast hc)
  have hprod : ∏ j, (1 - ENNReal.ofReal θ * ENNReal.ofReal (S.pm mark j))
        ^ ((fun i => if i ∈ γ then 2 else 0 : S.V → ℕ) j)
      = ∏ j ∈ γ.toFinset, (1 - ENNReal.ofReal θ * ENNReal.ofReal (S.pm mark j)) ^ 2 := by
    rw [← Finset.prod_subset (Finset.subset_univ γ.toFinset) fun j _ hj => by
      simp [List.mem_toFinset.not.1 hj]]
    exact Finset.prod_congr rfl fun j hj => by simp [List.mem_toFinset.1 hj]
  have hfac : ∀ j, ENNReal.ofReal (Real.exp (-(4 * θ) * S.pm mark j))
      ≤ (1 - ENNReal.ofReal θ * ENNReal.ofReal (S.pm mark j)) ^ 2 := by
    intro j
    have hp0 := S.pm_nonneg mark j
    have hp1 := S.pm_le_one mark hm j
    have ht0 : 0 ≤ θ * S.pm mark j := mul_nonneg h0.le hp0
    have ht1 : θ * S.pm mark j ≤ 1 / 2 := (mul_le_of_le_one_right h0.le hp1).trans h1
    have h2 := exp_le_one_sub ht0 ht1
    rw [← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ht0,
      ← ENNReal.ofReal_pow (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-(4 * θ) * S.pm mark j) = Real.exp (-(2 * (θ * S.pm mark j))) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h3]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) h2 2
  rw [hprod]
  refine le_trans ?_ (Finset.prod_le_prod fun j _ => hfac j)
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => Real.exp_nonneg _, ← Real.exp_sum,
    ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hle (by linarith)

end Sys

/-- The lower bound for one added particle. -/
theorem PieceExit_holds : PieceExit := by
  intro _ hiter hratio hpath S mark hm h x hx θ hθ0 hθ1
  set z : ℝ≥0∞ := ENNReal.ofReal (1 - θ) with hz
  have hz0 : 0 < z := ENNReal.ofReal_pos.2 (by linarith)
  have hz1 : z ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  have hθz : 1 - z = ENNReal.ofReal θ := by
    rw [hz, ENNReal.ofReal_sub _ hθ0.le, ENNReal.ofReal_one]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.2 (by linarith))
  have hit := hiter S mark hm z hz0 hz1 h x
  rw [hθz] at hit
  conv_rhs => rw [← hit]
  refine add_le_add le_rfl ?_
  rw [mul_assoc, ENNReal.ofReal_mul hθ0.le, mul_assoc]
  refine mul_le_mul_right ?_ _
  have hJ : ENNReal.ofReal (S.pm mark x * Real.exp (-4 * θ * S.Hx mark x))
      ≤ ∑' l, S.walkW mark (x :: l)
          * ENNReal.ofReal (Real.exp (-(4 * θ) * ((x :: l).map (S.pm mark)).sum)) := by
    rw [show -4 * θ * S.Hx mark x = -(4 * θ) * S.Hx mark x by ring]
    exact S.jensen_walk mark x hx (4 * θ) (by linarith)
  refine (mul_le_mul_left hJ _).trans ?_
  rw [Sys.markedMean, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans ?_ (hpath S mark hm z hz0 hz1 h (x :: l))
  refine le_trans ?_ (hratio S mark hm z hz0 hz1 h fun i => if i ∈ x :: l then 2 else 0)
  rw [mul_comm, hθz]
  exact mul_le_mul_right (S.prod_bound mark hm θ hθ0 hθ1 (x :: l)) _

end ArwLower
