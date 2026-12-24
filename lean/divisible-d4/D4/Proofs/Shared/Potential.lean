/-
Potentials of charges on a finite set in dimension four: the equation they
satisfy, their decay at infinity, the minimum principle against a nonnegative
superharmonic majorant, and the passage from an ordering of potentials to an
ordering of total charges.

The equilibrium charge `e_Q`, with `G_Q e_Q = 1` and `e_Q ≥ 0`, is taken as
the charge of the obstacle `1`; its potential is `1` on `Q` by the minimum
principle.
-/
import D4.Pieces.Heat
import D4.Proofs.Shared.Green4

open MeasureTheory Filter
open scoped Topology

namespace D4

lemma shared_pot_green_rec (x y : Z4) :
    greenM x y = (if x = y then 1 else 0) +
      LatticeProb.walkOp (fun z => greenM z y) x := by
  have hs : ∀ z : Z4, Summable fun k : ℕ => Sandpile.heatKernel 4 k z y :=
    fun z => shared_heat4_summable z y
  have hrec : ∀ k : ℕ, Sandpile.heatKernel 4 (k + 1) x y =
      (∑ i : Fin 4, (Sandpile.heatKernel 4 k (x + LatticeProb.unit i) y +
        Sandpile.heatKernel 4 k (x - LatticeProb.unit i) y)) / (2 * ((4 : ℕ) : ℝ)) :=
    fun k => rfl
  have h0 : Sandpile.heatKernel 4 0 x y = if x = y then 1 else 0 := rfl
  show ∑' k : ℕ, Sandpile.heatKernel 4 k x y = _
  rw [(hs x).tsum_eq_zero_add, h0]
  congr 1
  simp only [hrec, LatticeProb.walkOp, LatticeProb.nbrSum, greenM, Sandpile.green]
  rw [tsum_div_const, Summable.tsum_finsetSum (fun i _ => (hs _).add (hs _))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Summable.tsum_add (hs _) (hs _)

lemma shared_pot_heat_tendsto (y : Z4) (k : ℕ) :
    Tendsto (fun x => Sandpile.heatKernel 4 k x y) cofinite (𝓝 0) := by
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Set.finite_singleton y).compl_mem_cofinite] with x hx
    exact (ite_eq_right (show x ≠ y from hx)).symm
  | succ k ih =>
    have hshift : ∀ v : Z4,
        Tendsto (fun x => Sandpile.heatKernel 4 k (x + v) y) cofinite (𝓝 0) :=
      fun v => ih.comp (add_left_injective v).tendsto_cofinite
    have h := (tendsto_finsetSum Finset.univ fun (i : Fin 4) _ =>
      (hshift (LatticeProb.unit i)).add (hshift (-LatticeProb.unit i))).div_const
        (2 * ((4 : ℕ) : ℝ))
    simp only [add_zero, Finset.sum_const_zero, zero_div, ← sub_eq_add_neg] at h
    exact h

lemma shared_pot_green_tendsto (y : Z4) :
    Tendsto (fun x => greenM x y) cofinite (𝓝 0) := by
  obtain ⟨C, c, hC, hc, h⟩ := Sandpile.External.gaussianUpper 4 (by norm_num)
  have hb : Summable fun k : ℕ => if k = 0 then (1 : ℝ) else C * ((k : ℝ) ^ 2)⁻¹ := by
    rw [← summable_nat_add_iff 1]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    exact (summable_nat_add_iff 1).2
      ((Real.summable_nat_pow_inv.2 one_lt_two).mul_left C)
  have hle : ∀ (x : Z4) (k : ℕ), ‖Sandpile.heatKernel 4 k x y‖ ≤
      if k = 0 then (1 : ℝ) else C * ((k : ℝ) ^ 2)⁻¹ := by
    intro x k
    rw [Real.norm_of_nonneg (Sandpile.heatKernel_nonneg _ _ _)]
    split_ifs with hk
    · subst hk
      change (if x = y then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    · refine (h k (Nat.one_le_iff_ne_zero.2 hk) x y).trans ?_
      have e : (k : ℝ) ^ (-((4 : ℕ) : ℝ) / 2) = ((k : ℝ) ^ 2)⁻¹ := by
        rw [show (-((4 : ℕ) : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
      rw [e]
      refine mul_le_of_le_one_right (mul_nonneg hC.le (by positivity))
        (Real.exp_le_one_iff.2 ?_)
      rw [neg_mul, neg_div]
      exact neg_nonpos.2 (div_nonneg (mul_nonneg hc.le (sq_nonneg _)) (Nat.cast_nonneg _))
  have := tendsto_tsum_of_dominated_convergence hb (fun k => shared_pot_heat_tendsto y k)
    (Eventually.of_forall hle)
  rw [tsum_zero] at this
  exact this

lemma shared_pot_tendsto (Q : Finset Z4) (q : Z4 → ℝ) :
    Tendsto (greenOn Q q) cofinite (𝓝 0) := by
  have h := tendsto_finsetSum Q fun y _ => (shared_pot_green_tendsto y).mul_const (q y)
  simp only [zero_mul, Finset.sum_const_zero] at h
  exact h

lemma shared_pot_nonneg {Q : Finset Z4} {q : Z4 → ℝ} (hq : ∀ y ∈ Q, 0 ≤ q y) (x : Z4) :
    0 ≤ greenOn Q q x :=
  Finset.sum_nonneg fun y hy => mul_nonneg (shared_green4_nonneg _ _) (hq y hy)

lemma shared_pot_add (Q : Finset Z4) (q q' : Z4 → ℝ) (x : Z4) :
    greenOn Q (fun y => q y + q' y) x = greenOn Q q x + greenOn Q q' x := by
  simp only [greenOn, mul_add, Finset.sum_add_distrib]

lemma shared_pot_walkOp_add (u v : Z4 → ℝ) (x : Z4) :
    LatticeProb.walkOp (fun z => u z + v z) x =
      LatticeProb.walkOp u x + LatticeProb.walkOp v x := by
  simp only [LatticeProb.walkOp, LatticeProb.nbrSum, Finset.sum_add_distrib]
  ring

lemma shared_pot_walkOp_sub (u v : Z4 → ℝ) (x : Z4) :
    LatticeProb.walkOp (fun z => u z - v z) x =
      LatticeProb.walkOp u x - LatticeProb.walkOp v x := by
  simp only [LatticeProb.walkOp, LatticeProb.nbrSum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

/-- `(I - P) G_Q q = q 1_Q`. -/
lemma shared_pot_eq (Q : Finset Z4) (q : Z4 → ℝ) (x : Z4) :
    greenOn Q q x = LatticeProb.walkOp (greenOn Q q) x + if x ∈ Q then q x else 0 := by
  have hlin : LatticeProb.walkOp (greenOn Q q) x =
      ∑ y ∈ Q, LatticeProb.walkOp (fun z => greenM z y) x * q y := by
    simp only [LatticeProb.walkOp, LatticeProb.nbrSum, greenOn, div_mul_eq_mul_div,
      ← Finset.sum_div, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 2 <;> exact Finset.sum_comm
  have hδ : (if x ∈ Q then q x else 0) = ∑ y ∈ Q, (if x = y then (1 : ℝ) else 0) * q y := by
    simp [ite_mul]
  rw [hlin, hδ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [shared_pot_green_rec x y]
  ring

lemma shared_pot_superharmonic {Q : Finset Z4} {q : Z4 → ℝ} (hq : ∀ y ∈ Q, 0 ≤ q y) (x : Z4) :
    LatticeProb.walkOp (greenOn Q q) x ≤ greenOn Q q x := by
  have h := shared_pot_eq Q q x
  have : (0 : ℝ) ≤ if x ∈ Q then q x else 0 := by
    split_ifs with hx
    · exact hq x hx
    · exact le_rfl
  linarith

/-- The minimum principle: a nonnegative superharmonic function which lies above
the potential on the positive charges lies above it everywhere. -/
lemma shared_pot_le_of_superharmonic {Q : Finset Z4} {q v : Z4 → ℝ}
    (hq : ∀ y ∈ Q, 0 ≤ q y) (hv : ∀ x, 0 ≤ v x)
    (hsup : ∀ x, LatticeProb.walkOp v x ≤ v x)
    (hsupp : ∀ x ∈ Q, 0 < q x → greenOn Q q x ≤ v x) (x : Z4) :
    greenOn Q q x ≤ v x := by
  by_contra hx
  set w : Z4 → ℝ := fun z => v z - greenOn Q q z with hw
  have hx0 : w x < 0 := by simp only [hw]; linarith [not_le.1 hx]
  have hfin : {z | w z ≤ w x}.Finite := by
    have h := (shared_pot_tendsto Q q).eventually_lt_const (show 0 < -w x by linarith)
    refine (eventually_cofinite.1 h).subset fun z hz => ?_
    have hz' : v z - greenOn Q q z ≤ w x := hz
    have := hv z
    simp only [Set.mem_ofPred_eq, not_lt]
    linarith
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ w hfin ⟨x, le_refl (w x)⟩
  have hglob : ∀ z, w m ≤ w z := fun z => by
    by_cases hz : w z ≤ w x
    · exact hmin z hz
    · exact le_trans hm (le_of_lt (not_le.1 hz))
  have hMfin : {z | w z = w m}.Finite :=
    hfin.subset fun z (hz : w z = w m) => hz.le.trans hm
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image _ (fun z : Z4 => z 0) hMfin ⟨m, rfl⟩
  have ha' : w a = w m := ha
  have haneg : w a < 0 := ha' ▸ lt_of_le_of_lt hm hx0
  have hzero : (if a ∈ Q then q a else 0) = 0 := by
    split_ifs with haQ
    · refine le_antisymm (not_lt.1 fun hpos => ?_) (hq a haQ)
      have := hsupp a haQ hpos
      simp only [hw] at haneg
      linarith
    · rfl
  have hwalk : LatticeProb.walkOp w a ≤ w m := by
    have e := shared_pot_eq Q q a
    rw [hzero, add_zero] at e
    rw [← ha', show w = fun z => v z - greenOn Q q z from hw, shared_pot_walkOp_sub]
    linarith [hsup a]
  have hsum : ∑ i : Fin 4, ((w (a + LatticeProb.unit i) - w m) +
      (w (a - LatticeProb.unit i) - w m)) ≤ 0 := by
    have e : ∑ i : Fin 4, ((w (a + LatticeProb.unit i) - w m) +
        (w (a - LatticeProb.unit i) - w m)) =
        8 * (LatticeProb.walkOp w a - w m) := by
      simp only [LatticeProb.walkOp, LatticeProb.nbrSum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    rw [e]
    linarith
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      0 ≤ (w (a + LatticeProb.unit i) - w m) + (w (a - LatticeProb.unit i) - w m) :=
    fun i _ => add_nonneg (sub_nonneg.2 (hglob _)) (sub_nonneg.2 (hglob _))
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
    (le_antisymm hsum (Finset.sum_nonneg hnn)) 0 (Finset.mem_univ _)
  have hnext : w (a + LatticeProb.unit 0) = w m := by
    linarith [hglob (a + LatticeProb.unit 0), hglob (a - LatticeProb.unit 0)]
  have := hmax _ (show a + LatticeProb.unit 0 ∈ {z | w z = w m} from hnext)
  simp [LatticeProb.unit] at this

/-- The equilibrium charge of `Q`. -/
lemma shared_pot_equilibrium (h1 : C01_charge) (Q : Finset Z4) :
    ∃ e : Z4 → ℝ, (∀ x ∈ Q, 0 ≤ e x) ∧ ∀ x ∈ Q, greenOn Q e x = 1 := by
  obtain ⟨-, ⟨-, he⟩, -⟩ := h1 Q (fun _ => 1)
  set e := charge Q (fun _ => 1)
  have hnn : ∀ x ∈ Q, 0 ≤ e x := fun x hx => (he x hx).1
  have hone : ∀ x : Z4, LatticeProb.walkOp (fun _ : Z4 => (1 : ℝ)) x ≤ 1 := by
    intro x
    norm_num [LatticeProb.walkOp, LatticeProb.nbrSum]
  refine ⟨e, hnn, fun x hx => le_antisymm ?_ (he x hx).2.1⟩
  refine shared_pot_le_of_superharmonic (v := fun _ => 1) hnn (fun _ => zero_le_one) hone
    (fun z hz hpos => ?_) x
  rcases mul_eq_zero.1 (he z hz).2.2 with h | h
  · exact absurd h hpos.ne'
  · exact (sub_eq_zero.1 h).le

/-- A potential ordering on `Q` gives a total charge ordering. -/
lemma shared_pot_total_le (h1 : C01_charge) (Q : Finset Z4) (q q' : Z4 → ℝ)
    (h : ∀ x ∈ Q, greenOn Q q x ≤ greenOn Q q' x) :
    ∑ x ∈ Q, q x ≤ ∑ x ∈ Q, q' x := by
  obtain ⟨e, he, heq⟩ := shared_pot_equilibrium h1 Q
  have swap : ∀ f : Z4 → ℝ, ∑ x ∈ Q, f x = ∑ y ∈ Q, e y * greenOn Q f y := by
    intro f
    calc ∑ x ∈ Q, f x = ∑ x ∈ Q, f x * greenOn Q e x :=
          Finset.sum_congr rfl fun x hx => by rw [heq x hx, mul_one]
      _ = ∑ x ∈ Q, ∑ y ∈ Q, f x * (greenM x y * e y) := by
          simp only [greenOn, Finset.mul_sum]
      _ = ∑ y ∈ Q, ∑ x ∈ Q, f x * (greenM x y * e y) := Finset.sum_comm
      _ = ∑ y ∈ Q, e y * greenOn Q f y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [greenOn, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [shared_green4_symm x y]
          ring
  rw [swap q, swap q']
  exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h y hy) (he y hy)

end D4
