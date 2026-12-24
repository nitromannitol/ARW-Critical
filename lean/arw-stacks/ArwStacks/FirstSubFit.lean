/-
`SubFit` of `FirstCut.lean`: a potential close to a quadratic polynomial near `A` is the potential
of a constant on `A` (l.602-605).
-/
import ArwStacks.FirstCut
import ArwStacks.Restriction

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Fi

/-- The two neighbours in one direction of a monomial of degree at most `2`. -/
private lemma second_diff {d : ℕ} (m : Fin d → ℕ) (hm : ∑ k, m k ≤ 2) (i : Fin d) :
    ∃ c : ℝ, ∀ x : Site d,
      (∏ k, ((nbr x (i, true) k : ℤ) : ℝ) ^ m k) + (∏ k, ((nbr x (i, false) k : ℤ) : ℝ) ^ m k)
        = 2 * (∏ k, (x k : ℝ) ^ m k) + c := by
  have hsplit : ∀ (x : Site d) (s : Bool),
      (∏ k, ((nbr x (i, s) k : ℤ) : ℝ) ^ m k)
        = ((x i : ℝ) + if s then 1 else -1) ^ m i
          * ∏ k ∈ Finset.univ.erase i, (x k : ℝ) ^ m k := by
    intro x s
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · cases s <;> simp [nbr]
    · refine Finset.prod_congr rfl fun k hk => ?_
      simp [nbr, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hsum := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
  refine ⟨if m i = 2 then 2 else 0, fun x => ?_⟩
  rw [hsplit, hsplit, ← Finset.mul_prod_erase _ (fun k => (x k : ℝ) ^ m k) (Finset.mem_univ i)]
  have hmi : m i = 0 ∨ m i = 1 ∨ m i = 2 := by omega
  rcases hmi with h | h | h
  · simp [h]; ring
  · simp [h]; ring
  · have h0 : ∀ k ∈ Finset.univ.erase i, m k = 0 := by
      intro k hk
      exact Finset.sum_eq_zero_iff.1 (show ∑ k ∈ Finset.univ.erase i, m k = 0 by omega) k hk
    have h1 : ∏ k ∈ Finset.univ.erase i, (x k : ℝ) ^ m k = 1 :=
      Finset.prod_eq_one fun k hk => by rw [h0 k hk, pow_zero]
    simp [h, h1]; ring

/-- A quadratic polynomial differs from its average over the neighbours by a constant. -/
private lemma ev_sub_nbrAvg {d : ℕ} [NeZero d] (q : MvPolynomial (Fin d) ℝ)
    (hq : q.totalDegree ≤ 2) : ∃ c : ℝ, ∀ x : Site d, ev d q x - nbrAvg (ev d q) x = c := by
  have hdeg : ∀ m ∈ q.support, ∑ k, m k ≤ 2 := by
    intro m hm
    have := (MvPolynomial.le_totalDegree hm).trans hq
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  have h : ∀ m ∈ q.support, ∀ i : Fin d, ∃ c : ℝ, ∀ x : Site d,
      (∏ k, ((nbr x (i, true) k : ℤ) : ℝ) ^ m k) + (∏ k, ((nbr x (i, false) k : ℤ) : ℝ) ^ m k)
        = 2 * (∏ k, (x k : ℝ) ^ m k) + c := fun m hm i => second_diff _ (hdeg m hm) i
  choose! c hc using h
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hev : ∀ x : Site d, ev d q x
      = ∑ m ∈ q.support, q.coeff m * ∏ k, (x k : ℝ) ^ m k := fun x =>
    MvPolynomial.eval_eq' _ _
  refine ⟨-(∑ i : Fin d, ∑ m ∈ q.support, q.coeff m * c m i) / (2 * d), fun x => ?_⟩
  have hsum : ∑ p : Fin d × Bool, ev d q (nbr x p)
      = 2 * d * ev d q x + ∑ i : Fin d, ∑ m ∈ q.support, q.coeff m * c m i := by
    have h1 : ∀ i : Fin d, ∑ s : Bool, ev d q (nbr x (i, s))
        = 2 * ev d q x + ∑ m ∈ q.support, q.coeff m * c m i := by
      intro i
      rw [Fintype.sum_bool, hev, hev, hev, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← mul_add, hc m hm i x]
      ring
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold nbrAvg
  rw [hsum]
  field_simp
  ring

theorem SubFit_of : SubFit := by
  intro d _ V A hAV v q hq hnb e he
  obtain ⟨c, hc⟩ := ev_sub_nbrAvg q hq
  refine ⟨c, ?_⟩
  set f : Site d → ℝ := ext0 V (pot d V v) with hf
  set g : Site d → ℝ := fun x => f x - ev d q x with hg
  have hfV : ∀ x (hx : x ∈ V), f x = pot d V v ⟨x, hx⟩ := fun x hx => by
    simp only [hf, ext0, hx, dite_true]
  have hfout : ∀ x ∉ V, f x = 0 := fun x hx => by simp only [hf, ext0, hx, dite_false]
  have hnear : ∀ x (hx : x ∈ V), x ∈ A ∨ (∃ y ∈ A, Adj y x) → |g x| ≤ e := by
    intro x hx h
    have := he ⟨x, hx⟩ h
    rwa [← hfV x hx] at this
  -- `(1 - walk) f = v` at the sites of `V`
  have hfv : ∀ x (hx : x ∈ V), f x - nbrAvg f x = v ⟨x, hx⟩ := by
    intro x hx
    have h1 := Restrict.pot_eq V v ⟨x, hx⟩
    have h2 := Restrict.walk_mulVec V f hfout ⟨x, hx⟩
    have h3 : (fun j : V => f j) = pot d V v := funext fun j => hfV j.1 j.2
    rw [h3] at h2
    rwa [h2, ← hfV x hx] at h1
  set gA : A → ℝ := fun x => g x.1 with hgA
  set w : A → ℝ := pot d A (fun y => v ⟨y.1, hAV y.2⟩ - c) with hw
  set u : A → ℝ := gA - w with hu
  -- the part of `g` outside `A`
  set out : Site d → ℝ := fun x => if x ∈ A then 0 else g x with hout
  set inn : Site d → ℝ := fun x => if x ∈ A then g x else 0 with hinn
  have hstep : ∀ x : A, u x - (walk d A *ᵥ u) x = nbrAvg out x.1 := by
    intro x
    have h1 := Restrict.walk_mulVec A inn (fun y hy => by simp only [hinn, hy, ite_false]) x
    have h2 : (fun j : A => inn j) = gA := funext fun j => by simp only [hinn, hgA, j.2, ite_true]
    rw [h2] at h1
    have h3 := Restrict.pot_eq A (fun y => v ⟨y.1, hAV y.2⟩ - c) x
    rw [← hw] at h3
    have h4 : nbrAvg inn x.1 + nbrAvg out x.1 = nbrAvg g x.1 := by
      unfold nbrAvg
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hinn, hout]
      split <;> simp
    have h5 : g x.1 - nbrAvg g x.1 = v ⟨x.1, hAV x.2⟩ - c := by
      have h6 : nbrAvg g x.1 = nbrAvg f x.1 - nbrAvg (ev d q) x.1 := by
        unfold nbrAvg
        rw [← sub_div, ← Finset.sum_sub_distrib]
      have := hfv x.1 (hAV x.2)
      have := hc x.1
      simp only [hg] at h6 ⊢
      linarith
    rw [hu, Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, h1]
    have : gA x = g x.1 := rfl
    linarith
  -- the maximum principle
  have hbound : ∀ x : A, |u x| ≤ e := by
    intro x0
    have he0 : 0 ≤ e := (abs_nonneg _).trans (hnear x0.1 (hAV x0.2) (Or.inl x0.2))
    set one : Site d → ℝ := fun x => if x ∈ A then e else 0 with hone
    set rest : Site d → ℝ := fun x => if x ∈ A then 0 else e with hrest
    have hE : ∀ x : A, e - (walk d A *ᵥ fun _ => e) x = nbrAvg rest x.1 := by
      intro x
      have h1 := Restrict.walk_mulVec A one (fun y hy => by simp only [hone, hy, ite_false]) x
      have h2 : (fun j : A => one j) = fun _ => e := funext fun j => by
        simp only [hone, j.2, ite_true]
      rw [h2] at h1
      have h3 : nbrAvg one x.1 + nbrAvg rest x.1 = e := by
        unfold nbrAvg
        rw [← add_div, ← Finset.sum_add_distrib]
        have : ∀ p : Fin d × Bool, one (nbr x.1 p) + rest (nbr x.1 p) = e := by
          intro p
          simp only [hone, hrest]
          split <;> simp
        rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
        have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
        push_cast
        field_simp
      rw [h1]
      linarith
    have habs : ∀ x : A, |nbrAvg out x.1| ≤ nbrAvg rest x.1 := by
      intro x
      unfold nbrAvg
      rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 * d by positivity)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      simp only [hout, hrest]
      split_ifs with h
      · simp
      · exact hnear _ (hnb x.1 x.2 p) (Or.inr ⟨x.1, x.2, (Restrict.adj_iff _ _).2 ⟨p, rfl⟩⟩)
    have h1 := Restrict.nonneg_of_super A ((fun _ => e) - u) (fun x => by
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply]
      have := hE x
      have := hstep x
      have := (abs_le.1 (habs x)).2
      linarith) x0
    have h2 := Restrict.nonneg_of_super A ((fun _ => e) + u) (fun x => by
      rw [Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
      have := hE x
      have := hstep x
      have := (abs_le.1 (habs x)).1
      linarith) x0
    rw [Pi.sub_apply] at h1
    rw [Pi.add_apply] at h2
    rw [abs_le]
    constructor <;> linarith
  intro x
  have h1 := abs_le.1 (hbound x)
  have h2 := abs_le.1 (hnear x.1 (hAV x.2) (Or.inl x.2))
  have h3 : u x = g x.1 - w x := rfl
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Fi

end ArwStacks
