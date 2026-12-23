/-
The diagonal of the killed Green matrix is at most `2d` times the `l^1` distance to the complement.

With `f` the column of the Green matrix at `x`, the energy of `f` is `4 d f(x)`. A shortest path from
`x` to a point outside, run in both directions, carries at least twice the sum of the squared
increments, which by Cauchy-Schwarz is at least `2 f(x)^2 / n`.
-/
import ArwStacks.Restriction

open ArwMonotonicity ArwDensity
open scoped Classical Matrix

namespace ArwStacks

namespace Diag

open Restrict

variable {d : ℕ}

/-- The `l^1` distance. -/
def dist1 (z y : Site d) : ℕ := ∑ k, (z k - y k).natAbs

/-- The reverse of a step. -/
def rev (q : Fin d × Bool) : Fin d × Bool := (q.1, !q.2)

/-- The vector of a step. -/
def stepVec (q : Fin d × Bool) : Site d := Pi.single q.1 (if q.2 then 1 else -1)

lemma nbr_eq (z : Site d) (q : Fin d × Bool) : nbr z q = z + stepVec q := by
  funext k
  unfold nbr stepVec
  by_cases h : k = q.1
  · subst h
    simp
  · simp [h]

lemma nbr_rev (z : Site d) (q : Fin d × Bool) : nbr (nbr z q) (rev q) = z := by
  have h : stepVec q + stepVec (rev q) = (0 : Site d) := by
    unfold stepVec rev
    rw [← Pi.single_add]
    cases q.2 <;> simp
  rw [nbr_eq, nbr_eq, add_assoc, h, add_zero]

/-- A step which reduces the distance. -/
lemma exists_step (z y : Site d) (h : 0 < dist1 z y) :
    ∃ q, dist1 (nbr z q) y + 1 = dist1 z y := by
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 h)
  have hzk : z k ≠ y k := fun e => hk (by rw [e, sub_self, Int.natAbs_zero])
  refine ⟨(k, decide (z k < y k)), ?_⟩
  unfold dist1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun j => (z j - y j).natAbs) (Finset.mem_univ k)]
  have h1 : ∑ j ∈ Finset.univ.erase k, (nbr z (k, decide (z k < y k)) j - y j).natAbs
      = ∑ j ∈ Finset.univ.erase k, (z j - y j).natAbs := by
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold nbr
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : (nbr z (k, decide (z k < y k)) k - y k).natAbs + 1 = (z k - y k).natAbs := by
    unfold nbr
    rw [Function.update_self]
    by_cases hlt : z k < y k
    · simp only [hlt, decide_true, ite_true]
      omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]
      omega
  rw [h1]
  omega

/-- The energy of a function which vanishes off `D` and solves `f - avg f = delta_x` on `D`. -/
lemma sq_le (hd : 1 ≤ d) (D : Finset (Site d)) (x y : Site d) (hx : x ∈ D) (hy : y ∉ D)
    (f : Site d → ℝ) (hf0 : ∀ z ∉ D, f z = 0)
    (hf : ∀ z ∈ D, f z - nbrAvg f z = if z = x then 1 else 0) :
    f x ^ 2 ≤ 2 * (d : ℝ) * (dist1 x y : ℝ) * f x := by
  have hd0 : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have : NeZero d := ⟨by omega⟩
  set n := dist1 x y with hn
  -- the shortest path
  set step : Site d → Fin d × Bool := fun z =>
    if h : ∃ q, dist1 (nbr z q) y + 1 = dist1 z y then h.choose else (0, true) with hstep
  set p : ℕ → Site d := fun i => (fun z => nbr z (step z))^[i] x with hp
  have hps : ∀ i, p (i + 1) = nbr (p i) (step (p i)) := fun i => by
    simp only [hp, Function.iterate_succ_apply']
  have hdist : ∀ i, i ≤ n → dist1 (p i) y + i = n := by
    intro i
    induction i with
    | zero => intro _; simp [hp, hn]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 : ∃ q, dist1 (nbr (p i) q) y + 1 = dist1 (p i) y := exists_step _ _ (by omega)
      have h3 : dist1 (p (i + 1)) y + 1 = dist1 (p i) y := by
        rw [hps]
        simp only [hstep, dite_eq_left h2]
        exact h2.choose_spec
      omega
  have hpn : p n = y := by
    have h1 : dist1 (p n) y = 0 := by have := hdist n le_rfl; omega
    funext k
    have h2 := (Finset.sum_eq_zero_iff.1 h1) k (Finset.mem_univ _)
    omega
  -- all sums over one finite set
  set W : Finset (Site d) := D ∪ Finset.univ.biUnion (fun q => D.image fun z => nbr z q)
    ∪ (Finset.range (n + 1)).image p with hW
  have hDW : D ⊆ W := fun z hz => Finset.mem_union_left _ (Finset.mem_union_left _ hz)
  have hnbrW : ∀ z ∈ D, ∀ q, nbr z q ∈ W := fun z hz q =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨q, Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩))
  have hpW : ∀ i, i ≤ n → p i ∈ W := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have htsum : ∀ g : Site d → ℝ, (∀ z ∉ W, g z = 0) → ∑' z, g z = ∑ z ∈ W, g z :=
    fun g hg => tsum_eq_sum hg
  have hsummable : ∀ g : Site d → ℝ, (∀ z ∉ W, g z = 0) → Summable g :=
    fun g hg => summable_of_ne_finset_zero hg
  have hfW : ∀ z ∉ W, f z = 0 := fun z hz => hf0 z fun h => hz (hDW h)
  -- the energy identity
  have hq : ∀ q : Fin d × Bool, ∑ z ∈ W, (f z - f (nbr z q)) ^ 2
      = 2 * ∑ z ∈ D, f z * (f z - f (nbr z q)) := by
    intro q
    have hshift0 : ∀ z ∉ W, f (nbr z q) ^ 2 = 0 := by
      intro z hz
      rw [hf0, zero_pow two_ne_zero]
      intro h
      apply hz
      have := hnbrW _ h (rev q)
      rwa [nbr_rev] at this
    have hsq0 : ∀ z ∉ W, f z ^ 2 = 0 := fun z hz => by rw [hfW z hz, zero_pow two_ne_zero]
    have hmix0 : ∀ z ∉ W, f z * f (nbr z q) = 0 := fun z hz => by rw [hfW z hz, zero_mul]
    have htr : ∑ z ∈ W, f (nbr z q) ^ 2 = ∑ z ∈ W, f z ^ 2 := by
      rw [← htsum _ hshift0, ← htsum _ hsq0]
      simp only [nbr_eq]
      exact (Equiv.addRight (stepVec q)).tsum_eq fun z => f z ^ 2
    have h1 : ∑ z ∈ W, (f z - f (nbr z q)) ^ 2
        = ∑ z ∈ W, f z ^ 2 - 2 * ∑ z ∈ W, f z * f (nbr z q) + ∑ z ∈ W, f (nbr z q) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have h2 : ∑ z ∈ D, f z * (f z - f (nbr z q))
        = ∑ z ∈ W, f z ^ 2 - ∑ z ∈ W, f z * f (nbr z q) := by
      rw [← Finset.sum_sub_distrib,
        ← Finset.sum_subset hDW (f := fun z => f z ^ 2 - f z * f (nbr z q))
          (fun z _ hz => by rw [hf0 z hz]; ring)]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h1, h2, htr]
    ring
  have henergy : ∑ q : Fin d × Bool, ∑ z ∈ W, (f z - f (nbr z q)) ^ 2
      = 4 * (d : ℝ) * f x := by
    simp only [hq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ z ∈ D, ∑ q : Fin d × Bool, f z * (f z - f (nbr z q))
        = if z = x then 2 * (d : ℝ) * f x else 0 := by
      intro z hz
      have h2 : ∑ q : Fin d × Bool, (f z - f (nbr z q)) = 2 * (d : ℝ) * (f z - nbrAvg f z) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        unfold nbrAvg
        rw [mul_sub, mul_div_cancel₀ _ hd0.ne']
        simp [mul_comm]
      rw [← Finset.mul_sum, h2, hf z hz]
      split
      · rename_i h
        rw [h]
        ring
      · ring
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' D x, ite_eq_left hx]
    ring
  -- the path carries part of the energy
  set F : Site d × (Fin d × Bool) → ℝ := fun a => (f a.1 - f (nbr a.1 a.2)) ^ 2 with hF
  set T1 := (Finset.range n).image fun i => (p i, step (p i)) with hT1
  set T2 := (Finset.range n).image fun i => (p (i + 1), rev (step (p i))) with hT2
  have hinj : ∀ i j, i ≤ n → j ≤ n → p i = p j → i = j := by
    intro i j hi hj h
    have h1 := hdist i hi
    have h2 := hdist j hj
    rw [h] at h1
    omega
  have hinj1 : Set.InjOn (fun i => (p i, step (p i))) (Finset.range n : Set ℕ) := by
    intro i hi j hj h
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hinj i j hi.le hj.le (congrArg Prod.fst h)
  have hinj2 : Set.InjOn (fun i => (p (i + 1), rev (step (p i)))) (Finset.range n : Set ℕ) := by
    intro i hi j hj h
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    have := hinj (i + 1) (j + 1) hi hj (congrArg Prod.fst h)
    omega
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, hj, h⟩ := Finset.mem_image.1 h2
    rw [Finset.mem_range] at hi hj
    have hpt : p (j + 1) = p i := congrArg Prod.fst h
    have hdir : rev (step (p j)) = step (p i) := congrArg Prod.snd h
    have hij := hinj (j + 1) i hj hi.le hpt
    have hback : p (i + 1) = p j := by
      rw [hps i, ← hdir, ← hpt, hps j, nbr_rev]
    have := hinj (i + 1) j hi hj.le hback
    omega
  have hsub : T1 ∪ T2 ⊆ W ×ˢ (Finset.univ : Finset (Fin d × Bool)) := by
    intro a ha
    refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.1 ha with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      exact hpW i (Finset.mem_range.1 hi).le
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      exact hpW (i + 1) (Finset.mem_range.1 hi)
  set S : ℝ := ∑ i ∈ Finset.range n, (f (p i) - f (p (i + 1))) ^ 2 with hS
  have h1 : ∑ a ∈ T1, F a = S := by
    rw [hT1, Finset.sum_image hinj1]
    exact Finset.sum_congr rfl fun i _ => by simp only [hF, ← hps]
  have h2 : ∑ a ∈ T2, F a = S := by
    rw [hT2, Finset.sum_image hinj2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hF, hps i, nbr_rev]
    ring
  have hlow : 2 * S ≤ 4 * (d : ℝ) * f x := by
    have h3 : ∑ a ∈ T1 ∪ T2, F a ≤ ∑ a ∈ W ×ˢ (Finset.univ : Finset (Fin d × Bool)), F a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => sq_nonneg _
    rw [Finset.sum_union hdisj, h1, h2, Finset.sum_product_right] at h3
    rw [← henergy, two_mul]
    exact h3
  have htel : ∑ i ∈ Finset.range n, (f (p i) - f (p (i + 1))) = f x := by
    rw [Finset.sum_range_sub' (fun i => f (p i)), hpn, hf0 y hy, sub_zero]
    rfl
  have hcs : f x ^ 2 ≤ (n : ℝ) * S := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => f (p i) - f (p (i + 1)))
    rwa [htel, Finset.card_range] at this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hlow hn0]

end Diag

/-- `DiagDist`. -/
theorem DiagDist_holds : DiagDist := by
  intro d hd D x y hy
  have : NeZero d := ⟨by omega⟩
  set v : D → ℝ := Pi.single x 1 with hv
  set f : Site d → ℝ := ext0 D (pot d D v) with hfdef
  have hpot : ∀ z : D, pot d D v z = greenMat d D z x := by
    intro z
    unfold pot
    rw [hv, Matrix.mulVec_single_one]
    rfl
  have hf0 : ∀ z ∉ D, f z = 0 := fun z hz => dite_eq_right hz
  have hfD : (fun j : D => f j) = pot d D v := funext fun j => dite_eq_left j.2
  have hf : ∀ z ∈ D, f z - nbrAvg f z = if z = (x : Site d) then 1 else 0 := by
    intro z hz
    have h1 := Restrict.pot_eq D v ⟨z, hz⟩
    rw [← hfD, Restrict.walk_mulVec D f hf0] at h1
    rw [h1, hv, Pi.single_apply]
    exact if_congr Subtype.ext_iff rfl rfl
  have hfx : f x = greenMat d D x x := by
    rw [← hpot x]
    exact congrFun hfD x
  have h := Diag.sq_le hd D x y x.2 hy f hf0 hf
  rw [hfx] at h
  have hsum : (Diag.dist1 (x : Site d) y : ℝ) = ∑ k, |((x : Site d) k : ℝ) - (y k : ℝ)| := by
    unfold Diag.dist1
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  rw [hsum] at h
  have h0 : 0 ≤ 2 * (d : ℝ) * ∑ k, |((x : Site d) k : ℝ) - (y k : ℝ)| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => abs_nonneg _)
  by_cases hg : 0 < greenMat d D x x
  · rw [sq] at h
    exact le_of_mul_le_mul_right h hg
  · exact le_trans (not_lt.1 hg) h0

end ArwStacks
