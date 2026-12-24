/-
A function on the cube of the coordinates is the sum of its centred coefficients, and a function
which does not read `j` has none with `j`. Hence a flag at `j` times such a function is a
combination of observables.

Text: line 215.
-/
import LongRange.StageBReleaseBasic

open ArwMonotonicity ArwDensity

namespace ArwLongrange.StageB.Release

variable {V : Type} [Fintype V] [DecidableEq V]

lemma cube_interp (ρ : V → ℝ) (f : (V → Bool) → ℝ) (x : V → Bool) :
    ∑ B : Finset V, cf ρ f B * ∏ i ∈ B, ((if x i then (1 : ℝ) else 0) - ρ i) = f x := by
  have key : ∀ y : V → Bool, ∑ B : Finset V,
      (∏ i, if i ∈ B then (if y i then (1 : ℝ) else -1) else (if y i then ρ i else 1 - ρ i))
        * ∏ i ∈ B, ((if x i then (1 : ℝ) else 0) - ρ i) = if y = x then 1 else 0 := fun y => by
    set a : V → ℝ := fun i => (if y i then 1 else -1) * ((if x i then 1 else 0) - ρ i) with ha
    set b : V → ℝ := fun i => if y i then ρ i else 1 - ρ i with hb
    have h1 : ∀ B : Finset V,
        (∏ i, if i ∈ B then (if y i then (1 : ℝ) else -1) else b i)
          * ∏ i ∈ B, ((if x i then (1 : ℝ) else 0) - ρ i)
        = (∏ i ∈ B, a i) * ∏ i ∈ Finset.univ \ B, b i := fun B => by
      rw [Finset.prod_ite, Finset.filter_not, Finset.filter_univ_mem, mul_right_comm,
        ← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl fun B _ => h1 B, ← Finset.powerset_univ, ← Finset.prod_add]
    have h2 : ∀ i, a i + b i = if y i = x i then 1 else 0 := fun i => by
      rw [ha, hb]
      cases hy : y i <;> cases hx : x i <;> simp [hy, hx]
    rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_boole]
    simp [funext_iff]
  simp only [cf, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

lemma cf_zero (ρ : V → ℝ) (f : (V → Bool) → ℝ) (j : V)
    (hf : ∀ x b, f (Function.update x j b) = f x) (B : Finset V) (hj : j ∈ B) : cf ρ f B = 0 := by
  have hinv : Function.Involutive fun x : V → Bool => Function.update x j (!x j) := fun x => by
    simp
  set g : (V → Bool) → ℝ := fun x => f x * ∏ i,
    if i ∈ B then (if x i then 1 else -1) else (if x i then ρ i else 1 - ρ i) with hg
  have hodd : ∀ x, g (Function.update x j (!x j)) = -g x := fun x => by
    simp only [hg, hf]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i =>
        if i ∈ B then (if x i then (1 : ℝ) else -1) else (if x i then ρ i else 1 - ρ i))
        (Finset.mem_univ j),
      Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
    simp only [hj, ite_true, Function.update_self]
    cases x j <;> simp
  have h : ∑ x, g x = ∑ x, -g x := by
    rw [← Equiv.sum_comp hinv.toPerm g]
    exact Finset.sum_congr rfl fun x _ => hodd x
  rw [Finset.sum_neg_distrib] at h
  change ∑ x, g x = 0
  linarith

/-- A flag at `j` times a function which does not read `j`, as a combination of observables. -/
lemma interp_point (r : ℝ) (H : Finset V) (j : V) (hjH : j ∉ H) (f : (V → Bool) → ℝ)
    (hf : ∀ x b, f (Function.update x j b) = f x) (ζ : Conf V) :
    (if actives (ζ j) = 1 then f (coordOf H ζ) else 0)
      = ∑ B : Finset V, cf (rho H r) f B * obs r (insert j (B ∩ H)) (B \ insert j H) ζ := by
  have hterm : ∀ B : Finset V, cf (rho H r) f B * obs r (insert j (B ∩ H)) (B \ insert j H) ζ
      = (if actives (ζ j) = 1 then (1 : ℝ) else 0) * (cf (rho H r) f B
        * ∏ i ∈ B, ((if coordOf H ζ i then (1 : ℝ) else 0) - rho H r i)) := fun B => by
    by_cases hj : j ∈ B
    · rw [cf_zero _ f j hf B hj, zero_mul, zero_mul, mul_zero]
    have e1 : B \ insert j H = B \ H := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => hj (e ▸ h.1), h.2⟩⟩
    have h1 : ∏ i ∈ B ∩ H, (if actives (ζ i) = 1 then (1 : ℝ) else 0)
        = ∏ i ∈ B ∩ H, ((if coordOf H ζ i then (1 : ℝ) else 0) - rho H r i) :=
      Finset.prod_congr rfl fun i hi => by
        have hiH := (Finset.mem_inter.1 hi).2
        simp [coordOf, rho, hiH]
    have h2 : ∏ i ∈ B \ H, ((if ζ i = none then (1 : ℝ) else 0) - r)
        = ∏ i ∈ B \ H, ((if coordOf H ζ i then (1 : ℝ) else 0) - rho H r i) :=
      Finset.prod_congr rfl fun i hi => by
        have hiH := (Finset.mem_sdiff.1 hi).2
        simp [coordOf, rho, hiH]
    rw [obs, e1, Finset.prod_insert fun h => hjH (Finset.mem_inter.1 h).2, h1, h2, mul_assoc,
      Finset.prod_inter_mul_prod_sdiff]
    ring
  rw [Finset.sum_congr rfl fun B _ => hterm B, ← Finset.mul_sum, cube_interp, ite_mul, one_mul,
    zero_mul]

/-- The sum over the terms of `put`. -/
lemma sum_put (r : ℝ) (H : Finset V) (j : V) (f : (V → Bool) → ℝ) (h : Term V → ℝ) :
    ∑ τ' : Term V, put r H j f τ' * h τ'
      = ∑ B : Finset V, cf (rho H r) f B * h (insert j H, insert j (B ∩ H), B \ insert j H) := by
  simp only [put, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end ArwLongrange.StageB.Release
