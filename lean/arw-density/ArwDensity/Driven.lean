import ArwDensity.Statements
/-!
The driven-dissipative chain on a finite set has the wired law as its only stationary law.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

section Addition

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V}

/-- The addition operator at `i` as a linear map. -/
noncomputable def addLin (N : Data V) (i : V) : ((V → Bool) → ℝ) →ₗ[ℝ] ((V → Bool) → ℝ) where
  toFun μ := addAt N i μ
  map_add' μ ν := by
    funext y
    simp only [addAt, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c μ := by
    funext y
    simp only [addAt, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

@[simp] lemma addLin_apply (i : V) (μ : (V → Bool) → ℝ) : addLin N i μ = addAt N i μ := rfl

/-- The addition operators of a word, as a linear map. -/
noncomputable def wordLin (N : Data V) (w : List V) : ((V → Bool) → ℝ) →ₗ[ℝ] ((V → Bool) → ℝ) :=
  w.foldr (fun i g => addLin N i ∘ₗ g) LinearMap.id

lemma wordLin_apply (w : List V) (μ : (V → Bool) → ℝ) : wordLin N w μ = w.foldr (addAt N) μ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change addAt N a (wordLin N w μ) = addAt N a (w.foldr (addAt N) μ)
    rw [ih]

lemma wordLin_concat (w : List V) (i : V) (μ : (V → Bool) → ℝ) :
    wordLin N (w ++ [i]) μ = wordLin N w (addAt N i μ) := by
  rw [wordLin_apply, wordLin_apply, List.foldr_append]
  rfl

lemma sum_abs_addAt_le (hN : Admissible N) (i : V) (μ : (V → Bool) → ℝ) :
    ∑ y, |addAt N i μ y| ≤ ∑ x, |μ x| := by
  calc ∑ y, |addAt N i μ y|
      ≤ ∑ y, ∑ x, |μ x| *
          lawFrom N (Function.update (ofPattern x) i (arrive (ofPattern x i))) y := by
        refine Finset.sum_le_sum fun y _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (lawFrom_nonneg hN _ _)]
    _ = ∑ x, |μ x| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, sum_lawFrom hN, mul_one]

lemma sum_abs_wordLin_le (hN : Admissible N) (w : List V) (μ : (V → Bool) → ℝ) :
    ∑ y, |wordLin N w μ y| ≤ ∑ x, |μ x| := by
  induction w with
  | nil => exact le_of_eq rfl
  | cons a w ih => exact (sum_abs_addAt_le hN a _).trans ih

/-- A signed measure which the average of the addition operators fixes keeps its total
variation under every word of addition operators. -/
lemma sum_abs_wordLin_eq (hN : Admissible N) [Nonempty V] (δ : (V → Bool) → ℝ)
    (hδ : ∑ i : V, addAt N i δ = (Fintype.card V : ℝ) • δ) (w : List V) :
    ∑ y, |wordLin N w δ y| = ∑ x, |δ x| := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have hle : ∀ j : V, ∑ y, |wordLin N (w ++ [j]) δ y| ≤ ∑ x, |δ x| := fun j =>
      sum_abs_wordLin_le hN _ _
    have hsum : ∑ j : V, wordLin N (w ++ [j]) δ = (Fintype.card V : ℝ) • wordLin N w δ := by
      simp only [wordLin_concat]
      rw [← map_sum, hδ, map_smul]
    have hge : (Fintype.card V : ℝ) * ∑ x, |δ x|
        ≤ ∑ j : V, ∑ y, |wordLin N (w ++ [j]) δ y| := by
      rw [← ih, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      have e := congrFun hsum y
      rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
      rw [← abs_of_pos hn, ← abs_mul, ← e]
      exact Finset.abs_sum_le_sum_abs _ _
    refine le_antisymm (hle i) (le_of_not_gt fun hlt => ?_)
    have : ∑ j : V, ∑ y, |wordLin N (w ++ [j]) δ y| < ∑ _j : V, ∑ x, |δ x| :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact absurd hge (not_le.mpr this)

end Addition

lemma driven_wired (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (hV : V.Nonempty) :
    driven d lam V (wired d lam V) = wired d lam V := by
  have hN := gridAdmissible d hd lam hlam V
  have hw := (wiredSampling V (grid d lam V) hN).1
  funext y
  have h : ∀ i : V, addAt (grid d lam V) i (wired d lam V) y = wired d lam V y := fun i =>
    congrFun (hw i) y
  have hc : (V.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hV).ne'
  unfold driven
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]

lemma driven_unique (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (hV : V.Nonempty)
    (p : (V → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hfix : driven d lam V p = p) : p = wired d lam V := by
  have hN := gridAdmissible d hd lam hlam V
  have : Nonempty V := hV.to_subtype
  obtain ⟨hw, hall⟩ := wiredSampling V (grid d lam V) hN
  have hwP := lawIsProbability V (grid d lam V) hN (fun _ => 1)
  have hc : (V.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hV).ne'
  set N := grid d lam V with hNdef
  set q := wired d lam V with hq
  have hδ : ∑ i : V, addAt N i (p - q) = (Fintype.card V : ℝ) • (p - q) := by
    have hsub : ∀ i : V, addAt N i (p - q) = addAt N i p - q := by
      intro i
      have e : addAt N i q = q := hw i
      change addLin N i (p - q) = _
      rw [map_sub, addLin_apply, addLin_apply, e]
    funext y
    have e : (∑ i : V, addAt N i p y) / (V.card : ℝ) = p y := congrFun hfix y
    rw [div_eq_iff hc] at e
    simp only [hsub, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, e]
    ring
  have h0 : wordLin N (Finset.univ : Finset V).toList (p - q) = 0 := by
    have e1 : (Finset.univ : Finset V).toList.foldr (addAt N) p = q := hall p hp hp1
    have e2 : (Finset.univ : Finset V).toList.foldr (addAt N) q = q := hall q hwP.1 hwP.2
    rw [map_sub, wordLin_apply, wordLin_apply, e1, e2, sub_self]
  have h := sum_abs_wordLin_eq hN (p - q) hδ (Finset.univ : Finset V).toList
  simp only [h0, Pi.zero_apply, abs_zero, Finset.sum_const_zero] at h
  funext y
  have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => abs_nonneg ((p - q) x)).mp h.symm y
    (Finset.mem_univ y)
  exact sub_eq_zero.mp (abs_eq_zero.mp this)

theorem driven_stationary : DrivenStationary :=
  fun _ _ hd hlam V hV =>
    ⟨driven_wired hd hlam V hV,
      fun p hp hp1 hfix => driven_unique hd hlam V hV p hp hp1 hfix⟩

#print axioms driven_stationary

end ArwDensity
