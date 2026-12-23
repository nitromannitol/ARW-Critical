import ArwDensity.SquareEffect
import ArwDensity.Effect
import ArwDensity.AlmostHarmonic
/-
One extra particle far from the boundary is invisible.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

lemma adj_nbr (x : Site d) (p : Fin d × Bool) : Adj x (nbr x p) := by
  unfold Adj nbr
  rw [Finset.sum_eq_single p.1]
  · rw [Function.update_self]
    cases p.2 <;> simp
  · intro k _ hk
    rw [Function.update_of_ne hk]
    simp
  · simp

lemma nbr_injective (x : Site d) : Function.Injective (nbr x) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hi := congrFun h i
  by_cases hij : i = j
  · subst hij
    simp only [nbr, Function.update_self] at hi
    cases b <;> cases c <;> simp_all
  · simp only [nbr, Function.update_self, Function.update_of_ne hij] at hi
    cases b <;> simp at hi

lemma nbr_true (x : Site d) (i : Fin d) : nbr x (i, true) = x + Pi.single i (1 : ℤ) := by
  funext k
  by_cases h : k = i
  · subst h
    simp [nbr]
  · simp [nbr, h]

lemma nbr_false (x : Site d) (i : Fin d) : nbr x (i, false) = x - Pi.single i (1 : ℤ) := by
  funext k
  by_cases h : k = i
  · subst h
    simp [nbr, sub_eq_add_neg]
  · simp [nbr, h]

/-- Away from the boundary the step of the walk is the mean over the neighbours. -/
lemma sum_grid_mul_eq_nbrAvg (V : Finset (Site d)) (x : V)
    (hx : ∀ p, nbr (x : Site d) p ∈ V) (D : Site d → ℝ) :
    ∑ z : V, (grid d lam V).P x z * D z = nbrAvg d D x := by
  set φ : Fin d × Bool → V := fun p => ⟨nbr (x : Site d) p, hx p⟩ with hφ
  have hinj : Function.Injective φ := fun p q h => nbr_injective _ (congrArg Subtype.val h)
  have h : ∑ p, (1 / (2 * d) : ℝ) * D (nbr (x : Site d) p)
      = ∑ z : V, (grid d lam V).P x z * D z := by
    refine Fintype.sum_of_injective φ hinj _ _ (fun z hz => ?_) (fun p => ?_)
    · have : ¬ Adj (x : Site d) (z : Site d) := fun ha => by
        obtain ⟨p, hp⟩ := exists_nbr_of_adj ha
        exact hz ⟨p, Subtype.ext hp.symm⟩
      show (if Adj (x : Site d) (z : Site d) then (1 : ℝ) / (2 * d) else 0) * D z = 0
      rw [ite_eq_right this, zero_mul]
    · show _ = (if Adj (x : Site d) (nbr (x : Site d) p) then (1 : ℝ) / (2 * d) else 0) * _
      rw [ite_eq_left (adj_nbr _ _)]
  rw [← h, Fintype.sum_prod_type]
  unfold nbrAvg
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, nbr_true, nbr_false]
  ring

lemma muAdd_sum_mem (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (r : ℝ≥0) (a : V → ℕ)
    (f : (V → Bool) → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    0 ≤ ∑ y, f y * muAdd d lam V r a y ∧ ∑ y, f y * muAdd d lam V r a y ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg (hf y).1 (muAdd_nonneg hd hlam V r a y), ?_⟩
  rw [← sum_muAdd hd hlam V r a]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_of_le_one_left (muAdd_nonneg hd hlam V r a y) (hf y).2

lemma effect_eq_sub (V : Finset (Site d)) (r : ℝ≥0) (a : V → ℕ) (f : (V → Bool) → ℝ) (x : V) :
    effect d lam V r a f x = ∑ y, f y * muAdd d lam V r (a + Pi.single x 1) y
      - ∑ y, f y * muAdd d lam V r a y := by
  unfold effect
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma effect_abs_le (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (r : ℝ≥0) (a : V → ℕ)
    (f : (V → Bool) → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : V) :
    |effect d lam V r a f x| ≤ 1 := by
  rw [effect_eq_sub]
  have h1 := muAdd_sum_mem hd hlam V r (a + Pi.single x 1) f hf
  have h2 := muAdd_sum_mem hd hlam V r a f hf
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- One extra particle far from the boundary changes little. -/
lemma invisible (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) (hr : 0 < r)
    (hmiss : Tendsto (fun n => missBox d lam r n) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ (V : Finset (Site d)) (x : V),
      (∀ y ∈ box d R, (x : Site d) + y ∈ V) →
      ∀ (a : V → ℕ) (f : (V → Bool) → ℝ), (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      |effect d lam V r a f x| ≤ ε := by
  intro ε hε
  obtain ⟨ε', hε', R0, hsmall⟩ := small_of_almost_harmonic hd (1 / (4 * r)) ε hε
  obtain ⟨k, hk⟩ := (hmiss.eventually_le_const hε').exists
  refine ⟨R0 + k + 1, fun V x hx a f hf => ?_⟩
  set D : Site d → ℝ := fun y =>
    if h : (x : Site d) + y ∈ V then effect d lam V r a f ⟨(x : Site d) + y, h⟩ else 0 with hD
  have hDmem : ∀ (y : Site d) (h : (x : Site d) + y ∈ V),
      D y = effect d lam V r a f ⟨(x : Site d) + y, h⟩ := fun y h => by
    simp only [hD, dite_eq_left h]
  have hD1 : ∀ y, |D y| ≤ 1 := by
    intro y
    by_cases h : (x : Site d) + y ∈ V
    · rw [hDmem y h]
      exact effect_abs_le hd hlam V r a f hf _
    · simp only [hD, dite_eq_right h, abs_zero, zero_le_one]
  have hD2 : ∀ F : Finset (Site d), ∑ y ∈ F, D y ^ 2 ≤ 1 / (4 * r) := by
    intro F
    refine le_trans ?_ (sum_sq_effect_le hd hlam V r hr a f hf)
    set e : Site d → ℝ := fun z => if h : z ∈ V then effect d lam V r a f ⟨z, h⟩ else 0 with he
    have h1 : ∑ y ∈ F, D y ^ 2 = ∑ z ∈ F.map (addLeftEmbedding (x : Site d)), e z ^ 2 := by
      rw [Finset.sum_map]
      rfl
    have h2 : ∑ z : V, effect d lam V r a f z ^ 2 = ∑ z ∈ V, e z ^ 2 := by
      rw [← Finset.sum_coe_sort V]
      exact Finset.sum_congr rfl fun z _ => by simp only [he, dite_eq_left z.2, Subtype.coe_eta]
    rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not (F.map (addLeftEmbedding (x : Site d)))
      (· ∈ V)]
    have h3 : ∑ z ∈ (F.map (addLeftEmbedding (x : Site d))).filter (fun z => ¬ z ∈ V), e z ^ 2
        = 0 := Finset.sum_eq_zero fun z hz => by
      simp only [he, dite_eq_right (Finset.mem_filter.mp hz).2]
      ring
    rw [h3, add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.mp hz).2)
      fun _ _ _ => sq_nonneg _
  have hmem : ∀ y ∈ box d R0, ∀ w ∈ box d (k + 1), (x : Site d) + y + w ∈ V := by
    intro y hy w hw
    rw [add_assoc]
    refine hx _ (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_)
    have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
    have h2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw i)
    rw [Pi.add_apply]
    omega
  have hD3 : ∀ y ∈ box d R0, |D y - nbrAvg d D y| ≤ ε' := by
    intro y hy
    have h0 : (0 : Site d) ∈ box d (k + 1) :=
      Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (by simp; omega)
    have hz : (x : Site d) + y ∈ V := by simpa using hmem y hy 0 h0
    set z : V := ⟨(x : Site d) + y, hz⟩ with hzdef
    have hnbr : ∀ p, nbr (z : Site d) p ∈ V := by
      intro p
      have hw : nbr (0 : Site d) p ∈ box d (k + 1) := by
        refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
        unfold nbr
        by_cases h : i = p.1
        · subst h
          rw [Function.update_self]
          cases p.2 <;> simp <;> omega
        · rw [Function.update_of_ne h]
          simp
          omega
      have : nbr (z : Site d) p = (x : Site d) + y + nbr (0 : Site d) p := by
        funext i
        by_cases h : i = p.1
        · subst h
          simp [nbr, hzdef]
        · simp [nbr, h, hzdef]
      rw [this]
      exact hmem y hy _ hw
    have havg : ∑ w : V, (grid d lam V).P z w * effect d lam V r a f w = nbrAvg d D y := by
      have h := sum_grid_mul_eq_nbrAvg (lam := lam) V z hnbr
        (fun u => D (u - (x : Site d)))
      have h1 : ∀ w : V, D ((w : Site d) - (x : Site d)) = effect d lam V r a f w := by
        intro w
        have hw : (x : Site d) + ((w : Site d) - (x : Site d)) ∈ V := by
          rw [add_sub_cancel]
          exact w.2
        rw [hDmem _ hw]
        exact congrArg _ (Subtype.ext (add_sub_cancel _ _))
      simp only [h1] at h
      rw [h]
      unfold nbrAvg
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : (z : Site d) + Pi.single i (1 : ℤ) - (x : Site d) = y + Pi.single i (1 : ℤ) := by
        simp only [hzdef]
        abel
      have e2 : (z : Site d) - Pi.single i (1 : ℤ) - (x : Site d) = y - Pi.single i (1 : ℤ) := by
        simp only [hzdef]
        abel
      beta_reduce
      rw [e1, e2]
    rw [hDmem y hz, ← havg]
    refine le_trans (effect_defect hd hlam V r a f hf z) (le_trans ?_ hk)
    refine missProb_le_missBox hd hlam V z r k fun w hw => ?_
    refine hmem y hy w (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_)
    have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw i)
    omega
  have h := hsmall D hD1 hD2 hD3
  have h0 : (x : Site d) + 0 ∈ V := by simp
  rw [hDmem 0 h0] at h
  have : (⟨(x : Site d) + 0, h0⟩ : V) = x := Subtype.ext (add_zero _)
  rwa [this] at h

/-- The same for the particles of `h`, all in `U`, added one at a time. -/
lemma invisible_many (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) (hr : 0 < r)
    (hmiss : Tendsto (fun n => missBox d lam r n) atTop (𝓝 0))
    (h : Site d → ℕ) (U : Finset (Site d)) (hU : ∀ z ∉ U, h z = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ (V : Finset (Site d)),
      (∀ x ∈ U, x ∈ V ∧ ∀ y ∈ box d R, x + y ∈ V) →
      ∀ f : (V → Bool) → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      |∑ y, f y * (muAdd d lam V r (fun v => h v) y - mu d lam V r y)| ≤ ε := by
  intro ε hε
  set n := ∑ z ∈ U, h z with hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨R, hR⟩ := invisible hd hlam r hr hmiss (ε / ((n : ℝ) + 1)) (div_pos hε hn1)
  refine ⟨R, fun V hV f hf => ?_⟩
  have key : ∀ (m : ℕ) (a : V → ℕ), ∑ v, a v = m → (∀ v : V, a v ≠ 0 → (v : Site d) ∈ U) →
      |∑ y, f y * muAdd d lam V r a y - ∑ y, f y * muAdd d lam V r 0 y|
        ≤ (m : ℝ) * (ε / ((n : ℝ) + 1)) := by
    intro m
    induction m with
    | zero =>
      intro a ha _
      have : a = 0 := funext fun v =>
        Finset.sum_eq_zero_iff.mp ha v (Finset.mem_univ v)
      simp [this]
    | succ m ih =>
      intro a ha haU
      obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
        by_contra hne
        push Not at hne
        rw [Finset.sum_eq_zero fun v _ => hne v] at ha
        omega
      set a' : V → ℕ := Function.update a v (a v - 1) with ha'
      have hsplit : a = a' + Pi.single v 1 := by
        funext w
        by_cases hw : w = v
        · subst hw
          simp only [ha', Pi.add_apply, Function.update_self, Pi.single_eq_same]
          omega
        · simp [ha', hw]
      have hsum : ∑ w, a' w = m := by
        rw [hsplit] at ha
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
          Finset.mem_univ, ite_true] at ha
        omega
      have haU' : ∀ w : V, a' w ≠ 0 → (w : Site d) ∈ U := by
        intro w hw
        refine haU w fun h0 => hw ?_
        rw [hsplit] at h0
        exact (Nat.add_eq_zero_iff.mp h0).1
      have h1 := ih a' hsum haU'
      have h2 := hR V v (hV _ (haU v hv)).2 a' f hf
      rw [effect_eq_sub, ← hsplit] at h2
      have h3 := abs_sub_le (∑ y, f y * muAdd d lam V r a y)
        (∑ y, f y * muAdd d lam V r a' y) (∑ y, f y * muAdd d lam V r 0 y)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  have hle : ∑ v : V, h v ≤ n := by
    rw [Finset.sum_coe_sort V h, hn]
    exact Finset.sum_le_sum_of_ne_zero fun z _ hz => by
      by_contra hzU
      exact hz (hU z hzU)
  have hfin := key _ (fun v : V => h v) rfl fun v hv => by
    by_contra hvU
    exact hv (hU _ hvU)
  unfold mu
  simp only [mul_sub, Finset.sum_sub_distrib]
  refine hfin.trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hn1]
  have : ((∑ v : V, h v : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  nlinarith

end ArwDensity

#print axioms ArwDensity.invisible
#print axioms ArwDensity.invisible_many
