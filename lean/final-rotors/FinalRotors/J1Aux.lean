/-
Helpers for the disk lemma's data: steps, edge fields, and the circuit argument.
-/
import FinalRotors.Interfaces

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

lemma step0_eq : step 0 = unitStep 0 := by decide
lemma step1_eq : step 1 = unitStep 1 := by decide
lemma step2_eq : step 2 = -unitStep 0 := by decide
lemma step3_eq : step 3 = -unitStep 1 := by decide

lemma toC_add' (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

lemma toC_unit0 : toC (unitStep 0) = 1 := by
  apply Complex.ext <;> simp [toC, unitStep]

lemma toC_unit1 : toC (unitStep 1) = I := by
  apply Complex.ext <;> simp [toC, unitStep]

lemma constField_add (a b : ℂ) (i : Fin 2) (x : Z2) :
    constField (a + b) i x = constField a i x + constField b i x := by
  unfold constField; split_ifs <;> simp

lemma constField_sub (a b : ℂ) (i : Fin 2) (x : Z2) :
    constField (a - b) i x = constField a i x - constField b i x := by
  unfold constField; split_ifs <;> simp

lemma E_sub_E {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k k' : Z2) (i : Fin 2) (x : Z2) :
    T.E ζ k i x - T.E ζ k' i x
      = T.E0 k i x - T.E0 k' i x + constField ((toC k' - toC k) / (starRingEnd ℂ) (toC q)) i x := by
  have h : (toC k' - toC k) / (starRingEnd ℂ) (toC q)
      = (ζ - toC k) / (starRingEnd ℂ) (toC q) - (ζ - toC k') / (starRingEnd ℂ) (toC q) := by ring
  rw [h, constField_sub]
  unfold TorusFields.E
  ring

/-- The fractional class of `E_k` at parameter `ζ`. -/
lemma E_class {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k x : Z2) :
    (∃ n : ℤ, T.E ζ k 0 x - (L0 q m x + (ζ - T.c) / (starRingEnd ℂ) (toC q)).re = n) ∧
    (∃ n : ℤ, T.E ζ k 1 x - (L0 q m x + (ζ - T.c) / (starRingEnd ℂ) (toC q)).im = n) := by
  have h : L0 q m x + (ζ - T.c) / (starRingEnd ℂ) (toC q)
      = (L0 q m x + (toC k - T.c) / (starRingEnd ℂ) (toC q))
        + (ζ - toC k) / (starRingEnd ℂ) (toC q) := by ring
  obtain ⟨⟨n0, h0⟩, ⟨n1, h1⟩⟩ := T.E0_class k x
  constructor
  · refine ⟨n0, ?_⟩
    rw [h, ← h0, Complex.add_re]
    simp only [TorusFields.E, constField, if_true]
    ring
  · refine ⟨n1, ?_⟩
    rw [h, ← h1, Complex.add_im]
    simp only [TorusFields.E, constField, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    ring

lemma cast_flowZ (F : Fin 2 → Z2 → ℤ) (v : Z2) (d : Fin 4) :
    (flowZ F v d : ℝ) = stepVal (fun i x => (F i x : ℝ)) v d := by
  unfold flowZ stepVal; split_ifs <;> simp

lemma sum_stepVal (F : Fin 2 → Z2 → ℝ) (v : Z2) : ∑ d : Fin 4, stepVal F v d = divg F v := by
  simp only [Fin.sum_univ_four, divg, Fin.sum_univ_two, stepVal, if_true,
    if_neg (show (1 : Fin 4) ≠ 0 by decide), if_neg (show (2 : Fin 4) ≠ 0 by decide),
    if_neg (show (2 : Fin 4) ≠ 1 by decide), if_neg (show (3 : Fin 4) ≠ 0 by decide),
    if_neg (show (3 : Fin 4) ≠ 1 by decide), if_neg (show (3 : Fin 4) ≠ 2 by decide)]
  ring

lemma divg_E {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k v : Z2) : divg (T.E ζ k) v = 0 := by
  have h : divg (T.E ζ k) v = divg (T.E0 k) v := by
    simp only [divg, TorusFields.E, constField]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, T.E0_div]

/-- An integer field with zero divergence, seen through its real values. -/
lemma sum_flowZ_eq_zero (F : Fin 2 → Z2 → ℤ) (v : Z2)
    (h : divg (fun i x => (F i x : ℝ)) v = 0) : ∑ d : Fin 4, flowZ F v d = 0 := by
  have : (∑ d : Fin 4, (flowZ F v d : ℝ)) = 0 := by
    simp only [cast_flowZ]
    rw [sum_stepVal, h]
  exact_mod_cast this

lemma stepVal_half {S : Set Z2} {η : Fin 2 → Z2 → ℝ}
    (hη : ∀ i x, x ∈ S → x + unitStep i ∈ S → η i x = 1 / 2 ∨ η i x = -(1 / 2))
    {v : Z2} {d : Fin 4} (hv : v ∈ S) (hw : v + step d ∈ S) :
    stepVal η v d = 1 / 2 ∨ stepVal η v d = -(1 / 2) := by
  have neg : ∀ t : ℝ, t = 1 / 2 ∨ t = -(1 / 2) → -t = 1 / 2 ∨ -t = -(1 / 2) := by
    rintro t (h | h) <;> rw [h]
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  fin_cases d
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, step0_eq] at hw
    exact hη 0 v hv hw
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, step1_eq] at hw
    exact hη 1 v hv hw
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, step2_eq, ← sub_eq_add_neg] at hw
    exact neg _ (hη 0 (v - unitStep 0) hw (by rwa [sub_add_cancel]))
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, step3_eq, ← sub_eq_add_neg] at hw
    exact neg _ (hη 1 (v - unitStep 1) hw (by rwa [sub_add_cancel]))

/-- A field that is a difference of two fields up to a gradient on `S` is so along every step in `S`. -/
lemma stepVal_grad {S : Set Z2} {F η η' : Fin 2 → Z2 → ℝ} {G : Z2 → ℝ}
    (hF : ∀ i x, x ∈ S → x + unitStep i ∈ S → F i x = (η i x - η' i x) - (G (x + unitStep i) - G x))
    {v : Z2} {d : Fin 4} (hv : v ∈ S) (hw : v + step d ∈ S) :
    stepVal F v d = (stepVal η v d - stepVal η' v d) - (G (v + step d) - G v) := by
  fin_cases d
  · simp only [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, step0_eq] at hw ⊢
    exact hF 0 v hv hw
  · simp only [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, step1_eq] at hw ⊢
    exact hF 1 v hv hw
  · simp only [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, step2_eq, ← sub_eq_add_neg] at hw ⊢
    have h := hF 0 (v - unitStep 0) hw (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at h
    change -F 0 (v - unitStep 0) = (-η 0 (v - unitStep 0) - -η' 0 (v - unitStep 0)) - _
    rw [h]; ring
  · simp only [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, step3_eq, ← sub_eq_add_neg] at hw ⊢
    have h := hF 1 (v - unitStep 1) hw (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at h
    change -F 1 (v - unitStep 1) = (-η 1 (v - unitStep 1) - -η' 1 (v - unitStep 1)) - _
    rw [h]; ring

/-- The circuit argument: an integer field that equals `η - η'` up to a gradient, for two half-unit
fields without a positive circuit, has no directed circuit. -/
lemma no_dirCircuit {S : Set Z2} {F : Fin 2 → Z2 → ℤ} {η η' : Fin 2 → Z2 → ℝ} {G : Z2 → ℝ}
    (hF : ∀ i x, x ∈ S → x + unitStep i ∈ S →
      (F i x : ℝ) = (η i x - η' i x) - (G (x + unitStep i) - G x))
    (hη : ∀ i x, x ∈ S → x + unitStep i ∈ S → η i x = 1 / 2 ∨ η i x = -(1 / 2))
    (hη' : ∀ i x, x ∈ S → x + unitStep i ∈ S → η' i x = 1 / 2 ∨ η' i x = -(1 / 2))
    (h : ¬ ∃ (k : ℕ) (l : Loop k), (∀ i, l.x i ∈ S) ∧ ∀ i, 0 < stepVal η (l.x i) (l.d i))
    (h' : ¬ ∃ (k : ℕ) (l : Loop k), (∀ i, l.x i ∈ S) ∧ ∀ i, 0 < stepVal η' (l.x i) (l.d i)) :
    ¬ HasDirIn S F := by
  rintro ⟨k, l, hS, hd⟩
  have : NeZero k := ⟨by have := l.three; omega⟩
  have hnext : ∀ j, l.x j + step (l.d j) ∈ S := fun j => l.next j ▸ hS (j + 1)
  set s : ZMod k → ℝ := fun j => stepVal η (l.x j) (l.d j) with hs
  set s' : ZMod k → ℝ := fun j => stepVal η' (l.x j) (l.d j) with hs'
  have hsv : ∀ j, s j = 1 / 2 ∨ s j = -(1 / 2) := fun j => stepVal_half hη (hS j) (hnext j)
  have hsv' : ∀ j, s' j = 1 / 2 ∨ s' j = -(1 / 2) := fun j => stepVal_half hη' (hS j) (hnext j)
  have hf : ∀ j, (flowZ F (l.x j) (l.d j) : ℝ) = (s j - s' j) - (G (l.x (j + 1)) - G (l.x j)) := by
    intro j
    rw [cast_flowZ, l.next]
    exact stepVal_grad (F := fun i x => (F i x : ℝ)) hF (hS j) (hnext j)
  have hG : ∑ j, (G (l.x (j + 1)) - G (l.x j)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) fun j => G (l.x j)
  have hsum : ∑ j, (flowZ F (l.x j) (l.d j) : ℝ) = ∑ j, (s j - s' j) := by
    simp only [hf]
    rw [Finset.sum_sub_distrib, hG, sub_zero]
  have key : ∀ t : ZMod k → ℝ, (∀ j, t j ≤ 1) → ∑ j : ZMod k, (1 : ℝ) ≤ ∑ j, t j → ∀ j, t j = 1 := by
    intro t ht hle j
    have h0 : ∑ j, (1 - t j) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun j _ => sub_nonneg.2 (ht j))
      rw [Finset.sum_sub_distrib]; linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (ht j)).1 h0 j (Finset.mem_univ j)
    linarith
  rcases hd with hpos | hneg
  · have h1 : ∀ j, s j - s' j = 1 := by
      refine key (fun j => s j - s' j) (fun j => ?_) ?_
      · rcases hsv j with a | a <;> rcases hsv' j with b | b <;> rw [a, b] <;> norm_num
      · rw [← hsum]
        refine Finset.sum_le_sum fun j _ => ?_
        have : (1 : ℤ) ≤ flowZ F (l.x j) (l.d j) := hpos j
        exact_mod_cast this
    refine h ⟨k, l, hS, fun j => ?_⟩
    change 0 < s j
    have := h1 j
    rcases hsv j with a | a <;> rcases hsv' j with b | b <;> linarith
  · have h1 : ∀ j, s' j - s j = 1 := by
      refine key (fun j => s' j - s j) (fun j => ?_) ?_
      · rcases hsv j with a | a <;> rcases hsv' j with b | b <;> rw [a, b] <;> norm_num
      · have e : ∑ j, (s' j - s j) = ∑ j, -(flowZ F (l.x j) (l.d j) : ℝ) := by
          rw [Finset.sum_neg_distrib, hsum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e]
        refine Finset.sum_le_sum fun j _ => ?_
        have : (1 : ℤ) ≤ -flowZ F (l.x j) (l.d j) := by have := hneg j; omega
        exact_mod_cast this
    refine h' ⟨k, l, hS, fun j => ?_⟩
    change 0 < s' j
    have := h1 j
    rcases hsv j with a | a <;> rcases hsv' j with b | b <;> linarith

end FinalRotors
