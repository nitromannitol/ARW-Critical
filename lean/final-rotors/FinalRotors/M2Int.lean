/-
Integrality of the two differences on an edge: proofs of `edgeInt` and `refInt`.
-/
import FinalRotors.M2

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace M2Int

/-- Two half-unit signs differ by `-1`, `0` or `1`. -/
theorem halfDiff {s t : ℝ} (hs : s = 1 / 2 ∨ s = -(1 / 2)) (ht : t = 1 / 2 ∨ t = -(1 / 2)) :
    ∃ c : ℤ, s - t = c ∧ |c| ≤ 1 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact ⟨0, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨-1, by norm_num, by decide⟩
  · exact ⟨0, by norm_num, by decide⟩

/-- One difference is an integer and the sum of the two is a small integer. -/
theorem pair_of {u v : ℝ} {a c : ℤ} (ha : u = a) (hc : u + v = c) (h1 : |c| ≤ 1) :
    ∃ a b : ℤ, u = a ∧ v = b ∧ |a + b| ≤ 1 :=
  ⟨a, c - a, ha, by push_cast; linarith, by rwa [add_sub_cancel]⟩

/-- Half-unit values on the edges inside `B` give half-unit values on the directed edges inside `B`. -/
theorem stepVal_half {F : Fin 2 → Z2 → ℝ} {B : Set Z2}
    (h : ∀ i y, y ∈ B → y + unitStep i ∈ B → F i y = 1 / 2 ∨ F i y = -(1 / 2))
    {x : Z2} {d : Fin 4} (hx : x ∈ B) (hxd : x + step d ∈ B) :
    stepVal F x d = 1 / 2 ∨ stepVal F x d = -(1 / 2) := by
  have s0 : step 0 = unitStep 0 := by
    ext j; fin_cases j <;> simp [step, unitStep]
  have s1 : step 1 = unitStep 1 := by
    ext j; fin_cases j <;> simp [step, unitStep]
  have s2 : step 2 = -unitStep 0 := by
    ext j; fin_cases j <;> simp [step, unitStep]
  have s3 : step 3 = -unitStep 1 := by
    ext j; fin_cases j <;> simp [step, unitStep]
  have neg : ∀ i : Fin 2, x - unitStep i ∈ B →
      -F i (x - unitStep i) = 1 / 2 ∨ -F i (x - unitStep i) = -(1 / 2) := by
    intro i hy
    rcases h i (x - unitStep i) hy (by rwa [sub_add_cancel]) with e | e
    · exact Or.inr (by rw [e])
    · exact Or.inl (by rw [e, neg_neg])
  fin_cases d
  · exact h 0 x hx (by rw [← s0]; exact hxd)
  · exact h 1 x hx (by rw [← s1]; exact hxd)
  · exact neg 0 (by rw [sub_eq_add_neg, ← s2]; exact hxd)
  · exact neg 1 (by rw [sub_eq_add_neg, ← s3]; exact hxd)

theorem stepVal_add (F G : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (fun i y => F i y + G i y) x d = stepVal F x d + stepVal G x d := by
  simp only [stepVal]
  split_ifs <;> ring

theorem stepVal_int {F G : Fin 2 → Z2 → ℝ} (h : ∀ i y, ∃ n : ℤ, F i y - G i y = n) (x : Z2) (d : Fin 4) :
    ∃ n : ℤ, stepVal F x d - stepVal G x d = n := by
  have neg : ∀ i : Fin 2, ∃ n : ℤ, -F i (x - unitStep i) - -G i (x - unitStep i) = n := by
    intro i
    obtain ⟨n, hn⟩ := h i (x - unitStep i)
    exact ⟨-n, by push_cast; linarith⟩
  fin_cases d
  · exact h 0 x
  · exact h 1 x
  · exact neg 0
  · exact neg 1

/-- `E_k + α_ℓ` is a half-unit sign on every directed edge. -/
theorem ref_half {q m : Z2} (T : TorusFields q m) (ζ : ℂ) {k ℓ : Z2} (h : Compatible k ℓ) (x : Z2)
    (d : Fin 4) :
    stepVal (T.E ζ k) x d + stepVal (T.al ζ ℓ) x d = 1 / 2 ∨
      stepVal (T.E ζ k) x d + stepVal (T.al ζ ℓ) x d = -(1 / 2) := by
  have hH : ∀ i y, T.E ζ k i y + T.al ζ ℓ i y = 1 / 2 ∨ T.E ζ k i y + T.al ζ ℓ i y = -(1 / 2) := by
    intro i y
    have e : T.E ζ k i y + T.al ζ ℓ i y = T.E0 k i y + T.al0 ℓ i y
        + constField ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)) i y := by
      have c : (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)
          = (ζ - toC k) / (starRingEnd ℂ) (toC q) + (toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q) := by
        ring
      simp only [TorusFields.E, TorusFields.al, constField, c, add_re, add_im]
      split_ifs <;> ring
    rw [e]
    exact T.half k ℓ h i y
  rw [← stepVal_add]
  exact stepVal_half (B := Set.univ) (fun i y _ _ => hH i y) trivial trivial

/-- The fractional class of `E_k` at the parameter `ζ` does not depend on `k`. -/
theorem E_class {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k y : Z2) :
    (∃ n : ℤ, T.E ζ k 0 y - (L0 q m y + (ζ - T.c) / (starRingEnd ℂ) (toC q)).re = n) ∧
      (∃ n : ℤ, T.E ζ k 1 y - (L0 q m y + (ζ - T.c) / (starRingEnd ℂ) (toC q)).im = n) := by
  have e : L0 q m y + (ζ - T.c) / (starRingEnd ℂ) (toC q)
      = (L0 q m y + (toC k - T.c) / (starRingEnd ℂ) (toC q)) + (ζ - toC k) / (starRingEnd ℂ) (toC q) := by
    ring
  obtain ⟨⟨n, hn⟩, ⟨n', hn'⟩⟩ := T.E0_class k y
  refine ⟨⟨n, ?_⟩, ⟨n', ?_⟩⟩
  · have hE : T.E ζ k 0 y = T.E0 k 0 y + ((ζ - toC k) / (starRingEnd ℂ) (toC q)).re := by
      simp [TorusFields.E, constField]
    rw [hE, e, add_re]
    linarith
  · have hE : T.E ζ k 1 y = T.E0 k 1 y + ((ζ - toC k) / (starRingEnd ℂ) (toC q)).im := by
      simp [TorusFields.E, constField]
    rw [hE, e, add_im]
    linarith

end M2Int

open M2Int

theorem refInt_holds : refInt := by
  intro q m _ T ζ x d k ℓ k' ℓ' h h'
  have hE : ∀ i y, ∃ n : ℤ, T.E ζ k i y - T.E ζ k' i y = n := by
    intro i y
    fin_cases i
    · obtain ⟨n, hn⟩ := (E_class T ζ k y).1
      obtain ⟨n', hn'⟩ := (E_class T ζ k' y).1
      exact ⟨n - n', by simp only [Fin.zero_eta]; push_cast; linarith⟩
    · obtain ⟨n, hn⟩ := (E_class T ζ k y).2
      obtain ⟨n', hn'⟩ := (E_class T ζ k' y).2
      exact ⟨n - n', by simp only [Fin.mk_one]; push_cast; linarith⟩
  obtain ⟨a, ha⟩ := stepVal_int hE x d
  obtain ⟨c, hc, hc1⟩ := halfDiff (ref_half T ζ h x d) (ref_half T ζ h' x d)
  exact pair_of ha (by rw [← hc]; ring) hc1

theorem edgeInt_holds : edgeInt := by
  intro q m hq T B lam θ X hX x d hx hxd k ℓ hk
  set ζ := zetaAt T lam θ x with hζdef
  set w : ℂ := lam - toC m / (starRingEnd ℂ) (toC q) with hw
  have hq0 : toC q ≠ 0 := by
    intro h
    apply hq
    ext i
    fin_cases i
    · have := congrArg re h
      simpa [toC] using this
    · have := congrArg im h
      simpa [toC] using this
  have hqc : (starRingEnd ℂ) (toC q) ≠ 0 := (map_ne_zero _).2 hq0
  have hζ : (ζ - T.c) / (starRingEnd ℂ) (toC q) = θ + w * (starRingEnd ℂ) (toC x) := by
    rw [hζdef, hw]
    simp only [zetaAt, Mmap, mu, map_div₀]
    field_simp
    ring
  -- the classes of `X.E` and of `E_k` at a site of `B` differ by the drift `w (x - y)‾`
  have hdiff : ∀ y ∈ B,
      (∃ n : ℤ, X.E 0 y - T.E ζ k 0 y = n - (w * ((starRingEnd ℂ) (toC x) - (starRingEnd ℂ) (toC y))).re) ∧
      (∃ n : ℤ, X.E 1 y - T.E ζ k 1 y = n - (w * ((starRingEnd ℂ) (toC x) - (starRingEnd ℂ) (toC y))).im) := by
    intro y hy
    have e : L0 q m y + (ζ - T.c) / (starRingEnd ℂ) (toC q)
        = (θ + lam * (starRingEnd ℂ) (toC y))
          + w * ((starRingEnd ℂ) (toC x) - (starRingEnd ℂ) (toC y)) := by
      rw [hζ, hw, L0]
      ring
    obtain ⟨⟨n, hn⟩, ⟨n', hn'⟩⟩ := hX.frac y hy
    obtain ⟨p, hp⟩ := (E_class T ζ k y).1
    obtain ⟨p', hp'⟩ := (E_class T ζ k y).2
    rw [e, add_re] at hp
    rw [e, add_im] at hp'
    exact ⟨⟨n - p, by push_cast; linarith⟩, ⟨n' - p', by push_cast; linarith⟩⟩
  have c0 : corr lam q m 0 = 0 := if_neg (by decide)
  have c1 : corr lam q m 1 = 0 := if_neg (by decide)
  have c2 : corr lam q m 2 = w.re := by
    have s : toC (step 2) = -1 := by simp [toC, step, Complex.ext_iff]
    rw [corr, if_pos (by decide), s, ← hw]
    simp
  have c3 : corr lam q m 3 = -w.re := by
    have s : toC (step 3) = -I := by simp [toC, step, Complex.ext_iff]
    rw [corr, if_pos (by decide), s, ← hw, map_neg, conj_I, neg_neg, mul_assoc, I_mul_I, mul_neg, mul_one,
      neg_re]
  have hmem : ∀ i : Fin 2, step d = -unitStep i → x - unitStep i ∈ B := by
    intro i h
    rwa [sub_eq_add_neg, ← h]
  have ha : ∃ a : ℤ, stepVal X.E x d - Eref T lam ζ x k d = a := by
    fin_cases d
    · obtain ⟨n, hn⟩ := (hdiff x hx).1
      rw [sub_self, mul_zero, zero_re, sub_zero] at hn
      refine ⟨n, ?_⟩
      show X.E 0 x - (T.E ζ k 0 x + corr lam q m 0) = n
      rw [c0]
      linarith
    · obtain ⟨n, hn⟩ := (hdiff x hx).2
      rw [sub_self, mul_zero, zero_im, sub_zero] at hn
      refine ⟨n, ?_⟩
      show X.E 1 x - (T.E ζ k 1 x + corr lam q m 1) = n
      rw [c1]
      linarith
    · have hy : x - unitStep 0 ∈ B :=
        hmem 0 (by ext j; fin_cases j <;> simp [step, unitStep])
      have s : (starRingEnd ℂ) (toC x) - (starRingEnd ℂ) (toC (x - unitStep 0)) = 1 := by
        have : toC (x - unitStep 0) = toC x - 1 := by simp [toC, unitStep, Complex.ext_iff]
        rw [this, map_sub, map_one]
        ring
      obtain ⟨n, hn⟩ := (hdiff _ hy).1
      rw [s, mul_one] at hn
      refine ⟨-n, ?_⟩
      show -X.E 0 (x - unitStep 0) - (-T.E ζ k 0 (x - unitStep 0) + corr lam q m 2) = ((-n : ℤ) : ℝ)
      rw [c2]
      push_cast
      linarith
    · have hy : x - unitStep 1 ∈ B :=
        hmem 1 (by ext j; fin_cases j <;> simp [step, unitStep])
      have s : (starRingEnd ℂ) (toC x) - (starRingEnd ℂ) (toC (x - unitStep 1)) = -I := by
        have : toC (x - unitStep 1) = toC x - I := by simp [toC, unitStep, Complex.ext_iff]
        rw [this, map_sub, conj_I]
        ring
      have t : (w * -I).im = -w.re := by simp
      obtain ⟨n, hn⟩ := (hdiff _ hy).2
      rw [s, t] at hn
      refine ⟨-n, ?_⟩
      show -X.E 1 (x - unitStep 1) - (-T.E ζ k 1 (x - unitStep 1) + corr lam q m 3) = ((-n : ℤ) : ℝ)
      rw [c3]
      push_cast
      linarith
  obtain ⟨a, ha⟩ := ha
  obtain ⟨c, hc, hc1⟩ := halfDiff (stepVal_half hX.half hx hxd) (ref_half T ζ hk x d)
  refine pair_of ha ?_ hc1
  rw [← hc, Eref]
  ring

end FinalRotors

#print axioms FinalRotors.edgeInt_holds
#print axioms FinalRotors.refInt_holds
