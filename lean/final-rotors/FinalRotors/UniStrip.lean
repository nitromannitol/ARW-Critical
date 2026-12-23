/-
Symmetry in final rotors, the uniform bounds, the two combinations (`uni_strips` of U1.lean). `F` numbers
the strips of a change of the current and `G` those of a change of the gradient. Around each of the
two cycles `F ± G` takes two consecutive values; if the two pairs differed, one of `F`, `G` would be
bounded. The cycles come from the fields `unit_E`, `unit_al` of `TorusFields`, and they have no
common bond (`CrossCount`).
-/
import FinalRotors.UniLong

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace UniStrip

open X24e UniLong

/-- The four faces at a site, counterclockwise; `quad v d` is left of the step `d` from `v`. -/
def quad (v : Z2) (d : Fin 4) : Z2 :=
  ![v, v - unitStep 0, v - unitStep 0 - unitStep 1, v - unitStep 1] d

/-- A step taken backwards has on its left what was on its right. -/
lemma quad_back (v : Z2) (d : Fin 4) : quad (v + step d) (d + 2) = quad v (d - 1) := by
  have h0 : step 0 = unitStep 0 := by decide
  have h1 : step 1 = unitStep 1 := by decide
  have h2 : step 2 = -unitStep 0 := by decide
  have h3 : step 3 = -unitStep 1 := by decide
  fin_cases d
  · show v + step 0 - unitStep 0 - unitStep 1 = v - unitStep 1
    rw [h0]; abel
  · show v + step 1 - unitStep 1 = v
    rw [h1]; abel
  · show v + step 2 = v - unitStep 0
    rw [h2]; abel
  · show v + step 3 - unitStep 0 = v - unitStep 0 - unitStep 1
    rw [h3]; abel

lemma quad_diff (A : Fin 2 → Z2 → ℝ) (F : Z2 → ℝ)
    (h : ∀ i f, F (f + unitStep i) - F f = dualRot A i f) (v : Z2) (d : Fin 4) :
    F (quad v d) - F (quad v (d - 1)) = stepVal A v d := by
  have r0 : ∀ f, F (f + unitStep 0) - F f = -A 1 (f + unitStep 0) := fun f => by
    rw [h 0 f]; simp [dualRot]
  have r1 : ∀ f, F (f + unitStep 1) - F f = A 0 (f + unitStep 1) := fun f => by
    rw [h 1 f]; simp [dualRot]
  have c : v - unitStep 0 - unitStep 1 + unitStep 0 = v - unitStep 1 := by abel
  fin_cases d
  · show F v - F (v - unitStep 1) = A 0 v
    have e := r1 (v - unitStep 1)
    rwa [sub_add_cancel] at e
  · show F (v - unitStep 0) - F v = A 1 v
    have e := r0 (v - unitStep 0)
    rw [sub_add_cancel] at e
    linarith
  · show F (v - unitStep 0 - unitStep 1) - F (v - unitStep 0) = -A 0 (v - unitStep 0)
    have e := r1 (v - unitStep 0 - unitStep 1)
    rw [sub_add_cancel] at e
    linarith
  · show F (v - unitStep 1) - F (v - unitStep 0 - unitStep 1) = -A 1 (v - unitStep 1)
    have e := r0 (v - unitStep 0 - unitStep 1)
    rw [c] at e
    exact e

/-- The flow at a site of a cycle: one along the step out, minus one back along the step in. -/
lemma flow_at {q h : Z2} (c : TorusCycle q h) (m : ℕ) (d : Fin 4) :
    stepVal c.flow (c.x (m + 1)) d
      = (if d = c.d (m + 1) then (1 : ℝ) else 0) - (if d = c.d m + 2 then 1 else 0) := by
  classical
  have two : ∀ a b : Fin 4, (a = b + 2) = (b = a + 2) := by decide
  rw [X24e.stepVal_flow, Finset.sum_sub_distrib]
  have out : ∀ n ∈ Finset.range c.len,
      (if Cong q (c.x n) (c.x (m + 1)) ∧ c.d n = d then (1 : ℝ) else 0)
        = if n = (m + 1) % c.len then (if d = c.d (m + 1) then (1 : ℝ) else 0) else 0 := by
    intro n hn
    have hv := visit c (m + 1) n (c.x (m + 1)) (refl_cong _ _) (Finset.mem_range.1 hn)
    rw [← ite_and]
    refine if_congr ⟨fun h' => ?_, fun h' => ?_⟩ rfl rfl
    · have e := hv.1 h'.1
      exact ⟨e, by rw [← h'.2, e, ← X24a.d_mod c (m + 1)]⟩
    · exact ⟨hv.2 h'.1, by rw [h'.1, ← X24a.d_mod c (m + 1), h'.2]⟩
  have back : ∀ n ∈ Finset.range c.len,
      (if Cong q (c.x (n + 1)) (c.x (m + 1)) ∧ c.d n = d + 2 then (1 : ℝ) else 0)
        = if n = m % c.len then (if d = c.d m + 2 then (1 : ℝ) else 0) else 0 := by
    intro n hn
    have nl := Finset.mem_range.1 hn
    have key : Cong q (c.x (n + 1)) (c.x (m + 1)) ↔ n = m % c.len := by
      constructor
      · intro h'
        have e : n + 1 ≡ m + 1 [MOD c.len] := mod_of_cong c h'
        have e' : n % c.len = m % c.len := Nat.ModEq.add_right_cancel' 1 e
        rwa [Nat.mod_eq_of_lt nl] at e'
      · intro h'
        have e' : n ≡ m [MOD c.len] := by
          show n % c.len = m % c.len
          rw [Nat.mod_eq_of_lt nl, h']
        have e : (n + 1) % c.len = (m + 1) % c.len := e'.add_right 1
        have v := visit c (m + 1) ((m + 1) % c.len) (c.x (m + 1)) (refl_cong _ _)
          (Nat.mod_lt _ c.pos)
        exact (cong_trans_iff (cong_mod c (n + 1))).2 (e ▸ v.2 rfl)
    rw [← ite_and]
    refine if_congr ⟨fun h' => ?_, fun h' => ?_⟩ rfl rfl
    · have e := key.1 h'.1
      refine ⟨e, ?_⟩
      rw [two, ← h'.2, e, ← X24a.d_mod c m]
    · refine ⟨key.2 h'.1, ?_⟩
      rw [h'.1, ← X24a.d_mod c m, two]
      exact h'.2
  rw [Finset.sum_congr rfl out, Finset.sum_congr rfl back,
    Finset.sum_ite_eq' (Finset.range c.len), Finset.sum_ite_eq' (Finset.range c.len),
    if_pos (Finset.mem_range.2 (Nat.mod_lt _ c.pos)),
    if_pos (Finset.mem_range.2 (Nat.mod_lt _ c.pos))]

/-- A cycle does not turn back. -/
lemma no_back {q h : Z2} (c : TorusCycle q h) (hlen : 2 < c.len) (m : ℕ) :
    c.d (m + 1) ≠ c.d m + 2 := by
  intro e
  have opp : step (c.d m + 2) = -step (c.d m) := step_opp _
  have h6 : c.x (m + 2) = c.x m := by
    rw [c.next (m + 1), e, c.next m, opp, add_neg_cancel_right]
  have h7 : (m + 2) % c.len = m % c.len := mod_of_cong c (h6 ▸ refl_cong _ _)
  have h9 : c.len ∣ 2 := by
    have := (Nat.modEq_iff_dvd' (Nat.le_add_right m 2)).1 h7.symm
    rwa [Nat.add_sub_cancel_left] at this
  exact absurd (Nat.le_of_dvd two_pos h9) (not_le.2 hlen)

/-- The values on the four faces at a site with one step in and one step out. -/
lemma four (w : Fin 4 → ℤ) (o b : Fin 4) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ob : o ≠ b)
    (h : ∀ d, w d - w (d - 1) = ε * ((if d = o then 1 else 0) - (if d = b then 1 else 0))) :
    (∀ d, w d = w b ∨ w d = w b + ε) ∧ w (o - 1) = w b := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  rw [show (0 : Fin 4) - 1 = 3 by decide] at h0
  rw [show (1 : Fin 4) - 1 = 0 by decide] at h1
  rw [show (2 : Fin 4) - 1 = 1 by decide] at h2
  rw [show (3 : Fin 4) - 1 = 2 by decide] at h3
  have m0 : (0 : Fin 4) - 1 = 3 := by decide
  have m1 : (1 : Fin 4) - 1 = 0 := by decide
  have m2 : (2 : Fin 4) - 1 = 1 := by decide
  have m3 : (3 : Fin 4) - 1 = 2 := by decide
  rcases hε with rfl | rfl <;> fin_cases o <;> fin_cases b <;>
    simp [m0, m1, m2, m3, Fin.forall_fin_succ] at h0 h1 h2 h3 ob ⊢ <;> omega

/-- Around a cycle `F + G` takes two consecutive values, if `F` numbers the strips of `±` the cycle
and `G` is constant along it. -/
lemma side {q h : Z2} (hq : 5 ≤ ‖toC q‖) (hh : h ≠ 0) (c : TorusCycle q h) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (F G : Z2 → ℤ)
    (hF : ∀ i f, ((F (f + unitStep i) : ℝ) - F f) = ε * dualRot c.flow i f)
    (hG : ∀ m, G (c.x (m + 1)) = G (c.x m)) :
    ∃ k : ℤ, ∀ m d, F (quad (c.x (m + 1)) d) + G (c.x (m + 1)) = k
      ∨ F (quad (c.x (m + 1)) d) + G (c.x (m + 1)) = k + 1 := by
  have hlen := FlowStep.two_lt_len hq hh c
  have εε : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have diff : ∀ v d, ((F (quad v d) : ℝ) - F (quad v (d - 1))) = ε * stepVal c.flow v d := by
    intro v d
    have := quad_diff c.flow (fun f => (ε : ℝ) * F f) (fun i f => by
      rw [← mul_sub, hF, ← mul_assoc, εε, one_mul]) v d
    rw [← this, ← mul_sub, ← mul_assoc, εε, one_mul]
  set a : ℕ → ℤ := fun m => F (quad (c.x m) (c.d m - 1)) with ha
  have step' : ∀ m, a (m + 1) = a m ∧ ∀ d, F (quad (c.x (m + 1)) d) = a m
      ∨ F (quad (c.x (m + 1)) d) = a m + ε := by
    intro m
    have e : ∀ d, F (quad (c.x (m + 1)) d) - F (quad (c.x (m + 1)) (d - 1))
        = ε * ((if d = c.d (m + 1) then 1 else 0) - (if d = c.d m + 2 then 1 else 0)) := by
      intro d
      have := diff (c.x (m + 1)) d
      rw [flow_at] at this
      exact_mod_cast this
    have f := four (fun d => F (quad (c.x (m + 1)) d)) _ _ ε hε (no_back c hlen m) e
    have back : F (quad (c.x (m + 1)) (c.d m + 2)) = a m := by
      rw [c.next, quad_back]
    simp only [back] at f
    exact ⟨f.2, f.1⟩
  have acon : ∀ m, a m = a 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [(step' m).1, ih]
  have gcon : ∀ m, G (c.x m) = G (c.x 0) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [hG, ih]
  refine ⟨a 0 + G (c.x 0) + min ε 0, fun m d => ?_⟩
  have := (step' m).2 d
  rw [acon m] at this
  rw [gcon (m + 1)]
  rcases hε with rfl | rfl
  · rw [show min (1 : ℤ) 0 = 0 by decide]; omega
  · rw [show min (-1 : ℤ) 0 = -1 by decide]; omega

lemma quad_add (v t : Z2) (d : Fin 4) : quad (v + t) d = quad v d + t := by
  fin_cases d <;> simp [quad] <;> abel

/-- A site at an end of a bond that carries the flow is a site of the cycle. -/
lemma on_cycle {q h : Z2} (c : TorusCycle q h) (i : Fin 2) (y : Z2) (hf : c.flow i y ≠ 0) :
    (∃ m z, y = c.x (m + 1) + mulG q z) ∧ ∃ m z, y + unitStep i = c.x (m + 1) + mulG q z := by
  classical
  have e : stepVal c.flow y (![0, 1] i) = c.flow i y := by
    fin_cases i <;> rfl
  have s : step (![0, 1] i) = unitStep i := by
    fin_cases i <;> decide
  rw [← e, X24e.stepVal_flow] at hf
  obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have later : ∀ n y, Cong q (c.x n) y → ∃ m z, y = c.x (m + 1) + mulG q z := by
    intro n y hc
    obtain ⟨w, hw⟩ := hc
    have p := c.pos
    refine ⟨n + c.len - 1, -(w + h), ?_⟩
    have e1 : n + c.len - 1 + 1 = n + c.len := by omega
    rw [e1, c.winding, hw, X24a.mulG_neg, X24a.mulG_add]
    abel
  by_cases h1 : Cong q (c.x n) y ∧ c.d n = ![0, 1] i
  · obtain ⟨w, hw⟩ := h1.1
    refine ⟨later n y h1.1, later (n + 1) _ ⟨w, ?_⟩⟩
    rw [c.next, h1.2, s, hw]
    abel
  · rw [if_neg h1, zero_sub, neg_ne_zero] at hn
    have h2 : Cong q (c.x (n + 1)) y ∧ c.d n = ![0, 1] i + 2 := by
      by_contra h2
      exact hn (if_neg h2)
    obtain ⟨w, hw⟩ := h2.1
    refine ⟨later (n + 1) y h2.1, later n _ ⟨w, ?_⟩⟩
    have n' := c.next n
    rw [h2.2, step_opp, s, hw] at n'
    have : c.x n = y + mulG q w + unitStep i := by
      rw [n', neg_add_cancel_right]
    rw [this]
    abel

lemma const_int (J : Z2 → ℤ) (h : ∀ i x, J (x + unitStep i) = J x) (x y : Z2) : J x = J y := by
  have a := X8.const_of_steps (fun x => (J x : ℝ)) (fun i x => by simp only [h])
  exact_mod_cast (a x).trans (a y).symm

/-- `F - G` takes two consecutive values: `F` numbers the strips of the cycle `c`, `G` those of the
cycle `e`, and the two cycles have no common bond. -/
lemma core {q h1 h2 : Z2} (hq : 5 ≤ ‖toC q‖) (n1 : h1 ≠ 0) (n2 : h2 ≠ 0) (c : TorusCycle q h1)
    (e : TorusCycle q h2) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (A : Fin 2 → Z2 → ℝ) (F G : Z2 → ℤ)
    (hF : ∀ i x, ((F (x + unitStep i) : ℝ) - F x) = dualRot c.flow i x)
    (hG : ∀ i x, ((G (x + unitStep i) : ℝ) - G x) = A i x)
    (hA : ∀ i x, dualRot A i x = ε * e.flow i x)
    (dis : ∀ i x, c.flow i x ≠ 0 → A i x = 0)
    (per : ∀ w s z, F (w + mulG q z) - G (s + mulG q z) = F w - G s)
    (Fbig : ∃ x y, F x - F y = 2) (Gbig : ∃ x y, G x - G y = 2) :
    ∃ k : ℤ, ∀ x, F x - G x = k ∨ F x - G x = k + 1 := by
  have εε : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have ε0 : (ε : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one εε
  have eF : ∀ i x, e.flow i x = ε * dualRot A i x := by
    intro i x
    rw [hA, ← mul_assoc, εε, one_mul]
  have dis' : ∀ i x, dualRot A i x ≠ 0 → dualRot c.flow i x = 0 := by
    have dis2 : ∀ i x, A i x ≠ 0 → c.flow i x = 0 := fun i x ha => by
      by_contra hc
      exact ha (dis i x hc)
    intro i x
    unfold dualRot
    split_ifs
    · rw [neg_ne_zero, neg_eq_zero]; exact dis2 _ _
    · exact dis2 _ _
  -- on each cycle the other function is constant
  have gcon : ∀ m, -G (c.x (m + 1)) = -G (c.x m) := by
    intro m
    have o := flowOnStep_holds q h1 hq n1 c m
    rw [stepVal_eq] at o
    have nz := right_ne_zero_of_mul_eq_one o
    have s := pot_step A (fun x => (G x : ℝ)) (fun i x => (hG i x).symm) (c.x m) (c.d m)
    rw [stepVal_eq, dis _ _ nz, mul_zero, ← c.next, sub_eq_zero] at s
    have : G (c.x (m + 1)) = G (c.x m) := by exact_mod_cast s
    rw [this]
  have fcon : ∀ m, F (e.x (m + 1)) = F (e.x m) := by
    intro m
    have o := flowOnStep_holds q h2 hq n2 e m
    rw [stepVal_eq] at o
    have nz := right_ne_zero_of_mul_eq_one o
    rw [eF] at nz
    have z := dis' _ _ (right_ne_zero_of_mul nz)
    have s := pot_step (dualRot c.flow) (fun x => (F x : ℝ)) (fun i x => (hF i x).symm)
      (e.x m) (e.d m)
    rw [stepVal_eq, z, mul_zero, ← e.next, sub_eq_zero] at s
    exact_mod_cast s
  obtain ⟨k, hk⟩ := side hq n1 c 1 (Or.inl rfl) F (fun y => -G y)
    (fun i f => by rw [Int.cast_one, one_mul]; exact hF i f) gcon
  have hF' : ∀ i f, (((-G (f + unitStep i + unitStep 0 + unitStep 1) : ℤ) : ℝ)
      - ((-G (f + unitStep 0 + unitStep 1) : ℤ) : ℝ)) = ε * dualRot e.flow i f := by
    intro i f
    have a := hG i (f + unitStep 0 + unitStep 1)
    have r : f + unitStep i + unitStep 0 + unitStep 1
        = f + unitStep 0 + unitStep 1 + unitStep i := by abel
    have b : dualRot e.flow i f = -(ε * A i (f + unitStep 0 + unitStep 1)) := by
      fin_cases i
      · show -e.flow 1 (f + unitStep 0) = -(ε * A 0 (f + unitStep 0 + unitStep 1))
        rw [eF]
        rfl
      · show e.flow 0 (f + unitStep 1) = -(ε * A 1 (f + unitStep 0 + unitStep 1))
        rw [eF, add_right_comm]
        show (ε : ℝ) * -A 1 (f + unitStep 1 + unitStep 0) = _
        rw [mul_neg]
    rw [r, b, mul_neg, ← mul_assoc, εε, one_mul, Int.cast_neg, Int.cast_neg]
    linarith
  obtain ⟨k', hk'⟩ := side hq n2 e ε hε (fun y => -G (y + unitStep 0 + unitStep 1)) F hF' fcon
  -- the pairs of a site and a face that the two cycles control
  have onC : ∀ m z d, F (quad (c.x (m + 1) + mulG q z) d) - G (c.x (m + 1) + mulG q z) = k
      ∨ F (quad (c.x (m + 1) + mulG q z) d) - G (c.x (m + 1) + mulG q z) = k + 1 := by
    intro m z d
    rw [quad_add, per]
    have := hk m d
    omega
  set o : Z2 := unitStep 0 + unitStep 1 with ho
  have onD : ∀ m z d, F (e.x (m + 1) + mulG q z) - G (quad (e.x (m + 1) + mulG q z) d + o) = k'
      ∨ F (e.x (m + 1) + mulG q z) - G (quad (e.x (m + 1) + mulG q z) d + o) = k' + 1 := by
    intro m z d
    have r : quad (e.x (m + 1)) d + mulG q z + o = quad (e.x (m + 1)) d + o + mulG q z := by abel
    rw [quad_add, r, per]
    have := hk' m d
    simp only [add_assoc, ← ho] at this ⊢
    omega
  -- a site moves on a fixed face
  have move1 : ∀ i x, G (x + unitStep i) = G x
      ∨ (F x - G x = k' ∨ F x - G x = k' + 1)
        ∧ (F x - G (x + unitStep i) = k' ∨ F x - G (x + unitStep i) = k' + 1) := by
    intro i x
    by_cases h0 : A i x = 0
    · have := hG i x
      rw [h0, sub_eq_zero] at this
      exact Or.inl (by exact_mod_cast this)
    · right
      have nz : e.flow (Fin.rev i) (x - unitStep (Fin.rev i)) ≠ 0 := by
        rw [eF]
        refine mul_ne_zero ε0 ?_
        fin_cases i
        · show dualRot A 1 (x - unitStep 1) ≠ 0
          show A 0 (x - unitStep 1 + unitStep 1) ≠ 0
          rwa [sub_add_cancel]
        · show dualRot A 0 (x - unitStep 0) ≠ 0
          show -A 1 (x - unitStep 0 + unitStep 0) ≠ 0
          rw [sub_add_cancel]
          exact neg_ne_zero.2 h0
      obtain ⟨-, m, z, hm⟩ := on_cycle e _ _ nz
      rw [sub_add_cancel] at hm
      have s0 : quad x 2 + o = x := by
        show x - unitStep 0 - unitStep 1 + (unitStep 0 + unitStep 1) = x
        abel
      have s1 : quad x (![3, 1] i) + o = x + unitStep i := by
        fin_cases i
        · show x - unitStep 1 + (unitStep 0 + unitStep 1) = x + unitStep 0
          abel
        · show x - unitStep 0 + (unitStep 0 + unitStep 1) = x + unitStep 1
          abel
      have a := onD m z 2
      have b := onD m z (![3, 1] i)
      rw [← hm, s0] at a
      rw [← hm, s1] at b
      exact ⟨a, b⟩
  -- a face moves at a fixed site
  have move2 : ∀ i x, F (x + unitStep i) = F x
      ∨ (F x - G (x + unitStep i) = k ∨ F x - G (x + unitStep i) = k + 1)
        ∧ (F (x + unitStep i) - G (x + unitStep i) = k
          ∨ F (x + unitStep i) - G (x + unitStep i) = k + 1) := by
    intro i x
    by_cases h0 : dualRot c.flow i x = 0
    · have := hF i x
      rw [h0, sub_eq_zero] at this
      exact Or.inl (by exact_mod_cast this)
    · right
      have nz : c.flow (Fin.rev i) (x + unitStep i) ≠ 0 := by
        fin_cases i
        · exact neg_ne_zero.1 h0
        · exact h0
      obtain ⟨⟨m, z, hm⟩, -⟩ := on_cycle c _ _ nz
      have s0 : quad (x + unitStep i) 0 = x + unitStep i := rfl
      have s1 : quad (x + unitStep i) (![1, 3] i) = x := by
        fin_cases i
        · show x + unitStep 0 - unitStep 0 = x
          abel
        · show x + unitStep 1 - unitStep 1 = x
          abel
      have a := onC m z (![1, 3] i)
      have b := onC m z 0
      rw [← hm, s1] at a
      rw [← hm, s0] at b
      exact ⟨a, b⟩
  rcases lt_trichotomy k' k with lt | eq | gt
  · exfalso
    obtain ⟨x, y, hxy⟩ := Fbig
    have := const_int (fun x => F x - if k + 1 ≤ F x - G x then 1 else 0) (fun i x => by
      have a := move1 i x
      have b := move2 i x
      split_ifs <;> omega) x y
    split_ifs at this <;> omega
  · refine ⟨k, fun x => ?_⟩
    have := const_int (fun x => if F x - G x = k ∨ F x - G x = k + 1 then 1 else 0) (fun i x => by
      have a := move1 i x
      have b := move2 i x
      refine if_congr ⟨fun _ => ?_, fun _ => ?_⟩ rfl rfl <;> omega) x (c.x 1)
    have start := onC 0 0 0
    rw [X24a.mulG_zero, add_zero] at start
    change F (c.x 1) - G (c.x 1) = k ∨ F (c.x 1) - G (c.x 1) = k + 1 at start
    rw [if_pos start] at this
    by_contra h
    rw [if_neg h] at this
    exact zero_ne_one this
  · exfalso
    obtain ⟨x, y, hxy⟩ := Gbig
    have := const_int (fun x => G x + if k' + 1 ≤ F x - G x then 1 else 0) (fun i x => by
      have a := move1 i x
      have b := move2 i x
      split_ifs <;> omega) x y
    split_ifs at this <;> omega

/-- One of the two combinations; `s` is the sign between the two linear parts. -/
lemma combo {q m : Z2} (hq : 5 ≤ ‖toC q‖) (T : TorusFields q m) (k : Z2) (j h : Fin 2) (hne : h ≠ j)
    {H H' P P' : Z2 → ℝ} (hH : IsStream q (T.E0 k) H) (hH' : IsStream q (T.E0 (k + unitStep j)) H')
    (hP : IsPot q (T.al0 k) P) (hP' : IsPot q (T.al0 (k - unitStep h)) P')
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hlin : ∀ x, linS q j x = s * linP q h x) :
    ∃ c : ℝ, ∀ x, (H' x - H x) - s * (P' x - P x) = c
      ∨ (H' x - H x) - s * (P' x - P x) = c + 1 := by
  have hq0 : q ≠ 0 := Uni.ne_zero_of hq
  have hqc : (starRingEnd ℂ) (toC q) ≠ 0 := by
    refine (map_ne_zero _).2 fun h0 => ?_
    rw [h0, norm_zero] at hq
    norm_num at hq
  obtain ⟨c, hc⟩ := T.unit_E k j
  obtain ⟨e, he⟩ := T.unit_al (k - unitStep h) h
  have hE : dE T 0 k k j = c.flow := by
    funext i x
    rw [dE_self, hc i x]
  set w : ℂ := toC (unitStep h) / (starRingEnd ℂ) (toC q) with hw
  have hA : dAl T 0 k k h
      = fun i x => T.al0 (k - unitStep h) i x - T.al0 k i x - constField w i x := by
    funext i x
    rw [dAl_self]
  have he' : ∀ i x, dualRot (dAl T 0 k k h) i x = -e.flow i x := by
    intro i x
    have b := he i x
    simp only [sub_add_cancel] at b
    rw [← b, hA]
    unfold dualRot
    split_ifs <;> ring
  have dis : ∀ i x, c.flow i x ≠ 0 → dAl T 0 k k h i x = 0 := by
    intro i x hx
    by_contra ha
    obtain ⟨hfin, -, hrep, -⟩ := torusBasics_holds q hq0
    obtain ⟨y, hy, z, rfl⟩ := hrep x
    rw [← hE] at hx
    rw [X8.dE_per T 0 k k j] at hx
    rw [X8.dAl_per T 0 k k h] at ha
    have h0 := (CrossCount_holds torusBasics_holds q m T hq 0 k k (compat_self k) j h).2
    rw [if_neg (Ne.symm hne), Set.ncard_eq_zero
      (Set.Finite.subset (Set.finite_univ.prod hfin) fun u hu => ⟨Set.mem_univ _, hu.1⟩)] at h0
    have : (i, y) ∈ ({u : Fin 2 × Z2 | u.2 ∈ fund q ∧ dE T 0 k k j u.1 u.2 ≠ 0
        ∧ dAl T 0 k k h u.1 u.2 ≠ 0} : Set _) := ⟨hy, hx, ha⟩
    rw [h0] at this
    exact this
  obtain ⟨⟨G, hG⟩, ⟨F, hF⟩, -⟩ :=
    AlternateLines_holds torusBasics_holds q m T hq 0 k k (compat_self k) j h hne
  rw [hE] at hF
  set f : Z2 → ℝ := fun x => H' x - H x - linS q j x with hf
  set g : Z2 → ℝ := fun x => P' x - P x - linP q h x with hg
  have st : ∀ i : Fin 2, step (![0, 1] i) = unitStep i := by
    intro i
    fin_cases i <;> decide
  have sv : ∀ (v : ℂ) (i : Fin 2) x, stepVal (constField v) x (![0, 1] i) = constField v i x := by
    intro v i x
    fin_cases i <;> rfl
  have fi : ∀ i x, f (x + unitStep i) - f x = dualRot c.flow i x := by
    intro i x
    have a := hH'.2.1 i x
    have b := hH.2.1 i x
    set w' : ℂ := I * toC (unitStep j) / (starRingEnd ℂ) (toC q) with hw'
    have l : linS q j (x + unitStep i) - linS q j x = constField w' i x := by
      have := lin_step w' x (![0, 1] i)
      rwa [st, sv] at this
    have r : dualRot c.flow i x
        = dualRot (T.E0 (k + unitStep j)) i x - dualRot (T.E0 k) i x - constField w' i x := by
      have v : w' = I * (toC (unitStep j) / (starRingEnd ℂ) (toC q)) := by rw [hw', mul_div_assoc]
      rw [← hE, v]
      fin_cases i <;> simp [dualRot, dE_self, constField, neg_div] <;> ring
    simp only [hf]
    rw [r, ← a, ← b, ← l]
    ring
  have gi' : ∀ i x, g (x + unitStep i) - g x = dAl T 0 k k h i x := by
    intro i x
    have a := hP'.2.1 i x
    have b := hP.2.1 i x
    have l : linP q h (x + unitStep i) - linP q h x = constField w i x := by
      have := lin_step w x (![0, 1] i)
      rwa [st, sv] at this
    rw [hA]
    simp only [hg]
    rw [a, b, ← l]
    ring
  have Fa : ∀ x, (F x : ℝ) = f x + ((F 0 : ℝ) - f 0) := by
    intro x
    have := X8.const_of_steps (fun x => (F x : ℝ) - f x) (fun i x => by
      have a := hF i x
      have b := fi i x
      linarith) x
    linarith
  have Gb : ∀ x, (G x : ℝ) = g x + ((G 0 : ℝ) - g 0) := by
    intro x
    have := X8.const_of_steps (fun x => (G x : ℝ) - g x) (fun i x => by
      have a := hG i x
      have b := gi' i x
      linarith) x
    linarith
  have ladd : ∀ x y, linS q j (x + y) = linS q j x + linS q j y := by
    intro x y
    simp only [linS, Circuit.toC_add, map_add, mul_add, Complex.add_re]
  have fper : ∀ x z, f (x + mulG q z) = f x - linS q j (mulG q z) := by
    intro x z
    simp only [hf]
    rw [hH'.1, hH.1, ladd]
    ring
  have padd : ∀ x y, linP q h (x + y) = linP q h x + linP q h y := by
    intro x y
    simp only [linP, Circuit.toC_add, map_add, mul_add, Complex.add_re]
  have gper : ∀ x z, g (x + mulG q z) = g x - linP q h (mulG q z) := by
    intro x z
    simp only [hg]
    rw [hP'.1, hP.1, padd]
    ring
  -- one period along which both functions grow
  set z0 : Z2 := mulG ![0, -2] (unitStep j) with hz0
  have big : linS q j (mulG q z0) = -2 := by
    have h2 : toC ![0, -2] = -2 * I := by
      apply Complex.ext <;> simp [toC]
    have u1 : toC (unitStep j) * (starRingEnd ℂ) (toC (unitStep j)) = 1 := by
      fin_cases j <;> apply Complex.ext <;> simp [toC, unitStep]
    have key : I * toC (unitStep j) / (starRingEnd ℂ) (toC q)
        * (starRingEnd ℂ) (toC (mulG q z0)) = -2 := by
      rw [hz0, X24a.toC_mulG, X24a.toC_mulG, h2]
      simp only [map_mul, map_neg, Complex.conj_I, map_ofNat]
      field_simp
      linear_combination (I ^ 2) * u1 + Complex.I_sq
    unfold linS
    rw [key]
    norm_num
  have ss : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have big' : (s : ℝ) * linP q h (mulG q z0) = -2 := by rw [← hlin, big]
  have m0 : ∀ z : Z2, (0 : Z2) + mulG q z = mulG q z := fun z => zero_add _
  obtain ⟨k0, hk0⟩ := core hq (neg_ne_zero.2 (ustep_ne j)) (wind_ne h) c e (-s) (by omega)
    (fun i x => s * dAl T 0 k k h i x) F (fun x => s * G x) hF
    (fun i x => by
      push_cast
      rw [← mul_sub, hG i x])
    (fun i x => by
      have : dualRot (fun i x => (s : ℝ) * dAl T 0 k k h i x) i x
          = s * dualRot (dAl T 0 k k h) i x := by
        unfold dualRot
        split_ifs <;> ring
      rw [this, he']
      push_cast
      ring)
    (fun i x hx => by rw [dis i x hx, mul_zero])
    (fun a b z => by
      have : (F (a + mulG q z) : ℝ) - s * G (b + mulG q z) = F a - s * G b := by
        rw [Fa (a + mulG q z), Fa a, Gb (b + mulG q z), Gb b, fper, gper, hlin]
        ring
      exact_mod_cast this)
    ⟨mulG q z0, 0, by
      have : (F (mulG q z0) : ℝ) - F 0 = 2 := by
        rw [Fa (mulG q z0), Fa 0, ← m0 z0, fper, big]
        ring
      exact_mod_cast this⟩
    ⟨mulG q z0, 0, by
      have : (s : ℝ) * G (mulG q z0) - s * G 0 = 2 := by
        rw [Gb (mulG q z0), Gb 0, ← m0 z0, gper]
        linear_combination -big'
      exact_mod_cast this⟩
  refine ⟨k0 - ((F 0 : ℝ) - f 0) + s * ((G 0 : ℝ) - g 0), fun x => ?_⟩
  have key : (H' x - H x) - s * (P' x - P x)
      = ((F x - s * G x : ℤ) : ℝ) - ((F 0 : ℝ) - f 0) + s * ((G 0 : ℝ) - g 0) := by
    push_cast
    rw [Fa x, Gb x]
    simp only [hf, hg, hlin]
    ring
  rw [key]
  rcases hk0 x with a | a <;> rw [a]
  · left; rfl
  · right
    push_cast
    ring

end UniStrip

open UniStrip in
theorem uni_strips_holds : uni_strips := by
  intro q m hq T k H H0 H1 P P0 P1 hH hH0 hH1 hP hP0 hP1
  have e0 : I * toC (unitStep 0) = toC (unitStep 1) := by
    apply Complex.ext <;> simp [toC, unitStep]
  have e1 : I * toC (unitStep 1) = -toC (unitStep 0) := by
    apply Complex.ext <;> simp [toC, unitStep]
  have l0 : ∀ x, linS q 0 x = ((1 : ℤ) : ℝ) * linP q 1 x := by
    intro x
    rw [Int.cast_one, one_mul, linS, linP, e0]
  have l1 : ∀ x, linS q 1 x = ((-1 : ℤ) : ℝ) * linP q 0 x := by
    intro x
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, linS, linP, e1, neg_div, neg_mul, Complex.neg_re]
  obtain ⟨c, hc⟩ := combo hq T k 0 1 (by decide) hH hH0 hP hP1 1 (Or.inl rfl) l0
  obtain ⟨d, hd⟩ := combo hq T k 1 0 (by decide) hH hH1 hP hP0 (-1) (Or.inr rfl) l1
  refine ⟨⟨c, fun x => ?_⟩, ⟨d, fun x => ?_⟩⟩
  · simpa only [Int.cast_one, one_mul] using hc x
  · simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add] using hd x

end FinalRotors

#print axioms FinalRotors.uni_strips_holds
