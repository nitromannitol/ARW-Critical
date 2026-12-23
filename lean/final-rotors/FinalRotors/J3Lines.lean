/-
Symmetry in final rotors, o(n): the level lines of a strip number and the last and first
meeting of the transverse line with the sides.

A level of a strip number is one lift of the cycle of `unit_al`.
The transverse line crosses the chosen lift once, since the strip number of its family increases along the
lift and by one per period. So it enters the strip from one side and leaves by the other: the parity of the
chosen lift is constant on each side line and differs between the first and the last face of the piece.
-/
import FinalRotors.J3
import FinalRotors.X24e

namespace FinalRotors

namespace J3L

open AlignedRotor AlignedRotor.Circuit Complex

/-! ### Edges and faces -/

theorem edgeOf_eq_iff (x y : Z2) (d e : Fin 4) :
    edgeOf x d = edgeOf y e ↔ (x = y ∧ d = e) ∨ (y = x + step d ∧ e = d + 2) := by
  fin_cases d <;> fin_cases e <;>
    simp [edgeOf, step, unitStep, Prod.ext_iff, funext_iff, Fin.forall_fin_two, Matrix.vecHead,
      Matrix.vecTail] <;> omega

theorem crossedBy_eq_iff (x y : Z2) (d e : Fin 4) :
    crossedBy x d = crossedBy y e ↔ (x = y ∧ d = e) ∨ (y = x + step d ∧ e = d + 2) := by
  fin_cases d <;> fin_cases e <;>
    simp [crossedBy, step, unitStep, Prod.ext_iff, funext_iff, Fin.forall_fin_two, Matrix.vecHead,
      Matrix.vecTail] <;> omega

theorem onEdge_iff_edge (L : LatticeLine) (x : Z2) (d : Fin 4) :
    L.OnEdge x d ↔ ∃ n, edgeOf (L.X n) (L.D n) = edgeOf x d := by
  refine exists_congr fun n => ?_
  rw [edgeOf_eq_iff, L.next]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1, h2⟩

/-- The lower left corner of the four faces, relative to the vertex, as in `Loop.face`. -/
theorem face_eq (x : Z2) : Loop.face x 0 = x ∧ Loop.face x 1 = x - unitStep 0 ∧
    Loop.face x 2 = x - unitStep 0 - unitStep 1 ∧ Loop.face x 3 = x - unitStep 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [Loop.face, unitStep]

/-- The edge leaving `x` in direction `d` is crossed from the face on its right. -/
theorem crossedBy_face (x : Z2) (d : Fin 4) : crossedBy (Loop.face x (d - 1)) (d + 1) = edgeOf x d := by
  obtain ⟨f0, f1, f2, f3⟩ := face_eq x
  fin_cases d
  · show crossedBy (Loop.face x 3) 1 = edgeOf x 0
    rw [f3]; simp [crossedBy, edgeOf]
  · show crossedBy (Loop.face x 0) 2 = edgeOf x 1
    rw [f0]; simp [crossedBy, edgeOf]
  · show crossedBy (Loop.face x 1) 3 = edgeOf x 2
    rw [f1]; simp [crossedBy, edgeOf]
  · show crossedBy (Loop.face x 2) 0 = edgeOf x 3
    rw [f2]; simp [crossedBy, edgeOf]
    abel

theorem face_right_step (x : Z2) (d : Fin 4) : Loop.face x (d - 1) + step (d + 1) = Loop.face x d := by
  obtain ⟨f0, f1, f2, f3⟩ := face_eq x
  fin_cases d
  · show Loop.face x 3 + step 1 = Loop.face x 0
    rw [f3, f0]; funext i; fin_cases i <;> simp [step, unitStep]
  · show Loop.face x 0 + step 2 = Loop.face x 1
    rw [f0, f1]; funext i; fin_cases i <;> simp [step, unitStep, sub_eq_add_neg]
  · show Loop.face x 1 + step 3 = Loop.face x 2
    rw [f1, f2]; funext i; fin_cases i <;> simp [step, unitStep, sub_eq_add_neg]
  · show Loop.face x 2 + step 0 = Loop.face x 3
    rw [f2, f3]; funext i; fin_cases i <;> simp [step, unitStep]

/-- Both ends of a crossed edge are corners of the face left and of the face entered. -/
theorem corner_of_crossed (f x : Z2) (d e : Fin 4) (h : crossedBy f d = edgeOf x e) :
    (∃ s, Loop.face x s = f) ∧ (∃ s, Loop.face x s = f + step d) := by
  rw [← crossedBy_face, crossedBy_eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨e - 1, h1.symm⟩, ⟨e, ?_⟩⟩
    rw [h1, h2, face_right_step]
  · have hd : d = e + 1 + 2 := by
      rw [h2]
      exact (by decide : ∀ a : Fin 4, a = a + 2 + 2) d
    refine ⟨⟨e, ?_⟩, ⟨e - 1, h1⟩⟩
    have back : ∀ a : Fin 4, step a + step (a + 2) = 0 := by decide
    rw [← face_right_step x e, h1, h2, add_assoc, back, add_zero]

/-- Two adjacent faces share a corner. -/
theorem share (f : Z2) (d : Fin 4) : ∃ x s s', Loop.face x s = f ∧ Loop.face x s' = f + step d := by
  obtain ⟨x, e, he⟩ : ∃ x e, crossedBy f d = edgeOf x e := by
    fin_cases d
    · exact ⟨f + unitStep 0, 1, by simp [crossedBy, edgeOf]⟩
    · exact ⟨f + unitStep 1, 0, by simp [crossedBy, edgeOf]⟩
    · exact ⟨f, 1, by simp [crossedBy, edgeOf]⟩
    · exact ⟨f, 0, by simp [crossedBy, edgeOf]⟩
  obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ := corner_of_crossed f x d e he
  exact ⟨x, s, s', hs, hs'⟩

/-! ### The level lines -/

/-- `flipL` changes one coordinate by one and keeps compatibility. -/
theorem flip_spec (k ℓ : Z2) (hc : Compatible k ℓ) (i : Fin 2) :
    Compatible k (flipL k ℓ i) ∧ (flipL k ℓ i = ℓ + unitStep i ∨ flipL k ℓ i = ℓ - unitStep i) := by
  constructor
  · intro j
    by_cases h : j = i
    · subst h
      have := hc j
      simp only [flipL, Function.update_self]
      omega
    · simp only [flipL, Function.update_of_ne h]
      exact hc j
  · rcases hc i with h | h
    · right
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [flipL, Function.update_self, Pi.sub_apply, unitStep, Pi.single_eq_same]
        omega
      · simp [flipL, unitStep, hj]
    · left
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [flipL, Function.update_self, Pi.add_apply, unitStep, Pi.single_eq_same]
        omega
      · simp [flipL, unitStep, hj]

theorem sigma_spec (k ℓ : Z2) (hc : Compatible k ℓ) (i : Fin 2) :
    flipL k ℓ i i - ℓ i = 1 ∨ flipL k ℓ i i - ℓ i = -1 := by
  have := hc i
  simp only [flipL, Function.update_self]
  omega

variable {q m : Z2} (T : TorusFields q m)

/-- The change of the gradient is the difference of two orientation fields. -/
theorem dAl_half (ζ : ℂ) (k ℓ : Z2) (hc : Compatible k ℓ) (i a : Fin 2) (x : Z2) :
    dAl T ζ k ℓ i a x = 1 ∨ dAl T ζ k ℓ i a x = 0 ∨ dAl T ζ k ℓ i a x = -1 := by
  have h1 := T.half k (flipL k ℓ i) (flip_spec k ℓ hc i).1 a x
  have h2 := T.half k ℓ hc a x
  have e : dAl T ζ k ℓ i a x
      = (T.E0 k a x + T.al0 (flipL k ℓ i) a x
          + constField ((toC (flipL k ℓ i) + hhalf - toC k) / (starRingEnd ℂ) (toC q)) a x)
        - (T.E0 k a x + T.al0 ℓ a x + constField ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)) a x) := by
    have c : ∀ u v : ℂ, constField (u - v) a x = constField u a x - constField v a x := by
      intro u v
      unfold constField
      split_ifs <;> simp
    have s : ∀ ℓ' : Z2, (toC ℓ' + hhalf - ζ) / (starRingEnd ℂ) (toC q)
        = (toC ℓ' + hhalf - toC k) / (starRingEnd ℂ) (toC q) - (ζ - toC k) / (starRingEnd ℂ) (toC q) := by
      intro ℓ'
      ring
    simp only [dAl, TorusFields.al, s, c]
    ring
  rw [e]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- The unit cycle on the dual that carries the change of the gradient, with its sign. -/
theorem dual_cycle (ζ : ℂ) (k ℓ : Z2) (hc : Compatible k ℓ) (i : Fin 2) :
    ∃ (ℓ0 : Z2) (cyc : TorusCycle q (mulG ![0, 1] (unitStep i))) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ a x, dualRot (fun b y => T.al0 (ℓ0 + unitStep i) b y
          + constField (toC (unitStep i) / (starRingEnd ℂ) (toC q)) b y - T.al0 ℓ0 b y) a x = cyc.flow a x) ∧
      (∀ a x, dualRot (dAl T ζ k ℓ i) a x = σ * cyc.flow a x) := by
  have c : ∀ (u v : ℂ) a x, constField (u - v) a x = constField u a x - constField v a x := by
    intro u v a x
    unfold constField
    split_ifs <;> simp
  have key : ∀ (ℓ1 ℓ2 : Z2), ℓ2 = ℓ1 + unitStep i → ∀ b y,
      T.al ζ ℓ2 b y - T.al ζ ℓ1 b y = T.al0 (ℓ1 + unitStep i) b y
        + constField (toC (unitStep i) / (starRingEnd ℂ) (toC q)) b y - T.al0 ℓ1 b y := by
    intro ℓ1 ℓ2 h b y
    have s : (toC ℓ2 + hhalf - ζ) / (starRingEnd ℂ) (toC q)
        = (toC ℓ1 + hhalf - ζ) / (starRingEnd ℂ) (toC q) - -(toC (unitStep i) / (starRingEnd ℂ) (toC q)) := by
      have e : toC ℓ2 = toC ℓ1 + toC (unitStep i) := by
        rw [h]; apply Complex.ext <;> simp [toC]
      rw [e]; ring
    have n : constField (-(toC (unitStep i) / (starRingEnd ℂ) (toC q))) b y
        = -constField (toC (unitStep i) / (starRingEnd ℂ) (toC q)) b y := by
      unfold constField
      split_ifs <;> simp
    simp only [TorusFields.al, s, c, n]
    rw [h]
    ring
  rcases (flip_spec k ℓ hc i).2 with h | h
  · obtain ⟨cyc, hcyc⟩ := T.unit_al ℓ i
    refine ⟨ℓ, cyc, 1, Or.inl rfl, hcyc, fun a x => ?_⟩
    have e : dAl T ζ k ℓ i = fun b y => T.al0 (ℓ + unitStep i) b y
        + constField (toC (unitStep i) / (starRingEnd ℂ) (toC q)) b y - T.al0 ℓ b y := by
      funext b y
      exact key ℓ _ h b y
    rw [e, one_mul, hcyc]
  · obtain ⟨cyc, hcyc⟩ := T.unit_al (ℓ - unitStep i) i
    refine ⟨ℓ - unitStep i, cyc, -1, Or.inr rfl, hcyc, fun a x => ?_⟩
    have h' : ℓ = flipL k ℓ i + unitStep i := by rw [h]; abel
    have e : ∀ b y, dAl T ζ k ℓ i b y = -(T.al0 (ℓ - unitStep i + unitStep i) b y
        + constField (toC (unitStep i) / (starRingEnd ℂ) (toC q)) b y - T.al0 (ℓ - unitStep i) b y) := by
      intro b y
      have := key (flipL k ℓ i) ℓ h' b y
      rw [← h, ← this]
      simp only [dAl]
      ring
    rw [← hcyc, neg_one_mul]
    unfold dualRot
    split_ifs <;> simp only [e]

/-- The dual rotation of the differences of a potential, along a step: right end minus left end of the edge
that is crossed. -/
theorem stepVal_dual (F : Fin 2 → Z2 → ℝ) (G : Z2 → ℤ) (h : IsStrip F G) (f : Z2) (d : Fin 4) :
    stepVal (dualRot F) f d = (if d = 0 ∨ d = 3 then (-1 : ℝ) else 1)
      * ((G ((crossedBy f d).1 + unitStep (crossedBy f d).2) : ℝ) - G (crossedBy f d).1) := by
  have a : ∀ x : Z2, x - unitStep 0 + unitStep 0 = x := fun x => sub_add_cancel _ _
  have b : ∀ x : Z2, x - unitStep 1 + unitStep 1 = x := fun x => sub_add_cancel _ _
  fin_cases d
  · have e : stepVal (dualRot F) f 0 = -F 1 (f + unitStep 0) := by simp [stepVal, dualRot]
    show stepVal (dualRot F) f 0 = (-1) * ((G (f + unitStep 0 + unitStep 1) : ℝ) - G (f + unitStep 0))
    rw [e, h]; ring
  · have e : stepVal (dualRot F) f 1 = F 0 (f + unitStep 1) := by simp [stepVal, dualRot]
    show stepVal (dualRot F) f 1 = 1 * ((G (f + unitStep 1 + unitStep 0) : ℝ) - G (f + unitStep 1))
    rw [e, h]; ring
  · have e : stepVal (dualRot F) f 2 = F 1 f := by simp [stepVal, dualRot, a]
    show stepVal (dualRot F) f 2 = 1 * ((G (f + unitStep 1) : ℝ) - G f)
    rw [e, h]; ring
  · have e : stepVal (dualRot F) f 3 = -F 0 f := by simp [stepVal, dualRot, b]
    show stepVal (dualRot F) f 3 = (-1) * ((G (f + unitStep 0) : ℝ) - G f)
    rw [e, h]; ring

theorem levelLines_holds : levelLines := by
  intro _ C C' q m T hq5 hcb ζ k ℓ hc i G hG
  have hq0 : toC q ≠ 0 := norm_pos_iff.1 (by linarith)
  have hqne : q ≠ 0 := fun h => hq0 (X24a.toC_eq_zero.2 h)
  have hh : mulG ![0, 1] (unitStep i) ≠ 0 :=
    (by decide : ∀ i : Fin 2, mulG ![0, 1] (unitStep i) ≠ 0) i
  obtain ⟨ℓ0, cyc, σ, hσ, hcyc, hflow⟩ := dual_cycle T ζ k ℓ hc i
  have hshort : ShortCycle C' cyc := hcb ℓ0 i cyc hcyc
  -- the winding of the cycle is a unit vector along the other coordinate
  obtain ⟨ε, hε, hw⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ mulG ![0, 1] (unitStep i) = ε • unitStep (i + 1) := by
    fin_cases i
    · exact ⟨1, Or.inl rfl, by decide⟩
    · exact ⟨-1, Or.inr rfl, by decide⟩
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> simp [h]
  set τ : ℤ := flipL k ℓ i i - ℓ i with hτ
  have hτ1 : τ = 1 ∨ τ = -1 := sigma_spec k ℓ hc i
  have hτ2 : τ * τ = 1 := by rcases hτ1 with h | h <;> simp [h]
  -- the potential steps by at most one
  have unit : ∀ x a, |G (x + unitStep a) - G x| ≤ 1 := by
    intro x a
    have h := hG.grad a x
    have e : G (x + unitStep a) - G x = 1 ∨ G (x + unitStep a) - G x = 0 ∨ G (x + unitStep a) - G x = -1 := by
      rcases dAl_half T ζ k ℓ hc i a x with h' | h' | h' <;> rw [h'] at h
      · left; exact_mod_cast h
      · right; left; exact_mod_cast h
      · right; right; exact_mod_cast h
    rcases e with e | e | e <;> rw [e] <;> norm_num
  -- the edges that the cycle crosses are those where the potential steps
  have crossing : ∀ f d, stepVal cyc.flow f d ≠ 0 ↔
      G ((crossedBy f d).1 + unitStep (crossedBy f d).2) ≠ G (crossedBy f d).1 := by
    intro f d
    have h1 := stepVal_dual (dAl T ζ k ℓ i) G hG.grad f d
    have h2 : stepVal (dualRot (dAl T ζ k ℓ i)) f d = σ * stepVal cyc.flow f d := by
      unfold stepVal
      split_ifs <;> simp only [hflow] <;> ring
    rw [h2] at h1
    have hs : (if d = 0 ∨ d = 3 then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
    have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    rw [Ne, Ne, not_iff_not]
    constructor
    · intro h
      rw [h, mul_zero] at h1
      have := (mul_eq_zero.1 h1.symm).resolve_left hs
      exact_mod_cast sub_eq_zero.1 this
    · intro h
      rw [h, sub_self, mul_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left hσ0
  -- a face is visited once on the torus, so a step of the cycle has a nonzero value
  have noback : ∀ n, cyc.d (n + 1) ≠ cyc.d n + 2 := by
    intro n h
    have back : ∀ a : Fin 4, step a + step (a + 2) = 0 := by decide
    have h2 : cyc.x (n + 2) = cyc.x n := by
      rw [show n + 2 = (n + 1) + 1 by ring, cyc.next, cyc.next, h, add_assoc, back, add_zero]
    have h3 : X24e.Cong q (cyc.x (n + 2)) (cyc.x n) := ⟨0, by rw [h2, X24a.mulG_zero, add_zero]⟩
    have h4 := (X24e.visit cyc n ((n + 2) % cyc.len) (cyc.x n)
      ⟨0, by rw [X24a.mulG_zero, add_zero]⟩ (Nat.mod_lt _ cyc.pos)).1
      ((X24e.cong_trans_iff (X24e.cong_mod cyc (n + 2))).1 h3)
    have h5 : cyc.len ∣ 2 := by
      have : n ≡ n + 2 [MOD cyc.len] := h4.symm
      have := (Nat.modEq_iff_dvd' (by omega)).1 this
      rwa [show n + 2 - n = 2 by omega] at this
    obtain ⟨t, ht⟩ := h5
    have h6 := X24a.x_add cyc n t
    rw [show n + t * cyc.len = n + 2 by rw [mul_comm, ← ht], h2] at h6
    have h7 : (t : ℤ) • mulG q (mulG ![0, 1] (unitStep i)) = 0 :=
      add_left_cancel (a := cyc.x n) (by rw [add_zero, ← h6])
    rcases smul_eq_zero.1 h7 with h8 | h8
    · have : t = 0 := by exact_mod_cast h8
      subst this
      omega
    · exact X24a.mulG_ne_zero hqne hh h8
  have nz : ∀ n, stepVal cyc.flow (cyc.x n) (cyc.d n) ≠ 0 := by
    intro n
    classical
    have hp : n + cyc.len - 1 + 1 = n + cyc.len := by have := cyc.pos; omega
    have hd : cyc.d (n + cyc.len - 1 + 1) = cyc.d n := by rw [hp, cyc.dper]
    have h := X24e.sum_flow cyc (n + cyc.len - 1) (cyc.x n)
      ⟨mulG ![0, 1] (unitStep i), by rw [hp, cyc.winding]⟩ (fun e => if e = cyc.d n then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    have hne : cyc.d (n + cyc.len - 1) + 2 ≠ cyc.d n := by
      intro hb
      refine noback (n + cyc.len - 1) ?_
      rw [hd, hb]
    rw [h, hd, if_pos rfl, if_neg hne]
    norm_num
  -- the lift through a translate, and the level it runs along
  let S0 : Z2 → LatticeLine := fun z => X24a.lift cyc z hqne hh
  let low : Z2 × Fin 2 → ℤ := fun e => min (G (e.1 + unitStep e.2)) (G e.1)
  have level : ∀ e : Z2 × Fin 2, G (e.1 + unitStep e.2) ≠ G e.1 → LevelEdge G (low e) e := by
    intro e h
    have := abs_le.1 (unit e.1 e.2)
    unfold LevelEdge
    simp only [low]
    omega
  have level_uniq : ∀ lv (e : Z2 × Fin 2), LevelEdge G lv e → G (e.1 + unitStep e.2) ≠ G e.1 ∧ lv = low e := by
    intro lv e h
    unfold LevelEdge at h
    simp only [low]
    omega
  have nzG : ∀ n, G ((crossedBy (cyc.x n) (cyc.d n)).1 + unitStep (crossedBy (cyc.x n) (cyc.d n)).2)
      ≠ G (crossedBy (cyc.x n) (cyc.d n)).1 := fun n => (crossing _ _).1 (nz n)
  -- along one lift the level does not change
  have around : ∀ (f : Z2) (d₁ d₂ : Fin 4) (lv₁ lv₂ : ℤ), d₁ ≠ d₂ →
      LevelEdge G lv₁ (crossedBy f d₁) → LevelEdge G lv₂ (crossedBy f d₂) →
      (∀ d, d ≠ d₁ → d ≠ d₂ → G ((crossedBy f d).1 + unitStep (crossedBy f d).2) = G (crossedBy f d).1) →
      lv₁ = lv₂ := by
    intro f d₁ d₂ lv₁ lv₂ hne h1 h2 h3
    have c0 : crossedBy f 0 = (f + unitStep 0, 1) := rfl
    have c1 : crossedBy f 1 = (f + unitStep 1, 0) := rfl
    have c2 : crossedBy f 2 = (f, 1) := rfl
    have c3 : crossedBy f 3 = (f, 0) := rfl
    have comm : f + unitStep 1 + unitStep 0 = f + unitStep 0 + unitStep 1 := add_right_comm _ _ _
    unfold LevelEdge at h1 h2
    fin_cases d₁ <;> fin_cases d₂ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 h2 h3 hne <;>
      first
        | exact absurd rfl hne
        | (have a0 := h3 0; have a1 := h3 1; have a2 := h3 2; have a3 := h3 3
           simp (config := { decide := true }) only [c0, c1, c2, c3, comm, ne_eq, true_implies, false_implies,
             not_true_eq_false, not_false_eq_true] at h1 h2 a0 a1 a2 a3
           omega)
  have zero : ∀ n d, d ≠ cyc.d (n + 1) → d ≠ cyc.d n + 2 → stepVal cyc.flow (cyc.x (n + 1)) d = 0 := by
    intro n d h1 h2
    classical
    have h := X24e.sum_flow cyc n (cyc.x (n + 1)) ⟨0, by rw [X24a.mulG_zero, add_zero]⟩
      (fun e => if e = d then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [h, if_neg h1.symm, if_neg h2.symm, sub_zero]
  have back_edge : ∀ n, crossedBy (cyc.x (n + 1)) (cyc.d n + 2) = crossedBy (cyc.x n) (cyc.d n) := by
    intro n
    exact ((crossedBy_eq_iff _ _ _ _).2 (Or.inr ⟨cyc.next n, rfl⟩)).symm
  have const : ∀ n, low (crossedBy (cyc.x (n + 1)) (cyc.d (n + 1))) = low (crossedBy (cyc.x n) (cyc.d n)) := by
    intro n
    have h1 := level _ (nzG (n + 1))
    have h2 := level _ (nzG n)
    rw [← back_edge n] at h2 ⊢
    refine around (cyc.x (n + 1)) _ _ _ _ (noback n) h1 h2 fun d hd1 hd2 => ?_
    by_contra h
    exact (crossing _ _).2 h (zero n d hd1 hd2)
  set lv0 : ℤ := low (crossedBy (cyc.x 0) (cyc.d 0)) with hlv0
  have const0 : ∀ n, low (crossedBy (cyc.x n) (cyc.d n)) = lv0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [const, ih]
  -- translating the cycle translates the level
  have shiftG : ∀ (f z : Z2) (d : Fin 4),
      low (crossedBy (f + mulG q z) d) = low (crossedBy f d) + τ * z i := by
    intro f z d
    have e : crossedBy (f + mulG q z) d = ((crossedBy f d).1 + mulG q z, (crossedBy f d).2) := by
      unfold crossedBy
      split_ifs <;> simp [add_right_comm]
    rw [e]
    simp only [low]
    rw [add_right_comm, hG.quasi, hG.quasi, ← hτ, min_add_add_right]
  have SX : ∀ (z : Z2) (k : ℤ) (n : ℕ), (S0 z).X (k * cyc.len + n)
        = cyc.x n + mulG q (k • mulG ![0, 1] (unitStep i) + z) ∧ (S0 z).D (k * cyc.len + n) = cyc.d n := by
    intro z k n
    have h := X24a.lift_at cyc z k n
    refine ⟨?_, h.2⟩
    show X24a.liftX cyc z (k * cyc.len + n) = _
    rw [h.1, X24a.mulG_add, X24a.mulG_zsmul, add_assoc]
  -- the line at level `lv`
  let z_ : ℤ → Z2 := fun lv => (τ * (lv - lv0)) • unitStep i
  let S : ℤ → LatticeLine := fun lv => S0 (z_ lv)
  have zi : ∀ lv, z_ lv i = τ * (lv - lv0) := by
    intro lv
    simp [z_, unitStep]
  have lowS : ∀ lv n, low (crossedBy ((S lv).X n) ((S lv).D n)) = lv := by
    intro lv n
    obtain ⟨k, a, -, rfl⟩ := X24a.decomp cyc n
    rw [(SX _ k a).1, (SX _ k a).2, shiftG, const0]
    have e : (k • mulG ![0, 1] (unitStep i) + z_ lv) i = z_ lv i := by
      have : mulG ![0, 1] (unitStep i) i = 0 :=
        (by decide : ∀ i : Fin 2, mulG ![0, 1] (unitStep i) i = 0) i
      simp [this]
    rw [e, zi, ← mul_assoc, hτ2]
    ring
  have edgeS : ∀ lv n, LevelEdge G lv (crossedBy ((S lv).X n) ((S lv).D n)) := by
    intro lv n
    have h := lowS lv n
    obtain ⟨k, a, -, rfl⟩ := X24a.decomp cyc n
    have hne : G ((crossedBy ((S lv).X (k * cyc.len + a)) ((S lv).D (k * cyc.len + a))).1
          + unitStep (crossedBy ((S lv).X (k * cyc.len + a)) ((S lv).D (k * cyc.len + a))).2)
        ≠ G (crossedBy ((S lv).X (k * cyc.len + a)) ((S lv).D (k * cyc.len + a))).1 := by
      have e : ∀ (f z : Z2) (d : Fin 4), crossedBy (f + mulG q z) d
          = ((crossedBy f d).1 + mulG q z, (crossedBy f d).2) := by
        intro f z d
        unfold crossedBy
        split_ifs <;> simp [add_right_comm]
      rw [(SX _ k a).1, (SX _ k a).2, e]
      dsimp only
      rw [add_right_comm, hG.quasi, hG.quasi]
      intro h'
      exact nzG a (add_right_cancel h')
    have := level _ hne
    rwa [h] at this
  have edges : ∀ lv f d, (S lv).OnEdge f d ↔ LevelEdge G lv (crossedBy f d) := by
    intro lv f d
    constructor
    · rintro ⟨n, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [h1, h2]; exact edgeS lv n
      · have e : crossedBy f d = crossedBy ((S lv).X n) ((S lv).D n) :=
          ((crossedBy_eq_iff _ _ _ _).2 (Or.inr ⟨h1.trans ((S lv).next n), h2⟩)).symm
        rw [e]; exact edgeS lv n
    · intro h
      obtain ⟨hne, hlv⟩ := level_uniq lv _ h
      have hnz := (crossing f d).2 hne
      rw [X24e.stepVal_flow] at hnz
      obtain ⟨a, ha, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have ha' : a < cyc.len := Finset.mem_range.1 ha
      -- the step of the cycle that uses this edge, from either side
      have use : ∀ (g : Z2) (e : Fin 4), X24e.Cong q (cyc.x a) g → cyc.d a = e →
          LevelEdge G lv (crossedBy g e) → ∃ n, (S lv).X n = g ∧ (S lv).D n = e := by
        intro g e hg he hl
        obtain ⟨z, hz⟩ := hg
        have hg' : g = cyc.x a + mulG q (-z) := by rw [hz, X24a.mulG_neg, add_neg_cancel_right]
        have hl' := (level_uniq lv _ hl).2
        rw [hg', ← he, shiftG, const0] at hl'
        have hzi : (-z) i = z_ lv i := by
          rw [zi, hl', show lv0 + τ * (-z) i - lv0 = τ * (-z) i by ring, ← mul_assoc, hτ2, one_mul]
        set t : ℤ := ε * ((-z) (i + 1) - z_ lv (i + 1)) with ht
        have hz2 : -z = t • mulG ![0, 1] (unitStep i) + z_ lv := by
          have two : ∀ a b : Fin 2, b = a ∨ b = a + 1 := by decide
          have ne : ∀ a : Fin 2, a ≠ a + 1 := by decide
          funext j
          rw [hw, smul_smul, ht]
          have e : ε * ((-z) (i + 1) - z_ lv (i + 1)) * ε = (-z) (i + 1) - z_ lv (i + 1) := by
            linear_combination ((-z) (i + 1) - z_ lv (i + 1)) * hε2
          rw [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rcases two i j with hj | hj <;> rw [hj]
          · unfold unitStep
            rw [Pi.single_eq_of_ne (ne i), mul_zero, zero_add, hzi]
          · unfold unitStep
            rw [Pi.single_eq_same, mul_one]
            exact (sub_add_cancel _ _).symm
        refine ⟨t * cyc.len + a, ?_, ?_⟩
        · rw [(SX _ t a).1, ← hz2, ← hg']
        · rw [(SX _ t a).2, he]
      by_cases h1 : X24e.Cong q (cyc.x a) f ∧ cyc.d a = d
      · obtain ⟨n, hn1, hn2⟩ := use f d h1.1 h1.2 h
        exact ⟨n, Or.inl ⟨hn1.symm, hn2.symm⟩⟩
      · rw [if_neg h1, zero_sub, neg_ne_zero] at hterm
        have h2 : X24e.Cong q (cyc.x (a + 1)) f ∧ cyc.d a = d + 2 := by
          by_contra h2
          exact hterm (if_neg h2)
        have two : ∀ a : Fin 4, a + 2 + 2 = a := by decide
        have back : ∀ a : Fin 4, step (a + 2) + step a = 0 := by decide
        have hg : X24e.Cong q (cyc.x a) (f + step d) := by
          obtain ⟨z, hz⟩ := h2.1
          refine ⟨z, ?_⟩
          rw [cyc.next, h2.2] at hz
          have := congrArg (· + step d) hz
          simp only [add_assoc, back, add_zero] at this
          rw [this]; abel
        have hd : cyc.d a = d + 2 := h2.2
        have ecr : crossedBy (f + step d) (d + 2) = crossedBy f d :=
          ((crossedBy_eq_iff _ _ _ _).2 (Or.inr ⟨rfl, rfl⟩)).symm
        obtain ⟨n, hn1, hn2⟩ := use (f + step d) (d + 2) hg hd (by rw [ecr]; exact h)
        refine ⟨n, Or.inr ⟨?_, ?_⟩⟩
        · rw [(S lv).next, hn1, hn2, add_assoc, add_comm (step d), back, add_zero]
        · rw [hn2, two]
  refine ⟨S, ⟨edges, ?_, ?_, unit⟩, ?_⟩
  · intro lv lv' f h1 h2
    obtain ⟨n, hn⟩ := h1
    obtain ⟨n', hn'⟩ := h2
    obtain ⟨k, a, ha, rfl⟩ := X24a.decomp cyc n
    obtain ⟨k', a', ha', rfl⟩ := X24a.decomp cyc n'
    have e1 := lowS lv (k * cyc.len + a)
    have e2 := lowS lv' (k' * cyc.len + a')
    have hX : (S lv).X (k * cyc.len + a) = (S lv').X (k' * cyc.len + a') := hn.trans hn'.symm
    rw [(SX _ k a).1, (SX _ k' a').1] at hX
    have haa : a = a' := by
      refine cyc.simple a a' ha ha' ⟨(k' • mulG ![0, 1] (unitStep i) + z_ lv')
        - (k • mulG ![0, 1] (unitStep i) + z_ lv), ?_⟩
      rw [sub_eq_add_neg, X24a.mulG_add, X24a.mulG_neg, ← add_assoc, ← hX, add_neg_cancel_right]
    have hD : (S lv).D (k * cyc.len + a) = (S lv').D (k' * cyc.len + a') := by
      rw [(SX _ k a).2, (SX _ k' a').2, haa]
    rw [hn, hD] at e1
    rw [hn'] at e2
    exact e1.symm.trans e2
  · intro lv
    refine ⟨mulG ![0, 1] (unitStep i), ?_, rfl⟩
    rcases hε with h | h <;> rw [hw, h]
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · intro lv n t ht
    have toC_sub : ∀ u v : Z2, toC (u - v) = toC u - toC v := by
      intro u v
      apply Complex.ext <;> simp [toC]
    obtain ⟨k, a, -, rfl⟩ := X24a.decomp cyc n
    rw [show (k * cyc.len + a + t : ℤ) = k * cyc.len + ((a + t : ℕ) : ℤ) by push_cast; ring,
      (SX _ k (a + t)).1, (SX _ k a).1, add_sub_add_right_eq_sub, toC_sub]
    exact hshort a t ht

/-! ### The meeting of the transverse line with the sides -/

theorem exists_dir_periodic (L : LatticeLine) (n : ℤ) (t : ℤ) : L.D (n + t * L.len) = L.D n := by
  have per : ∀ n, L.D (n + L.len) = L.D n := by
    intro n
    have inj : Function.Injective step := by decide
    apply inj
    have h1 := L.next (n + L.len)
    rw [show n + (L.len : ℤ) + 1 = (n + 1) + L.len by ring, L.per, L.per, L.next n] at h1
    have h2 : L.X n + step (L.D n) + L.p = L.X n + L.p + step (L.D n) := add_right_comm _ _ _
    rw [h2] at h1
    exact (add_left_cancel h1).symm
  have : Function.Periodic L.D (L.len : ℤ) := per
  simpa using this.int_mul t n

theorem meeting_of (h3c : crossOnce) : meeting := by
  intro _ hsides C q m T hq5 ζ k ℓ hc j h hhj Ct L hL F G hF hG S U hS hU z n0
    Lz hup g V
  obtain ⟨mono, period, constG, same⟩ := h3c C q m T hq5 ζ k ℓ hc j h hhj Ct L hL F G hF hG
  have LzX : ∀ n, Lz.X n = L.X n + mulG q z := fun n => rfl
  have LzD : ∀ n, Lz.D n = L.D n := fun n => rfl
  set a : ℤ := F (Lz.X n0) with ha
  -- along the lift `F` does not decrease and goes up once per period
  have Fmono : Monotone fun n => F (Lz.X n) := by
    refine monotone_int_of_le_succ fun n => ?_
    rcases mono z n with h | h <;> simp only [LzX] <;> omega
  have once : ∀ n, F (Lz.X n) = a → F (Lz.X (n + 1)) = a + 1 → n = n0 := by
    intro n h1 h2
    rcases lt_trichotomy n n0 with h | h | h
    · have : F (Lz.X (n + 1)) ≤ F (Lz.X n0) := Fmono (by omega)
      omega
    · exact h
    · have : F (Lz.X (n0 + 1)) ≤ F (Lz.X n) := Fmono (by omega)
      omega
  have gconst : ∀ n, G (Lz.X n) = g := by
    intro n
    show G (L.X n + mulG q z) = G (L.X n0 + mulG q z)
    rw [constG z n, constG z n0]
  -- the transverse line crosses the lift at step `n0` only
  have edgeF : ∀ n, LevelEdge F a (edgeOf (Lz.X n) (Lz.D n)) → n = n0 := by
    intro n hl
    have hs : F (Lz.X (n + 1)) = F (Lz.X n) ∨ F (Lz.X (n + 1)) = F (Lz.X n) + 1 := by
      exact mono z n
    have e : ∀ (x : Z2) (d : Fin 4), LevelEdge F a (edgeOf x d) →
        (F x = a ∧ F (x + step d) = a + 1) ∨ (F x = a + 1 ∧ F (x + step d) = a) := by
      intro x d h
      have u0 : ∀ y : Z2, y - unitStep 0 + unitStep 0 = y := fun y => sub_add_cancel _ _
      have u1 : ∀ y : Z2, y - unitStep 1 + unitStep 1 = y := fun y => sub_add_cancel _ _
      have s0 : step 0 = unitStep 0 := by decide
      have s1 : step 1 = unitStep 1 := by decide
      have s2 : step 2 = -unitStep 0 := by decide
      have s3 : step 3 = -unitStep 1 := by decide
      unfold LevelEdge at h
      fin_cases d <;> simp [edgeOf, u0, u1] at h <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, s0,
        s1, s2, s3, ← sub_eq_add_neg] <;> tauto
    have hn := Lz.next n
    rcases e _ _ hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hn] at h2
      exact once n h1 h2
    · rw [← hn] at h2
      omega
  have cross0 : LevelEdge F a (edgeOf (Lz.X n0) (Lz.D n0)) := by
    have hn := Lz.next n0
    have h1 : F (Lz.X n0 + step (Lz.D n0)) = a + 1 := by rw [← hn, hup]
    have u0 : ∀ y : Z2, y - unitStep 0 + unitStep 0 = y := fun y => sub_add_cancel _ _
    have u1 : ∀ y : Z2, y - unitStep 1 + unitStep 1 = y := fun y => sub_add_cancel _ _
    have s0 : step 0 = unitStep 0 := by decide
    have s1 : step 1 = unitStep 1 := by decide
    have s2 : step 2 = -unitStep 0 := by decide
    have s3 : step 3 = -unitStep 1 := by decide
    have e : ∀ (x : Z2) (d : Fin 4), F x = a → F (x + step d) = a + 1 → LevelEdge F a (edgeOf x d) := by
      intro x d hx hy
      unfold LevelEdge
      fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, s0, s1, s2, s3,
        ← sub_eq_add_neg] at hy <;> simp [edgeOf, u0, u1, hx, hy]
    exact e _ _ ha.symm h1
  obtain ⟨t0, ht0⟩ : ∃ t0, crossedBy (V.X t0) (V.D t0) = edgeOf (Lz.X n0) (Lz.D n0) := by
    have h1 : V.OnEdge (Loop.face (Lz.X n0) (Lz.D n0 - 1)) (Lz.D n0 + 1) :=
      (hU.edges a _ _).2 (by rw [crossedBy_face]; exact cross0)
    obtain ⟨t, h | h⟩ := h1
    · exact ⟨t, by rw [← h.1, ← h.2, crossedBy_face]⟩
    · refine ⟨t, ?_⟩
      rw [← crossedBy_face]
      exact (crossedBy_eq_iff _ _ _ _).2 (Or.inr ⟨h.1.trans (V.next t), h.2⟩)
  have only : ∀ t n, crossedBy (V.X t) (V.D t) = edgeOf (Lz.X n) (Lz.D n) → n = n0 ∧ t = t0 := by
    intro t n h
    have h1 : LevelEdge F a (crossedBy (V.X t) (V.D t)) := (hU.edges a _ _).1 ⟨t, Or.inl ⟨rfl, rfl⟩⟩
    rw [h] at h1
    have hn := edgeF n h1
    refine ⟨hn, ?_⟩
    rw [hn, ← ht0, crossedBy_eq_iff] at h
    rcases h with ⟨h2, -⟩ | ⟨h2, h3⟩
    · exact V.inj h2
    · exfalso
      have e1 : V.X t0 = V.X (t + 1) := by rw [V.next]; exact h2
      have e2 : V.X t = V.X (t0 + 1) := by
        have back : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
        rw [V.next, h2, h3, add_assoc, back, add_zero]
      have i1 := V.inj e1
      have i2 := V.inj e2
      omega
  -- the corners of a face on and off the side lines
  have G1 : ∀ (f : Z2) (d : Fin 4) (lv : ℤ), LevelEdge G lv (crossedBy f d) → OnFace (S lv) f := by
    intro f d lv hl
    obtain ⟨n, h | h⟩ := (hS.edges lv f d).2 hl
    · exact ⟨n, h.1.symm⟩
    · exact ⟨n + 1, h.1.symm⟩
  have step_edge : ∀ e : Z2 × Fin 2, G (e.1 + unitStep e.2) ≠ G e.1 →
      LevelEdge G (min (G (e.1 + unitStep e.2)) (G e.1)) e := by
    intro e h
    have := abs_le.1 (hS.unit e.1 e.2)
    unfold LevelEdge
    omega
  have corners : ∀ (f : Z2), ∃ c : Fin 4 → ℤ, (∀ s x, Loop.face x s = f → G x = c s) ∧
      (∀ d, LevelEdge G (min (G ((crossedBy f d).1 + unitStep (crossedBy f d).2)) (G (crossedBy f d).1))
          (crossedBy f d) ∨ G ((crossedBy f d).1 + unitStep (crossedBy f d).2) = G (crossedBy f d).1) := by
    intro f
    refine ⟨![G f, G (f + unitStep 0), G (f + unitStep 0 + unitStep 1), G (f + unitStep 1)], ?_, ?_⟩
    · intro s x hx
      obtain ⟨f0, f1, f2, f3⟩ := face_eq x
      fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hx ⊢
      · rw [f0] at hx; simp [hx]
      · rw [f1] at hx; simp [← hx]
      · rw [f2] at hx
        have e : f + unitStep 0 + unitStep 1 = x := by rw [← hx]; abel
        simp [e]
      · rw [f3] at hx; simp [← hx]
    · intro d
      by_cases h : G ((crossedBy f d).1 + unitStep (crossedBy f d).2) = G (crossedBy f d).1
      · exact Or.inr h
      · exact Or.inl (step_edge _ h)
  -- a face on a side line has its corners at the two levels of that line
  have on_line : ∀ f lv, OnFace (S lv) f → ∀ s x, Loop.face x s = f → G x = lv ∨ G x = lv + 1 := by
    intro f lv hf s x hx
    have lev : ∀ d, G ((crossedBy f d).1 + unitStep (crossedBy f d).2) ≠ G (crossedBy f d).1 →
        LevelEdge G lv (crossedBy f d) := by
      intro d hne
      have h1 := step_edge _ hne
      have h2 := hS.apart _ _ f (G1 f d _ h1) hf
      rwa [h2] at h1
    obtain ⟨n, hn⟩ := hf
    have own : LevelEdge G lv (crossedBy f ((S lv).D n)) :=
      (hS.edges lv _ _).1 ⟨n, Or.inl ⟨hn.symm, rfl⟩⟩
    obtain ⟨c, hc1, -⟩ := corners f
    have pair : ∀ d, (G ((crossedBy f d).1 + unitStep (crossedBy f d).2) = G (crossedBy f d).1) ∨
        LevelEdge G lv (crossedBy f d) := by
      intro d
      by_cases h : G ((crossedBy f d).1 + unitStep (crossedBy f d).2) = G (crossedBy f d).1
      · exact Or.inl h
      · exact Or.inr (lev d h)
    have c0 : crossedBy f 0 = (f + unitStep 0, 1) := rfl
    have c1 : crossedBy f 1 = (f + unitStep 1, 0) := rfl
    have c2 : crossedBy f 2 = (f, 1) := rfl
    have c3 : crossedBy f 3 = (f, 0) := rfl
    have comm : f + unitStep 1 + unitStep 0 = f + unitStep 0 + unitStep 1 := add_right_comm _ _ _
    have p0 := pair 0
    have p1 := pair 1
    have p2 := pair 2
    have p3 := pair 3
    have q0 : ∀ d, d = (S lv).D n → LevelEdge G lv (crossedBy f d) := fun d hd => hd ▸ own
    have own4 : LevelEdge G lv (crossedBy f 0) ∨ LevelEdge G lv (crossedBy f 1) ∨
        LevelEdge G lv (crossedBy f 2) ∨ LevelEdge G lv (crossedBy f 3) := by
      have all : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
      rcases all ((S lv).D n) with h | h | h | h
      · exact Or.inl (q0 0 h.symm)
      · exact Or.inr (Or.inl (q0 1 h.symm))
      · exact Or.inr (Or.inr (Or.inl (q0 2 h.symm)))
      · exact Or.inr (Or.inr (Or.inr (q0 3 h.symm)))
    unfold LevelEdge at p0 p1 p2 p3 own4
    simp only [c0, c1, c2, c3, comm] at p0 p1 p2 p3 own4
    have all4 : (G f = lv ∨ G f = lv + 1) ∧ (G (f + unitStep 0) = lv ∨ G (f + unitStep 0) = lv + 1) ∧
        (G (f + unitStep 0 + unitStep 1) = lv ∨ G (f + unitStep 0 + unitStep 1) = lv + 1) ∧
        (G (f + unitStep 1) = lv ∨ G (f + unitStep 1) = lv + 1) := by omega
    obtain ⟨f0, f1, f2, f3⟩ := face_eq x
    have four : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases four s with rfl | rfl | rfl | rfl
    · rw [f0] at hx; rw [hx]; exact all4.1
    · rw [f1] at hx
      have e : x = f + unitStep 0 := by rw [← hx]; abel
      rw [e]; exact all4.2.1
    · rw [f2] at hx
      have e : x = f + unitStep 0 + unitStep 1 := by rw [← hx]; abel
      rw [e]; exact all4.2.2.1
    · rw [f3] at hx
      have e : x = f + unitStep 1 := by rw [← hx]; abel
      rw [e]; exact all4.2.2.2
  let side : ℤ → Prop := fun t => OnFace (S (g - 1)) (V.X t) ∨ OnFace (S g) (V.X t)
  let flat : ℤ → Prop := fun t => ∀ s x, Loop.face x s = V.X t → G x = g
  -- a face with a corner at `g` that lies on neither side has all its corners at `g`
  have flat_of : ∀ t, (∃ s x, Loop.face x s = V.X t ∧ G x = g) → ¬ side t → flat t := by
    intro t ⟨s0, x0, hx0, hg0⟩ hns s x hx
    have none : ∀ d, G ((crossedBy (V.X t) d).1 + unitStep (crossedBy (V.X t) d).2)
        = G (crossedBy (V.X t) d).1 := by
      intro d
      by_contra hne
      have h1 := G1 _ d _ (step_edge _ hne)
      have h2 := on_line _ _ h1 s0 x0 hx0
      apply hns
      rw [hg0] at h2
      rcases h2 with h2 | h2
      · right; rwa [← h2] at h1
      · left
        rw [show g - 1 = min (G ((crossedBy (V.X t) d).1 + unitStep (crossedBy (V.X t) d).2))
          (G (crossedBy (V.X t) d).1) by omega]
        exact h1
    obtain ⟨c, hc1, -⟩ := corners (V.X t)
    have c0 : crossedBy (V.X t) 0 = (V.X t + unitStep 0, 1) := rfl
    have c2 : crossedBy (V.X t) 2 = (V.X t, 1) := rfl
    have c3 : crossedBy (V.X t) 3 = (V.X t, 0) := rfl
    have n0' := none 0
    have n2 := none 2
    have n3 := none 3
    rw [c0] at n0'
    rw [c2] at n2
    rw [c3] at n3
    dsimp only at n0' n2 n3
    have val : ∀ s x, Loop.face x s = V.X t → G x = G (V.X t) := by
      intro s x hx
      obtain ⟨f0, f1, f2, f3⟩ := face_eq x
      have four : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
      rcases four s with rfl | rfl | rfl | rfl
      · rw [f0] at hx; rw [hx]
      · rw [f1] at hx
        have e : x = V.X t + unitStep 0 := by rw [← hx]; abel
        rw [e, n3]
      · rw [f2] at hx
        have e : x = V.X t + unitStep 0 + unitStep 1 := by rw [← hx]; abel
        rw [e, n0', n3]
      · rw [f3] at hx
        have e : x = V.X t + unitStep 1 := by rw [← hx]; abel
        rw [e, n2]
    rw [val s x hx, ← val s0 x0 hx0, hg0]
  have next_corner : ∀ t, flat t → ∃ s x, Loop.face x s = V.X (t + 1) ∧ G x = g := by
    intro t ht
    obtain ⟨x, s, s', h1, h2⟩ := share (V.X t) (V.D t)
    exact ⟨s', x, by rw [V.next]; exact h2, ht s x h1⟩
  have prev_corner : ∀ t, flat (t + 1) → ∃ s x, Loop.face x s = V.X t ∧ G x = g := by
    intro t ht
    obtain ⟨x, s, s', h1, h2⟩ := share (V.X t) (V.D t)
    exact ⟨s, x, h1, ht s' x (by rw [V.next]; exact h2)⟩
  have at0 : (∃ s x, Loop.face x s = V.X t0 ∧ G x = g) ∧ (∃ s x, Loop.face x s = V.X (t0 + 1) ∧ G x = g) := by
    obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ := corner_of_crossed _ _ _ _ ht0
    exact ⟨⟨s, _, hs, gconst n0⟩, ⟨s', _, by rw [V.next]; exact hs', gconst n0⟩⟩
  -- the strip number grows by one, up or down, over a period of the transverse line
  obtain ⟨τ, hτ, per⟩ : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ (t κ : ℤ), G (V.X (t + κ * V.len)) = G (V.X t) + κ * τ := by
    obtain ⟨w, hw, hp⟩ := hU.period a
    have hjh : j + 1 = h := by
      have : ∀ j h : Fin 2, h ≠ j → j + 1 = h := by decide
      exact this j h hhj
    rw [hjh] at hw
    have hσ := sigma_spec k ℓ hc h
    have hwh : w h = 1 ∨ w h = -1 := by
      rcases hw with e | e <;> rw [e] <;> simp [unitStep]
    refine ⟨(flipL k ℓ h h - ℓ h) * w h, ?_, fun t κ => ?_⟩
    · rcases hσ with e | e <;> rcases hwh with e' | e' <;> rw [e, e'] <;> norm_num
    have one : ∀ t, G (V.X (t + V.len)) = G (V.X t) + (flipL k ℓ h h - ℓ h) * w h := by
      intro t
      have hp' : V.p = mulG q w := hp
      rw [V.per, hp', hG.quasi]
    have P : Function.Periodic (fun t => G (V.X t) * V.len - t * ((flipL k ℓ h h - ℓ h) * w h)) (V.len : ℤ) := by
      intro t
      simp only [one]
      ring
    have := P.int_mul κ t
    simp only [Int.cast_eq] at this
    have hlen : (V.len : ℤ) ≠ 0 := by exact_mod_cast V.pos.ne'
    refine mul_right_cancel₀ hlen ?_
    linear_combination this
  -- so the line reaches a side line in both directions
  have before : ∃ t, t ≤ t0 ∧ side t := by
    by_contra hcon
    push Not at hcon
    have all : ∀ n : ℕ, flat (t0 - n) := by
      intro n
      induction n with
      | zero => simpa using flat_of t0 at0.1 (hcon t0 le_rfl)
      | succ n ih =>
        have e : t0 - (n : ℤ) = t0 - ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [e] at ih
        exact flat_of _ (prev_corner _ ih) (hcon _ (by omega))
    have val : ∀ t, flat t → G (V.X t) = g := fun t ht => ht 0 _ (face_eq _).1
    have h1 := val _ (all 0)
    have h2 := val _ (all (2 * V.len))
    have e : t0 - ((2 * V.len : ℕ) : ℤ) = t0 + (-2) * V.len := by push_cast; ring
    rw [e, per] at h2
    rw [Nat.cast_zero, sub_zero] at h1
    omega
  have after : ∃ t, t0 + 1 ≤ t ∧ side t := by
    by_contra hcon
    push Not at hcon
    have all : ∀ n : ℕ, flat (t0 + 1 + n) := by
      intro n
      induction n with
      | zero => simpa using flat_of (t0 + 1) at0.2 (hcon _ le_rfl)
      | succ n ih =>
        have e : t0 + 1 + ((n + 1 : ℕ) : ℤ) = (t0 + 1 + n) + 1 := by push_cast; ring
        rw [e]
        exact flat_of _ (next_corner _ ih) (hcon _ (by omega))
    have val : ∀ t, flat t → G (V.X t) = g := fun t ht => ht 0 _ (face_eq _).1
    have h1 := val _ (all 0)
    have h2 := val _ (all (2 * V.len))
    have e : t0 + 1 + ((2 * V.len : ℕ) : ℤ) = t0 + 1 + 2 * V.len := by push_cast; ring
    rw [e, per] at h2
    rw [Nat.cast_zero, add_zero] at h1
    omega
  obtain ⟨α, ⟨hα0, hαs⟩, hαmax⟩ := Int.exists_greatest_of_bdd (P := fun t => t ≤ t0 ∧ side t)
    ⟨t0, fun t ht => ht.1⟩ before
  obtain ⟨β, ⟨hβ0, hβs⟩, hβmin⟩ := Int.exists_least_of_bdd (P := fun t => t0 + 1 ≤ t ∧ side t)
    ⟨t0 + 1, fun t ht => ht.1⟩ after
  have between : ∀ t, α < t → t < β → ¬ side t := by
    intro t h1 h2 hs
    by_cases h : t ≤ t0
    · have := hαmax t ⟨h, hs⟩
      omega
    · have := hβmin t ⟨by omega, hs⟩
      omega
  have flat_mid : ∀ t, α < t → t < β → flat t := by
    have down : ∀ n : ℕ, α < t0 - n → flat (t0 - n) := by
      intro n
      induction n with
      | zero =>
        intro h1
        have h1' : α < t0 := by simpa using h1
        simpa using flat_of t0 at0.1 (between t0 h1' (by omega))
      | succ n ih =>
        intro h1
        have e : t0 - (n : ℤ) = t0 - ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        have h2 := ih (by omega)
        rw [e] at h2
        exact flat_of _ (prev_corner _ h2) (between _ h1 (by omega))
    have up : ∀ n : ℕ, t0 + 1 + n < β → flat (t0 + 1 + n) := by
      intro n
      induction n with
      | zero =>
        intro h1
        have h1' : t0 + 1 < β := by simpa using h1
        simpa using flat_of (t0 + 1) at0.2 (between _ (by omega) h1')
      | succ n ih =>
        intro h1
        have e : t0 + 1 + ((n + 1 : ℕ) : ℤ) = (t0 + 1 + n) + 1 := by push_cast; ring
        have h2 := ih (by omega)
        rw [e]
        exact flat_of _ (next_corner _ h2) (between _ (by omega) (by omega))
    intro t h1 h2
    by_cases h : t ≤ t0
    · have e : t = t0 - ((t0 - t).toNat : ℤ) := by omega
      rw [e]
      exact down _ (by omega)
    · have e : t = t0 + 1 + ((t - (t0 + 1)).toNat : ℤ) := by omega
      rw [e]
      exact up _ (by omega)
  -- the parity of the lift separates the two sides
  obtain ⟨s, hs, -⟩ := hsides Lz
  have par : ∀ (f : Z2) (d : Fin 4), s f = s (f + step d) ↔ ¬ ∃ n, edgeOf (Lz.X n) (Lz.D n) = crossedBy f d := by
    intro f d
    have two : ∀ d : Fin 4, d - 1 + 1 = d := by decide
    obtain ⟨x, e, h1, h2⟩ : ∃ x e, Loop.face x (e - 1) = f ∧ e + 1 = d := by
      refine ⟨f - Loop.face 0 (d - 1 - 1), d - 1, ?_, two d⟩
      have tr : ∀ (x : Z2) (c : Fin 4), Loop.face x c = x + Loop.face 0 c := by
        intro x c
        unfold Loop.face
        rw [zero_sub, sub_eq_add_neg]
      rw [tr]
      abel
    have h3 : f + step d = Loop.face x e := by rw [← h1, ← h2, face_right_step]
    have h4 : crossedBy f d = edgeOf x e := by rw [← h1, ← h2, crossedBy_face]
    rw [h3, h4, ← h1, eq_comm, hs, onEdge_iff_edge]
  have sside : ∀ lv n, s ((S lv).X n) = s ((S lv).X 0) := by
    intro lv
    have one : ∀ n, s ((S lv).X (n + 1)) = s ((S lv).X n) := by
      intro n
      rw [(S lv).next, eq_comm, par]
      rintro ⟨n', hn'⟩
      have h1 : LevelEdge G lv (crossedBy ((S lv).X n) ((S lv).D n)) :=
        (hS.edges lv _ _).1 ⟨n, Or.inl ⟨rfl, rfl⟩⟩
      rw [← hn'] at h1
      have u0 : ∀ y : Z2, y - unitStep 0 + unitStep 0 = y := fun y => sub_add_cancel _ _
      have u1 : ∀ y : Z2, y - unitStep 1 + unitStep 1 = y := fun y => sub_add_cancel _ _
      have s0 : step 0 = unitStep 0 := by decide
      have s1 : step 1 = unitStep 1 := by decide
      have s2 : step 2 = -unitStep 0 := by decide
      have s3 : step 3 = -unitStep 1 := by decide
      have e : ∀ (x : Z2) (d : Fin 4), G x = g → G (x + step d) = g → ¬ LevelEdge G lv (edgeOf x d) := by
        intro x d hx hy h
        unfold LevelEdge at h
        fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, s0, s1, s2, s3,
          ← sub_eq_add_neg] at hy <;> simp [edgeOf, u0, u1, hx, hy] at h <;> omega
      exact e _ _ (gconst n') (by rw [← Lz.next]; exact gconst _) h1
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [one, ih]
    | pred i ih =>
      have := one (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  have vstep : ∀ t, t ≠ t0 → s (V.X (t + 1)) = s (V.X t) := by
    intro t ht
    rw [V.next, eq_comm, par]
    rintro ⟨n, hn⟩
    exact ht (only t n hn.symm).2
  have vchange : s (V.X t0) ≠ s (V.X (t0 + 1)) := by
    rw [V.next, Ne, par, not_not]
    exact ⟨n0, ht0.symm⟩
  have sα : s (V.X α) = s (V.X t0) := by
    have : ∀ n : ℕ, s (V.X (t0 - n)) = s (V.X t0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : t0 - (n : ℤ) = t0 - ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [e, vstep _ (by omega)] at ih
        exact ih
    have e : α = t0 - ((t0 - α).toNat : ℤ) := by omega
    rw [e]
    exact this _
  have sβ : s (V.X β) = s (V.X (t0 + 1)) := by
    have : ∀ n : ℕ, s (V.X (t0 + 1 + n)) = s (V.X (t0 + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : t0 + 1 + ((n + 1 : ℕ) : ℤ) = (t0 + 1 + n) + 1 := by push_cast; ring
        rw [e, vstep _ (by omega), ih]
    have e : β = t0 + 1 + ((β - (t0 + 1)).toNat : ℤ) := by omega
    rw [e]
    exact this _
  have diff : s (V.X α) ≠ s (V.X β) := by rw [sα, sβ]; exact vchange
  -- the two ends lie on different sides
  have ends : ∀ lv, OnFace (S lv) (V.X α) → OnFace (S lv) (V.X β) → False := by
    intro lv h1 h2
    obtain ⟨n1, e1⟩ := h1
    obtain ⟨n2, e2⟩ := h2
    apply diff
    rw [← e1, ← e2, sside lv n1, sside lv n2]
  obtain ⟨mb, mf, hmm, hmb, hmf⟩ : ∃ mb mf : ℤ, (mb = g - 1 ∧ mf = g ∨ mb = g ∧ mf = g - 1) ∧
      OnFace (S mb) (V.X α) ∧ OnFace (S mf) (V.X β) := by
    rcases hαs with h1 | h1 <;> rcases hβs with h2 | h2
    · exact (ends _ h1 h2).elim
    · exact ⟨g - 1, g, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨g, g - 1, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
    · exact (ends _ h1 h2).elim
  -- every face of the piece is within one of `g`
  have near : ∀ t, α ≤ t → t ≤ β → ∀ x c, Loop.face x c = V.X t → |G x - g| ≤ 1 := by
    intro t h1 h2 x c hx
    rw [abs_le]
    by_cases ha' : t = α
    · rw [ha'] at hx
      have := on_line _ _ hmb c x hx
      omega
    by_cases hb' : t = β
    · rw [hb'] at hx
      have := on_line _ _ hmf c x hx
      omega
    have := flat_mid t (by omega) (by omega) c x hx
    omega
  refine ⟨α, β, mb, mf, hmm, hmb, hmf, ?_, ⟨t0, hα0, by omega, ht0⟩, ?_, near⟩
  · intro t h1 h2 lv hon
    have hf := flat_mid t h1 h2
    have h3 := on_line _ _ hon 0 _ (face_eq (V.X t)).1
    rw [hf 0 _ (face_eq (V.X t)).1] at h3
    apply between t h1 h2
    rcases h3 with h3 | h3
    · right; rwa [← h3] at hon
    · left; rwa [show g - 1 = lv by omega]
  · intro t h1 h2 x d hflowx hcr
    obtain ⟨n, z', hx, hd⟩ := (hL.flow x d).1 hflowx
    -- the bond is on a lift whose strip number is `g`
    obtain ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := corner_of_crossed _ _ _ _ hcr
    rw [← V.next] at hc2
    have hxg : G x = g := by
      by_cases ha' : α < t
      · exact flat_mid t ha' h2 c1 x hc1
      by_cases hb' : t + 1 < β
      · exact flat_mid (t + 1) (by omega) hb' c2 x hc2
      have e1 : t = α := by omega
      have e2 : t + 1 = β := by omega
      rw [e2] at hc2
      rw [e1] at hc1
      have u1 := on_line _ _ hmb c1 x hc1
      have u2 := on_line _ _ hmf c2 x hc2
      omega
    obtain ⟨n'', hn''⟩ := same z z' n0 n (by rw [← hx, hxg]; exact gconst n0)
    have hx'' : x = Lz.X n'' := hx.trans hn''
    have hd'' : d = Lz.D n'' := by
      obtain ⟨t', ht'⟩ := hL.simple n'' n (z - z') (by
        have e : L.X n + mulG q z' = L.X n'' + mulG q z := hn''
        rw [sub_eq_add_neg, X24a.mulG_add, X24a.mulG_neg, ← add_assoc, ← e, add_neg_cancel_right])
      rw [hd, LzD, ht', exists_dir_periodic]
    rw [hx'', hd''] at hcr
    obtain rfl := (only t n'' hcr).1
    exact ⟨hx'', hd''⟩

end J3L

theorem levelLines_holds : levelLines := J3L.levelLines_holds

theorem meeting_of (h : crossOnce) : meeting := J3L.meeting_of h

end FinalRotors

#print axioms FinalRotors.levelLines_holds
#print axioms FinalRotors.meeting_of
