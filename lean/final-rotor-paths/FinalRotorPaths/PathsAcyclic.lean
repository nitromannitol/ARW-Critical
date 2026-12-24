/-
The second flow has no directed circuit where both fields of top arrows are acyclic (`rowP5`), from the
statement on one counterclockwise circuit (`rowP4`).

A closed walk of the second flow is a closed walk of nearest neighbour steps in the turned lattice, from vertices to
face centres and back. A shortest one is simple. It, or its reverse, is a `Circuit.Loop`; the reverse is a circuit of
the second flow with the two fields exchanged. The set of trapped vertices of `rowP4` then contradicts acyclicity.
-/
import FinalRotorPaths.RowsPaths
import FinalRotors.J2Walk

namespace FinalRotors.SecondFlow

open AlignedRotor AlignedRotor.Circuit

/-! ### A shortest closed walk is simple -/

lemma exists_walk_of_transGen {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.TransGen r a b) :
    ∃ m, 0 < m ∧ ∃ f : ℕ → α, f 0 = a ∧ f m = b ∧ ∀ i < m, r (f i) (f (i + 1)) := by
  induction h with
  | @single b h =>
    refine ⟨1, one_pos, fun i => if i = 0 then a else b, by simp, by simp, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simpa using h
  | @tail b c _ hbc ih =>
    obtain ⟨m, _, f, f0, fm, hf⟩ := ih
    refine ⟨m + 1, by omega, fun i => if i ≤ m then f i else c, by simp [f0], by simp, fun i hi => ?_⟩
    show r (if i ≤ m then f i else c) (if i + 1 ≤ m then f (i + 1) else c)
    rcases Nat.lt_or_ge i m with h | h
    · rw [if_pos h.le, if_pos (by omega)]
      exact hf i h
    · obtain rfl : i = m := by omega
      rw [if_pos le_rfl, if_neg (by omega), fm]
      exact hbc

/-- A relation with a closed walk has a simple closed walk. -/
theorem exists_simple_closed {α : Type*} {r : α → α → Prop} {a : α} (h : Relation.TransGen r a a) :
    ∃ (m : ℕ) (_ : NeZero m) (x : ZMod m → α), Function.Injective x ∧ ∀ k, r (x k) (x (k + 1)) := by
  classical
  have ex : ∃ m, 0 < m ∧ ∃ f : ℕ → α, f 0 = f m ∧ ∀ i < m, r (f i) (f (i + 1)) := by
    obtain ⟨m, hm, f, f0, fm, hf⟩ := exists_walk_of_transGen h
    exact ⟨m, hm, f, f0.trans fm.symm, hf⟩
  obtain ⟨hm, f, hc, hf⟩ := Nat.find_spec ex
  have hmin : ∀ n < Nat.find ex, ¬ (0 < n ∧ ∃ f : ℕ → α, f 0 = f n ∧ ∀ i < n, r (f i) (f (i + 1))) :=
    fun n hn => Nat.find_min ex hn
  generalize Nat.find ex = m at hm hc hf hmin
  have : NeZero m := ⟨hm.ne'⟩
  have key : ∀ i j, i < j → j < m → f i ≠ f j := by
    intro i j hij hj e
    refine hmin (j - i) (by omega) ⟨by omega, fun k => f (i + k), ?_, fun k hk => hf (i + k) (by omega)⟩
    show f (i + 0) = f (i + (j - i))
    rw [add_zero, show i + (j - i) = j by omega, e]
  refine ⟨m, this, fun k => f k.val, ?_, ?_⟩
  · intro a b e
    apply ZMod.val_injective
    rcases lt_trichotomy a.val b.val with c | c | c
    · exact absurd e (key _ _ c (ZMod.val_lt b))
    · exact c
    · exact absurd e.symm (key _ _ c (ZMod.val_lt a))
  · intro k
    have hk := ZMod.val_lt k
    have v : (k + 1).val = (k.val + 1) % m := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    show r (f k.val) (f (k + 1).val)
    rw [v]
    rcases Nat.lt_or_ge (k.val + 1) m with c | c
    · rw [Nat.mod_eq_of_lt c]
      exact hf _ hk
    · have e : k.val + 1 = m := by omega
      have h := hf _ hk
      rw [e] at h
      rw [e, Nat.mod_self, hc]
      exact h

/-! ### The turned lattice -/

lemma diagVertex_injective : Function.Injective diagVertex := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [diagVertex, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  funext i
  fin_cases i
  · show x 0 = y 0
    omega
  · show x 1 = y 1
    omega

/-- The centre of a face has one place in the turned lattice, from whichever corner it is reached. -/
lemma diagVertex_add_step (x : Z2) (q : Fin 4) :
    diagVertex x + step q = diagVertex (Loop.face x q) + ![1, 0] := by
  funext i
  fin_cases q <;> fin_cases i <;> simp [diagVertex, Loop.face, step] <;> ring

/-- A neighbour of a vertex in the turned lattice is not a vertex. -/
lemma diagVertex_step_ne (x y : Z2) (e : Fin 4) : diagVertex y ≠ diagVertex x + step e := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases e <;> simp [diagVertex, step] at h0 h1 <;> omega

/-- A half step of the second flow: out of a vertex of `B` along the arrow of `u`, or into a vertex of `B` against the
arrow of `w`. -/
def HalfStep (u w : Z2 → ℤ) (B : Set Z2) (p q : Z2) : Prop :=
  ∃ e : Fin 4, q = p + step e ∧
    ((∃ x ∈ B, topDir (u x) ≠ topDir (w x) ∧ p = diagVertex x ∧ e = topDir (u x) - 1) ∨
      ∃ y ∈ B, topDir (u y) ≠ topDir (w y) ∧ q = diagVertex y ∧ e = topDir (w y) + 1)

lemma transGen_half {u w : Z2 → ℤ} {B : Set Z2} {x y : Z2} (hx : x ∈ B) (hy : y ∈ B) (h : SecondStep u w x y) :
    Relation.TransGen (HalfStep u w B) (diagVertex x) (diagVertex y) := by
  obtain ⟨nx, ny, hf⟩ := h
  have a : diagVertex x + step (topDir (u x) - 1) = diagVertex y + step (topDir (w y) - 1) := by
    rw [diagVertex_add_step, diagVertex_add_step, hf]
  have z : ∀ t : Fin 4, step (t - 1) + step (t + 1) = 0 := by decide
  refine (Relation.TransGen.single ⟨_, rfl, Or.inl ⟨x, hx, nx, rfl, rfl⟩⟩).tail
    ⟨topDir (w y) + 1, ?_, Or.inr ⟨y, hy, ny, rfl, rfl⟩⟩
  rw [a, add_assoc, z, add_zero]

/-! ### `rowP5` -/

/-- **P5 from P4.** -/
theorem rowP5_of_rowP4 (h4 : rowP4) : rowP5 := by
  intro u w B S hrow hu hw x₀ hx₀
  -- a circuit of either flow through vertices of `B` traps a set of sites
  have trap : ∀ (u' w' : Z2 → ℤ), AcyclicOn u' S → ∀ (m : ℕ) (l : Loop m), IsSecondCircuit u' w' l →
      (∀ k v, l.x k = diagVertex v → v ∈ B) → False := by
    intro u' w' hac m l hl hB
    obtain ⟨V, hfin, hne, hcl, hbet⟩ := h4 u' w' m l hl
    refine not_acyclicOn_of_closed V hfin hne (fun y hy => ?_) hcl hac
    obtain ⟨a, b, ⟨i, hi⟩, ⟨j, hj⟩, hab⟩ := hbet y hy
    exact hrow a (hB i a hi) b (hB j b hj) y hab
  have hcyc : Relation.TransGen (HalfStep u w B) (diagVertex x₀) (diagVertex x₀) := by
    refine Relation.TransGen.lift' (p := HalfStep u w B) diagVertex ?_ _ _ hx₀
    intro a b h
    exact transGen_half h.1 h.2.1 h.2.2
  obtain ⟨m, hm, x, inj, hs⟩ := exists_simple_closed hcyc
  choose d next hd using hs
  have hout : ∀ k v, x k = diagVertex v → v ∈ B ∧ topDir (u v) ≠ topDir (w v) ∧ d k = topDir (u v) - 1 := by
    intro k v hv
    rcases hd k with ⟨y, hy, ny, e, hk⟩ | ⟨y, -, -, e, -⟩
    · obtain rfl := diagVertex_injective (hv.symm.trans e)
      exact ⟨hy, ny, hk⟩
    · rw [next k, hv] at e
      exact absurd e.symm (diagVertex_step_ne _ _ _)
  have hin : ∀ k v, x (k + 1) = diagVertex v → v ∈ B ∧ topDir (u v) ≠ topDir (w v) ∧ d k = topDir (w v) + 1 := by
    intro k v hv
    rcases hd k with ⟨y, -, -, e, -⟩ | ⟨y, hy, ny, e, hk⟩
    · rw [next k, e] at hv
      exact absurd hv.symm (diagVertex_step_ne _ _ _)
    · obtain rfl := diagVertex_injective (hv.symm.trans e)
      exact ⟨hy, ny, hk⟩
  have h3 : 3 ≤ m := by
    obtain ⟨k, v, hk⟩ : ∃ k v, x k = diagVertex v := by
      rcases hd 0 with ⟨y, -, -, e, -⟩ | ⟨y, -, -, e, -⟩
      · exact ⟨_, y, e⟩
      · exact ⟨_, y, e⟩
    by_contra hlt
    have h0 := hm.out
    have two : k + 1 + 1 = k := by
      obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
      · exact Subsingleton.elim _ _
      · have h2 : ∀ j : ZMod 2, j + 1 + 1 = j := by decide
        exact h2 k
    obtain ⟨-, ne, h1⟩ := hout k v hk
    obtain ⟨-, -, h2⟩ := hin (k + 1) v (by rw [two, hk])
    have e := next (k + 1)
    rw [two, next k, h1, h2, add_assoc, left_eq_add] at e
    have key : ∀ s t : Fin 4, step (s - 1) + step (t + 1) = 0 → s = t := by decide
    exact ne (key _ _ e)
  obtain ⟨k0, ⟨l, lx, ld⟩ | ⟨l, lx, ld⟩⟩ := J2W.loop_of_closed h3 x d inj next
  · refine trap u w hu m l ⟨fun k v hv => ?_, fun k y hy => ?_⟩ fun k v hv => ?_
    · rw [lx] at hv
      rw [ld]
      exact (hout _ v hv).2
    · rw [lx, show k + 1 + k0 = k + k0 + 1 by ring] at hy
      rw [ld]
      exact (hin _ y hy).2.2
    · rw [lx] at hv
      exact (hout _ v hv).1
  · have a1 : ∀ t : Fin 4, t + 1 + 2 = t - 1 := by decide
    have a2 : ∀ t : Fin 4, t - 1 + 2 = t + 1 := by decide
    refine trap w u hw m l ⟨fun k v hv => ?_, fun k y hy => ?_⟩ fun k v hv => ?_
    · rw [lx, show k0 - k = k0 - k - 1 + 1 by ring] at hv
      obtain ⟨-, ne, h⟩ := hin _ v hv
      rw [ld, h, a1]
      exact ⟨ne.symm, rfl⟩
    · rw [lx, show k0 - (k + 1) = k0 - k - 1 by ring] at hy
      rw [ld, (hout _ y hy).2.2, a2]
    · rw [lx] at hv
      exact (hout _ v hv).1

end FinalRotors.SecondFlow

#print axioms FinalRotors.SecondFlow.rowP5_of_rowP4
