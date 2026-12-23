/-
The arrows of an acyclic rectangle with a surrounding ring form a tree with one exit, the complement is a dual
tree to the exterior, and the two orient a field with values `±1/2`.
-/
import FinalRotors.X1

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

namespace X1a

/-! ### Boxes, steps and edges -/

theorem mem_box {a b x : Z2} : x ∈ Set.Icc a b ↔ (a 0 ≤ x 0 ∧ a 1 ≤ x 1) ∧ x 0 ≤ b 0 ∧ x 1 ≤ b 1 := by
  simp only [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]

/-- From a face to the corner that has it on its right along the step in the direction `k - 1`. -/
def corner (k : Fin 4) : Z2 := (![![1, 1], ![0, 1], ![0, 0], ![1, 0]] : Fin 4 → Z2) k

theorem crossEdge_def (f : Z2) (k : Fin 4) : crossEdge f k = edgeOf (f + corner k) (k - 1) := rfl

theorem arrow_edgeOf (w : Z2 → ℤ) (v : Z2) (d : Fin 4) :
    ArrowEdge w (edgeOf v d) ↔ topSite w v = v + step d ∨ topSite w (v + step d) = v := by
  have u0 : unitStep 0 = step 0 := by decide
  have u1 : unitStep 1 = step 1 := by decide
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases d
  · simp [ArrowEdge, edgeOf, u0]
  · simp [ArrowEdge, edgeOf, u1]
  · simp [ArrowEdge, edgeOf, u0, s2, or_comm]
  · simp [ArrowEdge, edgeOf, u1, s3, or_comm]

theorem cross_face (v : Z2) (d : Fin 4) : crossEdge (Loop.face v (d - 1)) (d + 1) = edgeOf v d := by
  have h : ∀ d : Fin 4, corner (d + 1) = (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d - 1) := by decide
  have e : d + 1 - 1 = d := add_sub_cancel_right d 1
  rw [crossEdge_def, e, h, Loop.face, sub_add_cancel]

theorem cross_face' (v : Z2) (d : Fin 4) : crossEdge (Loop.face v d) (d - 1) = edgeOf v d := by
  have h := cross_face (v + step d) (d + 2)
  have e1 : ∀ d : Fin 4, d + 2 - 1 = d + 1 := by decide
  have e2 : ∀ d : Fin 4, d + 2 + 1 = d - 1 := by decide
  rw [e1, e2, Loop.face_step] at h
  rw [h, (edgeOf_rev v d).1]

theorem face_next (v : Z2) (d : Fin 4) : Loop.face v (d - 1) + step (d + 1) = Loop.face v d := by
  have h : ∀ d : Fin 4, step (d + 1) = (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d - 1)
      - (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) d := by decide
  rw [Loop.face, Loop.face, h]
  abel

theorem face_prev (v : Z2) (d : Fin 4) : Loop.face v d + step (d - 1) = Loop.face v (d - 1) := by
  have h : ∀ d : Fin 4, step (d - 1) = -step (d + 1) := by decide
  rw [← face_next v d, h]
  abel

/-- A vertex of a face of the box is in the box with its ring. -/
theorem vertex_of_face {P Q v : Z2} {q : Fin 4} (h : Loop.face v q ∈ Set.Icc P (Q - 1)) : v ∈ Set.Icc P Q := by
  rw [mem_box] at h ⊢
  fin_cases q <;> simp [Loop.face] at h <;> omega

theorem face_corner {P Q f : Z2} (hf : f ∈ Set.Icc P (Q - 1)) (k : Fin 4) : f + corner k ∈ Set.Icc P Q := by
  have h : ∀ (k : Fin 4) (i : Fin 2), 0 ≤ corner k i ∧ corner k i ≤ 1 := by decide
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 : P i ≤ f i := hf.1 i
    have h2 := (h k i).1
    change P i ≤ f i + corner k i
    omega
  · have h1 : f i ≤ Q i - 1 := hf.2 i
    have h2 := (h k i).2
    change f i + corner k i ≤ Q i
    omega

theorem stepVal_rev (F : Fin 2 → Z2 → ℝ) (v : Z2) (d : Fin 4) : stepVal F (v + step d) (d + 2) = -stepVal F v d := by
  have u0 : unitStep 0 = step 0 := by decide
  have u1 : unitStep 1 = step 1 := by decide
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases d <;> simp [stepVal, u0, u1, s2, s3, sub_eq_add_neg]

/-- A dual step has the value of the step of the lattice that has its starting face on the right. -/
theorem stepVal_dual (F : Fin 2 → Z2 → ℝ) (f : Z2) (k : Fin 4) :
    stepVal (dualRot F) f k = stepVal F (f + corner k) (k - 1) := by
  have e0 : f + corner 0 - unitStep 1 = f + unitStep 0 := by
    rw [add_sub_assoc, show corner 0 - unitStep 1 = unitStep 0 by decide]
  have e1 : f + corner 1 = f + unitStep 1 := by rw [show corner 1 = unitStep 1 by decide]
  have e2 : f + corner 2 = f := by rw [show corner 2 = 0 by decide, add_zero]
  have e3 : f + corner 3 - unitStep 0 = f := by
    rw [add_sub_assoc, show corner 3 - unitStep 0 = 0 by decide, add_zero]
  fin_cases k
  · change -F 1 (f + unitStep 0) = -F 1 (f + corner 0 - unitStep 1)
    rw [e0]
  · change F 0 (f + unitStep 1) = F 0 (f + corner 1)
    rw [e1]
  · change - -F 1 (f - unitStep 0 + unitStep 0) = F 1 (f + corner 2)
    rw [neg_neg, sub_add_cancel, e2]
  · change -F 0 (f - unitStep 1 + unitStep 1) = -F 0 (f + corner 3 - unitStep 0)
    rw [sub_add_cancel, e3]

/-- A nonzero winding number about a face means that the face is inside the box of the circuit. -/
theorem wind_inside {n : ℕ} [NeZero n] (l : Loop n) {P Q : Z2} (hmem : ∀ k, l.x k ∈ Set.Icc P Q) {f : Z2}
    (hf : l.wind f ≠ 0) : f ∈ Set.Icc P (Q - 1) := by
  have hbox := l.wind_box hmem hf
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have h0 := (mem_box.1 (hmem k)).2
  have h1 := (mem_box.1 (hmem (k + 1))).2
  rw [l.next] at h1
  rw [mem_box] at hbox ⊢
  simp only [Pi.sub_apply, Pi.one_apply]
  unfold Loop.wt at hk
  split_ifs at hk with a b b
  · simp at hk
  · have e : (l.x k + step (l.d k)) 1 = l.x k 1 + 1 := by
      rw [a.1]
      simp [step]
    omega
  · have e : (l.x k + step (l.d k)) 1 = l.x k 1 - 1 := by
      rw [b.1]
      simp [step, sub_eq_add_neg]
    omega
  · simp at hk

/-! ### Leaving a box -/

/-- Arrows that always leave a set have no cycle in it. -/
theorem acyclic_of_leave {w : Z2 → ℤ} {S : Set Z2} (h : ∀ x ∈ S, ∃ n, (topSite w)^[n] x ∉ S) :
    AcyclicOn w S := by
  intro x hx
  have key : ∀ a b, Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b = topSite w a) a b →
      ∃ n, 0 < n ∧ (topSite w)^[n] a = b ∧ ∀ k ≤ n, (topSite w)^[k] a ∈ S := by
    intro a b hab
    induction hab with
    | single h =>
      refine ⟨1, one_pos, h.2.2.symm, fun k hk => ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
      · exact h.1
      · rw [Function.iterate_one, ← h.2.2]
        exact h.2.1
    | @tail b c _ h ih =>
      obtain ⟨n, hn, he, hS⟩ := ih
      have hnext : (topSite w)^[n + 1] a = c := by rw [Function.iterate_succ_apply', he, ← h.2.2]
      refine ⟨n + 1, n.succ_pos, hnext, fun k hk => ?_⟩
      rcases Nat.of_le_succ hk with hk | rfl
      · exact hS k hk
      · rw [hnext]
        exact h.2.1
  obtain ⟨n, hn, he, hS⟩ := key x x hx
  obtain ⟨m, hm⟩ := h x (hS 0 n.zero_le)
  have hp : Function.IsPeriodicPt (topSite w) n x := he
  rw [← hp.iterate_mod_apply] at hm
  exact hm (hS _ (Nat.mod_lt m hn).le)

/-! ### The dual tree -/

/-- The faces from which the exterior is reached in at most `n` steps that cross no arrow. -/
def reach (F : Set Z2) (w : Z2 → ℤ) : ℕ → Set Z2
  | 0 => Fᶜ
  | n + 1 => reach F w n ∪ {f | ∃ k : Fin 4, ¬ArrowEdge w (crossEdge f k) ∧ f + step k ∈ reach F w n}

/-- Every face reaches the exterior: the boundary of the faces that do not would consist of arrows, and the
vertex of it furthest from the exit would have no second boundary edge. -/
theorem exists_reach (P Q : Z2) (w : Z2 → ℤ)
    (hleave : ∀ x ∈ Set.Icc P Q, ∃ n, (topSite w)^[n] x ∉ Set.Icc P Q) :
    ∀ f, ∃ n, f ∈ reach (Set.Icc P (Q - 1)) w n := by
  classical
  by_contra hc
  set S : Set Z2 := {f | ∀ n, f ∉ reach (Set.Icc P (Q - 1)) w n} with hS
  have hSF : S ⊆ Set.Icc P (Q - 1) := by
    intro f hf
    by_contra h
    exact hf 0 h
  have harrow : ∀ g ∈ S, ∀ k : Fin 4, g + step k ∉ S → ArrowEdge w (crossEdge g k) := by
    intro g hg k hk
    by_contra ha
    simp only [hS, Set.mem_setOf_eq, not_forall, not_not] at hk
    obtain ⟨n, hn⟩ := hk
    exact hg (n + 1) (Or.inr ⟨k, ha, hn⟩)
  let B : Z2 → Fin 4 → Prop := fun v d => ¬(Loop.face v d ∈ S ↔ Loop.face v (d - 1) ∈ S)
  have hB : ∀ v d, B v d → ArrowEdge w (edgeOf v d) := by
    intro v d h
    by_cases h1 : Loop.face v d ∈ S
    · have h2 : Loop.face v (d - 1) ∉ S := fun h2 => h (iff_of_true h1 h2)
      rw [← cross_face']
      exact harrow _ h1 _ (by rwa [face_prev])
    · have h2 : Loop.face v (d - 1) ∈ S := by
        by_contra h2
        exact h (iff_of_false h1 h2)
      rw [← cross_face]
      exact harrow _ h2 _ (by rwa [face_next])
  have hBbox : ∀ v d, B v d → v ∈ Set.Icc P Q := by
    intro v d h
    by_cases h1 : Loop.face v d ∈ S
    · exact vertex_of_face (hSF h1)
    · have h2 : Loop.face v (d - 1) ∈ S := by
        by_contra h2
        exact h (iff_of_false h1 h2)
      exact vertex_of_face (hSF h2)
  have hBrev : ∀ v d, B v d → B (v + step d) (d + 2) := by
    intro v d h
    have e1 : ∀ d : Fin 4, d + 2 - 1 = d + 1 := by decide
    have e2 : Loop.face (v + step d) (d + 1) = Loop.face v d := Loop.face_step v d
    have e3 : Loop.face (v + step d) (d + 2) = Loop.face v (d - 1) := by
      have h4 : ∀ d : Fin 4, step d - (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d + 2)
          = -(![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d - 1) := by decide
      rw [Loop.face, Loop.face, add_sub_assoc, h4, ← sub_eq_add_neg]
    change ¬(Loop.face (v + step d) (d + 2) ∈ S ↔ Loop.face (v + step d) (d + 2 - 1) ∈ S)
    rw [e1, e2, e3, iff_comm]
    exact h
  have htwo : ∀ v d, B v d → ∃ d', d' ≠ d ∧ B v d' := by
    intro v d h
    have key : ∀ a : Fin 4 → Bool, ∀ d : Fin 4, a d ≠ a (d - 1) → ∃ d', d' ≠ d ∧ a d' ≠ a (d' - 1) := by decide
    have hb : ∀ d, B v d ↔ decide (Loop.face v d ∈ S) ≠ decide (Loop.face v (d - 1) ∈ S) := by
      intro d
      rw [Ne, decide_eq_decide]
    obtain ⟨d', h1, h2⟩ := key (fun q => decide (Loop.face v q ∈ S)) d ((hb d).1 h)
    exact ⟨d', h1, (hb d').2 h2⟩
  set V : Set Z2 := {v | ∃ d, B v d} with hV
  have hVfin : V.Finite := (Set.finite_Icc P Q).subset fun v ⟨d, h⟩ => hBbox v d h
  have hVne : V.Nonempty := by
    obtain ⟨f, hf⟩ := not_forall.1 hc
    have hfS : f ∈ S := fun n hn => hf ⟨n, hn⟩
    have hsome : ∃ n : ℕ, f + (n : ℤ) • step 0 ∉ S := by
      refine ⟨(Q 0 - f 0).toNat, fun h => ?_⟩
      have h1 := (mem_box.1 (hSF h)).2.1
      simp [step] at h1
      omega
    obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, f + (n : ℤ) • step 0 ∉ S ∧ ∀ m : ℕ, m < n → f + (m : ℤ) • step 0 ∈ S := by
      refine ⟨Nat.find hsome, Nat.find_spec hsome, fun m hm => ?_⟩
      exact not_not.1 (Nat.find_min hsome (m := m) hm)
    rcases n with _ | n
    · simp [hfS] at hn
    have hg := hmin n n.lt_succ_self
    set g := f + (n : ℤ) • step 0 with hgdef
    have hg' : g + step 0 ∉ S := by
      have e : g + step 0 = f + ((n + 1 : ℕ) : ℤ) • step 0 := by
        rw [hgdef]
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rwa [e]
    refine ⟨g + step 0 + step 1, 3, ?_⟩
    have e3 : Loop.face (g + step 0 + step 1) 3 = g + step 0 := by
      rw [Loop.face_three, add_sub_cancel_right]
    have e2 : Loop.face (g + step 0 + step 1) (3 - 1) = g := by
      rw [show (3 : Fin 4) - 1 = 2 by decide, Loop.face_two]
      abel
    change ¬(_ ↔ _)
    rw [e3, e2]
    exact fun h => hg' (h.2 hg)
  have hne : ∀ x, x ∈ Set.Icc P Q → ∃ n, (topSite w)^[n] x ∉ Set.Icc P Q := hleave
  let e : Z2 → ℕ := fun x => if h : ∃ n, (topSite w)^[n] x ∉ Set.Icc P Q then Nat.find h else 0
  have hstep : ∀ a b, a ∈ Set.Icc P Q → b ∈ Set.Icc P Q → topSite w a = b → e a = e b + 1 := by
    intro a b ha hb hab
    have h1 := hne a ha
    have h2 := hne b hb
    simp only [e, dif_pos h1, dif_pos h2]
    rw [Nat.find_eq_iff]
    refine ⟨?_, fun m hm => ?_⟩
    · rw [Function.iterate_succ_apply, hab]
      exact Nat.find_spec h2
    · rcases m with _ | m
      · simpa using ha
      · rw [Function.iterate_succ_apply, hab]
        exact Nat.find_min h2 (by omega)
  obtain ⟨v, hv, hmax⟩ := Set.exists_max_image V e hVfin hVne
  obtain ⟨d, hd⟩ := hv
  obtain ⟨d', hdd, hd'⟩ := htwo v d hd
  have hin : ∃ a, B v a ∧ topSite w (v + step a) = v := by
    by_cases h1 : topSite w v = v + step d
    · refine ⟨d', hd', ?_⟩
      rcases (arrow_edgeOf w v d').1 (hB v d' hd') with h | h
      · have hinj : ∀ a b : Fin 4, step a = step b → a = b := by decide
        exact absurd (hinj _ _ (add_left_cancel (h.symm.trans h1))) hdd
      · exact h
    · exact ⟨d, hd, ((arrow_edgeOf w v d).1 (hB v d hd)).resolve_left h1⟩
  obtain ⟨a, ha, harr⟩ := hin
  have hu : v + step a ∈ V := ⟨a + 2, hBrev v a ha⟩
  have h1 := hstep _ _ (hBbox _ _ (hBrev v a ha)) (hBbox v a ha) harr
  have h2 := hmax _ hu
  omega

theorem unit_le (P Q : Z2) (i : Fin 2) (x : Z2) :
    x ∈ Set.Icc P Q ∧ x + unitStep i ∈ Set.Icc P Q ↔ x ∈ Set.Icc P (Q - unitStep i) := by
  rw [mem_box, mem_box, mem_box]
  fin_cases i <;> simp [unitStep] <;> omega

theorem card_box (P Q : Z2) : (Finset.Icc P Q).card = (Q 0 + 1 - P 0).toNat * (Q 1 + 1 - P 1).toNat := by
  rw [Pi.card_Icc, Fin.prod_univ_two, Int.card_Icc, Int.card_Icc]

/-- Euler's formula for a rectangle. -/
theorem card_edges (P Q : Z2) (h : P ≤ Q) :
    (edges P Q).card + 1 = (Finset.Icc P Q).card + (Finset.Icc P (Q - 1)).card := by
  have e : edges P Q = (Finset.Icc P (Q - unitStep 0)).image (fun x => ((0 : Fin 2), x))
      ∪ (Finset.Icc P (Q - unitStep 1)).image (fun x => ((1 : Fin 2), x)) := by
    ext ⟨i, x⟩
    rw [mem_edges, unit_le, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [Finset.mem_Icc, Set.mem_Icc, Prod.mk.injEq]
    constructor
    · intro hx
      fin_cases i
      · exact Or.inl ⟨x, hx, rfl, rfl⟩
      · exact Or.inr ⟨x, hx, rfl, rfl⟩
    · rintro (⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩) <;> exact hy
  have hd : Disjoint ((Finset.Icc P (Q - unitStep 0)).image (fun x => ((0 : Fin 2), x)))
      ((Finset.Icc P (Q - unitStep 1)).image (fun x => ((1 : Fin 2), x))) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hb
    exact one_ne_zero (congrArg Prod.fst hz)
  have inj : ∀ i : Fin 2, Function.Injective fun x : Z2 => (i, x) := fun i x y h => (Prod.mk.inj h).2
  rw [e, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (inj 0),
    Finset.card_image_of_injective _ (inj 1), card_box, card_box, card_box, card_box]
  have h0 : P 0 ≤ Q 0 := h 0
  have h1 : P 1 ≤ Q 1 := h 1
  obtain ⟨a, ha⟩ : ∃ a : ℕ, Q 0 = P 0 + a := ⟨(Q 0 - P 0).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, Q 1 = P 1 + b := ⟨(Q 1 - P 1).toNat, by omega⟩
  have t1 : ∀ (c : ℤ) (n : ℕ), (c + n + 1 - c).toNat = n + 1 := fun c n => by omega
  have t0 : ∀ (c : ℤ) (n : ℕ), (c + n - 1 + 1 - c).toNat = n := fun c n => by omega
  simp [unitStep, ha, hb, t1]
  ring

/-- A rectangle whose arrows always leave it, at one vertex only, has a dual tree and an orientation. -/
theorem trees (P Q : Z2) (hPQ : P ≤ Q) (w : Z2 → ℤ) (x₀ : Z2) (hx₀ : x₀ ∈ Set.Icc P Q)
    (hleave : ∀ x ∈ Set.Icc P Q, ∃ n, (topSite w)^[n] x ∉ Set.Icc P Q)
    (hexit : ∀ x ∈ Set.Icc P Q, topSite w x ∈ Set.Icc P Q ↔ x ≠ x₀) :
    ∃ (par : Z2 → Fin 4) (η : Fin 2 → Z2 → ℝ), DualTree P Q w par ∧ Oriented P Q w par η := by
  classical
  have hac := acyclic_of_leave hleave
  have two : ∀ a b, a ∈ Set.Icc P Q → b ∈ Set.Icc P Q → topSite w a = b → topSite w b ≠ a := by
    intro a b ha hb h1 h2
    exact hac a (Relation.TransGen.head ⟨ha, hb, h1.symm⟩ (Relation.TransGen.single ⟨hb, ha, h2.symm⟩))
  have hr := exists_reach P Q w hleave
  let dist : Z2 → ℕ := fun f => Nat.find (hr f)
  have hpar : ∀ f, ∃ k : Fin 4, f ∈ Set.Icc P (Q - 1) →
      ¬ArrowEdge w (crossEdge f k) ∧ dist (f + step k) < dist f := by
    intro f
    by_cases hf : f ∈ Set.Icc P (Q - 1)
    swap
    · exact ⟨0, fun h => absurd h hf⟩
    have hs : f ∈ reach (Set.Icc P (Q - 1)) w (dist f) := Nat.find_spec (hr f)
    cases hd : dist f with
    | zero =>
      rw [hd] at hs
      exact absurd hf hs
    | succ n =>
      rw [hd] at hs
      rcases hs with hs | ⟨k, hk, hn⟩
      · exact absurd hs (Nat.find_min (hr f) (show n < dist f by omega))
      · exact ⟨k, fun _ => ⟨hk, Nat.lt_succ_of_le (Nat.find_min' _ hn)⟩⟩
  choose par hpar using hpar
  have hout : ∀ f ∈ Set.Icc P (Q - 1), ∃ n : ℕ, (fun g => g + step (par g))^[n] f ∉ Set.Icc P (Q - 1) := by
    have : ∀ m f, dist f = m → ∃ n : ℕ, (fun g => g + step (par g))^[n] f ∉ Set.Icc P (Q - 1) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro f hm
        by_cases hf : f ∈ Set.Icc P (Q - 1)
        swap
        · exact ⟨0, hf⟩
        obtain ⟨n, hn⟩ := ih _ (hm ▸ (hpar f hf).2) _ rfl
        exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
    exact fun f _ => this _ f rfl
  -- the edges crossed by the tree are distinct
  have tinj : Set.InjOn (fun f => crossEdge f (par f)) (Set.Icc P (Q - 1)) := by
    intro f hf g hg h
    by_contra hfg
    have key : ∀ (f g : Z2) (a b : Fin 4), crossEdge f a = crossEdge g b → f ≠ g →
        g = f + step a ∧ f = g + step b := by
      intro f g a b h hfg
      have hc : ∀ k : Fin 4, corner k + step (k - 1) = corner (k - 1) := by decide
      have hd : ∀ a : Fin 4, corner (a - 1) - corner (a + 2) = step a := by decide
      have hs : ∀ a b : Fin 4, step (a - 1) + step (b - 1) = 0 → b = a + 2 := by decide
      have hn : ∀ b : Fin 4, step (b + 2) = -step b := by decide
      rcases edge_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hab : b = a := sub_left_injective h2
        subst hab
        exact absurd (add_right_cancel h1).symm hfg
      · have hsum : step (a - 1) + step (b - 1) = 0 := by
          have h3 := h2
          rw [h1, add_assoc] at h3
          exact add_eq_left.1 h3.symm
        have hb : b = a + 2 := hs a b hsum
        have hg : g = f + step a := by
          have h4 : g + corner b = f + corner (a - 1) := by
            rw [← hc a, ← add_assoc]
            exact h1
          rw [eq_sub_of_add_eq h4, hb, ← hd a]
          abel
        refine ⟨hg, ?_⟩
        rw [hg, hb, hn, add_neg_cancel_right]
    obtain ⟨e1, e2⟩ := key f g _ _ h hfg
    have d1 := (hpar f hf).2
    have d2 := (hpar g hg).2
    rw [← e1] at d1
    rw [← e2] at d2
    omega
  have hcross : ∀ f ∈ Set.Icc P (Q - 1), ∀ k : Fin 4, crossEdge f k ∈ edges P Q := by
    intro f hf k
    have hc : ∀ k : Fin 4, corner k + step (k - 1) = corner (k - 1) := by decide
    rw [crossEdge_def, edgeOf_mem, add_assoc, hc]
    exact ⟨face_corner hf _, face_corner hf _⟩
  have hall : ∀ e ∈ edges P Q, ¬ArrowEdge w e → ∃ f ∈ Set.Icc P (Q - 1), crossEdge f (par f) = e := by
    set T := (Finset.Icc P (Q - 1)).image fun f => crossEdge f (par f) with hT
    set N := (edges P Q).filter fun e => ¬ArrowEdge w e with hN
    set A := (edges P Q).filter fun e => ArrowEdge w e with hA
    set R := ((Finset.Icc P Q).erase x₀).image fun v => edgeOf v (topDir (w v)) with hR
    have hTN : T ⊆ N := by
      intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_Icc] at hf
      exact Finset.mem_filter.2 ⟨hcross f hf _, (hpar f hf).1⟩
    have hRA : R ⊆ A := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_erase, Finset.mem_Icc] at hv
      refine Finset.mem_filter.2 ⟨edgeOf_mem.2 ⟨hv.2, (hexit v hv.2).2 hv.1⟩, ?_⟩
      exact (arrow_edgeOf _ _ _).2 (Or.inl rfl)
    have cT : T.card = (Finset.Icc P (Q - 1)).card := by
      refine Finset.card_image_of_injOn ?_
      rw [Finset.coe_Icc]
      exact tinj
    have cR : R.card = ((Finset.Icc P Q).erase x₀).card := by
      refine Finset.card_image_of_injOn fun a ha b hb h => ?_
      rw [Finset.coe_erase, Finset.coe_Icc] at ha hb
      rcases edge_eq h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact h1.symm
      · exact (two a b ha.1 hb.1 h1.symm h2.symm).elim
    have hsum : A.card + N.card = (edges P Q).card :=
      Finset.card_filter_add_card_filter_not (s := edges P Q) fun e => ArrowEdge w e
    have hE := card_edges P Q hPQ
    have hx : ((Finset.Icc P Q).erase x₀).card + 1 = (Finset.Icc P Q).card :=
      Finset.card_erase_add_one (Finset.mem_Icc.2 hx₀)
    have h1 := Finset.card_le_card hRA
    have hNT : T = N := Finset.eq_of_subset_of_card_le hTN (by omega)
    intro e he ha
    have : e ∈ T := hNT ▸ Finset.mem_filter.2 ⟨he, ha⟩
    obtain ⟨f, hf, h⟩ := Finset.mem_image.1 this
    exact ⟨f, Finset.mem_Icc.1 hf, h⟩
  -- the orientation
  let sg : Fin 4 → ℝ := ![-(1 / 2), 1 / 2, 1 / 2, -(1 / 2)]
  let η : Fin 2 → Z2 → ℝ := fun i x =>
    if ArrowEdge w (i, x) then (if topSite w x = x + unitStep i then 1 / 2 else -(1 / 2))
    else if h : ∃ f ∈ Set.Icc P (Q - 1), crossEdge f (par f) = (i, x) then sg (par h.choose) else 1 / 2
  have habs : ∀ i x, |η i x| = 1 / 2 := by
    intro i x
    have hsg : ∀ k, |sg k| = 1 / 2 := by
      intro k
      fin_cases k <;> simp [sg]
    simp only [η]
    split_ifs <;> simp [hsg]
  refine ⟨par, η, ⟨fun f hf => (hpar f hf).1, hout, hall⟩, fun e _ => habs _ _, ?_, ?_⟩
  · intro x hx hy
    have u0 : unitStep 0 = step 0 := by decide
    have u1 : unitStep 1 = step 1 := by decide
    have s2 : step 2 = -step 0 := by decide
    have s3 : step 3 = -step 1 := by decide
    have fwd : ∀ i, topSite w x = x + unitStep i → η i x = 1 / 2 := by
      intro i h
      simp only [η, if_pos (show ArrowEdge w (i, x) from Or.inl h), if_pos h]
    have bwd : ∀ i y, y ∈ Set.Icc P Q → y + unitStep i = x → topSite w x = y → η i y = -(1 / 2) := by
      intro i y hy' e h
      have h2 : topSite w y ≠ y + unitStep i := by
        rw [e]
        exact two x y hx hy' h
      have ha : ArrowEdge w (i, y) := Or.inr (by rw [e]; exact h)
      simp only [η, if_pos ha, if_neg h2]
    have htop : topSite w x = x + step (topDir (w x)) := rfl
    rw [htop] at hy
    obtain ⟨d, hd⟩ : ∃ d, topDir (w x) = d := ⟨_, rfl⟩
    rw [hd] at hy htop ⊢
    fin_cases d <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hy htop ⊢
    · exact fwd 0 (by rw [u0, htop])
    · exact fwd 1 (by rw [u1, htop])
    · have e : x - unitStep 0 = x + step 2 := by rw [u0, s2, sub_eq_add_neg]
      change -η 0 (x - unitStep 0) = 1 / 2
      rw [bwd 0 (x - unitStep 0) (e ▸ hy) (sub_add_cancel _ _) (by rw [e, htop]), neg_neg]
    · have e : x - unitStep 1 = x + step 3 := by rw [u1, s3, sub_eq_add_neg]
      change -η 1 (x - unitStep 1) = 1 / 2
      rw [bwd 1 (x - unitStep 1) (e ▸ hy) (sub_add_cancel _ _) (by rw [e, htop]), neg_neg]
  · intro f hf
    -- the value on the edge crossed by the tree from `f`
    have val : ∀ i x, crossEdge f (par f) = (i, x) → η i x = sg (par f) := by
      intro i x he
      have hn : ¬ArrowEdge w (i, x) := he ▸ (hpar f hf).1
      have hex : ∃ g ∈ Set.Icc P (Q - 1), crossEdge g (par g) = (i, x) := ⟨f, hf, he⟩
      have : hex.choose = f :=
        tinj hex.choose_spec.1 hf (hex.choose_spec.2.trans he.symm)
      simp only [η, if_neg hn, dif_pos hex, this]
    have u0 : unitStep 0 = step 0 := by decide
    have u1 : unitStep 1 = step 1 := by decide
    obtain ⟨k, hk⟩ : ∃ k, par f = k := ⟨_, rfl⟩
    rw [hk] at val ⊢
    fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at val ⊢
    · have he : crossEdge f 0 = (1, f + unitStep 0) := by
        refine Prod.ext rfl ?_
        change f + corner 0 + step 3 = f + unitStep 0
        rw [add_assoc, u0, show corner 0 + step 3 = step 0 by decide]
      change -η 1 (f + unitStep 0) = 1 / 2
      rw [val _ _ he]
      simp [sg]
    · have he : crossEdge f 1 = (0, f + unitStep 1) := by
        refine Prod.ext rfl ?_
        change f + corner 1 = f + unitStep 1
        rw [show corner 1 = unitStep 1 by decide]
      change η 0 (f + unitStep 1) = 1 / 2
      rw [val _ _ he]
      simp [sg]
    · have he : crossEdge f 2 = (1, f) := by
        refine Prod.ext rfl ?_
        change f + corner 2 = f
        rw [show corner 2 = 0 by decide, add_zero]
      change - -η 1 (f - unitStep 0 + unitStep 0) = 1 / 2
      rw [neg_neg, sub_add_cancel, val _ _ he]
      simp [sg]
    · have he : crossEdge f 3 = (0, f) := by
        refine Prod.ext rfl ?_
        change f + corner 3 + step 2 = f
        rw [add_assoc, show corner 3 + step 2 = 0 by decide, add_zero]
      change -η 0 (f - unitStep 1 + unitStep 1) = 1 / 2
      rw [sub_add_cancel, val _ _ he]
      simp [sg]

/-! ### The ring -/

theorem top_ring (p q : Z2) (u : Z2 → ℤ) (x : Z2) (hx : x ∉ Set.Icc p q) :
    topSite (ringCounts p q u) x = x + step (ringDir p q x) := by
  have h : ∀ d : Fin 4, topDir ((![1, 0, 3, 2] : Fin 4 → ℤ) d) = d := by decide
  have hw : ringCounts p q u x = (![1, 0, 3, 2] : Fin 4 → ℤ) (ringDir p q x) := by
    rw [ringCounts, if_neg fun h => hx (Finset.mem_Icc.1 h)]
  rw [topSite, hw, h]

theorem top_inside (p q : Z2) (u : Z2 → ℤ) (x : Z2) (hx : x ∈ Set.Icc p q) :
    topSite (ringCounts p q u) x = topSite u x := by
  have hw : ringCounts p q u x = u x := by rw [ringCounts, if_pos (Finset.mem_Icc.2 hx)]
  rw [topSite, topSite, hw]

/-- Which side of the ring, counted in the order in which the arrows run to the exit. -/
def side (p q x : Z2) : ℤ :=
  if x 1 = p 1 - 1 then 0 else if x 0 = q 0 + 1 then 1 else if x 1 = q 1 + 1 then 2 else 3

/-- The number of arrows from a site of the ring to the exit. -/
def rank (p q x : Z2) : ℤ :=
  if x 1 = p 1 - 1 then x 0 - (p 0 - 1)
  else if x 0 = q 0 + 1 then (q 0 - p 0 + 2) + (x 1 - (p 1 - 1))
  else if x 1 = q 1 + 1 then (q 0 - p 0 + 2) + (q 1 - p 1 + 2) + (q 0 + 1 - x 0)
  else 2 * (q 0 - p 0 + 2) + (q 1 - p 1 + 2) + (q 1 + 1 - x 1)

/-- One arrow along the ring: it stays on the ring, comes one nearer the exit, and either goes straight on
the same side or turns into the side before. -/
theorem ring_step (p q x : Z2) (hpq : p ≤ q) (hx : x ∈ Set.Icc (p - 1) (q + 1)) (hr : x ∉ Set.Icc p q)
    (h0 : x ≠ p - 1) :
    x + step (ringDir p q x) ∈ Set.Icc (p - 1) (q + 1) ∧ x + step (ringDir p q x) ∉ Set.Icc p q ∧
      rank p q (x + step (ringDir p q x)) = rank p q x - 1 ∧ 0 ≤ rank p q x - 1 ∧
      ((ringDir p q (x + step (ringDir p q x)) = ringDir p q x ∧
          side p q (x + step (ringDir p q x)) = side p q x) ∨
        side p q (x + step (ringDir p q x)) + 1 = side p q x) := by
  have hp0 : p 0 ≤ q 0 := hpq 0
  have hp1 : p 1 ≤ q 1 := hpq 1
  have ne : ¬(x 0 = p 0 - 1 ∧ x 1 = p 1 - 1) := by
    intro h
    apply h0
    funext i
    fin_cases i
    · simpa using h.1
    · simpa using h.2
  have eq_iff : ∀ y : Z2, y = p - 1 ↔ y 0 = p 0 - 1 ∧ y 1 = p 1 - 1 := by
    intro y
    simp [funext_iff, Fin.forall_fin_two]
  rw [mem_box] at hx hr
  simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at hx
  have hd : ∀ y : Z2, ringDir p q y = if y 0 = p 0 - 1 ∧ y 1 = p 1 - 1 then 2
      else if y 1 = q 1 + 1 ∧ y 0 < q 0 + 1 then 0 else if y 0 = q 0 + 1 ∧ p 1 - 1 < y 1 then 3
      else if y 1 = p 1 - 1 ∧ p 0 - 1 < y 0 then 2 else 1 := by
    intro y
    simp only [ringDir, eq_iff]
  have cases : (x 1 = p 1 - 1 ∧ p 0 - 1 < x 0) ∨ (x 0 = q 0 + 1 ∧ p 1 - 1 < x 1) ∨
      (x 1 = q 1 + 1 ∧ x 0 < q 0 + 1) ∨ (x 0 = p 0 - 1 ∧ p 1 - 1 < x 1 ∧ x 1 < q 1 + 1) := by omega
  have go : ∀ d : Fin 4, ringDir p q x = d → ∀ y : Z2, x + step d = y →
      (y ∈ Set.Icc (p - 1) (q + 1) ∧ y ∉ Set.Icc p q ∧ rank p q y = rank p q x - 1 ∧ 0 ≤ rank p q x - 1 ∧
        ((ringDir p q y = d ∧ side p q y = side p q x) ∨ side p q y + 1 = side p q x)) →
      x + step (ringDir p q x) ∈ Set.Icc (p - 1) (q + 1) ∧ x + step (ringDir p q x) ∉ Set.Icc p q ∧
        rank p q (x + step (ringDir p q x)) = rank p q x - 1 ∧ 0 ≤ rank p q x - 1 ∧
        ((ringDir p q (x + step (ringDir p q x)) = ringDir p q x ∧
            side p q (x + step (ringDir p q x)) = side p q x) ∨
          side p q (x + step (ringDir p q x)) + 1 = side p q x) := by
    rintro d rfl y rfl h
    exact h
  have co : ∀ (d : Fin 4) (i : Fin 2), (x + step d) i = x i + step d i := fun _ _ => rfl
  have s00 : step 0 0 = 1 ∧ step 0 1 = 0 := by decide
  have s10 : step 1 0 = 0 ∧ step 1 1 = 1 := by decide
  have s20 : step 2 0 = -1 ∧ step 2 1 = 0 := by decide
  have s30 : step 3 0 = 0 ∧ step 3 1 = -1 := by decide
  rcases cases with c | c | c | c
  · have e : ringDir p q x = 2 := by rw [hd]; split_ifs <;> omega
    refine go 2 e _ rfl ?_
    simp only [mem_box, rank, side, hd, co, s20, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    refine ⟨by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
    left
    constructor <;> split_ifs <;> first | rfl | omega
  · have e : ringDir p q x = 3 := by rw [hd]; split_ifs <;> omega
    refine go 3 e _ rfl ?_
    simp only [mem_box, rank, side, hd, co, s30, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    refine ⟨by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
    by_cases h : x 1 - 1 = p 1 - 1
    · right; split_ifs <;> omega
    · left; constructor <;> split_ifs <;> first | rfl | omega
  · have e : ringDir p q x = 0 := by rw [hd]; (split_ifs; omega)
    refine go 0 e _ rfl ?_
    simp only [mem_box, rank, side, hd, co, s00, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    refine ⟨by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
    by_cases h : x 0 + 1 = q 0 + 1
    · right; split_ifs <;> omega
    · left; constructor <;> split_ifs <;> first | rfl | omega
  · have e : ringDir p q x = 1 := by rw [hd]; split_ifs <;> omega
    refine go 1 e _ rfl ?_
    simp only [mem_box, rank, side, hd, co, s10, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    refine ⟨by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
    by_cases h : x 1 + 1 = q 1 + 1
    · right; split_ifs <;> omega
    · left; constructor <;> split_ifs <;> first | rfl | omega

/-- From the ring the arrows leave the big rectangle. -/
theorem ring_leave (p q : Z2) (u : Z2 → ℤ) (hpq : p ≤ q) (x : Z2) (hx : x ∈ Set.Icc (p - 1) (q + 1))
    (hr : x ∉ Set.Icc p q) : ∃ n, (topSite (ringCounts p q u))^[n] x ∉ Set.Icc (p - 1) (q + 1) := by
  have : ∀ (n : ℕ) (x : Z2), x ∈ Set.Icc (p - 1) (q + 1) → x ∉ Set.Icc p q → rank p q x ≤ n →
      ∃ n, (topSite (ringCounts p q u))^[n] x ∉ Set.Icc (p - 1) (q + 1) := by
    have exit : ∀ x : Z2, x = p - 1 → x ∉ Set.Icc p q →
        ∃ n, (topSite (ringCounts p q u))^[n] x ∉ Set.Icc (p - 1) (q + 1) := by
      intro x h hr
      refine ⟨1, ?_⟩
      rw [Function.iterate_one, top_ring p q u x hr]
      have e : ringDir p q x = 2 := by rw [ringDir, if_pos h]
      rw [e, h, mem_box]
      simp [step]
    intro n
    induction n with
    | zero =>
      intro x hx hr h
      by_cases h0 : x = p - 1
      · exact exit x h0 hr
      have := ring_step p q x hpq hx hr h0
      omega
    | succ n ih =>
      intro x hx hr h
      by_cases h0 : x = p - 1
      · exact exit x h0 hr
      obtain ⟨h1, h2, h3, -⟩ := ring_step p q x hpq hx hr h0
      obtain ⟨m, hm⟩ := ih _ h1 h2 (by omega)
      refine ⟨m + 1, ?_⟩
      rwa [Function.iterate_succ_apply, top_ring p q u x hr]
  exact this (rank p q x).toNat x hx hr (Int.self_le_toNat _)

theorem step_big {p q x : Z2} (hx : x ∈ Set.Icc p q) (d : Fin 4) : x + step d ∈ Set.Icc (p - 1) (q + 1) := by
  rw [mem_box] at hx ⊢
  fin_cases d <;> simp [step] <;> omega

theorem leave (p q : Z2) (u : Z2 → ℤ) (hpq : p ≤ q) (hac : AcyclicOn u (Set.Icc p q)) :
    ∀ x ∈ Set.Icc (p - 1) (q + 1), ∃ n, (topSite (ringCounts p q u))^[n] x ∉ Set.Icc (p - 1) (q + 1) := by
  classical
  intro x hx
  by_cases hr : x ∈ Set.Icc p q
  swap
  · exact ring_leave p q u hpq x hx hr
  set f := topSite (ringCounts p q u) with hf
  have hex : ∃ n, f^[n] x ∉ Set.Icc p q := by
    by_contra h
    push Not at h
    refine not_acyclicOn_of_closed (u := u) (R := Set.Icc p q) (Set.range fun n => f^[n] x) ?_ ?_ ?_ ?_ hac
    · exact (Set.finite_Icc p q).subset (Set.range_subset_iff.2 h)
    · exact ⟨x, 0, rfl⟩
    · exact Set.range_subset_iff.2 h
    · rintro v ⟨n, rfl⟩
      refine ⟨n + 1, ?_⟩
      change f^[n + 1] x = topSite u (f^[n] x)
      rw [Function.iterate_succ_apply', hf, top_inside p q u _ (h n)]
  obtain ⟨n, hn, hmin⟩ : ∃ n, f^[n] x ∉ Set.Icc p q ∧ ∀ m < n, f^[m] x ∈ Set.Icc p q :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.1 (Nat.find_min hex hm)⟩
  rcases n with _ | n
  · exact absurd hr hn
  have hbig : f^[n + 1] x ∈ Set.Icc (p - 1) (q + 1) := by
    rw [Function.iterate_succ_apply']
    exact step_big (hmin n n.lt_succ_self) _
  obtain ⟨m, hm⟩ := ring_leave p q u hpq _ hbig hn
  exact ⟨m + (n + 1), by rwa [Function.iterate_add_apply]⟩

end X1a

open X1a in
/-- With the ring the arrows form a tree with one exit, and its complement is a dual tree. -/
theorem ring_trees_holds : ring_trees := by
  intro p q u hpq hac
  have hleave := leave p q u hpq hac
  have hsmall : p - 1 ≤ q + 1 := by
    intro i
    have : p i ≤ q i := hpq i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    omega
  have hcorner : p - 1 ∈ Set.Icc (p - 1) (q + 1) := ⟨le_rfl, hsmall⟩
  have hexit : ∀ x ∈ Set.Icc (p - 1) (q + 1),
      topSite (ringCounts p q u) x ∈ Set.Icc (p - 1) (q + 1) ↔ x ≠ p - 1 := by
    intro x hx
    constructor
    · rintro h rfl
      have hr : p - 1 ∉ Set.Icc p q := by
        intro h
        have := (mem_box.1 h).1.1
        simp at this
      rw [top_ring p q u _ hr] at h
      have e : ringDir p q (p - 1) = 2 := by rw [ringDir, if_pos rfl]
      rw [e, mem_box] at h
      simp [step] at h
    · intro h0
      by_cases hr : x ∈ Set.Icc p q
      · exact step_big hr _
      · rw [top_ring p q u x hr]
        exact (ring_step p q x hpq hx hr h0).1
  exact ⟨acyclic_of_leave hleave, hexit, trees _ _ hsmall _ _ hcorner hleave hexit⟩

end FinalRotors

#print axioms FinalRotors.ring_trees_holds
