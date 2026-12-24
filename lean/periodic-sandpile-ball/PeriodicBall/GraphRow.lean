/-
The graph on the detectors, transmitters and hubs is connected, locally finite, has the stated
degrees and is invariant under the free action of the translations; moreover every edge stays in a
cell or joins neighbouring cells, the hub is joined exactly to the other vertices of its cell, and an
ordinary vertex has exactly one neighbour in each neighbouring cell.
-/
import PeriodicBall.Root

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

variable {d : ℕ}

/-! ## Directions -/

private lemma step_apply (s : Dir d) (k : Fin d) :
    step s k = if k = s.1 then (if s.2 then -1 else 1) else 0 := by
  simp [step, Pi.single_apply]

/-- A unit vector is not zero. -/
private lemma step_ne_zero (s : Dir d) : step s ≠ 0 := by
  obtain ⟨j, b⟩ := s
  intro h
  have h1 := congrFun h j
  cases b <;> simp [step_apply] at h1

/-- Different directions have different unit vectors. -/
private lemma step_eq_step {s t : Dir d} : step s = step t ↔ s = t := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨j, b⟩ := s
  obtain ⟨k, c⟩ := t
  have h1 := congrFun h j
  by_cases hjk : j = k
  · subst hjk
    cases b <;> cases c <;> simp [step_apply] at h1 ⊢
  · cases b <;> simp [step_apply, hjk] at h1

private lemma step_opp (s : Dir d) : step (opp s) = -step s := by
  obtain ⟨j, b⟩ := s
  funext k
  cases b <;> by_cases hk : k = j <;> simp [step_apply, opp, hk]

private lemma opp_opp (s : Dir d) : opp (opp s) = s := by
  simp [opp]

private lemma opp_ne (s : Dir d) : opp s ≠ s := by
  obtain ⟨j, b⟩ := s
  cases b <;> simp [opp]

private lemma opp_inj {s t : Dir d} (h : opp s = opp t) : s = t := by
  simpa [opp_opp] using congrArg opp h

private lemma step_pos (j : Fin d) : step (j, false) = Pi.single j 1 := by
  simp [step]

private lemma step_neg (j : Fin d) : step (j, true) = Pi.single j (-1) := by
  simp [step]

/-! ## The neighbours of each kind of vertex

Each set of neighbours is the image of an injective map from an explicit finite type: the hub sees
the other vertices of its cell; a detector sees the hub, all transmitters of its group, its
neighbours in the graph on the detectors, and one transmitter in each neighbouring cell; a
transmitter sees the hub, all detectors of its group, the transmitters of its group with another
label, one detector in the cell in its own direction, and one transmitter in each other
neighbouring cell. -/

/-- The neighbours of the hub of the cell `x`. -/
private def nbH (x : Cell d) (k : {k : Kind d // k ≠ .H}) : Vertex d := (x, k.1)

/-- The neighbours of the detector `A_i(x, a)`. -/
private def nbA (Γ : DetectorGraphs d) (x : Cell d) (i : Dir d) (a : Label d) :
    Unit ⊕ (Label d × Dir d) ⊕ ↥((Γ.G i).neighborSet a) ⊕ Dir d → Vertex d
  | .inl _ => (x, .H)
  | .inr (.inl p) => (x, .B i p.1 p.2)
  | .inr (.inr (.inl b)) => (x, .A i b.1)
  | .inr (.inr (.inr t)) => (x + step t, .B (opp t) a i)

/-- The neighbours of the transmitter `B_i(x, a, j)`. -/
private def nbB (x : Cell d) (i : Dir d) (a : Label d) (j : Dir d) :
    Unit ⊕ Label d ⊕ ({b : Label d // b ≠ a} × Dir d) ⊕ Unit ⊕ {t : Dir d // t ≠ i} →
      Vertex d
  | .inl _ => (x, .H)
  | .inr (.inl b) => (x, .A i b)
  | .inr (.inr (.inl p)) => (x, .B i p.1.1 p.2)
  | .inr (.inr (.inr (.inl _))) => (x + step i, .A j a)
  | .inr (.inr (.inr (.inr t))) => (x + step t.1, .B (opp i) a j)

/-- The explicit set of neighbours of a vertex. -/
private def nbr (Γ : DetectorGraphs d) : Vertex d → Set (Vertex d)
  | (x, .H) => Set.range (nbH x)
  | (x, .A i a) => Set.range (nbA Γ x i a)
  | (x, .B i a j) => Set.range (nbB x i a j)

private lemma mem_nbrH {Γ : DetectorGraphs d} {x : Cell d} {w : Vertex d} :
    w ∈ nbr Γ (x, .H) ↔ ∃ p, nbH x p = w := Iff.rfl

private lemma mem_nbrA {Γ : DetectorGraphs d} {x : Cell d} {i : Dir d} {a : Label d}
    {w : Vertex d} : w ∈ nbr Γ (x, .A i a) ↔ ∃ p, nbA Γ x i a p = w := Iff.rfl

private lemma mem_nbrB {Γ : DetectorGraphs d} {x : Cell d} {i : Dir d} {a : Label d}
    {j : Dir d} {w : Vertex d} : w ∈ nbr Γ (x, .B i a j) ↔ ∃ p, nbB x i a j p = w := Iff.rfl

/-- Both ends of an edge of the text lie in the explicit set of neighbours of the other. -/
private lemma edge_mem {Γ : DetectorGraphs d} {v w : Vertex d} (h : Edge Γ v w) :
    w ∈ nbr Γ v ∧ v ∈ nbr Γ w := by
  cases h with
  | hub x k hk =>
    refine ⟨mem_nbrH.2 ⟨⟨k, hk⟩, rfl⟩, ?_⟩
    cases k with
    | H => exact absurd rfl hk
    | A i a => exact mem_nbrA.2 ⟨.inl (), rfl⟩
    | B i a j => exact mem_nbrB.2 ⟨.inl (), rfl⟩
  | detectorTransmitter x i a b j =>
    exact ⟨mem_nbrA.2 ⟨.inr (.inl (b, j)), rfl⟩, mem_nbrB.2 ⟨.inr (.inl a), rfl⟩⟩
  | detectors x i a b h =>
    exact ⟨mem_nbrA.2 ⟨.inr (.inr (.inl ⟨b, h⟩)), rfl⟩,
      mem_nbrA.2 ⟨.inr (.inr (.inl ⟨a, h.symm⟩)), rfl⟩⟩
  | transmitters x i a a' j j' h =>
    exact ⟨mem_nbrB.2 ⟨.inr (.inr (.inl (⟨a', Ne.symm h⟩, j'))), rfl⟩,
      mem_nbrB.2 ⟨.inr (.inr (.inl (⟨a, h⟩, j))), rfl⟩⟩
  | toDetector x i a j =>
    exact ⟨mem_nbrB.2 ⟨.inr (.inr (.inr (.inl ()))), rfl⟩,
      mem_nbrA.2 ⟨.inr (.inr (.inr (opp i))), by simp [nbA, step_opp, opp_opp]⟩⟩
  | across x i a j s h =>
    exact ⟨mem_nbrB.2 ⟨.inr (.inr (.inr (.inr ⟨s, h⟩))), rfl⟩,
      mem_nbrB.2 ⟨.inr (.inr (.inr (.inr ⟨opp s, fun e => h (opp_inj e)⟩))),
        by simp [nbB, step_opp, opp_opp]⟩⟩

/-- No vertex is its own explicit neighbour. -/
private lemma nbr_ne {Γ : DetectorGraphs d} {v w : Vertex d} (h : w ∈ nbr Γ v) : v ≠ w := by
  obtain ⟨x, k⟩ := v
  cases k with
  | H =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := mem_nbrH.1 h
    simpa [nbH] using hk.symm
  | A i a =>
    obtain ⟨p, rfl⟩ := mem_nbrA.1 h
    rcases p with _ | p | ⟨b, hb⟩ | t
    · simp [nbA]
    · simp [nbA]
    · simpa [nbA] using (Γ.G i).ne_of_adj hb
    · simp [nbA]
  | B i a j =>
    obtain ⟨p, rfl⟩ := mem_nbrB.1 h
    rcases p with _ | b | ⟨⟨b, hb⟩, l⟩ | _ | ⟨t, ht⟩
    · simp [nbB]
    · simp [nbB]
    · intro e
      simp [nbB] at e
      exact hb e.1.symm
    · simp [nbB]
    · simp [nbB, (opp_ne i).symm]

/-- Every explicit neighbour is joined by an edge of the text. -/
private lemma nbr_edge {Γ : DetectorGraphs d} {v w : Vertex d} (h : w ∈ nbr Γ v) :
    Edge Γ v w ∨ Edge Γ w v := by
  obtain ⟨x, k⟩ := v
  cases k with
  | H =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := mem_nbrH.1 h
    exact Or.inl (.hub x k hk)
  | A i a =>
    obtain ⟨p, rfl⟩ := mem_nbrA.1 h
    rcases p with _ | ⟨b, j⟩ | ⟨b, hb⟩ | t
    · exact Or.inr (.hub x _ (by simp))
    · exact Or.inl (.detectorTransmitter x i a b j)
    · exact Or.inl (.detectors x i a b hb)
    · have e := Edge.toDetector (Γ := Γ) (x + step t) (opp t) a i
      rw [step_opp, add_neg_cancel_right] at e
      exact Or.inr e
  | B i a j =>
    obtain ⟨p, rfl⟩ := mem_nbrB.1 h
    rcases p with _ | b | ⟨⟨b, hb⟩, l⟩ | _ | ⟨t, ht⟩
    · exact Or.inr (.hub x _ (by simp))
    · exact Or.inr (.detectorTransmitter x i b a j)
    · exact Or.inl (.transmitters x i a b j l (Ne.symm hb))
    · exact Or.inl (.toDetector x i a j)
    · exact Or.inl (.across x i a j t ht)

/-- The set of neighbours in the graph is the explicit one. -/
private lemma neighborSet_eq (Γ : DetectorGraphs d) (v : Vertex d) :
    (graph Γ).neighborSet v = nbr Γ v := by
  ext w
  rw [SimpleGraph.mem_neighborSet, graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact (edge_mem h).1
    · exact (edge_mem h).2
  · intro h
    exact ⟨nbr_ne h, nbr_edge h⟩

private lemma adj_iff {Γ : DetectorGraphs d} {v w : Vertex d} :
    (graph Γ).Adj v w ↔ w ∈ nbr Γ v := by
  rw [← SimpleGraph.mem_neighborSet, neighborSet_eq]

private lemma adj_of_edge {Γ : DetectorGraphs d} {v w : Vertex d} (h : Edge Γ v w) :
    (graph Γ).Adj v w :=
  adj_iff.2 (edge_mem h).1

/-! ## Injectivity and the degrees -/

private lemma nbH_inj (x : Cell d) : Function.Injective (nbH x) := by
  rintro ⟨k, hk⟩ ⟨l, hl⟩ e
  simp only [nbH, Prod.mk.injEq, true_and] at e
  subst e
  rfl

private lemma nbA_inj (Γ : DetectorGraphs d) (x : Cell d) (i : Dir d) (a : Label d) :
    Function.Injective (nbA Γ x i a) := by
  rintro (_ | ⟨b, j⟩ | ⟨b, hb⟩ | t) (_ | ⟨c, l⟩ | ⟨c, hc⟩ | s) e <;>
    simp_all [nbA, step_eq_step, step_ne_zero]

private lemma nbB_inj (x : Cell d) (i : Dir d) (a : Label d) (j : Dir d) :
    Function.Injective (nbB x i a j) := by
  rintro (_ | b | ⟨⟨b, hb⟩, l⟩ | _ | ⟨t, ht⟩) (_ | c | ⟨⟨c, hc⟩, l'⟩ | _ | ⟨s, hs⟩) e <;>
    simp_all [nbB, step_eq_step, step_ne_zero]

private lemma deg_eq_card {Γ : DetectorGraphs d} {v : Vertex d} {α : Type} {f : α → Vertex d}
    (hf : Function.Injective f) (h : nbr Γ v = Set.range f) : deg Γ v = Nat.card α := by
  rw [deg, neighborSet_eq, h, Set.ncard_range_of_injective hf]

private lemma card_ne {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Nat.card {b : α // b ≠ a} + 1 = Fintype.card α := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {b : α // ¬(b = a)} + 1 = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have := Fintype.card_pos_iff.2 ⟨a⟩
  omega

private lemma card_unit : Nat.card Unit = 1 := by simp

private lemma card_bool : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma card_fin (n : ℕ) : Nat.card (Fin n) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_label : Nat.card (Label d) = 6 * d := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

private lemma card_dir : Nat.card (Dir d) = 2 * d := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- The types of vertices of a cell: the hub, the detectors and the transmitters. -/
private def kindEquiv (d : ℕ) : Kind d ≃ Unit ⊕ (Dir d × Label d) ⊕ (Dir d × Label d × Dir d) where
  toFun
    | .H => .inl ()
    | .A i a => .inr (.inl (i, a))
    | .B i a j => .inr (.inr (i, a, j))
  invFun
    | .inl _ => .H
    | .inr (.inl p) => .A p.1 p.2
    | .inr (.inr p) => .B p.1 p.2.1 p.2.2
  left_inv k := by cases k <;> rfl
  right_inv p := by rcases p with _ | p | p <;> rfl

/-- A cell has `D + 1` vertices. -/
private lemma card_kind : Fintype.card (Kind d) = bigD d + 1 := by
  rw [Fintype.card_congr (kindEquiv d)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  unfold bigD
  ring

/-- The hub has degree `D`. -/
private lemma deg_H (Γ : DetectorGraphs d) (x : Cell d) : deg Γ (x, .H) = bigD d := by
  rw [deg_eq_card (nbH_inj x) rfl]
  have h := card_ne (Kind.H : Kind d)
  rw [card_kind] at h
  omega

/-- The detector `A_i(x, a)` has degree `K + 1 + i`. -/
private lemma deg_A (Γ : DetectorGraphs d) (x : Cell d) (i : Dir d) (a : Label d) :
    deg Γ (x, .A i a) = bigK d + 1 + idx i := by
  rw [deg_eq_card (nbA_inj Γ x i a) rfl]
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_coe_set_eq, Γ.regular, card_unit, card_bool,
    card_fin]
  unfold bigK
  ring

/-- The transmitter `B_i(x, a, j)` has degree `K + 4d + 1`. -/
private lemma deg_B (Γ : DetectorGraphs d) (x : Cell d) (i : Dir d) (a : Label d) (j : Dir d) :
    deg Γ (x, .B i a j) = bigK d + 2 * (2 * d) + 1 := by
  rw [deg_eq_card (nbB_inj x i a j) rfl]
  have hA := card_ne a
  have hT := card_ne i
  rw [← Nat.card_eq_fintype_card, card_label] at hA
  rw [← Nat.card_eq_fintype_card, card_dir] at hT
  have hP : (Nat.card {b : Label d // b ≠ a} + 1) * (2 * d) = 6 * d * (2 * d) := by rw [hA]
  simp only [Nat.card_sum, Nat.card_prod, card_unit, card_bool, card_fin]
  unfold bigK
  nlinarith [hA, hT, hP]

/-! ## The action of the translations -/

private lemma edge_shift {Γ : DetectorGraphs d} {v w : Vertex d} (z : Cell d) (h : Edge Γ v w) :
    Edge Γ (shift z v) (shift z w) := by
  cases h with
  | hub x k hk => exact .hub _ _ hk
  | detectorTransmitter x i a b j => exact .detectorTransmitter _ _ _ _ _
  | detectors x i a b h => exact .detectors _ _ _ _ h
  | transmitters x i a a' j j' h => exact .transmitters _ _ _ _ _ _ h
  | toDetector x i a j =>
    simp only [shift]
    rw [add_right_comm]
    exact .toDetector _ _ _ _
  | across x i a j s h =>
    simp only [shift]
    rw [add_right_comm]
    exact .across _ _ _ _ _ h

private lemma shift_shift_neg (z : Cell d) (v : Vertex d) : shift (-z) (shift z v) = v := by
  simp [shift]

private lemma adj_shift_of {Γ : DetectorGraphs d} (z : Cell d) {v w : Vertex d}
    (h : (graph Γ).Adj v w) : (graph Γ).Adj (shift z v) (shift z w) := by
  rw [graph, SimpleGraph.fromRel_adj] at h ⊢
  obtain ⟨hne, h⟩ := h
  refine ⟨fun e => hne ?_, h.imp (edge_shift z) (edge_shift z)⟩
  have e' := congrArg (shift (-z)) e
  rwa [shift_shift_neg, shift_shift_neg] at e'

/-- The translations preserve adjacency. -/
private lemma adj_shift (Γ : DetectorGraphs d) (z : Cell d) (v w : Vertex d) :
    (graph Γ).Adj (shift z v) (shift z w) ↔ (graph Γ).Adj v w := by
  refine ⟨fun h => ?_, adj_shift_of z⟩
  have h' := adj_shift_of (-z) h
  rwa [shift_shift_neg, shift_shift_neg] at h'

/-! ## Connectedness -/

/-- The hubs of neighbouring cells are joined by a path through two transmitters. -/
private lemma hub_reach (Γ : DetectorGraphs d) (x : Cell d) (s : Dir d) :
    (graph Γ).Reachable (x, .H) (x + step s, .H) := by
  have hd : 0 < d := s.1.pos
  let a : Label d := (false, ⟨0, by omega⟩)
  have h1 : (graph Γ).Adj (x, .H) (x, .B (opp s) a s) := adj_of_edge (.hub _ _ (by simp))
  have h2 : (graph Γ).Adj (x, .B (opp s) a s) (x + step s, .B (opp (opp s)) a s) :=
    adj_of_edge (.across _ _ _ _ _ (opp_ne s).symm)
  have h3 : (graph Γ).Adj (x + step s, .B (opp (opp s)) a s) (x + step s, .H) :=
    (adj_of_edge (.hub _ _ (by simp))).symm
  exact h1.reachable.trans (h2.reachable.trans h3.reachable)

/-- A property of cells that holds at zero and passes along every unit step holds everywhere. -/
private lemma cell_ind (P : Cell d → Prop) (h0 : P 0) (hs : ∀ x s, P x → P (x + step s))
    (x : Cell d) : P x := by
  have key : ∀ (y : Cell d) (j : Fin d) (n : ℤ), P y → P (y + Pi.single j n) := by
    intro y j n hy
    induction n using Int.induction_on with
    | zero => simpa using hy
    | succ n ih =>
      have := hs _ (j, false) ih
      rwa [step_pos, add_assoc, ← Pi.single_add] at this
    | pred n ih =>
      have := hs _ (j, true) ih
      rwa [step_neg, add_assoc, ← Pi.single_add, ← sub_eq_add_neg] at this
  have hS : ∀ S : Finset (Fin d), P (∑ j ∈ S, Pi.single j (x j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using h0
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, add_comm]
      exact key _ _ _ ih
  simpa [Finset.univ_sum_single] using hS Finset.univ

/-- The graph is connected. -/
private lemma connected (Γ : DetectorGraphs d) : (graph Γ).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(0, .H), ?_⟩
  rintro ⟨x, k⟩
  have hx : (graph Γ).Reachable (0, .H) (x, .H) :=
    cell_ind (fun y => (graph Γ).Reachable (0, .H) (y, .H)) (SimpleGraph.Reachable.refl _)
      (fun y s h => h.trans (hub_reach Γ y s)) x
  cases k with
  | H => exact hx
  | A i a => exact hx.trans (adj_of_edge (.hub _ _ (by simp))).reachable
  | B i a j => exact hx.trans (adj_of_edge (.hub _ _ (by simp))).reachable

/-! ## The local structure -/

/-- Every edge stays in a cell or joins neighbouring cells. -/
private lemma adj_cell {Γ : DetectorGraphs d} {v w : Vertex d} (h : (graph Γ).Adj v w) :
    w.1 = v.1 ∨ ∃ s : Dir d, w.1 = v.1 + step s := by
  rw [adj_iff] at h
  obtain ⟨x, k⟩ := v
  cases k with
  | H =>
    obtain ⟨p, rfl⟩ := mem_nbrH.1 h
    exact Or.inl rfl
  | A i a =>
    obtain ⟨p, rfl⟩ := mem_nbrA.1 h
    rcases p with _ | p | b | t
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨t, rfl⟩
  | B i a j =>
    obtain ⟨p, rfl⟩ := mem_nbrB.1 h
    rcases p with _ | b | p | _ | ⟨t, ht⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inr ⟨t, rfl⟩

/-- The hub is joined exactly to the other vertices of its cell. -/
private lemma hub_adj (Γ : DetectorGraphs d) (x : Cell d) (w : Vertex d) :
    (graph Γ).Adj (x, .H) w ↔ w.1 = x ∧ w.2 ≠ .H := by
  rw [adj_iff]
  constructor
  · intro h
    obtain ⟨⟨k, hk⟩, rfl⟩ := mem_nbrH.1 h
    exact ⟨rfl, hk⟩
  · rintro ⟨h1, h2⟩
    exact mem_nbrH.2 ⟨⟨w.2, h2⟩, Prod.ext h1.symm rfl⟩

/-- An ordinary vertex has exactly one neighbour in each neighbouring cell. -/
private lemma unique_out (Γ : DetectorGraphs d) (v : Vertex d) (hv : v.2 ≠ .H) (s : Dir d) :
    ∃! w, (graph Γ).Adj v w ∧ w.1 = v.1 + step s := by
  obtain ⟨x, k⟩ := v
  cases k with
  | H => exact absurd rfl hv
  | A i a =>
    refine ⟨(x + step s, .B (opp s) a i),
      ⟨adj_iff.2 (mem_nbrA.2 ⟨.inr (.inr (.inr s)), rfl⟩), rfl⟩, ?_⟩
    rintro w ⟨hw, hw1⟩
    obtain ⟨p, rfl⟩ := mem_nbrA.1 (adj_iff.1 hw)
    clear hw
    rcases p with _ | p | b | t <;>
      simp_all [nbA, step_eq_step, step_ne_zero]
  | B i a j =>
    by_cases hs : s = i
    · subst hs
      refine ⟨(x + step s, .A j a),
        ⟨adj_iff.2 (mem_nbrB.2 ⟨.inr (.inr (.inr (.inl ()))), rfl⟩), rfl⟩, ?_⟩
      rintro w ⟨hw, hw1⟩
      obtain ⟨p, rfl⟩ := mem_nbrB.1 (adj_iff.1 hw)
      clear hw
      rcases p with _ | b | p | _ | ⟨t, ht⟩ <;>
        simp_all [nbB, step_eq_step, step_ne_zero]
    · refine ⟨(x + step s, .B (opp i) a j),
        ⟨adj_iff.2 (mem_nbrB.2 ⟨.inr (.inr (.inr (.inr ⟨s, hs⟩))), rfl⟩), rfl⟩, ?_⟩
      rintro w ⟨hw, hw1⟩
      obtain ⟨p, rfl⟩ := mem_nbrB.1 (adj_iff.1 hw)
      clear hw
      rcases p with _ | b | p | _ | ⟨t, ht⟩ <;>
        simp_all [nbB, step_eq_step, step_ne_zero]

/-- **Row 7.** For every choice of the graphs on the detectors, the graph is connected and locally
finite with the stated degrees, the translations act on it freely by automorphisms with one orbit
for each of the `D + 1` types of vertex; every edge stays in a cell or joins neighbouring cells, the
hub is joined exactly to the other vertices of its cell, and an ordinary vertex has exactly one
neighbour in each neighbouring cell. -/
theorem row07_holds : Row07 := by
  refine ⟨fun d _ Γ => ⟨connected Γ, fun v => ?_, deg_H Γ, deg_A Γ, deg_B Γ,
    fun z v w => adj_shift Γ z v w, fun z v h => ?_, fun v => ?_, card_kind⟩,
    fun d _ Γ => ⟨fun v w h => adj_cell h, hub_adj Γ, unique_out Γ⟩⟩
  · rw [neighborSet_eq]
    obtain ⟨x, k⟩ := v
    cases k with
    | H => exact Set.finite_range _
    | A i a => exact Set.finite_range _
    | B i a j => exact Set.finite_range _
  · have := congrArg Prod.fst h
    simpa [shift] using this
  · refine ⟨v.2, ⟨v.1, by simp [shift]⟩, ?_⟩
    rintro k ⟨z, rfl⟩
    rfl

end LaplacianGrowth.PeriodicBall
