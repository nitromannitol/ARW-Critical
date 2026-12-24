import PeriodicBall.Statements

/-!
Small tests of the definitions of `Statements.lean` for `d = 2`. They are not part of what is
signed. The example `exampleGraph 2` of the detector graphs is checked to be regular, and the degrees
are computed from `Edge` for it: the neighbours of a vertex of the cell `0` are listed
in the finite set of the cells `0, ±e_j`, so a wrong edge changes a number below.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

example : Fintype.card (Kind 2) = 241 := by decide +kernel

example : bigD 2 = 240 ∧ bigK 2 = 52 := by decide

example (i : Dir 2) : step (opp i) = -step i := by
  obtain ⟨j, s⟩ := i
  cases s <;> simp [step, opp, Pi.single_neg]

instance (d : ℕ) (i : Dir d) : DecidableRel (exampleGraph d i).Adj := fun _ _ =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj _ _ _).symm

/-- The example of lines 243-245 is `i`-regular for `d = 2`. -/
def exampleTwo : DetectorGraphs 2 where
  G := exampleGraph 2
  regular i a := by
    have h : (exampleGraph 2 i).neighborSet a =
        ↑(Finset.univ.filter fun b => (exampleGraph 2 i).Adj a b) := by
      ext b; simp
    rw [h, Set.ncard_coe_finset]
    clear h
    revert i a
    decide +kernel

instance (i : Dir 2) : DecidableRel (exampleTwo.G i).Adj :=
  inferInstanceAs (DecidableRel (exampleGraph 2 i).Adj)

variable (Γ : DetectorGraphs 2) [∀ i, DecidableRel (Γ.G i).Adj]

/-- `Edge` as a decidable test. -/
def edgeTest (v w : Vertex 2) : Bool :=
  match v.2, w.2 with
  | .H, k => decide (v.1 = w.1 ∧ k ≠ .H)
  | .A i _, .B i' _ _ => decide (v.1 = w.1 ∧ i = i')
  | .A i p, .A i' q => decide (v.1 = w.1 ∧ i = i' ∧ (Γ.G i).Adj p q)
  | .B i a _, .B i' a' j' => decide ((v.1 = w.1 ∧ i = i' ∧ a ≠ a') ∨
      (∃ s : Dir 2, s ≠ i ∧ w.1 = v.1 + step s ∧ i' = opp i ∧ a' = a ∧ v.2 = .B i a j'))
  | .B i a j, .A j' a' => decide (w.1 = v.1 + step i ∧ j' = j ∧ a' = a)
  | _, .H => false

theorem edgeTest_iff (v w : Vertex 2) : edgeTest Γ v w = true ↔ Edge Γ v w := by
  constructor
  · obtain ⟨x, k⟩ := v
    obtain ⟨y, l⟩ := w
    cases k <;> cases l <;>
      simp only [edgeTest, decide_eq_true_eq, Bool.false_eq_true, false_implies]
    case H.H => rintro ⟨_, h⟩; exact absurd rfl h
    case H.A => rintro ⟨rfl, h⟩; exact .hub _ _ h
    case H.B => rintro ⟨rfl, h⟩; exact .hub _ _ h
    case A.A => rintro ⟨rfl, rfl, h⟩; exact .detectors _ _ _ _ h
    case A.B => rintro ⟨rfl, rfl⟩; exact .detectorTransmitter _ _ _ _ _
    case B.A => rintro ⟨rfl, rfl, rfl⟩; exact .toDetector _ _ _ _
    case B.B i a j i' a' j' =>
      rintro (⟨rfl, rfl, h⟩ | ⟨s, hs, rfl, rfl, rfl, h⟩)
      · exact .transmitters _ _ _ _ _ _ h
      · cases h; exact .across _ _ _ _ s hs
  · intro h
    cases h with
    | hub x k hk => cases k <;> simp_all [edgeTest]
    | detectorTransmitter => simp [edgeTest]
    | detectors x i a b h => simpa [edgeTest] using h
    | transmitters x i a a' j j' h => simp [edgeTest, h]
    | toDetector => simp [edgeTest]
    | across x i a j s h =>
      simp only [edgeTest, decide_eq_true_eq]
      refine Or.inr ⟨s, h, ?_⟩
      simp

/-- The cells next to `0`. -/
def nearCells : Finset (Cell 2) :=
  insert 0 (Finset.univ.image fun i : Dir 2 => step i)

/-- The list of the neighbours of a vertex of the cell `0`. -/
def nbrs (k : Kind 2) : Finset (Vertex 2) :=
  (nearCells ×ˢ Finset.univ).filter fun w =>
    (0, k) ≠ w ∧ (edgeTest Γ (0, k) w = true ∨ edgeTest Γ w (0, k) = true)

theorem mem_nearCells_step (i : Dir 2) : step i ∈ nearCells :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem deg_eq_card (k : Kind 2) : deg Γ ((0 : Cell 2), k) = (nbrs Γ k).card := by
  have neg : ∀ i : Dir 2, -step i = step (opp i) := fun ⟨j, s⟩ => by
    cases s <;> simp [step, opp, Pi.single_neg]
  have near : ∀ (l : Kind 2) (w : Vertex 2),
      Edge Γ (0, l) w ∨ Edge Γ w (0, l) → w.1 ∈ nearCells := by
    intro l w h
    have h0 : (0 : Cell 2) ∈ nearCells := Finset.mem_insert_self _ _
    rcases h with h | h
    · cases h <;> first
        | exact h0
        | (rw [zero_add]; exact mem_nearCells_step _)
    · generalize hv : ((0 : Cell 2), l) = v at h
      cases h <;> simp only [Prod.mk.injEq] at hv <;> first
        | (rw [← hv.1]; exact h0)
        | (rw [eq_neg_of_add_eq_zero_left hv.1.symm, neg]; exact mem_nearCells_step _)
  have : (graph Γ).neighborSet (0, k) = ↑(nbrs Γ k) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, graph, SimpleGraph.fromRel_adj, nbrs,
      Finset.coe_filter, Finset.mem_product, Finset.mem_univ, and_true, Set.mem_setOf_eq,
      edgeTest_iff]
    exact ⟨fun h => ⟨near k w h.2, h⟩, fun h => h.2⟩
  rw [deg, this, Set.ncard_coe_finset]

example : deg exampleTwo ((0 : Cell 2), Kind.H) = 240 := by
  rw [deg_eq_card]; decide +kernel

example : deg exampleTwo ((0 : Cell 2), Kind.A (0, false) (false, 0)) = 53 := by
  rw [deg_eq_card]; decide +kernel

example : deg exampleTwo ((0 : Cell 2), Kind.A (1, true) (false, 4)) = 56 := by
  rw [deg_eq_card]; decide +kernel

example : deg exampleTwo ((0 : Cell 2), Kind.A (1, true) (true, 0)) = 56 := by
  rw [deg_eq_card]; decide +kernel

example : deg exampleTwo ((0 : Cell 2), Kind.B (0, false) (false, 0) (1, false)) = 61 := by
  rw [deg_eq_card]; decide +kernel

example : deg exampleTwo ((0 : Cell 2), Kind.B (1, true) (true, 5) (1, true)) = 61 := by
  rw [deg_eq_card]; decide +kernel

#print axioms deg_eq_card

/-- S4 at `N = 0`: `R = 0`, so for `C ≥ 0` the inner condition holds for no cell. -/
example (d : ℕ) (hd : 2 ≤ d) (C : ℝ) (hC : 0 ≤ C) (x : Cell d) :
    let R : ℝ := (((0 : ℕ) : ℝ) / ((bigD d * bigK d : ℕ) * unitBallVolume d)) ^ (1 / (d : ℝ))
    ¬ ‖cellPoint x‖ < R - C * Real.log (2 + R) := by
  intro R h
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he : (1 / (d : ℝ)) ≠ 0 := (one_div_pos.2 hd').ne'
  have hR : R = 0 := by simp only [R, Nat.cast_zero, zero_div, Real.zero_rpow he]
  rw [hR] at h
  have h1 : 0 ≤ C * Real.log (2 + 0) := mul_nonneg hC (Real.log_nonneg (by norm_num))
  have h2 := norm_nonneg (cellPoint x)
  linarith

end LaplacianGrowth.PeriodicBall
