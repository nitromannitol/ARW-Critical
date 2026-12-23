import Sphere.Base

/-!
# The graph
Vertex labels are a hub and 8 groups, each with 24 detectors and 192
transmitters. On the detectors we choose a regular bipartite graph.
Each incident edge has a port. The neighbor map is injective, avoids the
center and is symmetric. The cell action is free with finitely many orbits.
-/

set_option autoImplicit false
noncomputable section
open Finset

namespace Sphere

abbrev Label := Bool × Fin 12

@[simp] lemma card_Label : Fintype.card Label = 24 := by decide

abbrev Others (a : Label) := {b : Label // b ≠ a}

@[simp] lemma card_Others (a : Label) : Fintype.card (Others a) = 23 := by
  change Fintype.card {b : Label // ¬(b = a)} = _
  rw [Fintype.card_subtype_compl (fun b => b = a),
    Fintype.card_subtype_eq, card_Label]

inductive Kind
  | H
  | A (i : I) (a : Label)
  | B (i : I) (a : Label) (j : I)
  deriving DecidableEq, Fintype

abbrev V := X × Kind
open Kind

def shift (z : X) (v : V) : V := (v.1+z,v.2)

@[simp] lemma shift_zero (v : V) : shift 0 v = v := by simp [shift]

@[simp] lemma shift_shift (x y : X) (v : V) :
    shift x (shift y v) = shift (x+y) v := by
  simp [shift, add_assoc, add_comm x y]

lemma shift_injective (x : X) : Function.Injective (shift x) := by
  rintro ⟨z,k⟩ ⟨w,l⟩
  simp [shift]

lemma free (z : X) (v : V) (h : shift z v = v) : z = 0 := by
  have h' := congrArg Prod.fst h
  simpa [shift] using h'

lemma cocompact : ∃ s : Finset V, ∀ v : V, ∃ w ∈ s, ∃ z : X, shift z w = v := by
  refine ⟨univ.image (fun k : Kind => ((0:X),k)), ?_⟩
  rintro ⟨x,k⟩
  exact ⟨(0,k), mem_image.mpr ⟨k, mem_univ _, rfl⟩, x, by simp [shift]⟩

def fan (i : I) (a : Label) (s : Fin (idx i)) : Label :=
  let c := s.castLE (by have := idx_lt i; omega : idx i ≤ 12)
  (!a.1, if a.1 then a.2 - c else a.2 + c)

@[simp] lemma fan_ne (i : I) (a : Label) (s : Fin (idx i)) : fan i a s ≠ a := by
  obtain ⟨b,j⟩ := a
  cases b <;> simp [fan]

@[simp] lemma fan_twice (i : I) (a : Label) (s : Fin (idx i)) :
    fan i (fan i a s) s = a := by
  obtain ⟨b,j⟩ := a
  cases b <;> simp [fan]

lemma fan_inj (i : I) (a : Label) : Function.Injective (fan i a) := by
  obtain ⟨b,j⟩ := a
  intro r s
  cases b <;> simp [fan]

def Port : Kind → Type
  | H => (I × Label) ⊕ (I × Label × I)
  | A i _ => Unit ⊕ (Label × I) ⊕ Fin (idx i) ⊕ I
  | B _ a _ => Unit ⊕ Label ⊕ (Others a × I) ⊕ I

instance instPort (k : Kind) : Fintype (Port k) := by
  cases k <;> unfold Port <;> infer_instance

def peer (i : I) (a : Label) (j s : I) : Kind :=
  if s = i then A j a else B (opp i) a j

def endpt : (k : Kind) → Port k → V
  | H, .inl (i,a) => (0,A i a)
  | H, .inr (i,a,j) => (0,B i a j)
  | A _ _, .inl _ => (0,H)
  | A i _, .inr (.inl (b,j)) => (0,B i b j)
  | A i a, .inr (.inr (.inl s)) => (0,A i (fan i a s))
  | A i a, .inr (.inr (.inr s)) => (-dir s,B s a i)
  | B _ _ _, .inl _ => (0,H)
  | B i _ _, .inr (.inl b) => (0,A i b)
  | B i _ _, .inr (.inr (.inl (b,l))) => (0,B i b.val l)
  | B i a j, .inr (.inr (.inr s)) => (dir s,peer i a j s)

def nbr (v : V) (p : Port v.2) : V := shift v.1 (endpt v.2 p)
def Adj (v w : V) := ∃ p : Port v.2, nbr v p = w
def degree (v : V) : ℤ := Fintype.card (Port v.2)
def traceSum (u : V → ℤ) (v : V) : ℤ := ∑ p : Port v.2, u (nbr v p)
def graphLap (u : V → ℤ) (v : V) := traceSum u v - degree v * u v

@[simp] lemma deg_H (x : X) : degree (x,H) = 1728 := by
  change (Fintype.card ((I × Label) ⊕ (I × Label × I)) : ℤ) = _
  simp

@[simp] lemma deg_A (x : X) (i : I) (a : Label) :
    degree (x,A i a) = 201 + (idx i : ℤ) := by
  change (Fintype.card (Unit ⊕ (Label × I) ⊕ Fin (idx i) ⊕ I) : ℤ) = _
  simp
  ring

@[simp] lemma deg_B (x : X) (i : I) (a : Label) (j : I) :
    degree (x,B i a j) = 217 := by
  change (Fintype.card (Unit ⊕ Label ⊕ (Others a × I) ⊕ I) : ℤ) = _
  simp

lemma deg_pos (v : V) : 0 < degree v := by
  obtain ⟨x,_|⟨i,a⟩|⟨i,a,j⟩⟩ := v <;> simp
  omega

private lemma no_loop (k : Kind) (p : Port k) : endpt k p ≠ (0,k) := by
  cases k with
  | H => rcases p with ⟨i,a⟩ | ⟨i,a,j⟩ <;> simp [endpt]
  | A i a => rcases p with _ | ⟨b,j⟩ | s | s <;> simp [endpt]
  | B i a j =>
    rcases p with _ | b | ⟨b,l⟩ | s <;> simp [endpt]
    exact fun h => (b.property h).elim

@[simp] lemma irreflexive (v : V) : ¬Adj v v := by
  rintro ⟨p,h⟩
  exact no_loop v.2 p (shift_injective v.1 (by simpa [nbr,shift] using h))

private lemma endpt_inj (k : Kind) : Function.Injective (endpt k) := by
  cases k with
  | H =>
    rintro (⟨i,a⟩|⟨i,a,j⟩) (⟨l,b⟩|⟨l,b,s⟩) <;> simp [Port,endpt]
  | A i a =>
    rintro (_|⟨b,j⟩|p|s) (_|⟨c,l⟩|q|r) <;>
      simp [Port, endpt, (fan_inj i a).eq_iff, dir_inj.eq_iff]
  | B i a j =>
    rintro (_|b|⟨b,l⟩|s) (_|c|⟨c,k⟩|r) <;>
      simp [Port, endpt, dir_inj.eq_iff, Ne.symm (dir_ne_zero _), Subtype.ext_iff]
    exact fun h _ => h

lemma nbr_inj (v : V) : Function.Injective (nbr v) :=
  (shift_injective v.1).comp (endpt_inj v.2)

lemma locally_finite (v : V) : {w | Adj v w}.Finite := Set.finite_range (nbr v)

lemma periodic (v w : V) (z : X) : Adj (shift z v) (shift z w) ↔ Adj v w := by
  have e (p : Port v.2) : nbr (shift z v) p = shift z (nbr v p) := by
    simp only [nbr, shift_shift]
    change shift (v.1+z) _ = _
    rw [add_comm]
    rfl
  constructor
  · rintro ⟨p,h⟩
    rw [e] at h
    exact ⟨p,shift_injective _ h⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p, e p⟩

lemma HA (x : X) (i : I) (a : Label) : Adj (x,H) (x,A i a) :=
  ⟨.inl (i,a), by simp [nbr, shift, endpt]⟩

lemma HB (x : X) (i : I) (a : Label) (j : I) : Adj (x,H) (x,B i a j) :=
  ⟨.inr (i,a,j), by simp [nbr, shift, endpt]⟩

lemma AH (x : X) (i : I) (a : Label) : Adj (x,A i a) (x,H) :=
  ⟨.inl (), by simp [nbr, shift, endpt]⟩

lemma BH (x : X) (i : I) (a : Label) (j : I) : Adj (x,B i a j) (x,H) :=
  ⟨.inl (), by simp [nbr, shift, endpt]⟩

lemma AB (x : X) (i : I) (a b : Label) (j : I) : Adj (x,A i a) (x,B i b j) :=
  ⟨.inr (.inl (b,j)), by simp [nbr, shift, endpt]⟩

lemma BA (x : X) (i : I) (a b : Label) (j : I) : Adj (x,B i b j) (x,A i a) :=
  ⟨.inr (.inl a), by simp [nbr, shift, endpt]⟩

lemma jump (x : X) (i : I) (a : Label) (j : I) :
    Adj (x,B i a j) (x + dir i,A j a) :=
  ⟨.inr (.inr (.inr i)), by simp [nbr, shift, endpt, peer, add_comm]⟩

lemma reverse (v w : V) (h : Adj v w) : Adj w v := by
  obtain ⟨x,k⟩ := v
  obtain ⟨p,rfl⟩ := h
  cases k with
  | H =>
    rcases p with ⟨i,a⟩|⟨i,a,j⟩ <;> simp only [nbr,shift,endpt,zero_add]
    · exact AH _ _ _
    · exact BH _ _ _ _
  | A i a =>
    rcases p with _|⟨b,j⟩|s|s <;> simp only [nbr,shift,endpt,zero_add]
    · exact HA _ _ _
    · exact BA _ _ _ _ _
    · exact ⟨.inr (.inr (.inl s)), by simp [nbr, shift, endpt]⟩
    · simpa [add_comm] using jump (-dir s+x) s a i
  | B i a j =>
    rcases p with _|b|⟨b,l⟩|s <;> simp only [nbr,shift,endpt,zero_add]
    · exact HB _ _ _ _
    · exact AB _ _ _ _ _
    · exact ⟨.inr (.inr (.inl (⟨a,Ne.symm b.property⟩,j))), by simp [nbr,shift,endpt]⟩
    · by_cases e : s = i
      · subst s
        simp only [peer, if_true]
        exact ⟨.inr (.inr (.inr i)), by simp [nbr,shift,endpt]⟩
      · have eo : opp s ≠ opp i := by
          intro he
          exact e (by simpa using congrArg opp he)
        simp only [peer, if_neg e]
        exact ⟨.inr (.inr (.inr (opp s))), by simp [nbr,shift,endpt,peer,eo]⟩

abbrev Walk := Relation.ReflTransGen Adj

lemma hub_walk (x y : X) : Walk (x,H) (y,H) := by
  let a : Label := (true,0)
  suffices h : Walk (x,H) (x+(y-x),H) by simpa using h
  generalize y-x = z
  induction z using tax_ind with
  | base =>
    rw [add_zero]
  | step z i ih =>
    rw [← add_assoc]
    exact ((ih.tail (HB _ i a i)).tail (jump _ _ _ _)).tail (AH _ _ _)

theorem connected (v w : V) : Walk v w := by
  obtain ⟨x,k⟩ := v
  obtain ⟨y,l⟩ := w
  have a : Walk (x,k) (x,H) := by
    cases k with
    | H => exact .refl
    | A _ _ => exact .single (AH _ _ _)
    | B _ _ _ => exact .single (BH _ _ _ _)
  have b : Walk (y,H) (y,l) := by
    cases l with
    | H => exact .refl
    | A _ _ => exact .single (HA _ _ _)
    | B _ _ _ => exact .single (HB _ _ _ _)
  exact (a.trans (hub_walk x y)).trans b

end Sphere
