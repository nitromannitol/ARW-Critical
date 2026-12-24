/-
The overlap of two paths built from segments, edge by edge. Sites are split into the first `b`
coordinates and the counts of the last `k` axes. The sum of these counts is the number of the
segment, so a step of the second path can follow the first one only in the segment with the same
number and only if the counts agree.
-/
import Threshold.Pieces

open ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace Overlap

/-! ## Edges -/

section Edges

variable {d : ℕ}

/-- The directed edges of the path with steps `l` which starts at `p`. -/
def edgesFrom (p : Site d) : List (Fin d × Bool) → List (Site d × (Fin d × Bool))
  | [] => []
  | a :: l => (p, a) :: edgesFrom (nbr p a) l

lemma edgesFrom_append (p : Site d) (l l' : List (Fin d × Bool)) :
    edgesFrom p (l ++ l') = edgesFrom p l ++ edgesFrom (l.foldl nbr p) l' := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp [edgesFrom, ih]

lemma edgesFrom_eq (p : Site d) (l : List (Fin d × Bool)) :
    edgesFrom p l = (List.range l.length).filterMap
      fun i => (l[i]?).map fun a => ((l.take i).foldl nbr p, a) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map,
      List.filterMap_cons_some (b := (p, a)) (by simp), List.filterMap_map, edgesFrom, ih]
    congr 1

lemma edgesOf_eq (l : List (Fin d × Bool)) : edgesOf l = edgesFrom 0 l :=
  (edgesFrom_eq 0 l).symm

lemma nbr_add (x y : Site d) (a : Fin d × Bool) : nbr (x + y) a = x + nbr y a := by
  unfold nbr
  funext i
  by_cases h : i = a.1
  · subst h
    simp [add_assoc]
  · simp [h]

lemma foldl_add (x y : Site d) (l : List (Fin d × Bool)) :
    l.foldl nbr (x + y) = x + l.foldl nbr y := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, List.foldl_cons, nbr_add, ih]

lemma edgesFrom_add (x y : Site d) (l : List (Fin d × Bool)) :
    edgesFrom (x + y) l = (edgesFrom y l).map fun e => (x + e.1, e.2) := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih => rw [edgesFrom, edgesFrom, List.map_cons, nbr_add, ih]

lemma mem_edgesFrom_add (x y : Site d) (l : List (Fin d × Bool)) (a : Fin d × Bool) :
    (x + y, a) ∈ edgesFrom x l ↔ (y, a) ∈ edgesFrom 0 l := by
  have h := edgesFrom_add x 0 l
  rw [add_zero] at h
  rw [h, List.mem_map]
  constructor
  · rintro ⟨e, he, h1⟩
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    have : e = (y, a) := Prod.ext (add_left_cancel h2) h3
    rwa [this] at he
  · exact fun he => ⟨_, he, rfl⟩

/-- The factor of an edge: `1 + c` on the edges in `E`. -/
noncomputable def fac {α : Type*} (c : ℝ) (E : List α) (e : α) : ℝ :=
  open Classical in if e ∈ E then 1 + c else 1

lemma fac_congr {α β : Type*} (c : ℝ) {E : List α} {F : List β} {a : α} {a' : β}
    (h : a ∈ E ↔ a' ∈ F) : fac c E a = fac c F a' := by
  classical
  unfold fac
  exact if_congr h rfl rfl

lemma fac_eq {α : Type*} (c : ℝ) {E : List α} {a : α} {P : Prop} [Decidable P] (h : a ∈ E ↔ P) :
    fac c E a = if P then 1 + c else 1 := by
  classical
  unfold fac
  exact if_congr h rfl rfl

end Edges

/-! ## Split coordinates -/

section Split

variable {b k : ℕ}

/-- A step among the first `b` coordinates. -/
def emb (k : ℕ) (p : Fin b × Bool) : Fin (b + k) × Bool := (Fin.castAdd k p.1, p.2)

lemma castAdd_ne (i : Fin b) (j : Fin k) : Fin.castAdd k i ≠ Fin.natAdd b j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

lemma append_eq_iff (B B' : Site b) (K K' : Fin k → ℤ) :
    Fin.append B K = Fin.append B' K' ↔ B = B' ∧ K = K' := by
  refine ⟨fun h => ⟨funext fun i => ?_, funext fun j => ?_⟩, fun h => by rw [h.1, h.2]⟩
  · have := congrFun h (Fin.castAdd k i)
    rwa [Fin.append_left, Fin.append_left] at this
  · have := congrFun h (Fin.natAdd b j)
    rwa [Fin.append_right, Fin.append_right] at this

lemma nbr_emb (B : Site b) (K : Fin k → ℤ) (p : Fin b × Bool) :
    nbr (Fin.append B K : Site (b + k)) (emb k p) = Fin.append (nbr B p) K := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    by_cases h : i = p.1
    · subst h
      simp [nbr, emb]
      rfl
    · simp [nbr, emb, h]
  | right j =>
    have h : Fin.natAdd b j ≠ Fin.castAdd k p.1 := (castAdd_ne _ _).symm
    simp [nbr, emb, h]

lemma nbr_axis (B : Site b) (K : Fin k → ℤ) (t : Fin k) :
    nbr (Fin.append B K : Site (b + k)) (Fin.natAdd b t, true)
      = Fin.append B (K + Pi.single t 1) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    have h : Fin.castAdd k i ≠ Fin.natAdd b t := castAdd_ne _ _
    simp [nbr, h]
  | right j =>
    by_cases h : j = t
    · subst h
      simp [nbr]
    · simp [nbr, h]

lemma foldl_emb (B : Site b) (K : Fin k → ℤ) (l : List (Fin b × Bool)) :
    (l.map (emb k)).foldl nbr (Fin.append B K : Site (b + k))
      = Fin.append (l.foldl nbr B) K := by
  induction l generalizing B with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, nbr_emb, ih]

lemma edgesFrom_emb (B : Site b) (K : Fin k → ℤ) (l : List (Fin b × Bool)) :
    edgesFrom (Fin.append B K : Site (b + k)) (l.map (emb k))
      = (edgesFrom B l).map fun e => (Fin.append e.1 K, emb k e.2) := by
  induction l generalizing B with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, edgesFrom, edgesFrom, List.map_cons, nbr_emb, ih]

/-! ## One segment -/

/-- The steps of a segment with the walk `v` and the final axis `t`. -/
def letters (v : List (Fin b × Bool)) (t : Fin k) : List (Fin (b + k) × Bool) :=
  v.map (emb k) ++ [(Fin.natAdd b t, true)]

lemma foldl_letters (B : Site b) (K : Fin k → ℤ) (v : List (Fin b × Bool)) (t : Fin k) :
    (letters v t).foldl nbr (Fin.append B K : Site (b + k))
      = Fin.append (v.foldl nbr B) (K + Pi.single t 1) := by
  rw [letters, List.foldl_append, foldl_emb, List.foldl_cons, List.foldl_nil, nbr_axis]

lemma edgesFrom_letters (B : Site b) (K : Fin k → ℤ) (v : List (Fin b × Bool)) (t : Fin k) :
    edgesFrom (Fin.append B K : Site (b + k)) (letters v t)
      = (edgesFrom B v).map (fun e => (Fin.append e.1 K, emb k e.2))
        ++ [(Fin.append (v.foldl nbr B) K, (Fin.natAdd b t, true))] := by
  rw [letters, edgesFrom_append, edgesFrom_emb, foldl_emb]
  rfl

/-- The sum of the counts of the last `k` axes. -/
def ksum (z : Site (b + k)) : ℤ := ∑ j, z (Fin.natAdd b j)

lemma ksum_append (B : Site b) (K : Fin k → ℤ) :
    ksum (Fin.append B K : Site (b + k)) = ∑ j, K j := by
  simp [ksum]

lemma ksum_of_mem_letters (B : Site b) (K : Fin k → ℤ) (v : List (Fin b × Bool)) (t : Fin k)
    {e : Site (b + k) × (Fin (b + k) × Bool)}
    (he : e ∈ edgesFrom (Fin.append B K : Site (b + k)) (letters v t)) :
    ksum e.1 = ∑ j, K j ∧ ∃ z, e.1 = Fin.append z K := by
  rw [edgesFrom_letters, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨e', -, rfl⟩ | rfl
  · exact ⟨ksum_append _ _, _, rfl⟩
  · exact ⟨ksum_append _ _, _, rfl⟩

lemma sum_add_single (K : Fin k → ℤ) (t : Fin k) :
    ∑ j, (K + Pi.single t 1 : Fin k → ℤ) j = ∑ j, K j + 1 := by
  simp [Finset.sum_add_distrib]

end Split

end Overlap

end ArwThreshold
