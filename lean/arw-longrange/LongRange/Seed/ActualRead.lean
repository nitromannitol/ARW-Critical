/-
The marks of the tree, read from independent variables as the exploration visits the vertices
(line 93 of the text).
-/
import LongRange.Seed.ActualPath
import LongRange.Forest.AdaptReadPiece

set_option autoImplicit false

open ArwMonotonicity ArwDensity
open ArwLongrange.Forest

namespace ArwLongrange.StageB.Actual

variable {d : ℕ}

/-- The places of the independent variables: one for each site, and one for each bit and each
direction at each site. -/
abbrev Place (d : ℕ) := Site d ⊕ (Site d × (ℕ ⊕ ℕ))

/-- A vertex of the tree and which of its three marks. -/
abbrev Addr := List (Fin 2) × Fin 3

def aOf (ξ : Place d → Mark d) (x : Site d) : Bool := (ξ (.inl x)).1

def bOf (ξ : Place d → Mark d) (x : Site d) (n : ℕ) : Bool := (ξ (.inr (x, .inl n))).2.1

def eOf (ξ : Place d → Mark d) (x : Site d) (j i : ℕ) : Site d := (ξ (.inr (x, .inr (j + i)))).2.2

def run (a : Site d → Bool) (b : Site d → ℕ → Bool) (e : Site d → ℕ → ℕ → Site d) (m : ℕ) :
    State d :=
  (vstep a b e)^[m] start

lemma run_succ (a : Site d → Bool) (b : Site d → ℕ → Bool) (e : Site d → ℕ → ℕ → Site d) (m : ℕ) :
    run a b e (m + 1) = vstep a b e (run a b e m) :=
  Function.iterate_succ_apply' ..

lemma vstep_congr {o o' : Site d → Bool} {b b' : Site d → ℕ → Bool}
    {e e' : Site d → ℕ → ℕ → Site d} (S : State d)
    (h : ∀ w x rest, S.1.2 = (w, x) :: rest → oldBit o S w x = oldBit o' S w x ∧
      b x (idx o S w x) = b' x (idx o S w x) ∧
      ∀ i < 1 + (oldBit o S w x).toNat - (b x (idx o S w x)).toNat,
        e x (idx o S w x - (oldBit o S w x).toNat) i
          = e' x (idx o S w x - (oldBit o S w x).toNat) i) :
    vstep o b e S = vstep o' b' e' S := by
  obtain ⟨⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩, n⟩ := S
  · rfl
  obtain ⟨h1, h2, h3⟩ := h w x rest rfl
  have hi : idx o' ((done, (w, x) :: rest), n) w x = idx o ((done, (w, x) :: rest), n) w x := by
    simp only [idx, h1]
  simp only [vstep, hi, ← h1, ← h2, kids]
  congr 3
  refine List.map_congr_left fun i hi => ?_
  rw [h3 i (List.mem_range.1 hi)]

/-! ## Where to read -/

/-- The state after `k` visits, from the values read: four for each visit. -/
def recon (v : ℕ → Mark d) : ℕ → State d
  | 0 => start
  | k + 1 => vstep (fun _ => (v (4 * k)).1) (fun _ _ => (v (4 * k + 1)).2.1)
      (fun _ _ i => (v (4 * k + 2 + i)).2.2) (recon v k)

lemma recon_congr (v v' : ℕ → Mark d) (m : ℕ) (h : ∀ i < 4 * m, v i = v' i) :
    recon v m = recon v' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [recon, recon, ih fun i hi => h i (by omega)]
    refine vstep_congr _ fun w x rest _ => ⟨?_, ?_, fun i hi => ?_⟩
    · simp only [oldBit, h (4 * m) (by omega)]
    · simp only [h (4 * m + 1) (by omega)]
    · have := Bool.toNat_le (oldBit (fun _ => (v (4 * m)).1) (recon v' m) w x)
      simp only [h (4 * m + 2 + i) (by omega)]

/-- The place and the address of read `j` of the visit which comes next. -/
def slot (S : State d) (o new : Bool) (j : ℕ) : Option (Place d × Addr) :=
  S.1.2.head?.bind fun c =>
    let old := oldBit (fun _ => o) S c.1 c.2
    let k := idx (fun _ => o) S c.1 c.2
    if j = 0 then (if found S c.2 = none ∧ c.1 ≠ [] then some (.inl c.2, (c.1, 0)) else none)
    else if j = 1 then some (.inr (c.2, .inl k), (c.1, 1))
    else if j - 2 < 1 + old.toNat - new.toNat then
      some (.inr (c.2, .inr (k - old.toNat + (j - 2))), (c.1 ++ [Fin.ofNat 2 (j - 2)], 2))
    else none

def plan (n : ℕ) (v : Fin n → Mark d) : Option (Place d × Addr) :=
  let u : ℕ → Mark d := fun i => if h : i < n then v ⟨i, h⟩ else default
  slot (recon u (n / 4)) (u (4 * (n / 4))).1 (u (4 * (n / 4) + 1)).2.1 (n % 4)

lemma slot_congr (S : State d) {o o' new new' : Bool} {j : ℕ} (h1 : j ≠ 0 → o = o')
    (h2 : 1 < j → new = new') : slot S o new j = slot S o' new' j := by
  by_cases h0 : j = 0
  · subst h0; rfl
  obtain rfl := h1 h0
  by_cases h3 : j = 1
  · subst h3; rfl
  rw [h2 (by omega)]

lemma plan_eq (v : ℕ → Mark d) (n : ℕ) : plan n (fun i : Fin n => v i.val)
    = slot (recon v (n / 4)) (v (4 * (n / 4))).1 (v (4 * (n / 4) + 1)).2.1 (n % 4) := by
  unfold plan
  dsimp only
  have hu : ∀ i < n, (if _ : i < n then v i else default) = v i := fun i hi => dite_eq_left hi
  rw [recon_congr _ v (n / 4) fun i hi => hu i (by omega)]
  refine slot_congr _ (fun h => ?_) fun h => ?_
  · rw [hu _ (by omega)]
  · rw [hu _ (by omega)]

end ArwLongrange.StageB.Actual
