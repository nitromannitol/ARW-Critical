/-
The visits below the first new depth split into one tree for each child of the root
(l.105 and l.146).
-/
import LongRange.Seed.LinkStateCommute

open ArwLongrange.TreeVisits

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {s r p z a : ℝ}

/-! ### Lists of vertices -/

/-- The vertices of the depths `h, …, h + n - 1`. -/
def linkBelow (h n : ℕ) : List ℕ := List.range' (2 ^ h) (2 ^ (h + n) - 2 ^ h)

/-- The vertices of the depths `h + 1, …, h + n`. -/
def linkDeeper (h n : ℕ) : List ℕ := List.range' (2 ^ (h + 1)) (2 ^ (h + n + 1) - 2 ^ (h + 1))

lemma mem_linkBelow {n m : ℕ} (hm : m ∈ linkBelow h n) : 2 ^ h ≤ m := by
  rw [linkBelow, List.mem_range'_1] at hm
  exact hm.1

lemma linkBelow_succ (n : ℕ) :
    linkBelow h (n + 1) = linkBelow h n ++ List.range' (2 ^ (h + n)) (2 ^ (h + n)) := by
  have h1 : 2 ^ h ≤ 2 ^ (h + n) := Nat.pow_le_pow_right (by omega) (by omega)
  have e := List.range'_append_1 (s := 2 ^ h) (m := 2 ^ (h + n) - 2 ^ h) (n := 2 ^ (h + n))
  rw [Nat.add_sub_cancel' h1] at e
  rw [linkBelow, linkBelow, e, ← add_assoc, pow_succ]
  congr 1
  omega

/-- A branch at the root, below the first new depth. -/
lemma link_mem_branch {v n m : ℕ} (hv : 2 ≤ v) (hm : m ∈ (linkBelow h n).map (sub v)) :
    2 ^ (h + 1) ≤ m ∧ Under v m := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
  have hi' := mem_linkBelow hi
  have hi1 : 1 ≤ i := Nat.one_le_two_pow.trans hi'
  refine ⟨?_, (under_iff (by omega)).2 ⟨i, hi1, rfl⟩⟩
  refine le_trans ?_ (mul_le_sub (by omega) hi1)
  rw [pow_succ']
  exact Nat.mul_le_mul hv (Nat.pow_le_pow_right (by omega) ((Nat.le_log2 (by omega)).2 hi'))

lemma link_split (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) (n : ℕ)
    {g : (ℕ → TCell G) → ℝ} (hg : IsBdd g) :
    visitsW (lastBitBack h) P s r p (linkDeeper h n) g
      = visitsW (lastBitBack h) P s r p ((linkBelow h n).map (sub 2))
          (visitsW (lastBitBack h) P s r p ((linkBelow h n).map (sub 3)) g) := by
  induction n generalizing g with
  | zero => simp [linkDeeper, linkBelow, visitsW]
  | succ n ih =>
    have hd : linkDeeper h (n + 1)
        = linkDeeper h n ++ List.range' (2 ^ (h + n + 1)) (2 ^ (h + n + 1)) := by
      have e := linkBelow_succ (h := h + 1) n
      rwa [show h + 1 + n = h + n + 1 by omega, linkBelow, linkBelow, show h + 1 + (n + 1) = h + (n + 1) + 1
        by omega, show h + 1 + n = h + n + 1 by omega] at e
    set L := List.range' (2 ^ (h + n)) (2 ^ (h + n)) with hL
    have hL' : ∀ i ∈ L, 2 ^ h ≤ i := fun i hi => by
      rw [hL, List.mem_range'_1] at hi
      exact (Nat.pow_le_pow_right (by omega) (by omega)).trans hi.1
    have e : List.range' (2 ^ (h + n + 1)) (2 ^ (h + n + 1)) = L.map (sub 2) ++ L.map (sub 3) := by
      rw [hL, map_sub_range' (by omega), map_sub_range' (by omega), pow_succ',
        show 3 * 2 ^ (h + n) = 2 * 2 ^ (h + n) + 2 ^ (h + n) by ring, List.range'_append_1, two_mul]
    have mem : ∀ v, 2 ≤ v → ∀ m ∈ L.map (sub v), 2 ^ (h + 1) ≤ m ∧ Under v m := by
      intro v hv m hm
      refine link_mem_branch (n := n + 1) hv ?_
      rw [linkBelow_succ, List.map_append]
      exact List.mem_append_right _ hm
    rw [hd, e, visitsW_append, visitsW_append,
      ih (isBdd_visitsW hP0 hP (isBdd_visitsW hP0 hP hg _) _),
      visitsW_comm hP0 hP (v := 3) (w := 2) (by decide) (by decide) (by omega) _ _
        (fun m hm => link_mem_branch (by omega) hm) (mem 2 le_rfl) (isBdd_visitsW hP0 hP hg _),
      linkBelow_succ, ← hL, List.map_append, List.map_append, visitsW_append, visitsW_append]

/-! ### One branch and two branches -/

lemma link_not_under {u : ℕ} (h2 : Under 2 u) (h3 : Under 3 u) : False := by
  have e2 : Nat.log2 2 = 1 := by decide
  have e3 : Nat.log2 3 = 1 := by decide
  unfold Under at h2 h3
  rw [e2] at h2
  rw [e3] at h3
  omega

omit [DecidableEq G] in
/-- Visits in one branch do not change the other. -/
lemma link_subtree_off {v w n : ℕ} (hv : 2 ≤ v) (hw : 2 ≤ w)
    (hvw : ∀ u, Under v u → Under w u → False) (hv1 : Under v v) {T t : ℕ → TCell G}
    (e : ∀ i ∉ (linkBelow h n).map (sub w), T i = t i) : subtree v T = subtree v t := by
  have e' : ∀ u, Under v u → T u = t u := fun u hu =>
    e u fun hc => hvw u hu (link_mem_branch hw hc).2
  funext i
  unfold subtree
  split_ifs with hi0 hi1
  · rfl
  · rw [e' v hv1]
  · exact e' _ ((under_iff (by omega)).2 ⟨i, by omega, rfl⟩)

lemma link_one_branch (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) (h1 : 1 ≤ h) (n : ℕ)
    {φ : (ℕ → TCell G) → ℝ} (hφ : IsBdd φ) (t : ℕ → TCell G) (ht : Present t 2) :
    visitsW (lastBitBack h) P s r p (linkDeeper h n) (fun T => φ (subtree 2 T)) t
      = visitsW (lastBitBack h) P s r p (linkBelow h n) φ (subtree 2 t) := by
  obtain ⟨B, hB⟩ := hφ
  have e : visitsW (lastBitBack h) P s r p ((linkBelow h n).map (sub 3)) (fun T => φ (subtree 2 T))
      = fun T => φ (subtree 2 T) := by
    funext u
    refine visitsW_of_const hP _ u _ fun T e => congrArg φ
      (link_subtree_off (by omega) (by omega) (fun _ => link_not_under) (by decide) e)
  rw [link_split hP0 hP n (g := fun T => φ (subtree 2 T)) ⟨B, fun _ => hB _⟩, e]
  exact visitsW_sub_deep (by omega) φ _ (fun m hm => mem_linkBelow hm) h1 t ht

lemma link_two_branches (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) (h1 : 1 ≤ h) (n : ℕ)
    {φ ψ : (ℕ → TCell G) → ℝ} (hφ : IsBdd φ) (hψ : IsBdd ψ) (t : ℕ → TCell G) (h2 : Present t 2)
    (h3 : Present t 3) :
    visitsW (lastBitBack h) P s r p (linkDeeper h n) (fun T => φ (subtree 2 T) * ψ (subtree 3 T)) t
      = visitsW (lastBitBack h) P s r p (linkBelow h n) φ (subtree 2 t)
        * visitsW (lastBitBack h) P s r p (linkBelow h n) ψ (subtree 3 t) := by
  have hg : IsBdd fun T : ℕ → TCell G => φ (subtree 2 T) * ψ (subtree 3 T) := by
    obtain ⟨B, hB⟩ := hφ
    obtain ⟨C, hC⟩ := hψ
    refine ⟨B * C, fun T => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hB _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hB (subtree 2 T)))
  set K := visitsW (lastBitBack h) P s r p (linkBelow h n) ψ (subtree 3 t) with hK
  have inner : ∀ u, (∀ i ∉ (linkBelow h n).map (sub 2), u i = t i) →
      visitsW (lastBitBack h) P s r p ((linkBelow h n).map (sub 3))
        (fun T => φ (subtree 2 T) * ψ (subtree 3 T)) u = K * φ (subtree 2 u) := by
    intro u hu
    have hu3 : Present u 3 := by
      refine (present_congr fun i hi => (hu i fun hc => ?_).symm).1 h3
      have := (link_mem_branch le_rfl hc).1
      have := Nat.pow_le_pow_right (n := 2) (i := 1) (j := h + 1) (by omega) (by omega)
      omega
    have e3 : subtree 3 u = subtree 3 t :=
      link_subtree_off (by omega) le_rfl (fun _ a b => link_not_under b a) (by decide) hu
    rw [visitsW_factor _ (c := fun T => φ (subtree 2 T)) (fun T m hm x => congrArg φ
        (link_subtree_off (by omega) (by omega) (fun _ => link_not_under) (by decide)
          fun i hi => Function.update_of_ne (fun e : i = m => hi (e ▸ hm)) _ _)),
      visitsW_sub_deep (by omega) ψ _ (fun m hm => mem_linkBelow hm) h1 u hu3, e3, mul_comm]
  rw [link_split hP0 hP n hg, visitsW_congr _ t inner, visitsW_factor _ (fun _ _ _ _ => rfl),
    visitsW_sub_deep (by omega) φ _ (fun m hm => mem_linkBelow hm) h1 t h2, mul_comm]

end StageB
end ArwLongrange
