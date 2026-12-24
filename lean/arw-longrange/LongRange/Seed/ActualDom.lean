/-
The lists which follow the exploration use every site at least as often as any legal list does.
-/
import LongRange.Seed.ActualInv
import LongRange.Model.ComparisonPiece

set_option autoImplicit false

open ArwMonotonicity ArwDensity
open ArwLongrange.StageB.BoxLegal (departures_ofSteps)

namespace ArwLongrange.StageB.Actual

variable {d : ℕ}

noncomputable def prun (a : Site d → Bool) (ins : Site d → ℕ → Step d) (m : ℕ) : State d :=
  (pstep a ins)^[m] start

lemma pstep_head (a : Site d → Bool) (ins : Site d → ℕ → Step d) (x y : Site d)
    (done : List (Visit d)) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (n : Site d → ℕ) (hr : Rooted ((done, (w, y) :: rest), n)) :
    (∃ K, (pstep a ins ((done, (w, y) :: rest), n)).1.2 = rest ++ K) ∧
      num a (pstep a ins ((done, (w, y) :: rest), n)) x
        = if x = y then num a ((done, (w, y) :: rest), n) x + 1
          else num a ((done, (w, y) :: rest), n) x := by
  obtain ⟨-, hk⟩ := head_old a done w y rest n hr
  refine ⟨⟨_, rfl⟩, ?_⟩
  by_cases h : x = y
  · subst h
    rw [ite_eq_left rfl, ← hk]
    simp [pstep, vstep, num, found]
  · simp [pstep, vstep, num, found, h, Ne.symm h]

variable (a : Site d → Bool) (ins : Site d → ℕ → Step d)
  (hf : ∀ x, {j | ins x j ≠ none}.Infinite)
include hf

/-- A waiting particle is processed. -/
lemma num_grows (x : Site d) (S : State d) (l : List (Site d)) (I : Inv a ins S l)
    (hx : 0 < wait S x) : ∃ k, num a S x < num a ((pstep a ins)^[k] S) x := by
  have main : ∀ (pre : List (List (Fin 2) × Site d)) (S : State d) (l : List (Site d)),
      Inv a ins S l → ∀ w post, S.1.2 = pre ++ (w, x) :: post →
      ∃ k, num a S x < num a ((pstep a ins)^[k] S) x := by
    intro pre
    induction pre with
    | nil =>
      intro S l I w post hS
      obtain ⟨⟨done, queue⟩, n⟩ := S
      simp only [List.nil_append] at hS
      subst hS
      refine ⟨1, ?_⟩
      rw [Function.iterate_one, (pstep_head a ins x x done w post n I.root).2, ite_eq_left rfl]
      omega
    | cons c pre ih =>
      intro S l I w post hS
      obtain ⟨⟨done, queue⟩, n⟩ := S
      obtain ⟨w', y⟩ := c
      simp only [List.cons_append] at hS
      subst hS
      obtain ⟨⟨K, hK⟩, hn⟩ :=
        pstep_head a ins x y done w' (pre ++ (w, x) :: post) n I.root
      obtain ⟨t, I'⟩ := inv_step a ins hf _ l I
      obtain ⟨k, hk⟩ := ih _ _ I' w (post ++ K) (by rw [hK]; simp)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      refine lt_of_le_of_lt ?_ hk
      rw [hn]; split <;> omega
  obtain ⟨c, hc, hcx⟩ := List.countP_pos_iff.1 hx
  obtain ⟨w, y⟩ := c
  have : y = x := by simpa using hcx
  subst this
  obtain ⟨pre, post, hs⟩ := List.append_of_mem hc
  exact main pre S l I w post hs

/-- The chain of legal lists. -/
lemma chain : ∃ L : ℕ → List (Site d), (∀ m, Inv a ins (prun a ins m) (L m)) ∧
    ∀ m m', m ≤ m' → ∀ y, (L m).count y ≤ (L m').count y := by
  have h : ∀ m l, Inv a ins (prun a ins m) l → ∃ t, Inv a ins (prun a ins (m + 1)) (l ++ t) := by
    intro m l I
    obtain ⟨t, I'⟩ := inv_step a ins hf _ l I
    exact ⟨t, by rwa [prun, Function.iterate_succ_apply']⟩
  choose t ht using h
  let F : (m : ℕ) → {l // Inv a ins (prun a ins m) l} :=
    Nat.rec ⟨[], inv_start a ins⟩ fun m l => ⟨l.1 ++ t m l.1 l.2, ht m l.1 l.2⟩
  refine ⟨fun m => (F m).1, fun m => (F m).2, fun m m' h y => ?_⟩
  induction h with
  | refl => rfl
  | @step m' _ ih =>
    refine ih.trans ?_
    have e : (F (m' + 1)).1 = (F m').1 ++ t m' (F m').1 (F m').2 := rfl
    change (F m').1.count y ≤ (F (m' + 1)).1.count y
    rw [e, List.count_append]
    exact Nat.le_add_right _ _

/-- **The lists of the exploration dominate every legal list.** -/
lemma dom (L : ℕ → List (Site d)) (hL : ∀ m, Inv a ins (prun a ins m) (L m))
    (mono : ∀ m m', m ≤ m' → ∀ y, (L m).count y ≤ (L m').count y) (l : List (Site d))
    (hl : TLegal (fun _ => 1) (ofSteps ins) (seedInit a) l) :
    ∃ m, ∀ y, l.count y ≤ (L m).count y := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0, fun y => by simp⟩
  | append_singleton p z ih =>
    obtain ⟨-, -, hleg, -⟩ := RunPiece_holds (Site d) (ofSteps ins) (seedInit a)
    obtain ⟨hp, hz⟩ := (hleg (fun _ => 1) p z).1 hl
    obtain ⟨m, hm⟩ := ih hp
    by_cases hbig : ∃ m', m ≤ m' ∧ p.count z < (L m').count z
    · obtain ⟨m', h1, h2⟩ := hbig
      refine ⟨m', fun y => ?_⟩
      rw [List.count_append]
      have := (hm y).trans (mono m m' h1 y)
      by_cases hy : y = z
      · subst hy; rw [List.count_singleton_self]; omega
      · have : [z].count y = 0 := List.count_eq_zero.2 (by simpa using hy)
        omega
    exfalso
    have heq : ∀ m', m ≤ m' → (L m').count z = p.count z := fun m' h =>
      le_antisymm (not_lt.1 fun h2 => hbig ⟨m', h, h2⟩) ((hm z).trans (mono m m' h z))
    have waiting : ∀ m', m ≤ m' → 0 < wait (prun a ins m') z := by
      intro m' h
      have cmp := ComparisonPiece_holds RunPiece_holds (Site d) (fun _ => 1) (ofSteps ins)
        (ofSteps ins) (seedInit a) (seedInit a) p (L m') (fun _ => le_rfl)
        (fun _ _ => Or.inl rfl) (fun _ => le_rfl) hp
        (fun y => (hm y).trans (mono m m' h y)) z (heq m' h)
      have h1 : 1 ≤ actives ((mrun (ofSteps ins) (seedInit a) p).1 z) := by exact_mod_cast hz
      have h2 := h1.trans cmp
      rw [(hL m').state] at h2
      by_contra h0
      rw [ite_eq_left (by omega)] at h2
      split at h2 <;> simp [actives] at h2
    have big : ∀ B, ∃ m', m ≤ m' ∧ B ≤ num a (prun a ins m') z := by
      intro B
      induction B with
      | zero => exact ⟨m, le_rfl, Nat.zero_le _⟩
      | succ B ih =>
        obtain ⟨m', h1, h2⟩ := ih
        obtain ⟨k, hk⟩ := num_grows a ins hf z _ _ (hL m') (waiting m' h1)
        refine ⟨k + m', by omega, ?_⟩
        rw [prun, Function.iterate_add_apply, ← prun]
        omega
    obtain ⟨m', h1, h2⟩ := big (p.count z + 2)
    have h3 := (hL m').dep z
    have h4 : departures (ofSteps ins) z ((L m').count z) ≤ (L m').count z := by
      rw [departures_ofSteps]; exact Nat.count_le _
    have h5 := Bool.toNat_le (bit a (prun a ins m') z)
    rw [heq m' h1] at h3 h4
    omega

end ArwLongrange.StageB.Actual
