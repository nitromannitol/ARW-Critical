import ArwDensity.StabRelabel
/-
Activated random walk: two closed parts of a network stabilize independently. Proved by the
uniqueness of harmonic functions with given values on the stable states.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

section Apart

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A change at a site outside `C` is not seen on `C`. -/
lemma apart_update (C : Finset V) (η : Conf V) {i : V} (hi : i ∉ C) (o : Option ℕ) :
    (fun c : C => Function.update η i o c) = fun c : C => η c := by
  funext c
  exact Function.update_of_ne (fun h : (c : V) = i => hi (h ▸ c.2)) _ _

/-- Toppling inside a part with no jumps to the outside, seen through a function which depends
on the part only, up to a constant factor. -/
lemma apart_topple (N : Data V) (A : Finset V) (hA : ∀ i ∈ A, ∀ j ∉ A, N.P i j = 0)
    (u : A) (F : Conf A → ℝ) (H : Conf V → ℝ) (c : ℝ) (η : Conf V)
    (h1 : H (attempt η u) = F (attempt (fun a : A => η a) u) * c)
    (h2 : H (leave η u) = F (leave (fun a : A => η a) u) * c)
    (h3 : ∀ b : A, H (jump η u b) = F (jump (fun a : A => η a) u b) * c) :
    topple N u H η = topple (N.restrict A) u F (fun a : A => η a) * c := by
  have hrow : ∑ j, N.P u j = ∑ b : A, (N.restrict A).P u b :=
    (Finset.sum_subset (Finset.subset_univ A) fun j _ hj => hA _ u.2 j hj).symm.trans
      (Finset.sum_coe_sort A (N.P u)).symm
  have hjmp : ∑ j, N.P u j * H (jump η u j)
      = (∑ b : A, (N.restrict A).P u b * F (jump (fun a : A => η a) u b)) * c := by
    rw [← Finset.sum_subset (Finset.subset_univ A)
        (fun j _ hj => by rw [hA _ u.2 j hj, zero_mul]),
      ← Finset.sum_coe_sort A, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h3, ← mul_assoc]
    rfl
  have hs : sleepProb (N.restrict A) u = sleepProb N u := rfl
  unfold topple
  rw [h1, h2, hjmp, hrow, hs]
  ring

end Apart

/-- Two closed parts of a network stabilize independently. -/
lemma stab_apart {V : Type} [Fintype V] [DecidableEq V] (N : Data V) (hN : Admissible N)
    (A B : Finset V) (hAB : Disjoint A B)
    (hA : ∀ i ∈ A, ∀ j ∉ A, N.P i j = 0 ∧ N.P j i = 0)
    (hB : ∀ i ∈ B, ∀ j ∉ B, N.P i j = 0 ∧ N.P j i = 0)
    (g : Conf A → ℝ) (k : Conf B → ℝ) (η : Conf V) :
    stab N Finset.univ (fun ζ => g (fun a => ζ a) * k (fun b => ζ b)) η
      = stab (N.restrict A) Finset.univ g (fun a => η a)
        * stab (N.restrict B) Finset.univ k (fun b => η b) := by
  have hNA : Admissible (N.restrict A) := restrictAdmissible V N hN A
  have hNB : Admissible (N.restrict B) := restrictAdmissible V N hN B
  set G := stab (N.restrict A) Finset.univ g with hG
  set K := stab (N.restrict B) Finset.univ k with hK
  have h : (fun ξ : Conf V => G (fun a : A => ξ a) * K (fun b : B => ξ b))
      = stab N Finset.univ (fun ζ => g (fun a => ζ a) * k (fun b => ζ b)) := by
    refine eq_stab_of_harmonic hN (fun ξ i _ ha => ?_) (fun ξ hs => ?_)
    · by_cases hiA : i ∈ A
      · have hiB : i ∉ B := Finset.disjoint_left.mp hAB hiA
        have key := apart_topple N A (fun i hi j hj => (hA i hi j hj).1) ⟨i, hiA⟩ G
          (fun ξ : Conf V => G (fun a : A => ξ a) * K (fun b : B => ξ b))
          (K (fun b : B => ξ b)) ξ
          (by
            rw [box_attempt A ξ ⟨i, hiA⟩]
            exact congrArg (fun z => _ * K z) (apart_update B ξ hiB _))
          (by
            rw [box_leave A ξ ⟨i, hiA⟩]
            exact congrArg (fun z => _ * K z) (apart_update B ξ hiB _))
          (fun b => by
            have hbB : (b : V) ∉ B := Finset.disjoint_left.mp hAB b.2
            have e : (fun c : B => jump ξ i b c) = fun c : B => ξ c :=
              (apart_update B (leave ξ i) hbB _).trans (apart_update B ξ hiB _)
            rw [box_jump_in A ξ ⟨i, hiA⟩ b, e])
        have harm := harmonic_stab (W := Finset.univ) hNA g (fun a : A => ξ a) ⟨i, hiA⟩
          (Finset.mem_univ _) ha
        rw [← hG] at harm
        rw [harm] at key
        exact key
      by_cases hiB : i ∈ B
      · have key := apart_topple N B (fun i hi j hj => (hB i hi j hj).1) ⟨i, hiB⟩ K
          (fun ξ : Conf V => G (fun a : A => ξ a) * K (fun b : B => ξ b))
          (G (fun a : A => ξ a)) ξ
          (by
            rw [box_attempt B ξ ⟨i, hiB⟩, mul_comm]
            exact congrArg (fun z => _ * G z) (apart_update A ξ hiA _))
          (by
            rw [box_leave B ξ ⟨i, hiB⟩, mul_comm]
            exact congrArg (fun z => _ * G z) (apart_update A ξ hiA _))
          (fun b => by
            have hbA : (b : V) ∉ A := Finset.disjoint_right.mp hAB b.2
            have e : (fun c : A => jump ξ i b c) = fun c : A => ξ c :=
              (apart_update A (leave ξ i) hbA _).trans (apart_update A ξ hiA _)
            rw [box_jump_in B ξ ⟨i, hiB⟩ b, e, mul_comm])
        have harm := harmonic_stab (W := Finset.univ) hNB k (fun b : B => ξ b) ⟨i, hiB⟩
          (Finset.mem_univ _) ha
        rw [← hK] at harm
        rw [harm, mul_comm] at key
        exact key
      -- outside both parts nothing that is read changes
      set c := G (fun a : A => ξ a) * K (fun b : B => ξ b) with hc
      have out : ∀ (o : Option ℕ), G (fun a : A => Function.update ξ i o a)
          * K (fun b : B => Function.update ξ i o b) = c := fun o => by
        rw [apart_update A ξ hiA, apart_update B ξ hiB]
      have jmp : ∀ j, N.P i j * (G (fun a : A => jump ξ i j a) * K (fun b : B => jump ξ i j b))
          = N.P i j * c := by
        intro j
        by_cases hjA : j ∈ A
        · rw [(hA j hjA i hiA).2, zero_mul, zero_mul]
        by_cases hjB : j ∈ B
        · rw [(hB j hjB i hiB).2, zero_mul, zero_mul]
        have eA : (fun a : A => jump ξ i j a) = fun a : A => ξ a :=
          (apart_update A (leave ξ i) hjA _).trans (apart_update A ξ hiA _)
        have eB : (fun b : B => jump ξ i j b) = fun b : B => ξ b :=
          (apart_update B (leave ξ i) hjB _).trans (apart_update B ξ hiB _)
        rw [eA, eB]
      have h1 : G (fun a : A => attempt ξ i a) * K (fun b : B => attempt ξ i b) = c := out _
      have h2 : G (fun a : A => leave ξ i a) * K (fun b : B => leave ξ i b) = c := out _
      unfold topple
      beta_reduce
      rw [h1, h2, Finset.sum_congr rfl fun j _ => jmp j, ← Finset.sum_mul]
      ring
    · have sA : StableOn Finset.univ (fun a : A => ξ a) := fun a _ => hs _ (Finset.mem_univ _)
      have sB : StableOn Finset.univ (fun b : B => ξ b) := fun b _ => hs _ (Finset.mem_univ _)
      rw [hG, hK, stab_of_stable sA, stab_of_stable sB]
  exact (congrFun h η).symm

end ArwDensity
