/-
The bounds of line 215 and `eq:many` from the classes of weights: a class on tuples of labelled
sites bounds the sums over the terms through one and through two given sites.
-/
import LongRange.Release.SlotDom
import LongRange.StageBReleaseRoot

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

section Sums

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A sum of a dominated function over some terms: each tuple counts the terms it covers. -/
private lemma sum_le_of_dom (n : ℕ) (m : (Fin n → V) → ℝ) (hm : ∀ x, 0 ≤ m x) (f : Term V → ℝ)
    (hf : ∀ τ : Term V, |f τ| ≤ ∑ x : Fin n → V, if sites τ ⊆ Finset.univ.image x then m x else 0)
    (A : Term V → Prop) [DecidablePred A] (B : (Fin n → V) → Prop) [DecidablePred B]
    (hAB : ∀ τ x, A τ → sites τ ⊆ Finset.univ.image x → B x) :
    ∑ τ : Term V, (if A τ then |f τ| else 0) ≤
      8 ^ n * ∑ x ∈ Finset.univ.filter B, m x := by
  have h1 : ∀ τ : Term V, (if A τ then |f τ| else 0) ≤
      ∑ x : Fin n → V, if sites τ ⊆ Finset.univ.image x then (if B x then m x else 0) else 0 := by
    intro τ
    split
    · rename_i hA
      refine (hf τ).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
      split
      · rename_i hx
        rw [ite_eq_left (hAB τ x hA hx)]
      · rfl
    · refine Finset.sum_nonneg fun x _ => ?_
      split
      · split
        exacts [hm x, le_rfl]
      · exact le_rfl
  refine (Finset.sum_le_sum fun τ _ => h1 τ).trans ?_
  rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · exact_mod_cast card_terms_covered V n x
  · split
    exacts [hm x, le_rfl]

omit [Fintype V] in
private lemma mem_sites_of_has {τ : Term V} {j : V} (h : Has τ j) : j ∈ sites τ := by
  simp only [sites, Finset.mem_union]
  unfold Has at h
  tauto

/-- The sum over the terms through one site. -/
private lemma sum_one (P : V → V → ℝ) (n : ℕ) (a b e : ℝ) (f : Term V → ℝ)
    (h : Dom P n a b e f) (j : V) :
    ∑ τ : Term V, (if Has τ j then |f τ| else 0) ≤ 8 ^ n * (n * a) := by
  obtain ⟨m, hm, hf⟩ := h
  refine (sum_le_of_dom n m hm.nonneg f hf (fun τ => Has τ j) (fun x => ∃ i, x i = j)
    (fun τ x hτ hx => ?_)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · simpa using hx (mem_sites_of_has hτ)
  have h1 : ∀ x : Fin n → V, (if ∃ i, x i = j then m x else 0) ≤
      ∑ i : Fin n, if x i = j then m x else 0 := by
    intro x
    have h0 : ∀ i : Fin n, 0 ≤ if x i = j then m x else 0 := fun i => by
      split
      exacts [hm.nonneg x, le_rfl]
    split
    · rename_i hx
      obtain ⟨i, hi⟩ := hx
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i))
      rw [ite_eq_left hi]
    · exact Finset.sum_nonneg fun i _ => h0 i
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => a) fun i _ => ?_).trans_eq ?_
  · rw [← Finset.sum_filter]
    exact hm.one i j
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The sum over the terms through two sites. -/
private lemma sum_two (P : V → V → ℝ) (n : ℕ) (a b e : ℝ) (f : Term V → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hb : 0 ≤ b) (he : 0 ≤ e) (h : Dom P n a b e f) (j z : V)
    (hjz : j ≠ z) :
    ∑ τ : Term V, (if Has τ j ∧ Has τ z then |f τ| else 0) ≤
      8 ^ n * ((n : ℝ) ^ 2 * (b * P j z + e * P j z ^ 2)) := by
  obtain ⟨m, hm, hf⟩ := h
  have hB : 0 ≤ b * P j z + e * P j z ^ 2 :=
    add_nonneg (mul_nonneg hb (hP j z)) (mul_nonneg he (sq_nonneg _))
  refine (sum_le_of_dom n m hm.nonneg f hf (fun τ => Has τ j ∧ Has τ z)
    (fun x => (∃ i, x i = j) ∧ ∃ k, x k = z) (fun τ x hτ hx => ⟨?_, ?_⟩)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · simpa using hx (mem_sites_of_has hτ.1)
  · simpa using hx (mem_sites_of_has hτ.2)
  have h1 : ∀ x : Fin n → V, (if (∃ i, x i = j) ∧ ∃ k, x k = z then m x else 0) ≤
      ∑ i : Fin n, ∑ k : Fin n, if x i = j ∧ x k = z then m x else 0 := by
    intro x
    have h0 : ∀ i k : Fin n, 0 ≤ if x i = j ∧ x k = z then m x else 0 := fun i k => by
      split
      exacts [hm.nonneg x, le_rfl]
    split
    · rename_i hx
      obtain ⟨⟨i, hi⟩, k, hk⟩ := hx
      refine le_trans (le_of_eq_of_le (by rw [ite_eq_left ⟨hi, hk⟩])
        (Finset.single_le_sum (fun k _ => h0 i k) (Finset.mem_univ k)))
        (Finset.single_le_sum (f := fun i => ∑ k : Fin n, if x i = j ∧ x k = z then m x else 0)
          (fun i _ => Finset.sum_nonneg fun k _ => h0 i k) (Finset.mem_univ i))
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => h0 i k
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * (b * P j z + e * P j z ^ 2))
    fun i _ => ?_).trans_eq ?_
  · rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ => b * P j z + e * P j z ^ 2) fun k _ => ?_).trans_eq ?_
    · rw [← Finset.sum_filter]
      by_cases hik : i = k
      · rw [Finset.sum_eq_zero fun x hx => ?_]
        · exact hB
        · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hx).2
          rw [← hik] at h2
          exact absurd (h1.symm.trans h2) hjz
      · exact hm.two i k j z hik hjz
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end Sums

/-- The four bounds for one number of releases. -/
private lemma slot_bound_at (hMass : MassStep) (hFirst : FirstDom) (hSupport : SupportPiece)
    (lam : ℝ) (hlam : 0 < lam) (q : ℕ) (c : ℝ) (hc : 1 ≤ c) (a : ℕ) (ha : 1 ≤ a) (haq : a ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
    Kernel P ε c → ε ≤ 1 → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    |r - sOf lam| ≤ 2 * ε →
      (∀ j : V, (∑ τ : Term V, if Has τ j then |mu P (sOf lam) p r (2 * q) a τ| else 0)
          ≤ C * ε ^ a ∧
        (2 ≤ a → (∑ τ : Term V, if Has τ j then |mu P (sOf lam) p r (2 * q) a τ| else 0)
          ≤ C * ε ^ (a + 1))) ∧
      ∀ j x : V, j ≠ x →
        (∑ τ : Term V, if Has τ j ∧ Has τ x then |mu P (sOf lam) p r (2 * q) a τ| else 0)
          ≤ C * ε ^ a * P j x ∧
        (2 ≤ a →
          (∑ τ : Term V, if Has τ j ∧ Has τ x then |mu P (sOf lam) p r (2 * q) a τ| else 0)
            ≤ C * ε ^ (a - 1) * P j x * (P j x + ε ^ 2)) := by
  obtain rfl | ha2 : a = 1 ∨ 2 ≤ a := by omega
  · obtain ⟨C, hC, h⟩ := slot_dom_one hMass hSupport lam hlam (2 * q) q haq c hc
    set n := slotLab (2 * q) 1
    refine ⟨8 ^ n * (n : ℝ) ^ 2 * C + 8 ^ n * (n : ℝ) * C, by positivity,
      fun V _ _ _ P ε p r hK hε1 hp hr hrs => ?_⟩
    have hε0 : 0 ≤ ε := by
      have := abs_nonneg (r - sOf lam)
      linarith
    have hd := h V P ε p r hK hε0 hε1 hp hr hrs
    refine ⟨fun j => ⟨?_, fun h2 => absurd h2 (by omega)⟩, fun j x hjx =>
      ⟨?_, fun h2 => absurd h2 (by omega)⟩⟩
    · refine (sum_one P n _ _ _ _ hd j).trans ?_
      have : (0 : ℝ) ≤ 8 ^ n * (n : ℝ) ^ 2 * C * ε := by positivity
      rw [pow_one]
      linear_combination this
    · refine (sum_two P n _ _ _ _ hK.nonneg (by positivity) le_rfl hd j x hjx).trans ?_
      have : (0 : ℝ) ≤ 8 ^ n * (n : ℝ) * C * ε * P j x := by
        have := hK.nonneg j x
        positivity
      rw [pow_one]
      linear_combination this
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
    obtain ⟨C, hC, h⟩ := slot_dom_many hMass hFirst hSupport lam hlam (2 * q) q c hc k haq
    set n := slotLab (2 * q) (k + 2)
    refine ⟨2 * (8 ^ n * (n : ℝ) ^ 2 * C) + 8 ^ n * (n : ℝ) * C, by positivity,
      fun V _ _ _ P ε p r hK hε1 hp hr hrs => ?_⟩
    have hε0 : 0 ≤ ε := by
      have := abs_nonneg (r - sOf lam)
      linarith
    have hd := h V P ε p r hK hε0 hε1 hp hr hrs
    set X : ℝ := 8 ^ n * (n : ℝ) ^ 2 * C with hX
    set Y : ℝ := 8 ^ n * (n : ℝ) * C with hY
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    have h32 : ε ^ (k + 3) ≤ ε ^ (k + 2) := pow_le_pow_of_le_one hε0 hε1 (by omega)
    have hk3 : (0 : ℝ) ≤ ε ^ (k + 3) := pow_nonneg hε0 _
    have hone : ∀ j : V, (∑ τ : Term V,
          if Has τ j then |mu P (sOf lam) p r (2 * q) (k + 2) τ| else 0)
        ≤ (2 * X + Y) * ε ^ (k + 3) := by
      intro j
      refine (sum_one P n _ _ _ _ hd j).trans ?_
      refine le_of_eq_of_le (show _ = Y * ε ^ (k + 3) by rw [hY]; ring) ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hk3
    refine ⟨fun j => ⟨(hone j).trans (mul_le_mul_of_nonneg_left h32 (by positivity)),
      fun _ => hone j⟩, fun j x hjx => ?_⟩
    have hP := hK.nonneg j x
    have htwo := sum_two P n _ _ _ _ hK.nonneg (mul_nonneg hC.le hk3)
      (mul_nonneg hC.le (pow_nonneg hε0 (k + 1))) hd j x hjx
    have htwo' : (∑ τ : Term V, if Has τ j ∧ Has τ x then
          |mu P (sOf lam) p r (2 * q) (k + 2) τ| else 0)
        ≤ X * ε ^ (k + 1) * P j x * (P j x + ε ^ 2) := by
      refine htwo.trans_eq ?_
      rw [hX]
      ring
    refine ⟨?_, fun _ => htwo'.trans ?_⟩
    swap
    · rw [show k + 2 - 1 = k + 1 from rfl]
      have : (0 : ℝ) ≤ (X + Y) * ε ^ (k + 1) * P j x * (P j x + ε ^ 2) := by positivity
      linear_combination this
    -- `P ≤ ε` turns the form with a square into the form without
    have hsq : P j x + ε ^ 2 ≤ 2 * ε := by
      have h1 := hK.le j x
      have h2 : ε ^ 2 ≤ ε := by
        calc ε ^ 2 ≤ ε ^ 1 := pow_le_pow_of_le_one hε0 hε1 (by omega)
          _ = ε := pow_one ε
      linarith
    have h33 : (∑ τ : Term V, if Has τ j ∧ Has τ x then
          |mu P (sOf lam) p r (2 * q) (k + 2) τ| else 0) ≤ 2 * X * ε ^ (k + 2) * P j x := by
      refine htwo'.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_)
      ring
    refine h33.trans ?_
    have : (0 : ℝ) ≤ Y * ε ^ (k + 2) * P j x := by positivity
    linear_combination this

/-- **`SlotBound` from the classes**, by induction on the number of releases. -/
theorem SlotAsmPiece_holds : SlotAsmPiece := by
  intro _ hMass hFirst hSupport lam hlam q hq c hc
  have h : ∀ a ∈ Finset.Icc 1 q, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
      Kernel P ε c → ε ≤ 1 → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
      |r - sOf lam| ≤ 2 * ε →
        (∀ j : V, (∑ τ : Term V, if Has τ j then |mu P (sOf lam) p r (2 * q) a τ| else 0)
            ≤ C * ε ^ a ∧
          (2 ≤ a → (∑ τ : Term V, if Has τ j then |mu P (sOf lam) p r (2 * q) a τ| else 0)
            ≤ C * ε ^ (a + 1))) ∧
        ∀ j x : V, j ≠ x →
          (∑ τ : Term V, if Has τ j ∧ Has τ x then |mu P (sOf lam) p r (2 * q) a τ| else 0)
            ≤ C * ε ^ a * P j x ∧
          (2 ≤ a →
            (∑ τ : Term V, if Has τ j ∧ Has τ x then |mu P (sOf lam) p r (2 * q) a τ| else 0)
              ≤ C * ε ^ (a - 1) * P j x * (P j x + ε ^ 2)) := fun a ha =>
    slot_bound_at hMass hFirst hSupport lam hlam q c hc a (Finset.mem_Icc.1 ha).1
      (Finset.mem_Icc.1 ha).2
  choose! C hC0 hC using h
  refine ⟨1 + ∑ a ∈ Finset.Icc 1 q, C a, 1,
    by have := Finset.sum_nonneg hC0; positivity, one_pos, ?_⟩
  intro V _ _ _ P ε p r hK hε1 hp hr hrs a ha
  have hε0 : 0 ≤ ε := by
    have := abs_nonneg (r - sOf lam)
    linarith
  have hle : C a ≤ 1 + ∑ a ∈ Finset.Icc 1 q, C a := by
    have := Finset.single_le_sum hC0 ha
    linarith
  obtain ⟨h1, h2⟩ := hC a ha V P ε p r hK hε1 hp hr hrs
  refine ⟨fun j => ⟨(h1 j).1.trans ?_, fun h => ((h1 j).2 h).trans ?_⟩, fun j x hjx =>
    ⟨(h2 j x hjx).1.trans ?_, fun h => ((h2 j x hjx).2 h).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right hle (pow_nonneg hε0 _)
  · exact mul_le_mul_of_nonneg_right hle (pow_nonneg hε0 _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (pow_nonneg hε0 _))
      (hK.nonneg j x)
  · have := hK.nonneg j x
    gcongr

end Release
end StageB
end ArwLongrange
