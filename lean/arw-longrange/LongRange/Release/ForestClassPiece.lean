/-
The growth of labels: a weight of a class on the base labels, with further labels which are copies
of their parents or one step from them, stays in the class. The new labels are taken away one at a
time, a label of largest rank first.

Text: line 215.
-/
import LongRange.Release.SlotTools
import LongRange.StageBReleaseStep

namespace ArwLongrange
namespace StageB
namespace Release

/-- The class does not depend on the names of the labels. -/
theorem slots_relabel {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ} {n n' : ℕ}
    (σ : Fin n ≃ Fin n') {m : (Fin n → V) → ℝ} {a b e : ℝ} (h : Slots P a b e m) :
    Slots P a b e (fun x : Fin n' → V => m (x ∘ σ)) := by
  let E : (Fin n' → V) ≃ (Fin n → V) := Equiv.arrowCongr σ.symm (Equiv.refl V)
  have hE : ∀ x i, E x i = x (σ i) := fun _ _ => rfl
  refine ⟨fun x => h.nonneg _, fun i z => ?_, fun i k z w hik hzw => ?_⟩
  · refine le_of_eq_of_le ?_ (h.one (σ.symm i) z)
    exact Finset.sum_equiv E (fun x => by simp [hE]) fun _ _ => rfl
  · refine le_of_eq_of_le ?_ (h.two (σ.symm i) (σ.symm k) z w (σ.symm.injective.ne hik) hzw)
    exact Finset.sum_equiv E (fun x => by simp [hE]) fun _ _ => rfl

/-- **The growth of labels.** -/
theorem ForestClass_holds (hG : GrowPiece) : ForestClass := by
  intro V _ _ _ P ε c hK hc n N β par cpy rk hpar m a b e ha hb he hm
  have hee : 0 ≤ ε ^ 2 * e := mul_nonneg (sq_nonneg _) he
  have hB : 0 ≤ a + b + ε ^ 2 * e := add_nonneg (add_nonneg ha hb) hee
  suffices H : ∀ (k N : ℕ) (β : Fin n ↪ Fin N) (par : Fin N → Fin N) (cpy : Fin N → Bool)
      (rk : Fin N → ℕ), N = n + k →
      (∀ l, l ∉ Set.range β → par l ∈ Set.range β ∨ rk (par l) < rk l) →
      Slots P a ((1 + 2 * c) ^ k * (a + b + ε ^ 2 * e)) e (forestW P β par cpy m) by
    have hle : n ≤ N := by simpa using Fintype.card_le_of_embedding β
    exact H (N - n) N β par cpy rk (by omega) hpar
  intro k
  induction k with
  | zero =>
    intro N β par cpy rk hN _
    have hbij : Function.Bijective β :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨β.injective, by simp [hN]⟩
    have hfw : forestW P β par cpy m = fun x => m (x ∘ Equiv.ofBijective β hbij) := by
      funext z
      have h0 : Finset.univ \ Finset.univ.map β = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro l _
        obtain ⟨i, rfl⟩ := hbij.2 l
        simp
      unfold forestW
      rw [h0, Finset.prod_empty, mul_one]
      rfl
    rw [hfw]
    exact slots_mono V P _ _ _ _ _ _ _ _ hK.nonneg (slots_relabel _ hm) le_rfl
      (by rw [pow_zero, one_mul]; linarith) le_rfl
  | succ k ih =>
    intro N β par cpy rk hN hpar
    have hne : (Finset.univ \ Finset.univ.map β).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp
      omega
    obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image _ rk hne
    have hl₀' : l₀ ∉ Set.range β := by simpa using hl₀
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨n + k, by omega⟩
    have hβ : ∀ i, ∃ j, l₀.succAbove j = β i := fun i =>
      Fin.exists_succAbove_eq fun h => hl₀' ⟨i, h⟩
    choose β₀ hβ₀ using hβ
    let β' : Fin n ↪ Fin M :=
      ⟨β₀, fun i i' h => β.injective (by rw [← hβ₀ i, ← hβ₀ i', h])⟩
    have hrange : ∀ l, l₀.succAbove l ∈ Set.range β ↔ l ∈ Set.range β' := by
      intro l
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, Fin.succAbove_right_injective ((hβ₀ i).trans hi)⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, (hβ₀ i).symm.trans (congrArg _ hi)⟩
    have hpar₀ : par l₀ ≠ l₀ := by
      intro h
      rcases hpar l₀ hl₀' with h' | h'
      · rw [h] at h'; exact hl₀' h'
      · rw [h] at h'; exact lt_irrefl _ h'
    obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hpar₀
    have hnew : ∀ l, l ∉ Set.range β' → par (l₀.succAbove l) ≠ l₀ := by
      intro l hl h
      have hl' : l₀.succAbove l ∉ Set.range β := fun h' => hl ((hrange l).1 h')
      rcases hpar _ hl' with h' | h'
      · rw [h] at h'; exact hl₀' h'
      · rw [h] at h'
        exact absurd (hmax _ (by simpa using hl')) (not_le.2 h')
    have hex : ∀ l, ∃ j : Fin M, par (l₀.succAbove l) ≠ l₀ →
        l₀.succAbove j = par (l₀.succAbove l) := by
      intro l
      by_cases h : par (l₀.succAbove l) = l₀
      · exact ⟨l, fun h' => absurd h h'⟩
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h
        exact ⟨j, fun _ => hj⟩
    choose par' hpar' using hex
    have ih' := ih M β' par' (cpy ∘ l₀.succAbove) (rk ∘ l₀.succAbove) (by omega) (by
      intro l hl
      have e1 := hpar' l (hnew l hl)
      rcases hpar (l₀.succAbove l) (fun h => hl ((hrange l).1 h)) with h | h
      · exact Or.inl ((hrange _).1 (e1 ▸ h))
      · exact Or.inr (by simpa only [Function.comp_apply, e1] using h))
    set w' := forestW P β' par' (cpy ∘ l₀.succAbove) m with hw'
    have hfw : ∀ z, forestW P β par cpy m z = w' (z ∘ l₀.succAbove) *
        (if cpy l₀ then (if z l₀ = z (par l₀) then 1 else 0) else P (z (par l₀)) (z l₀)) := by
      intro z
      have hset : Finset.univ \ Finset.univ.map β =
          insert l₀ ((Finset.univ \ Finset.univ.map β').map l₀.succAboveEmb) := by
        ext l
        rcases Fin.eq_self_or_eq_succAbove l₀ l with rfl | ⟨j, rfl⟩
        · simpa using hl₀'
        · have := hrange j
          simp only [Set.mem_range] at this
          simp [this, Fin.succAbove_ne]
      have hmz : m (z ∘ β) = m ((z ∘ l₀.succAbove) ∘ β') :=
        congrArg m (funext fun i => congrArg z (hβ₀ i).symm)
      rw [hw']
      unfold forestW
      rw [hset, Finset.prod_insert (by simp [Fin.succAbove_ne]), Finset.prod_map, hmz, mul_assoc,
        mul_comm (ite _ _ _) (Finset.prod _ _)]
      congr 2
      refine Finset.prod_congr rfl fun l hl => ?_
      have e1 := hpar' l (hnew l (by simpa using hl))
      simp only [Fin.coe_succAboveEmb, Function.comp_apply, e1]
      congr!
    let σ : Fin (M + 1) ≃ Fin (M + 1) := finSuccEquivLast.trans (finSuccEquiv' l₀).symm
    have hσ : ∀ i : Fin M, σ i.castSucc = l₀.succAbove i := fun i => by simp [σ]
    have hσl : σ (Fin.last M) = l₀ := by simp [σ]
    have hread : ∀ z : Fin (M + 1) → V, (z ∘ σ) ∘ Fin.castSucc = z ∘ l₀.succAbove :=
      fun z => funext fun i => congrArg z (hσ i)
    set q := (1 + 2 * c) ^ k with hq
    have hq1 : 1 ≤ q := one_le_pow₀ (by linarith)
    have hBq : a + b + ε ^ 2 * e ≤ q * (a + b + ε ^ 2 * e) := le_mul_of_one_le_left hB hq1
    have hqB : 0 ≤ q * (a + b + ε ^ 2 * e) := hB.trans hBq
    have hpow : (1 + 2 * c) ^ (k + 1) * (a + b + ε ^ 2 * e) =
        q * (a + b + ε ^ 2 * e) + 2 * (c * (q * (a + b + ε ^ 2 * e))) := by
      rw [pow_succ, ← hq]; ring
    have hcq : 0 ≤ c * (q * (a + b + ε ^ 2 * e)) := mul_nonneg (by linarith) hqB
    have haq : a ≤ q * (a + b + ε ^ 2 * e) := le_trans (by linarith) hBq
    have heq : c * ε ^ 2 * e ≤ c * (q * (a + b + ε ^ 2 * e)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_trans (by linarith) hBq) (by linarith)
    have hstep : ∃ mm : (Fin (M + 1) → V) → ℝ,
        Slots P a ((1 + 2 * c) ^ (k + 1) * (a + b + ε ^ 2 * e)) e mm ∧
        ∀ z, forestW P β par cpy m z = mm (z ∘ σ) := by
      by_cases hcp : cpy l₀ = true
      · refine ⟨_, slots_mono V P _ _ _ _ _ _ _ _ hK.nonneg
          (slots_copy V P M w' _ _ _ hK.nonneg hqB he ih' p) le_rfl (by rw [hpow]; linarith)
          le_rfl, fun z => ?_⟩
        rw [hfw, ite_eq_left hcp]
        simp only [hread, Function.comp_apply, hσ, hσl, hp]
      · refine ⟨_, slots_mono V P _ _ _ _ _ _ _ _ hK.nonneg
          (hG V P ε c hK hc M w' _ _ _ ha hqB he ih' p) le_rfl (by rw [hpow]; linarith)
          le_rfl, fun z => ?_⟩
        rw [hfw, ite_eq_right hcp]
        simp only [hread, Function.comp_apply, hσ, hσl, hp]
    obtain ⟨mm, hmm, heqz⟩ := hstep
    rw [show forestW P β par cpy m = fun z => mm (z ∘ σ) from funext heqz]
    exact slots_relabel σ hmm

end Release
end StageB
end ArwLongrange
