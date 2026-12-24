/-
The classes of weights which dominate the coefficient measure of the release expansion after no
release, one release and more releases (line 215 and `eq:many`): from the second release on, each
release gains one power of `ε`.
-/
import LongRange.Release.SlotTools

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

section Start

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Before the first release the measure has one label. -/
private lemma dom_mu_zero (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) :
    Dom P 1 1 0 0 (mu P s p r D 0) := by
  refine ⟨fun _ => 1, ⟨fun _ => zero_le_one, fun i z => ?_, fun i k _ _ hik _ =>
    absurd (Subsingleton.elim i k) hik⟩, fun τ => ?_⟩
  · have h : (Finset.univ.filter fun x : Fin 1 → V => x i = z) = {fun _ => z} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        funext j
        rw [Subsingleton.elim j i, hx]
      · rintro rfl
        rfl
    rw [h, Finset.sum_singleton]
  · have h0 : ∀ x : Fin 1 → V, 0 ≤ if sites τ ⊆ Finset.univ.image x then (1 : ℝ) else 0 :=
      fun x => by split <;> norm_num
    simp only [mu]
    by_cases h : ∃ v : V, τ = (∅, ∅, {v})
    · rw [ite_eq_left h, abs_one]
      obtain ⟨v, rfl⟩ := h
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun x _ => h0 x)
        (Finset.mem_univ (fun _ : Fin 1 => v)))
      rw [ite_eq_left]
      intro y hy
      simpa [sites] using hy
    · rw [ite_eq_right h, abs_zero]
      exact Finset.sum_nonneg fun x _ => h0 x

/-- The term `({v}, {v}, ∅)` releases nothing further. -/
private lemma step_single (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (v : V) (τ' : Term V) :
    step P s p r D ({v}, {v}, ∅) τ' = 0 := by
  have h : ({v} : Finset V).powerset = {∅, {v}} := by
    rw [← insert_empty_eq v, Finset.powerset_insert, Finset.powerset_empty]
    rfl
  have h0 : (∅ : Finset V).ssubsets.erase ∅ = ∅ :=
    Finset.eq_empty_of_forall_notMem fun E hE =>
      Finset.not_ssubset_empty E (Finset.mem_ssubsets.1 (Finset.mem_erase.1 hE).2)
  have h1 : ({v} : Finset V).ssubsets.erase ∅ = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun E hE => ?_
    obtain ⟨hne, hE⟩ := Finset.mem_erase.1 hE
    rw [Finset.mem_ssubsets, Finset.ssubset_singleton_iff] at hE
    exact hne hE
  unfold step
  rw [ite_eq_left rfl, h, Finset.sum_insert (by simp), Finset.sum_singleton, h0, h1]
  simp [gamma, gammaN]

/-- The terms which occur after fewer than `q` releases are valid. -/
private lemma valid_of_mu (hSupport : SupportPiece) (P : V → V → ℝ) (s p r : ℝ) (D a q : ℕ)
    (τ : Term V) (haq : a < q) (h : mu P s p r D a τ ≠ 0) : Valid q D τ := by
  obtain ⟨h1, h2, h3, -, h5⟩ := hSupport V P s p r D a τ h
  refine ⟨h1, h2, lt_of_le_of_lt h3 haq, h5.trans ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ haq.le) 1

end Start

/-- The number of labels after `a` releases. -/
def slotLab (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1 + 2 ^ D
  | 2 => 2 ^ D + 2 ^ D
  | a + 3 => slotLab D (a + 2) + 2 ^ D

/-- A dominating weight of a larger class. -/
lemma slot_dom_mono {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ} {n : ℕ}
    {a b e a' b' e' : ℝ} {f : Term V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (h : Dom P n a b e f)
    (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') : Dom P n a' b' e' f := by
  obtain ⟨m, hm, hf⟩ := h
  exact ⟨m, slots_mono V P n m a b e a' b' e' hP hm ha hb he, hf⟩

/-- The first release. -/
lemma slot_dom_one (hMass : MassStep) (hSupport : SupportPiece) (lam : ℝ) (hlam : 0 < lam)
    (D q : ℕ) (hq : 1 ≤ q) (c : ℝ) (hc : 1 ≤ c) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
    Kernel P ε c → 0 ≤ ε → ε ≤ 1 → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
      |r - sOf lam| ≤ 2 * ε → Dom P (slotLab D 1) (C * ε) (C * ε) 0 (mu P (sOf lam) p r D 1) := by
  obtain ⟨C, hC, h⟩ := hMass lam hlam q D 1 c hc
  refine ⟨C, hC, fun V _ _ _ P ε p r hK hε0 hε1 hp hr hrs => ?_⟩
  have h' := h V P ε p r hK hε1 hp hr hrs 1 0 0 zero_le_one le_rfl le_rfl
    (mu P (sOf lam) p r D 0) (dom_mu_zero P _ p r D)
    (fun τ hτ => valid_of_mu hSupport P _ p r D 0 q τ hq hτ)
  refine slot_dom_mono hK.nonneg h' ?_ ?_ ?_
  · rw [mul_one]
  · simp
  · simp

/-- Two and more releases: each gains one power of `ε`. -/
lemma slot_dom_many (hMass : MassStep) (hFirst : FirstDom) (hSupport : SupportPiece) (lam : ℝ)
    (hlam : 0 < lam) (D q : ℕ) (c : ℝ) (hc : 1 ≤ c) (k : ℕ) (hk : k + 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
    Kernel P ε c → 0 ≤ ε → ε ≤ 1 → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
      |r - sOf lam| ≤ 2 * ε →
      Dom P (slotLab D (k + 2)) (C * ε ^ (k + 3)) (C * ε ^ (k + 3)) (C * ε ^ (k + 1))
        (mu P (sOf lam) p r D (k + 2)) := by
  induction k with
  | zero =>
    obtain ⟨C₁, hC₁, h₁⟩ := hFirst lam hlam D c hc
    obtain ⟨C₂, hC₂, h₂⟩ := hMass lam hlam q D (2 ^ D) c hc
    refine ⟨3 * C₂ * C₁, by positivity, fun V _ _ _ P ε p r hK hε0 hε1 hp hr hrs => ?_⟩
    set g : Term V → ℝ := fun τ => if ∃ v : V, τ = ({v}, {v}, ∅) then 0
      else mu P (sOf lam) p r D 1 τ with hg
    have hvalid : ∀ τ, g τ ≠ 0 → Valid q D τ := by
      intro τ hτ
      simp only [hg] at hτ
      split at hτ
      · exact absurd rfl hτ
      · exact valid_of_mu hSupport P _ p r D 1 q τ (by omega) hτ
    have h := h₂ V P ε p r hK hε1 hp hr hrs (C₁ * ε ^ 2) (C₁ * ε ^ 2) C₁ (by positivity)
      (by positivity) hC₁.le g (h₁ V P ε p r hK hε1 hp hr hrs) hvalid
    have heq : (fun τ' => ∑ τ : Term V, g τ * step P (sOf lam) p r D τ τ') =
        mu P (sOf lam) p r D 2 := by
      funext τ'
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [hg]
      split
      · rename_i hv
        obtain ⟨v, rfl⟩ := hv
        rw [step_single, mul_zero, mul_zero]
      · rfl
    rw [heq] at h
    have hpos : 0 ≤ C₂ * C₁ * ε ^ 3 := by positivity
    have hpos' : 0 ≤ C₂ * C₁ * ε := by positivity
    refine slot_dom_mono hK.nonneg h ?_ ?_ ?_
    · show C₂ * ε * (C₁ * ε ^ 2) ≤ 3 * C₂ * C₁ * ε ^ (0 + 3)
      have : C₂ * ε * (C₁ * ε ^ 2) = C₂ * C₁ * ε ^ 3 := by ring
      rw [this, zero_add]
      linarith
    · show C₂ * ε * (C₁ * ε ^ 2 + C₁ * ε ^ 2 + ε ^ 2 * C₁) ≤ 3 * C₂ * C₁ * ε ^ (0 + 3)
      have : C₂ * ε * (C₁ * ε ^ 2 + C₁ * ε ^ 2 + ε ^ 2 * C₁) = 3 * C₂ * C₁ * ε ^ 3 := by ring
      rw [this, zero_add]
    · show C₂ * ε * C₁ ≤ 3 * C₂ * C₁ * ε ^ (0 + 1)
      have : C₂ * ε * C₁ = C₂ * C₁ * ε := by ring
      rw [this, zero_add, pow_one]
      linarith
  | succ k ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih (by omega)
    obtain ⟨C₂, hC₂, h₂⟩ := hMass lam hlam q D (slotLab D (k + 2)) c hc
    refine ⟨3 * C₂ * C₁, by positivity, fun V _ _ _ P ε p r hK hε0 hε1 hp hr hrs => ?_⟩
    have h := h₂ V P ε p r hK hε1 hp hr hrs (C₁ * ε ^ (k + 3)) (C₁ * ε ^ (k + 3))
      (C₁ * ε ^ (k + 1)) (by positivity) (by positivity) (by positivity)
      (mu P (sOf lam) p r D (k + 2)) (h₁ V P ε p r hK hε0 hε1 hp hr hrs)
      (fun τ hτ => valid_of_mu hSupport P _ p r D (k + 2) q τ (by omega) hτ)
    have hpos : 0 ≤ C₂ * C₁ * ε ^ (k + 1 + 3) := by positivity
    have hpos' : 0 ≤ C₂ * C₁ * ε ^ (k + 1 + 1) := by positivity
    refine slot_dom_mono hK.nonneg h ?_ ?_ ?_
    · have : C₂ * ε * (C₁ * ε ^ (k + 3)) = C₂ * C₁ * ε ^ (k + 1 + 3) := by ring
      rw [this]
      linarith
    · have : C₂ * ε * (C₁ * ε ^ (k + 3) + C₁ * ε ^ (k + 3) + ε ^ 2 * (C₁ * ε ^ (k + 1))) =
          3 * C₂ * C₁ * ε ^ (k + 1 + 3) := by ring
      rw [this]
    · have : C₂ * ε * (C₁ * ε ^ (k + 1)) = C₂ * C₁ * ε ^ (k + 1 + 1) := by ring
      rw [this]
      linarith

end Release
end StageB
end ArwLongrange
