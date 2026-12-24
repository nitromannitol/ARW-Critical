/-
`FirstCoefAsmPiece` (lines 190-192 and 229 of the text): the first coefficient of the torus from
the error of the first release. One release of the root `0` leaves only the held set `{0}`, and
the term of the empty set of `FactOne` is the difference with `aZero`.
-/
import LongRange.StageBReleasePair

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-- A larger constant keeps the two properties of the step law. -/
private lemma kernel_mono {V : Type} [Fintype V] [AddCommGroup V] {P : V → V → ℝ} {ε c c' : ℝ}
    (h : Kernel P ε c) (hc : c ≤ c') : Kernel P ε c' ∧ (Sup3 P ε c → Sup3 P ε c') := by
  have hε : 0 ≤ ε := (h.nonneg 0 0).trans (h.le 0 0)
  refine ⟨⟨h.nonneg, h.shift, h.symm, h.sum, h.diag, h.le, ?_, ?_, ?_⟩, ?_⟩
  · intro x y hxy
    exact (h.conv x y hxy).trans (mul_le_mul_of_nonneg_right hc (h.nonneg _ _))
  · intro x y
    exact (h.sup x y).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  · intro x y hxy
    exact (h.sq x y hxy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (h.nonneg _ _))
  · intro h3 x y
    exact (h3 x y).trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hε 3))

/-- The torus step law has both properties with one constant. -/
private lemma torus_both (hk : KernelPiece) (h3 : Sup3TorusPiece) (hm : WalkMassPiece)
    (ht : WalkTorusPiece) (d : ℕ) (hd : 1 ≤ d) : ∃ c α₀ : ℝ, 1 ≤ c ∧ 0 < α₀ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
      Kernel (fun x y : Torus d N => torusStep α (y - x)) (torusEps d N α) c ∧
      Sup3 (fun x y : Torus d N => torusStep α (y - x)) (torusEps d N α) c := by
  obtain ⟨c₁, hc₁, hk'⟩ := hk hm ht d hd
  obtain ⟨α₁, hα₁, _, hk''⟩ := hk' 1 one_pos
  obtain ⟨c₂, α₂, _, hα₂, h3'⟩ := h3 hm ht d hd
  refine ⟨max c₁ c₂, min α₁ α₂, hc₁.trans (le_max_left _ _), lt_min hα₁ hα₂, ?_⟩
  intro α hα
  obtain ⟨N₁, hN₁⟩ := hk'' α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  obtain ⟨N₂, hN₂⟩ := h3' α ⟨hα.1, hα.2.trans (min_le_right _ _)⟩
  refine ⟨max N₁ N₂, fun N _ hN hodd => ?_⟩
  have hK := (hN₁ N ((le_max_left _ _).trans hN) hodd).2.2.1
  have h3'' := hN₂ N ((le_max_right _ _).trans hN) hodd
  refine ⟨(kernel_mono hK (le_max_left _ _)).1, fun x y => (h3'' x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg ((hK.nonneg 0 0).trans (hK.le 0 0)) 3)

theorem FirstCoefAsmPiece_holds : FirstCoefAsmPiece := by
  intro hF h1 hk h3 hm ht d hd lam hlam q hq
  obtain ⟨c, α₀, hc, hα₀, hT⟩ := torus_both hk h3 hm ht d hd
  obtain ⟨C, hC, hF'⟩ := hF lam hlam q hq c hc
  refine ⟨C, α₀, hC, hα₀, fun α hα => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hT α hα
  refine ⟨N₀, fun N _ hN hodd p hp r hr hrs => ?_⟩
  obtain ⟨hK, h3'⟩ := hN₀ N hN hodd
  set P : Torus d N → Torus d N → ℝ := fun x y => torusStep α (y - x) with hP
  set ε := torusEps d N α
  have hsum : ∑ S : Finset (Torus d N), mu P (sOf lam) p r (2 * q) 1 (S, {0}, ∅) =
      mu P (sOf lam) p r (2 * q) 1 ({0}, {0}, ∅) := by
    refine Finset.sum_eq_single _ (fun S _ hS => ?_) (by simp)
    by_contra h
    obtain ⟨v, e1, e2, _⟩ := (h1 _ P (sOf lam) p r (2 * q)).2 _ h
    exact hS (e1.trans e2.symm)
  have hlead : lead (sOf lam) p r P 0 ∅ = aZero lam p r (torusStep (d := d) (N := N) α) := by
    have h0 : ∑ i : Torus d N, (if (∅ : Finset (Torus d N)) = {i}
        then sOf lam * (1 - sOf lam) * p ^ 2 * P 0 i ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (Finset.singleton_ne_empty i).symm
    unfold lead aZero uOf
    rw [ite_eq_left rfl, h0, add_zero]
    simp only [hP, sub_zero]
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := hr
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hp.1, hp.2.le⟩
  rw [hsum, ← hlead]
  refine le_trans ?_ (hF' _ P ε p r hK h3' hp' hr' hrs 0)
  exact Finset.single_le_sum (f := fun B => |mu P (sOf lam) p r (2 * q) 1 ({0}, {0}, B) -
    lead (sOf lam) p r P 0 B|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ∅)

end Release
end StageB
end ArwLongrange
