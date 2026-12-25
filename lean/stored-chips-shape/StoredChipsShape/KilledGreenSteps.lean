import StoredChipsShape.KilledGreenFaces
import ArwStacks.HarmDiff

/-! # The difference of `S_R` at neighbours away from the faces and the origin
(`KilledGreenRegularity`, S l.373) -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (centred)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

lemma killedGreen_step {d J n : ℕ} [NeZero d] (hJ : 1 ≤ J) (hn : 1 ≤ n) {CH H : ℝ} (hH0 : 0 < H)
    (hHD : ∀ s : ℕ, 4 * 2 ^ (1 - 1) ≤ s → ∀ (x0 : Site d) (H : ℝ), 0 ≤ H → ∀ f : Site d → ℝ,
      (∀ x ∈ shift d x0 (cube d s), f x = nbrAvg f x) →
      (∀ x ∈ shift d x0 (cube d s), |f x| ≤ H ∧ ∀ p, |f (nbr x p)| ≤ H) →
      ∀ ks : List (Fin d), ks.length = 1 → ∀ x ∈ innerCube x0 s 1,
        (x + fun k => (ks.count k : ℤ)) ∈ innerCube x0 s 1 →
          |fdiff ks f x| ≤ CH * H / (s : ℝ) ^ 1)
    {s : ℕ} (hs4 : 4 ≤ s) (w : Site d) (k : Fin d)
    (hgood : ∀ z : Site d, (∀ i, |z i - w i| ≤ (s : ℤ) + 1) →
      z ∈ killBox d J n ∧ z ≠ 0 ∧ greenS d J n z ≤ H) :
    |greenS d J n (w + Pi.single k 1) - greenS d J n w| ≤ CH * H / s := by
  set x0 : Site d := fun i => w i - ((s : ℤ) - 1) / 2 with hx0
  have hcubemem : ∀ z : Site d, z ∈ shift d x0 (cube d s) ↔
      ∀ i, x0 i ≤ z i ∧ z i < x0 i + s := by
    intro z
    unfold ArwDensity.shift ArwDensity.cube
    rw [Finset.mem_map_equiv, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    change z i + -x0 i ∈ Finset.Ico (0 : ℤ) s ↔ _
    rw [Finset.mem_Ico]
    omega
  have hsZ : (4 : ℤ) ≤ s := by exact_mod_cast hs4
  have hclose : ∀ z ∈ shift d x0 (cube d s), ∀ i, |z i - w i| ≤ (s : ℤ) := by
    intro z hz i
    have h := (hcubemem z).1 hz i
    simp only [hx0] at h
    exact abs_le.2 ⟨by omega, by omega⟩
  have hval : ∀ z : Site d, (∀ i, |z i - w i| ≤ (s : ℤ) + 1) → |greenS d J n z| ≤ H := by
    intro z hz
    rw [abs_of_nonneg (killedGreen_nonneg hJ hn z)]
    exact (hgood z hz).2.2
  have hharm : ∀ z ∈ shift d x0 (cube d s),
      greenS d J n z = nbrAvg (greenS d J n) z := by
    intro z hz
    have h := hgood z fun i => (hclose z hz i).trans (by omega)
    exact killedGreen_harm hJ hn h.1 h.2.1
  have hbound : ∀ z ∈ shift d x0 (cube d s),
      |greenS d J n z| ≤ H ∧ ∀ p, |greenS d J n (nbr z p)| ≤ H := by
    intro z hz
    refine ⟨hval z fun i => (hclose z hz i).trans (by omega), fun p => hval _ fun i => ?_⟩
    have h1 := abs_le.1 (killedGreen_nbr_near z p i)
    have h2 := abs_le.1 (hclose z hz i)
    exact abs_le.2 ⟨by omega, by omega⟩
  have hcount : (w + fun j => (([k].count j : ℕ) : ℤ)) = w + Pi.single k 1 := by
    congr 1
    funext j
    by_cases h : j = k
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h]
      simp [Ne.symm h]
  have hinner : ∀ u : Site d, (∀ i, 0 ≤ u i - w i ∧ u i - w i ≤ 1) →
      u ∈ innerCube x0 s 1 := by
    intro u hu
    refine ⟨(hcubemem u).2 fun i => ?_, fun i => ?_⟩
    · have := hu i
      simp only [hx0]
      omega
    · have := hu i
      simp only [hx0, pow_one]
      have h : |2 * (u i - (w i - ((s : ℤ) - 1) / 2)) - ((s : ℤ) - 1)| ≤ 2 :=
        abs_le.2 ⟨by omega, by omega⟩
      omega
  have h1 := hinner w fun i => by omega
  have h2 := hinner (w + Pi.single k 1) fun i => by
    rw [Pi.add_apply]
    by_cases h : i = k
    · subst h
      rw [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne h]
      omega
  rw [← hcount] at h2
  have h := hHD s (by simpa using hs4) x0 H hH0.le (greenS d J n) hharm hbound [k] rfl w h1 h2
  rw [pow_one] at h
  exact h

end HeightStacks.Shape
