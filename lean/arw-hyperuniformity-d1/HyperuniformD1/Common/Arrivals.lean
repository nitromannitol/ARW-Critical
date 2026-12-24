import HyperuniformD1.FirstBound.Steps
import ArwStacks.LeastSolves
import ArwStacks.PopCompare

/-! Conservation of particles at one site, and the flux of equal inputs. -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Classical
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The signed sum of a function of the letters, over the first `l` of them. -/
noncomputable def arrivalSum (s : ℤ → Bool) (l : ℤ) (f : Bool → ℤ) : ℤ :=
  (∑ k ∈ Finset.Ioc 0 l, f (s k)) - ∑ k ∈ Finset.Ioc l 0, f (s k)

lemma count_eq_arrivalSum (s : ℤ → Bool) (S : Set Bool) (l : ℤ) :
    ArwStacks.count s S l = arrivalSum s l (fun a => if a ∈ S then 1 else 0) := by
  unfold ArwStacks.count arrivalSum
  congr 1

/-- At one site every jump goes to a neighbour or leaves through one of the two ends. -/
lemma lineZ_count_balance (n : ℕ) (i : Fin n) (s : ℤ → Bool) (l : ℤ) :
    l = (∑ j, ArwStacks.count s {a | (lineZ n).head i a = some j} l)
      + (if i.1 = 0 then ArwStacks.count s {false} l else 0)
      + (if i.1 + 1 = n then ArwStacks.count s {true} l else 0) := by
  have hsum : ∀ g : Fin n → Bool → ℤ,
      ∑ j, arrivalSum s l (g j) = arrivalSum s l (fun a => ∑ j, g j a) := by
    intro g
    unfold arrivalSum
    rw [Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_comm
  have hadd : ∀ f g : Bool → ℤ,
      arrivalSum s l f + arrivalSum s l g = arrivalSum s l (fun a => f a + g a) := by
    intro f g
    unfold arrivalSum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hif : ∀ (c : Prop) [Decidable c] (f : Bool → ℤ),
      (if c then arrivalSum s l f else 0) = arrivalSum s l (fun a => if c then f a else 0) := by
    intro c _ f
    split_ifs <;> simp [arrivalSum]
  have hone : arrivalSum s l (fun _ => 1) = l := by
    simp [arrivalSum]
  simp only [count_eq_arrivalSum, hsum, hif, hadd]
  refine hone.symm.trans (congrArg _ (funext fun a => ?_))
  cases a
  · by_cases h : i.1 = 0
    · have h' : ∀ j : Fin n, (lineZ n).head i false ≠ some j := fun j => by simp [lineZ, h]
      simp [h', h]
    · have h' : (lineZ n).head i false
          = some ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by simp [lineZ, h]
      simp [h', h]
  · by_cases h : i.1 + 1 < n
    · have h' : (lineZ n).head i true = some ⟨i.1 + 1, h⟩ := by simp [lineZ, h]
      simp [h', show i.1 + 1 ≠ n by omega]
    · have h' : ∀ j : Fin n, (lineZ n).head i true ≠ some j := fun j => by simp [lineZ, h]
      simp [h', show i.1 + 1 = n by have := i.2; omega]

theorem fluxAt_self (h : ℤ → ℤ) (u j : ℤ) (i : ℕ) : fluxAt h h u j i = j := by
  simp [fluxAt]

end ArwHyper
