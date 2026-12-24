import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import ArwStacks.LeastSolves
import ArwStacks.PopCompare

/-!
Lines 406-410: at zero inputs and zero source the responses are nonnegative and
their sum is the number of sleepers left behind.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal Classical

namespace ArwHyper

/-- The signed sum of a function of the letters, over the first `l` of them. -/
private noncomputable def P1_Zero_sig (s : ℤ → Bool) (l : ℤ) (f : Bool → ℤ) : ℤ :=
  (∑ k ∈ Finset.Ioc 0 l, f (s k)) - ∑ k ∈ Finset.Ioc l 0, f (s k)

private lemma P1_Zero_count (s : ℤ → Bool) (S : Set Bool) (l : ℤ) :
    ArwStacks.count s S l = P1_Zero_sig s l (fun a => if a ∈ S then 1 else 0) := by
  unfold ArwStacks.count P1_Zero_sig
  congr 1

/-- At one site every jump goes to a neighbour or leaves through one of the two ends. -/
private lemma P1_Zero_local (n : ℕ) (i : Fin n) (s : ℤ → Bool) (l : ℤ) :
    l = (∑ j, ArwStacks.count s {a | (lineZ n).head i a = some j} l)
      + (if i.1 = 0 then ArwStacks.count s {false} l else 0)
      + (if i.1 + 1 = n then ArwStacks.count s {true} l else 0) := by
  have hsum : ∀ g : Fin n → Bool → ℤ,
      ∑ j, P1_Zero_sig s l (g j) = P1_Zero_sig s l (fun a => ∑ j, g j a) := by
    intro g
    unfold P1_Zero_sig
    rw [Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_comm
  have hadd : ∀ f g : Bool → ℤ,
      P1_Zero_sig s l f + P1_Zero_sig s l g = P1_Zero_sig s l (fun a => f a + g a) := by
    intro f g
    unfold P1_Zero_sig
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hif : ∀ (c : Prop) [Decidable c] (f : Bool → ℤ),
      (if c then P1_Zero_sig s l f else 0) = P1_Zero_sig s l (fun a => if c then f a else 0) := by
    intro c _ f
    split_ifs <;> simp [P1_Zero_sig]
  have hone : P1_Zero_sig s l (fun _ => 1) = l := by
    simp [P1_Zero_sig]
  simp only [P1_Zero_count, hsum, hif, hadd]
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

theorem P1_Zero_holds (𝓜 : Set Model) : P1_Zero 𝓜 := by
  intro hL ω hω u n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : ∀ v : ℤ, respS 0 ω v 0 0 0 = (0, 0) := fun v => by simp [respS, outS]
    refine ⟨by simp [h], by simp [h], by simp [h], fun _ => ?_⟩
    simp [h, cnt]
  have hsolves : LeastSolves (lineZ n) := LeastSolves_holds (lineZ n)
  have ht : srcAt 0 u n 0 0 = 0 := by
    funext i
    simp [srcAt]
  have hys : ysolS 0 ω u n 0 0 = (lineZ n).ysol (restr u n ω) 0 := by
    unfold ysolS
    rw [ht]
  set σ := restr u n ω with hσ
  set z := (lineZ n).zsol σ 0 with hzdef
  have hex : ∃ z, IsLeast {z | (lineZ n).Super σ 0 z} z := hω u n 0
  have hz : IsLeast {z | (lineZ n).Super σ 0 z} z := by
    rw [hzdef]
    unfold Net.zsol least
    rw [dite_eq_left hex]
    exact hex.choose_spec
  set y : Fin n → ℤ := dep σ.2 z with hy
  have hysol : (lineZ n).ysol σ 0 = y := rfl
  have h0 : (lineZ n).Super σ 0 0 := by
    intro j
    rw [Pi.zero_apply, zero_add]
    refine Finset.sum_nonpos fun i _ => ?_
    refine (Least.count_mono _ _ ?_).trans_eq (Compare.count_zero _ _)
    unfold dep bit
    simp only [Pi.sub_apply, Pi.zero_apply]
    split_ifs <;> omega
  have hzle : z ≤ 0 := hz.2 h0
  have hyle : ∀ i, y i ≤ 0 := fun i => by
    have h1 : z i ≤ 0 := hzle i
    have h2 : y i = z i - bit σ.2 z i := rfl
    have h3 : 0 ≤ bit σ.2 z i := by
      unfold bit
      split_ifs <;> omega
    omega
  set l0 : Fin n := ⟨0, hn⟩ with hl0
  set l1 : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ with hl1
  set o1 : ℤ := ArwStacks.count (σ.1 l0) {false} (y l0) with ho1
  set o2 : ℤ := ArwStacks.count (σ.1 l1) {true} (y l1) with ho2
  have hs0 : σ.1 l0 = ω.1 (u + 1) := by
    funext k
    change ω.1 (u + 1 + ((0 : ℕ) : ℤ)) k = _
    rw [Nat.cast_zero, add_zero]
  have hs1 : σ.1 l1 = ω.1 (u + n) := by
    funext k
    change ω.1 (u + 1 + ((n - 1 : ℕ) : ℤ)) k = _
    rw [show u + 1 + ((n - 1 : ℕ) : ℤ) = u + n by omega]
  have hout : outS 0 ω u n 0 0 = (o1, o2) := by
    unfold outS
    rw [dite_eq_left hn, hys, hysol, ho1, ho2, hs0, hs1]
  have h1 : o1 ≤ 0 := (Least.count_mono _ _ (hyle l0)).trans_eq (Compare.count_zero _ _)
  have h2 : o2 ≤ 0 := (Least.count_mono _ _ (hyle l1)).trans_eq (Compare.count_zero _ _)
  have heq : ∀ j, (lineZ n).arr σ.1 y j = z j := fun j => by
    have h := (hsolves σ 0 z).1 hz j
    rwa [Pi.zero_apply, zero_add] at h
  have hsum : ∑ i, y i = (∑ j, z j) + o1 + o2 := by
    refine (Finset.sum_congr rfl fun i _ => P1_Zero_local n i (σ.1 i) (y i)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    congr 1
    · exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => heq j)
    · rw [Finset.sum_eq_single l0]
      · exact ite_eq_left rfl
      · intro i _ hi
        exact ite_eq_right fun h => hi (Fin.ext h)
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single l1]
      · exact ite_eq_left (show n - 1 + 1 = n by omega)
      · intro i _ hi
        refine ite_eq_right fun h => hi (Fin.ext ?_)
        change i.1 = n - 1
        omega
      · exact fun h => absurd (Finset.mem_univ _) h
  set N : ℕ := (Finset.univ.filter fun i => σ.2 i (z i) = true).card with hN
  have hbit : ∑ i, y i = (∑ j, z j) - (N : ℤ) := by
    have h : ∑ i, bit σ.2 z i = (N : ℤ) := by
      unfold bit
      rw [Finset.sum_boole]
    rw [← h, ← Finset.sum_sub_distrib]
    rfl
  have hNn : N ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hresp : respS 0 ω u n 0 0 = (((0 - o1 : ℤ) : ℝ), ((0 - o2 : ℤ) : ℝ)) := by
    unfold respS
    rw [hout]
  rw [hresp]
  refine ⟨?_, ?_, ?_, fun hu => ?_⟩
  · dsimp only
    exact_mod_cast (show (0 : ℤ) ≤ 0 - o1 by omega)
  · dsimp only
    exact_mod_cast (show (0 : ℤ) ≤ 0 - o2 by omega)
  · dsimp only
    exact_mod_cast (show (0 - o1) + (0 - o2) ≤ (n : ℤ) by omega)
  · have h5 : cnt (termBits ω n) = N := by
      subst hu
      rfl
    have h6 : respS 0 ω 0 n 0 0 = (((0 - o1 : ℤ) : ℝ), ((0 - o2 : ℤ) : ℝ)) := by
      subst hu
      exact hresp
    rw [h6, h5]
    dsimp only
    exact_mod_cast (show (0 - o1) + (0 - o2) = (N : ℤ) by omega)

end ArwHyper
