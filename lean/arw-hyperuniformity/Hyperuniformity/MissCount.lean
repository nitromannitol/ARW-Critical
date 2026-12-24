/-
The arrivals under a drive and their mean (l.640-646): almost surely the arrivals at a site are the
particles added there and the counted jumps into it, so their mean follows from the mean number of
jumps through each letter and the equation `G = I + G P` of the Green matrix.
-/
import Hyperuniformity.MissSteps
import Hyperuniformity.RestrictedCount
import ArwStacks.PopStops

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical Matrix

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

open Sys

private lemma count_of_nonneg {α : Type*} (s : ℤ → α) (T : Set α) {n : ℤ}
    (hn : 0 ≤ n) : ArwStacks.count s T n
      = ∑ k ∈ Finset.Ioc 0 n, if s k ∈ T then (1 : ℤ) else 0 := by
  unfold ArwStacks.count
  rw [Finset.Ioc_eq_empty_of_le hn, Finset.sum_empty, sub_zero]

private lemma count_letters {α : Type*} [DecidableEq α] (s : ℤ → α) (F : Finset α) (T : Set α)
    (hT : ∀ a, a ∈ T ↔ a ∈ F) {n : ℤ} (hn : 0 ≤ n) :
    ArwStacks.count s T n = ∑ a ∈ F, ArwStacks.count s {a} n := by
  classical
  simp only [count_of_nonneg s _ hn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq, hT]

private lemma head_eq_some (d : ℕ) [NeZero d] (V : Finset (Site d)) (k j : V) (a : Fin d × Bool) :
    (gridNet d V).head k a = some j ↔ a ∈ marksInto d V (j : Site d) k := by
  simp only [marksInto, Finset.mem_filter, Finset.mem_univ, true_and]
  change (if h : nbr (k : Site d) a ∈ V then some (⟨_, h⟩ : V) else none) = some j ↔ _
  split_ifs with h
  · simp [Subtype.ext_iff]
  · simp only [false_iff]
    exact fun e => h (e ▸ j.2)

theorem MissArrivals_holds : MissArrivals := by
  intro sh re d _ lam hlam V h hh
  have hs := Restricted.ae_solution (gridSys d V lam hlam) sh re h hh
  have hls : LeastSolves (gridNet d V) :=
    (sh.1 (gridSys d V lam hlam) (iidBits fun _ => sleep lam)).2.2.2.2.2.1
  filter_upwards [hs] with ω ⟨hleast, h0⟩
  change IsLeast {z | h ≤ (gridNet d V).H ω z} ((gridNet d V).zL ω h) at hleast
  change 0 ≤ (gridNet d V).zL ω h at h0
  have hH := (hls ω h ((gridNet d V).zL ω h)).2.2 hleast
  set z := (gridNet d V).zL ω h with hz
  have hn : ∀ k : V, 0 ≤ dL ω.2 z k := by
    intro k
    have e : z = fun k => ((z k).toNat : ℤ) := funext fun k => (Int.toNat_of_nonneg (h0 k)).symm
    rw [e]
    exact Restricted.dL_nat_nonneg (gridSys d V lam hlam) ω.2 (fun k => (z k).toNat) k
  refine ⟨fun k a => ?_, fun j => ?_⟩
  · unfold outCount
    rw [count_of_nonneg _ _ (hn k)]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · have h1 := congrFun hH j
    simp only [Net.H, Pi.sub_apply, Net.arr] at h1
    have h2 : ∑ k : V, ArwStacks.count (ω.1 k) {a | (gridNet d V).head k a = some j} (dL ω.2 z k)
        = ∑ k : V, ∑ a ∈ marksInto d V (j : Site d) k, outCount ω z k a :=
      Finset.sum_congr rfl fun k _ =>
        count_letters _ _ _ (fun a => head_eq_some d V k j a) (hn k)
    rw [h2] at h1
    omega

theorem MissMean_holds : MissMean := by
  intro sh re d _ lam hlam V i L hfar k
  set t : V → ℤ := drive d L V k with ht
  have ht0 : 0 ≤ t := by
    intro j
    show (0 : ℤ) ≤ if (j : Site d) = far d L then (k : ℤ) else 0
    split_ifs <;> simp
  have hti : t i = 0 := ite_eq_right hfar
  have htr : (gridNet d V).Transient := GridTransient_holds d V
  have hst : Stationary (iidBits fun _ : V => sleep lam) :=
    (sh.1 (gridSys d V lam hlam) (iidBits fun _ => sleep lam)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      (gridSys d V lam hlam).s
  have hm : MeanLetterJumps (V := V) (A := fun _ => Fin d × Bool) :=
    (re (gridSys d V lam hlam) (iidBits fun _ => sleep lam)).2.2.2.2.2.2.2.2.2
  have hml := hm (gridNet d V) (iidBits fun _ => sleep lam) hst htr t
  change Integrable (fun ω => ((gridNet d V).zL ω t i : ℝ)) (gridLaw d V lam) ∧
    ∫ ω, ((gridNet d V).zL ω t i : ℝ) ∂gridLaw d V lam = _
  have hae : (fun ω => ((gridNet d V).zL ω t i : ℝ)) =ᵐ[gridLaw d V lam]
      fun ω => ∑ m : V, ∑ a ∈ marksInto d V (i : Site d) m,
        (outCount ω ((gridNet d V).zL ω t) m a : ℝ) := by
    filter_upwards [MissArrivals_holds sh re d lam hlam V t ht0] with ω ⟨_, h⟩
    rw [h i, hti, zero_add]
    push_cast
    rfl
  have hint : ∀ (m : V) (a : Fin d × Bool), Integrable
      (fun ω => (outCount ω ((gridNet d V).zL ω t) m a : ℝ)) (gridLaw d V lam) :=
    fun m a => (hml m a).1
  refine ⟨(integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun a _ => hint m a).congr
    hae.symm, ?_⟩
  have hP : ∀ m : V, ∑ a ∈ marksInto d V (i : Site d) m, ((gridNet d V).p m a).toReal
      = (gridNet d V).P m i := by
    intro m
    simp only [Net.P, Matrix.of_apply, head_eq_some]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hE : ∫ ω, ((gridNet d V).zL ω t i : ℝ) ∂gridLaw d V lam
      = ∑ m : V, (gridNet d V).P m i * ∑ j, (gridNet d V).green j m * (t j : ℝ) := by
    rw [integral_congr_ae hae, integral_finsetSum _ fun m _ =>
      integrable_finsetSum _ fun a _ => hint m a]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun a _ => hint m a, ← hP m, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => (hml m a).2
  have hGP : (gridNet d V).green * (gridNet d V).P = (gridNet d V).green - 1 := by
    have h : (gridNet d V).green * (1 - (gridNet d V).P) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Stops.det_ne_zero _ htr))
    rw [Matrix.mul_sub, Matrix.mul_one] at h
    rw [← h]
    exact (sub_sub_cancel _ _).symm
  have hsum : ∑ m : V, (gridNet d V).P m i * ∑ j, (gridNet d V).green j m * (t j : ℝ)
      = ∑ j : V, (t j : ℝ) * (gridNet d V).green j i := by
    have hrow : ∀ j : V, (t j : ℝ) * ∑ m, (gridNet d V).green j m * (gridNet d V).P m i
        = (t j : ℝ) * (gridNet d V).green j i := by
      intro j
      rw [← Matrix.mul_apply, hGP, Matrix.sub_apply, Matrix.one_apply]
      split_ifs with hj
      · rw [hj, hti, Int.cast_zero, zero_mul, zero_mul]
      · rw [sub_zero]
    simp only [← hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
  have hgreen : (gridNet d V).green = greenMat d V := by
    unfold Net.green greenMat
    rw [GridNetWalk_holds d V]
  rw [hE, hsum, hgreen]
  have htj : ∀ j : V, (t j : ℝ) = if (j : Site d) = far d L then (k : ℝ) else 0 := by
    intro j
    show (((if (j : Site d) = far d L then (k : ℤ) else 0) : ℤ) : ℝ) = _
    split_ifs <;> simp
  simp only [htj, ite_mul, zero_mul]
  unfold greenAt
  by_cases hf : far d L ∈ V
  · rw [dite_eq_left ⟨hf, i.2⟩, Finset.sum_eq_single (⟨far d L, hf⟩ : V)]
    · rw [ite_eq_left rfl]
    · exact fun j _ hj => ite_eq_right fun e => hj (Subtype.ext e)
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [dite_eq_right fun h => hf h.1, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : (j : Site d) ≠ far d L := fun e => hf (e ▸ j.2)
    exact ite_eq_right hj

end ArwLower
