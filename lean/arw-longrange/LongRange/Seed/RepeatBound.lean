/-
Repeats inside the ancestor subtree have an exponential bound (line 159): each of the two new
vertices multiplies the mean of `2 ^ score` by at most `1 + p`.
-/
import LongRange.Seed.RepeatSteps

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Reps

open Coinc

variable {d : ℕ} (h H : ℕ)

variable (ν : Measure (Mark d)) [IsProbabilityMeasure ν] (π : Measure (Site d))
  [IsProbabilityMeasure π] (hν : ∀ z, ν {m | m.2.2 = z} = π {z})

include hν

variable (p : ℝ≥0∞) (hp : ∀ F : Finset (Site d), F.card ≤ 2 ^ (h + 1) → π F ≤ p)

include hp

/-- One step multiplies the mean of `2 ^ score` by at most `(1 + p) ^ 2`. -/
lemma step_le (j : ℕ) (s : Exploration d) :
    ∫⁻ ω in {ω | after Set.univ H j (rootZero ω) = s},
        2 ^ score h (after Set.univ H (j + 1) (rootZero ω))
          ∂Measure.infinitePi (fun _ : List (Fin 2) => ν)
      ≤ (1 + p) ^ 2 * (2 ^ score h s * Measure.infinitePi (fun _ : List (Fin 2) => ν)
          {ω | after Set.univ H j (rootZero ω) = s}) := by
  classical
  set μ := Measure.infinitePi (fun _ : List (Fin 2) => ν) with hμ
  set A := {ω : List (Fin 2) → Mark d | after Set.univ H j (rootZero ω) = s} with hAdef
  have hA : MeasurableSet A := meas H j (fun t => t = s) (measurableSet_singleton True) |>
    fun q => by simpa [hAdef] using q
  have h1p : (1 : ℝ≥0∞) ≤ (1 + p) ^ 2 := one_le_pow₀ le_self_add
  rcases Set.eq_empty_or_nonempty A with h0 | ⟨ω₀, hω₀⟩
  · simp [h0]
  rcases hs : s with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
  · have e : ∀ ω ∈ A, (2 : ℝ≥0∞) ^ score h (after Set.univ H (j + 1) (rootZero ω))
        = 2 ^ score h s := by
      intro ω hω
      rw [after_succ, show after Set.univ H j (rootZero ω) = s from hω, hs, revealed_stop]
    rw [setLIntegral_congr_fun hA e, setLIntegral_const, ← hs]
    exact le_mul_of_one_le_left' h1p
  have hs0 : after Set.univ H j (rootZero ω₀) = (done, (w, x) :: rest) :=
    (show _ = s from hω₀).trans hs
  have g := good H (rootZero ω₀) j
  rw [hs0] at g
  set l := (revealed s).reverse with hl
  have hlnd : (l.map Prod.fst).Nodup := by
    rw [hl, List.map_reverse, List.nodup_reverse, hs]
    exact g.nodup
  have hllen : ∀ v ∈ l, v.1.length ≤ w.length + 1 := by
    intro v hv
    rw [hl, List.mem_reverse, hs] at hv
    exact g.deep (w, x) rfl v hv
  have hnew : ∀ a : Fin 2, w ++ [a] ∉ l.map Prod.fst := by
    intro a
    rw [hl, List.map_reverse, List.mem_reverse, hs]
    exact child_new g a
  have hinv : ∀ a : Fin 2, ∀ ω m, Function.update ω (w ++ [a]) m ∈ A ↔ ω ∈ A := by
    intro a ω m
    have hr : rootZero (Function.update ω (w ++ [a]) m)
        = Function.update (rootZero ω) (w ++ [a]) m := by
      unfold rootZero
      rw [Function.update_of_ne (by simp : ([] : List (Fin 2)) ≠ w ++ [a]),
        Function.update_comm (by simp : w ++ [a] ≠ [])]
    have key : ∀ η η' : List (Fin 2) → Mark d, after Set.univ H j η = s →
        (∀ b, b ≠ w ++ [a] → η' b = η b) → after Set.univ H j η' = s := by
      intro η η' h1 h2
      rw [congr H η η' j fun v hv => h2 _ fun e => ?_, h1]
      rw [h1] at hv
      exact hnew a (List.mem_map.2 ⟨v, List.mem_reverse.2 hv, e⟩)
    change after Set.univ H j (rootZero _) = s ↔ after Set.univ H j (rootZero ω) = s
    rw [hr]
    exact ⟨fun q => key _ _ q fun b hb => (Function.update_of_ne hb _ _).symm,
      fun q => key _ _ q fun b hb => Function.update_of_ne hb _ _⟩
  set c0 := w ++ [(0 : Fin 2)] with hc0
  set c1 := w ++ [(1 : Fin 2)] with hc1
  set G : Site d → Site d → ℝ≥0∞ := fun y z =>
    2 ^ score h s * (2 ^ (if Rep h (c0, x + y) l then 1 else 0 : ℕ)
      * 2 ^ (if Rep h (c1, x + z) ((c0, x + y) :: l) then 1 else 0 : ℕ)) with hG
  have hle : ∀ ω ∈ A, (2 : ℝ≥0∞) ^ score h (after Set.univ H (j + 1) (rootZero ω))
      ≤ G (ω c0).2.2 (ω c1).2.2 := by
    intro ω hω
    have e : after Set.univ H j (rootZero ω) = s := hω
    have hz : ∀ a : Fin 2, rootZero ω (w ++ [a]) = ω (w ++ [a]) := fun a =>
      Function.update_of_ne (by simp) _ _
    set n := cnt H done w x (rootZero ω w) with hn
    have h2 : kids (rootZero ω) w x 2 = [(c0, x + (ω c0).2.2), (c1, x + (ω c1).2.2)] := by
      change [(c0, x + (rootZero ω c0).2.2), (c1, x + (rootZero ω c1).2.2)] = _
      rw [hc0, hc1, hz, hz]
    have htake : kids (rootZero ω) w x n = (kids (rootZero ω) w x 2).take n := by
      unfold kids
      rw [← List.map_take, List.take_range, min_eq_left (cnt_le H _ _ _ _)]
    have hsc : score h (after Set.univ H (j + 1) (rootZero ω))
        ≤ bad h (revealed s ++ kids (rootZero ω) w x 2).reverse := by
      have hsplit : revealed s ++ kids (rootZero ω) w x 2
          = (revealed s ++ kids (rootZero ω) w x n) ++ (kids (rootZero ω) w x 2).drop n := by
        rw [htake, List.append_assoc, List.take_append_drop]
      rw [hsplit, List.reverse_append, score, after_succ, e, hs, revealed_step, ← hn]
      exact bad_le_append h _ _
    have hval : bad h (revealed s ++ kids (rootZero ω) w x 2).reverse
        = score h s + (if Rep h (c0, x + (ω c0).2.2) l then 1 else 0 : ℕ)
          + (if Rep h (c1, x + (ω c1).2.2) ((c0, x + (ω c0).2.2) :: l) then 1 else 0 : ℕ) := by
      rw [h2, List.reverse_append]
      rfl
    refine (pow_right_mono₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hsc.trans hval.le)).trans (le_of_eq ?_)
    simp only [hG, pow_add, mul_assoc]
  refine (setLIntegral_mono_ae' hA (ae_of_all _ hle)).trans ?_
  rw [two_steps ν π hν c0 c1 (by simp [hc0, hc1]) A hA (hinv 0) (hinv 1) G, ← hs,
    ← mul_assoc ((1 + p) ^ 2), mul_comm (μ A)]
  refine mul_le_mul_left ?_ _
  have hin : ∀ y, ∫⁻ z, G y z ∂π
      ≤ 2 ^ score h s * (2 ^ (if Rep h (c0, x + y) l then 1 else 0 : ℕ) * (1 + p)) := by
    intro y
    simp only [hG]
    rw [lintegral_const_mul _ (measurable_of_countable _),
      lintegral_const_mul _ (measurable_of_countable _)]
    gcongr
    refine rep_le h π p hp c1 x _ ?_ fun v hv => ?_
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨hnew 0, hlnd⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · simp [hc0, hc1]
      · simpa [hc1] using hllen v hv
  refine (lintegral_mono hin).trans ?_
  rw [lintegral_const_mul _ (measurable_of_countable _),
    lintegral_mul_const _ (measurable_of_countable _), pow_two, mul_comm ((1 + p) * (1 + p))]
  gcongr
  exact rep_le h π p hp c0 x l hlnd fun v hv => by simpa [hc0] using hllen v hv

/-- The mean of `2 ^ score` after `j` steps. -/
lemma mean_le (j : ℕ) :
    ∫⁻ ω, 2 ^ score h (after Set.univ H j (rootZero ω))
        ∂Measure.infinitePi (fun _ : List (Fin 2) => ν) ≤ (1 + p) ^ (2 * j) := by
  set μ := Measure.infinitePi (fun _ : List (Fin 2) => ν) with hμ
  induction j with
  | zero =>
    have e : ∀ ω : List (Fin 2) → Mark d, score h (after Set.univ H 0 (rootZero ω)) = 0 := by
      intro ω
      simp [after, score, revealed, bad, Rep]
    simp [e]
  | succ j ih =>
    have hm : ∀ s : Exploration d,
        MeasurableSet {ω : List (Fin 2) → Mark d | after Set.univ H j (rootZero ω) = s} :=
      fun s => by simpa using meas H j (fun t => t = s) (measurableSet_singleton True)
    have hdec : ∀ f : (List (Fin 2) → Mark d) → ℝ≥0∞, ∫⁻ ω, f ω ∂μ
        = ∑' s : Exploration d, ∫⁻ ω in {ω | after Set.univ H j (rootZero ω) = s}, f ω ∂μ := by
      intro f
      rw [← lintegral_iUnion hm, show (⋃ s : Exploration d,
          {ω : List (Fin 2) → Mark d | after Set.univ H j (rootZero ω) = s}) = Set.univ from
        Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨_, rfl⟩, setLIntegral_univ]
      intro a b hab
      exact Set.disjoint_left.2 fun ω ha hb => hab (ha.symm.trans hb)
    have hold : ∫⁻ ω, 2 ^ score h (after Set.univ H j (rootZero ω)) ∂μ
        = ∑' s : Exploration d, 2 ^ score h s * μ {ω | after Set.univ H j (rootZero ω) = s} := by
      rw [hdec]
      refine tsum_congr fun s => ?_
      rw [setLIntegral_congr_fun (hm s) (g := fun _ => (2 : ℝ≥0∞) ^ score h s)
        (fun ω hω => by rw [show after Set.univ H j (rootZero ω) = s from hω]), setLIntegral_const]
    rw [hdec]
    refine (ENNReal.tsum_le_tsum fun s => step_le h H ν π hν p hp j s).trans ?_
    rw [ENNReal.tsum_mul_left, ← hold, mul_add, mul_one, pow_add, mul_comm]
    gcongr

/-- **The exponential bound for repeats.** -/
lemma tail_le (j B : ℕ) :
    Measure.infinitePi (fun _ : List (Fin 2) => ν)
        {ω | B ≤ score h (after Set.univ H j (rootZero ω))} * 2 ^ B ≤ (1 + p) ^ (2 * j) := by
  rw [mul_comm]
  refine le_trans ?_ (mean_le h H ν π hν p hp j)
  refine le_trans (mul_le_mul_right (measure_mono fun ω hω => ?_) _)
    (mul_meas_ge_le_lintegral (meas H j fun t => (2 : ℝ≥0∞) ^ score h t) (2 ^ B))
  exact pow_right_mono₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hω

end Reps
end StageB
end ArwLongrange
