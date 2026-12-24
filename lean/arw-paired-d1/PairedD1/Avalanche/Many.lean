/-
`ManyPiece` (`Avalanche/Statements.lean`): enough artificial jumps occur (lines 1905-1909). One walker in `[0, h]`
from `h - 1` leaves at `h` with probability `1 - 1/h`; its length has mean at least `h/4` on that
event and second moment at most `h³/2`. The walkers are independent, so a second moment bound for
the sum of the lengths under the conditioning gives the claim.
-/
import PairedD1.Avalanche.WalkMeas

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwPaired

namespace Av.Many

open WalkMeas

attribute [local instance] fair_prob

/-! ### The first step -/

lemma iter_shift (lo hi : ℤ) (l : Lists) (d : ℤ → ℕ) (p : ℤ) (c : ℤ → ℕ) (t : ℕ) :
    (jump lo hi l)^[t] (p, d + c)
      = (((jump lo hi (unused l d))^[t] (p, c)).1, d + ((jump lo hi (unused l d))^[t] (p,
          c)).2) := by
  have one : ∀ (p : ℤ) (c : ℤ → ℕ), jump lo hi l (p, d + c)
      = ((jump lo hi (unused l d) (p, c)).1, d + (jump lo hi (unused l d) (p, c)).2) := by
    intro p c
    unfold jump unused
    dsimp only
    split_ifs
    · refine Prod.ext rfl ?_
      funext y
      simp only [Pi.add_apply, Function.update_apply]
      split_ifs with h
      · subst h; omega
      · rfl
    · rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, one]

lemma step_point (lo hi x : ℤ) (l : Lists) (h1 : lo < x) (h2 : x < hi)
    (hne : (outTimes lo hi l (x, fun _ => 0)).Nonempty) :
    exitTime lo hi x l
        = exitTime lo hi (x + cond (l x 0) 1 (-1)) (unused l (Pi.single x 1)) + 1 ∧
      exitEnd lo hi x l = exitEnd lo hi (x + cond (l x 0) 1 (-1)) (unused l (Pi.single x 1)) := by
  set x' := x + cond (l x 0) 1 (-1) with hx'
  set d : ℤ → ℕ := Pi.single x 1 with hd
  set l' := unused l d with hl'
  have h0 : jump lo hi l (x, fun _ => 0) = (x', d + fun _ => 0) := by
    unfold jump
    rw [ite_eq_left ⟨h1, h2⟩]
    refine Prod.ext rfl ?_
    funext y
    simp only [hd, Function.update_apply, Pi.add_apply, Pi.single_apply, add_zero]
  have hit : ∀ t, ((jump lo hi l)^[t + 1] (x, fun _ => 0)).1
      = ((jump lo hi l')^[t] (x', fun _ => 0)).1 := by
    intro t
    rw [Function.iterate_succ_apply, h0, iter_shift]
  have hmem : ∀ t, t + 1 ∈ outTimes lo hi l (x, fun _ => 0)
      ↔ t ∈ outTimes lo hi l' (x', fun _ => 0) := by
    intro t
    simp only [outTimes, Set.mem_ofPred_eq, hit]
  have hz : (0 : ℕ) ∉ outTimes lo hi l (x, fun _ => 0) := by
    simp only [outTimes, Set.mem_ofPred_eq, Function.iterate_zero, id_eq, not_not]
    exact ⟨h1, h2⟩
  have hsucc : ∀ n ∈ outTimes lo hi l (x, fun _ => 0), ∃ k, n = k + 1 := by
    intro n hn
    rcases n with _ | k
    · exact absurd hn hz
    · exact ⟨k, rfl⟩
  have hne' : (outTimes lo hi l' (x', fun _ => 0)).Nonempty := by
    obtain ⟨n, hn⟩ := hne
    obtain ⟨k, rfl⟩ := hsucc n hn
    exact ⟨k, (hmem k).1 hn⟩
  have hT : exitTime lo hi x l = exitTime lo hi x' l' + 1 := by
    unfold exitTime
    refine le_antisymm (Nat.sInf_le ((hmem _).2 (Nat.sInf_mem hne'))) ?_
    obtain ⟨k, hk⟩ := hsucc _ (Nat.sInf_mem hne)
    have := Nat.sInf_le ((hmem k).1 (hk ▸ Nat.sInf_mem hne))
    omega
  refine ⟨hT, ?_⟩
  change ((jump lo hi l)^[exitTime lo hi x l] (x, fun _ => 0)).1
    = ((jump lo hi l')^[exitTime lo hi x' l'] (x', fun _ => 0)).1
  rw [hT, hit]

/-- The first direction at `x` is a fair bit, independent of the lists that remain. -/
lemma split (hW : WalkFresh) (x : ℤ) (G : ℤ → Lists → ℝ≥0∞) (hG : ∀ z, Measurable (G z)) :
    ∫⁻ l, G (x + cond (l x 0) 1 (-1)) (unused l (Pi.single x 1)) ∂fair
      = 2⁻¹ * ∫⁻ r, G (x + 1) r ∂fair + 2⁻¹ * ∫⁻ r, G (x - 1) r ∂fair := by
  have hstep : ∀ l : Lists, walk (x - 1) (x + 1) l (x, fun _ => 0)
      = (x + cond (l x 0) 1 (-1), Pi.single x 1) := by
    intro l
    have h0 : jump (x - 1) (x + 1) l (x, fun _ => 0)
        = (x + cond (l x 0) 1 (-1), Pi.single x 1) := by
      unfold jump
      rw [ite_eq_left ⟨by dsimp only; omega, by dsimp only; omega⟩]
      refine Prod.ext rfl ?_
      funext y
      simp only [Function.update_apply, Pi.single_apply, zero_add]
    have h1 : sInf (outTimes (x - 1) (x + 1) l (x, fun _ => 0)) = 1 := by
      have m1 : 1 ∈ outTimes (x - 1) (x + 1) l (x, fun _ => 0) := by
        simp only [outTimes, Set.mem_ofPred_eq, Function.iterate_one, h0]
        cases l x 0 <;> simp
      have m0 : (0 : ℕ) ∉ outTimes (x - 1) (x + 1) l (x, fun _ => 0) := by
        simp only [outTimes, Set.mem_ofPred_eq, Function.iterate_zero, id_eq, not_not]
        omega
      refine le_antisymm (Nat.sInf_le m1) (Nat.one_le_iff_ne_zero.2 fun h => ?_)
      have := Nat.sInf_mem (s := outTimes (x - 1) (x + 1) l (x, fun _ => 0)) ⟨1, m1⟩
      rw [h] at this
      exact m0 this
    unfold walk
    rw [h1, Function.iterate_one, h0]
  set ws : List (ℤ × ℤ) := [(x, x + 1)] with hws
  have hlaw := hW.2 (x - 1) ws (by
    intro w hw
    rw [hws, List.mem_singleton] at hw
    subst hw
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
  set f : Lists → (Fin ws.length → ℤ × (ℤ → ℕ)) × Lists := fun l =>
    (fun i : Fin ws.length => (walks (x - 1) l ws fun _ => 0).1[i.1]?.getD (0, fun _ => 0),
      unused l (walks (x - 1) l ws fun _ => 0).2) with hf
  set ν : Fin ws.length → Measure (ℤ × (ℤ → ℕ)) := fun i =>
    Measure.map (fun l => walk (x - 1) ws[i].2 l (ws[i].1, fun _ => 0)) fair with hν
  have hνp : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (meas_walk _ _ _).aemeasurable).2 inferInstance
  have hfm : AEMeasurable f fair := (meas_pair (x - 1) ws).aemeasurable
  let i0 : Fin ws.length := ⟨0, by simp [hws]⟩
  have hval : ∀ l : Lists, ((f l).1 i0).1 = x + cond (l x 0) 1 (-1) ∧
      (f l).2 = unused l (Pi.single x 1) := by
    intro l
    have h : walks (x - 1) l ws (fun _ => 0)
        = ([(x + cond (l x 0) 1 (-1), Pi.single x 1)], Pi.single x 1) := by
      rw [hws]
      simp only [walks, hstep, Nat.sub_zero]
    constructor
    · simp [hf, h, i0]
    · simp [hf, h]
  set g : ℤ → ℝ≥0∞ := fun z => ∫⁻ r, G z r ∂fair with hg
  have hGm : Measurable fun q : (Fin ws.length → ℤ × (ℤ → ℕ)) × Lists => G (q.1 i0).1 q.2 := by
    have : Measurable fun p : ℤ × Lists => G p.1 p.2 := measurable_from_prod_countable_right hG
    exact this.comp ((measurable_fst.comp ((measurable_pi_apply i0).comp measurable_fst)).prodMk
      measurable_snd)
  have e1 : ∫⁻ l, G (x + cond (l x 0) 1 (-1)) (unused l (Pi.single x 1)) ∂fair
      = ∫⁻ l, g (x + cond (l x 0) 1 (-1)) ∂fair := by
    have a1 : ∫⁻ l, G (x + cond (l x 0) 1 (-1)) (unused l (Pi.single x 1)) ∂fair
        = ∫⁻ q, G (q.1 i0).1 q.2 ∂(fair.map f) := by
      rw [lintegral_map' hGm.aemeasurable hfm]
      exact lintegral_congr fun l => by rw [(hval l).1, (hval l).2]
    have a2 : ∫⁻ q, G (q.1 i0).1 q.2 ∂(fair.map f) = ∫⁻ w, g (w i0).1 ∂(Measure.pi ν) := by
      rw [hlaw, lintegral_prod _ hGm.aemeasurable]
    have a3 : ∫⁻ w, g (w i0).1 ∂(Measure.pi ν) = ∫⁻ v, g v.1 ∂(ν i0) :=
      (measurePreserving_eval ν i0).lintegral_comp
        ((measurable_of_countable g).comp measurable_fst)
    have a4 : ∫⁻ v, g v.1 ∂(ν i0) = ∫⁻ l, g (x + cond (l x 0) 1 (-1)) ∂fair := by
      have e : ν i0 = fair.map (fun l => walk (x - 1) (x + 1) l (x, fun _ => 0)) := rfl
      rw [e]
      refine (lintegral_map ((measurable_of_countable g).comp measurable_fst)
        (meas_walk _ _ _)).trans (lintegral_congr fun l => ?_)
      simp only [Function.comp_apply, hstep]
    rw [a1, a2, a3, a4]
  set A : Set Lists := {l | l x 0 = true} with hA
  have hAm : MeasurableSet A := by
    have m : Measurable fun l : Lists => l x 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply x)
    exact m (MeasurableSet.singleton true)
  have hAp : fair A = 2⁻¹ := by
    have h := (hW.1 (x - 1) x (x + 1) (by omega) (by omega)).2
    have e : {l : Lists | (walk (x - 1) (x + 1) l (x, fun _ => 0)).1 = x + 1} = A := by
      ext l
      simp only [Set.mem_ofPred_eq, hstep, hA]
      cases l x 0 <;> simp
    have h2 : ((x : ℝ) - ((x - 1 : ℤ) : ℝ)) / (((x + 1 : ℤ) : ℝ) - ((x - 1 : ℤ) : ℝ)) = 2⁻¹ := by
      push_cast; ring
    rw [e, h2] at h
    rw [← ofReal_measureReal (measure_ne_top fair A), h,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hAc : fair Aᶜ = 2⁻¹ := by
    rw [prob_compl_eq_one_sub hAm, hAp, ENNReal.one_sub_inv_two]
  rw [e1]
  have e2 : (fun l : Lists => g (x + cond (l x 0) 1 (-1)))
      = fun l => A.indicator (fun _ => g (x + 1)) l + Aᶜ.indicator (fun _ => g (x - 1)) l := by
    funext l
    by_cases h : l x 0 = true
    · have hl : l ∈ A := h
      simp [hl, h]
    · have hl : l ∉ A := h
      rw [Bool.not_eq_true] at h
      simp [hl, h, sub_eq_add_neg]
  rw [e2, lintegral_add_left (measurable_const.indicator hAm), lintegral_indicator_const hAm,
    lintegral_indicator_const hAm.compl, hAp, hAc, mul_comm, mul_comm (g (x - 1))]

lemma first_step (hW : WalkFresh) (lo hi x : ℤ) (h1 : lo < x) (h2 : x < hi)
    (Φ : ℕ → ℤ → ℝ≥0∞) :
    ∫⁻ l, Φ (exitTime lo hi x l) (exitEnd lo hi x l) ∂fair
      = 2⁻¹ * ∫⁻ l, Φ (exitTime lo hi (x + 1) l + 1) (exitEnd lo hi (x + 1) l) ∂fair
        + 2⁻¹ * ∫⁻ l, Φ (exitTime lo hi (x - 1) l + 1) (exitEnd lo hi (x - 1) l) ∂fair := by
  have hG : ∀ z : ℤ, Measurable fun r : Lists => Φ (exitTime lo hi z r + 1) (exitEnd lo hi z
      r) := by
    intro z
    exact (measurable_of_countable fun p : ℕ × ℤ => Φ (p.1 + 1) p.2).comp
      ((meas_exitTime lo hi z).prodMk (meas_exitEnd lo hi z))
  rw [← split hW x (fun z r => Φ (exitTime lo hi z r + 1) (exitEnd lo hi z r)) hG]
  refine lintegral_congr_ae ?_
  filter_upwards [(hW.1 lo x hi h1 h2).1] with l hl
  obtain ⟨a, b⟩ := step_point lo hi x l h1 h2 hl
  rw [a, b]

/-! ### The moments of one walk -/

lemma exit_out (lo hi x : ℤ) (h : ¬ (lo < x ∧ x < hi)) (l : Lists) :
    exitTime lo hi x l = 0 ∧ exitEnd lo hi x l = x := by
  have h0 : (0 : ℕ) ∈ outTimes lo hi l (x, fun _ => 0) := h
  have hT : exitTime lo hi x l = 0 := Nat.le_zero.1 (Nat.sInf_le h0)
  refine ⟨hT, ?_⟩
  change ((jump lo hi l)^[exitTime lo hi x l] (x, fun _ => 0)).1 = x
  rw [hT]
  rfl

/-- `P(T > t)`. -/
noncomputable def pr (lo hi : ℤ) (t : ℕ) (x : ℤ) : ℝ := fair.real {l | t < exitTime lo hi x l}

lemma lint_gt (lo hi x : ℤ) (t : ℕ) :
    ∫⁻ l, (if t < exitTime lo hi x l then 1 else 0 : ℝ≥0∞) ∂fair = ENNReal.ofReal (pr lo hi t
        x) := by
  have hm : MeasurableSet {l | t < exitTime lo hi x l} := meas_exitTime lo hi x
      (MeasurableSet.of_discrete
    (s := {n : ℕ | t < n}))
  rw [pr, ofReal_measureReal (measure_ne_top _ _), ← lintegral_indicator_one hm]
  refine lintegral_congr fun l => ?_
  simp [Set.indicator_apply]

lemma pr_zero (hW : WalkFresh) (lo hi x : ℤ) (h1 : lo < x) (h2 : x < hi) : pr lo hi 0 x = 1 := by
  have : ∀ᵐ l ∂fair, l ∈ {l | 0 < exitTime lo hi x l} := by
    filter_upwards [(hW.1 lo x hi h1 h2).1] with l hl
    obtain ⟨a, -⟩ := step_point lo hi x l h1 h2 hl
    omega
  have hm : MeasurableSet {l | 0 < exitTime lo hi x l} := meas_exitTime lo hi x
      (MeasurableSet.of_discrete
    (s := {n : ℕ | 0 < n}))
  rw [pr, measureReal_def, (prob_compl_eq_zero_iff hm).1 (ae_iff.1 this), ENNReal.toReal_one]

lemma pr_out (lo hi x : ℤ) (h : ¬ (lo < x ∧ x < hi)) (t : ℕ) : pr lo hi t x = 0 := by
  have : {l : Lists | t < exitTime lo hi x l} = ∅ := by
    ext l
    simp [(exit_out lo hi x h l).1]
  rw [pr, this, measureReal_empty]

lemma pr_succ (hW : WalkFresh) (lo hi x : ℤ) (h1 : lo < x) (h2 : x < hi) (t : ℕ) :
    pr lo hi (t + 1) x = (pr lo hi t (x + 1) + pr lo hi t (x - 1)) / 2 := by
  have h := first_step hW lo hi x h1 h2 (fun n _ => if t + 1 < n then 1 else 0)
  simp only [add_lt_add_iff_right] at h
  rw [lint_gt, lint_gt, lint_gt] at h
  have h' := congrArg ENNReal.toReal h
  have n0 : ∀ (s : ℕ) (y : ℤ), 0 ≤ pr lo hi s y := fun _ _ => measureReal_nonneg
  have nt : ∀ y : ℤ, (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (pr lo hi t y) ≠ ⊤ := fun y =>
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_add (nt _) (nt _), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (n0 _ _), ENNReal.toReal_ofReal (n0 _ _),
    ENNReal.toReal_ofReal (n0 _ _), ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h'
  rw [h']
  ring

/-- The mean length of a walk from `x`. -/
def u (lo hi x : ℤ) : ℝ := ((x : ℝ) - lo) * ((hi : ℝ) - x)

lemma u_nonneg (lo hi x : ℤ) (h1 : lo ≤ x) (h2 : x ≤ hi) : 0 ≤ u lo hi x := by
  have a : (lo : ℝ) ≤ x := by exact_mod_cast h1
  have b : (x : ℝ) ≤ hi := by exact_mod_cast h2
  exact mul_nonneg (by linarith) (by linarith)

lemma u_avg (lo hi x : ℤ) : u lo hi (x + 1) + u lo hi (x - 1) = 2 * u lo hi x - 2 := by
  unfold u; push_cast; ring

lemma sum_succ (hW : WalkFresh) (lo hi x : ℤ) (h1 : lo < x) (h2 : x < hi) (w : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), w t * pr lo hi t x
      = w 0 + (∑ t ∈ Finset.range N, w (t + 1) * pr lo hi t (x + 1)
        + ∑ t ∈ Finset.range N, w (t + 1) * pr lo hi t (x - 1)) / 2 := by
  rw [Finset.sum_range_succ', pr_zero hW lo hi x h1 h2, mul_one, add_comm,
    ← Finset.sum_add_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pr_succ hW lo hi x h1 h2]
  ring

lemma first_bound (hW : WalkFresh) (lo hi : ℤ) (N : ℕ) :
    ∀ x, lo ≤ x → x ≤ hi → ∑ t ∈ Finset.range N, pr lo hi t x ≤ u lo hi x := by
  induction N with
  | zero => intro x a b; simpa using u_nonneg lo hi x a b
  | succ N ih =>
    intro x a b
    by_cases h : lo < x ∧ x < hi
    · have e := sum_succ hW lo hi x h.1 h.2 (fun _ => 1) N
      simp only [one_mul] at e
      rw [e]
      have i1 := ih (x + 1) (by omega) (by omega)
      have i2 := ih (x - 1) (by omega) (by omega)
      have := u_avg lo hi x
      linarith
    · rw [Finset.sum_eq_zero fun t _ => pr_out lo hi x h t]
      exact u_nonneg lo hi x a b

lemma second_bound (hW : WalkFresh) (lo hi : ℤ) (N : ℕ) :
    ∀ x, lo ≤ x → x ≤ hi → ∑ t ∈ Finset.range N, (2 * (t : ℝ) + 1) * pr lo hi t x
      ≤ ((hi : ℝ) - lo) ^ 2 / 2 * u lo hi x := by
  have hB : (0 : ℝ) ≤ ((hi : ℝ) - lo) ^ 2 / 2 := by positivity
  induction N with
  | zero => intro x a b; simpa using mul_nonneg hB (u_nonneg lo hi x a b)
  | succ N ih =>
    intro x a b
    by_cases h : lo < x ∧ x < hi
    · rw [sum_succ hW lo hi x h.1 h.2 (fun t => 2 * (t : ℝ) + 1) N]
      have split2 : ∀ y : ℤ,
          ∑ t ∈ Finset.range N, (2 * (((t + 1 : ℕ)) : ℝ) + 1) * pr lo hi t y
            = ∑ t ∈ Finset.range N, (2 * (t : ℝ) + 1) * pr lo hi t y
              + 2 * ∑ t ∈ Finset.range N, pr lo hi t y := by
        intro y
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        push_cast; ring
      rw [split2, split2]
      have i1 := ih (x + 1) (by omega) (by omega)
      have i2 := ih (x - 1) (by omega) (by omega)
      have j1 := first_bound hW lo hi N (x + 1) (by omega) (by omega)
      have j2 := first_bound hW lo hi N (x - 1) (by omega) (by omega)
      have hu := u_avg lo hi x
      have hmax : u lo hi x ≤ ((hi : ℝ) - lo) ^ 2 / 4 := by
        unfold u
        nlinarith [sq_nonneg (((x : ℝ) - lo) - ((hi : ℝ) - x))]
      have e : ((hi : ℝ) - lo) ^ 2 / 2 * u lo hi (x + 1) + ((hi : ℝ) - lo) ^ 2 / 2 * u lo hi (x - 1)
          = ((hi : ℝ) - lo) ^ 2 / 2 * (2 * u lo hi x - 2) := by
        rw [← mul_add, hu]
      push_cast
      nlinarith
    · rw [Finset.sum_eq_zero fun t _ => by rw [pr_out lo hi x h t, mul_zero]]
      exact mul_nonneg hB (u_nonneg lo hi x a b)

lemma sq_min (n N : ℕ) :
    ((min n N : ℕ) : ℝ≥0∞) ^ 2
      = ∑ t ∈ Finset.range N, ((2 * t + 1 : ℕ) : ℝ≥0∞) * (if t < n then 1 else 0) := by
  have h : (min n N) ^ 2 = ∑ t ∈ Finset.range N, (2 * t + 1) * (if t < n then 1 else 0) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      by_cases h : N < n
      · rw [ite_eq_left h, Nat.min_eq_right h.le, Nat.min_eq_right (show N + 1 ≤ n by omega)]
        ring
      · rw [ite_eq_right h, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
        ring
  have := congrArg (fun k : ℕ => (k : ℝ≥0∞)) h
  simpa only [Nat.cast_pow, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] using this

lemma second_moment (hW : WalkFresh) (lo hi x : ℤ) (a : lo ≤ x) (b : x ≤ hi) :
    ∫⁻ l, (exitTime lo hi x l : ℝ≥0∞) ^ 2 ∂fair
      ≤ ENNReal.ofReal (((hi : ℝ) - lo) ^ 2 / 2 * u lo hi x) := by
  have e : ∀ l, (exitTime lo hi x l : ℝ≥0∞) ^ 2 = ⨆ N, ((min (exitTime lo hi x l) N : ℕ) : ℝ≥0∞) ^
      2 := by
    intro l
    refine le_antisymm (le_iSup_of_le (exitTime lo hi x l) (by rw [min_self])) (iSup_le fun N => ?_)
    exact pow_le_pow_left' (by exact_mod_cast min_le_left _ _) 2
  simp_rw [e]
  rw [lintegral_iSup]
  · refine iSup_le fun N => ?_
    have hm : ∀ t : ℕ, Measurable fun l => (if t < exitTime lo hi x l then 1 else 0 : ℝ≥0∞) := fun t
        =>
      (measurable_of_countable fun n : ℕ => (if t < n then 1 else 0 : ℝ≥0∞)).comp (meas_exitTime lo
          hi x)
    simp_rw [sq_min]
    rw [lintegral_finsetSum _ fun t _ => (hm t).const_mul _]
    have : ∀ t : ℕ, ∫⁻ l, ((2 * t + 1 : ℕ) : ℝ≥0∞) * (if t < exitTime lo hi x l then 1 else 0) ∂fair
        = ENNReal.ofReal ((2 * (t : ℝ) + 1) * pr lo hi t x) := by
      intro t
      rw [lintegral_const_mul _ (hm t), lint_gt, ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← ENNReal.ofReal_natCast]
      push_cast; rfl
    rw [Finset.sum_congr rfl fun t _ => this t,
      ← ENNReal.ofReal_sum_of_nonneg (f := fun t : ℕ => (2 * (t : ℝ) + 1) * pr lo hi t x)
        fun t _ => mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (t : ℝ) + 1) measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (second_bound hW lo hi N x a b)
  · intro N
    exact ((measurable_of_countable fun n : ℕ => ((min n N : ℕ) : ℝ≥0∞) ^ 2).comp
      (meas_exitTime lo hi x))
  · intro i j hij l
    exact pow_le_pow_left' (by exact_mod_cast min_le_min_left _ hij) 2

/-- `E[T; exit at the right end]` from the point next to that end. -/
lemma right_mean (hW : WalkFresh) (lo : ℤ) (h : ℕ) (hh : 2 ≤ h) :
    ∫⁻ l, (if exitEnd lo (lo + h) (lo + h - 1) l = lo + h
        then (exitTime lo (lo + h) (lo + h - 1) l : ℝ≥0∞) else 0) ∂fair
      = ENNReal.ofReal (((h : ℝ) - 1) * (2 * h - 1) / (3 * h)) := by
  set hi : ℤ := lo + h with hhi
  set H : ℤ → ℝ≥0∞ := fun x =>
    ∫⁻ l, (if exitEnd lo hi x l = hi then (exitTime lo hi x l : ℝ≥0∞) else 0) ∂fair with hH
  have hfin : ∀ x, lo ≤ x → x ≤ hi → H x ≠ ⊤ := by
    intro x a b
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (le_trans (lintegral_mono fun l => ?_) (second_moment hW lo hi x a b))
    split_ifs
    · rw [← Nat.cast_pow]
      exact Nat.cast_le.2 (Nat.le_self_pow two_ne_zero _)
    · exact bot_le
  have hh0 : (0 : ℝ) < h := by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hexit : ∀ x, lo ≤ x → x ≤ hi →
      ∫⁻ l, (if exitEnd lo hi x l = hi then 1 else 0 : ℝ≥0∞) ∂fair
        = ENNReal.ofReal (((x : ℝ) - lo) / h) := by
    intro x a b
    by_cases c : lo < x ∧ x < hi
    · have hm : MeasurableSet {l | exitEnd lo hi x l = hi} := meas_exitEnd lo hi x
        (measurableSet_singleton hi)
      have e : ∫⁻ l, (if exitEnd lo hi x l = hi then 1 else 0 : ℝ≥0∞) ∂fair
          = fair {l | exitEnd lo hi x l = hi} := by
        rw [← lintegral_indicator_one hm]
        refine lintegral_congr fun l => ?_
        simp [Set.indicator_apply]
      have p := (hW.1 lo x hi c.1 c.2).2
      have q : ((hi : ℝ) - lo) = h := by rw [hhi]; push_cast; ring
      rw [q] at p
      rw [e, ← ofReal_measureReal (measure_ne_top fair _)]
      exact congrArg _ p
    · have e : ∀ l, exitEnd lo hi x l = x := fun l => (exit_out lo hi x c l).2
      simp_rw [e]
      rcases (show x = lo ∨ x = hi by omega) with rfl | rfl
      · rw [ite_eq_right (by omega)]; simp
      · have q : ((hi : ℝ) - lo) = h := by rw [hhi]; push_cast; ring
        rw [ite_eq_left rfl, q, div_self hh0.ne']; simp
  set f : ℤ → ℝ := fun x => (H x).toReal with hf
  have hrec : ∀ x, lo < x → x < hi → f x = (f (x + 1) + f (x - 1)) / 2 + ((x : ℝ) - lo) / h := by
    intro x a b
    have s := first_step hW lo hi x a b (fun n z => if z = hi then (n : ℝ≥0∞) else 0)
    have one : ∀ y, ∫⁻ l, (if exitEnd lo hi y l = hi then ((exitTime lo hi y l + 1 : ℕ) : ℝ≥0∞) else
        0) ∂fair
        = H y + ∫⁻ l, (if exitEnd lo hi y l = hi then 1 else 0 : ℝ≥0∞) ∂fair := by
      intro y
      have hm : Measurable fun l => (if exitEnd lo hi y l = hi then 1 else 0 : ℝ≥0∞) :=
        (measurable_of_countable fun z : ℤ => (if z = hi then 1 else 0 : ℝ≥0∞)).comp (meas_exitEnd
            lo hi y)
      rw [hH]
      dsimp only
      rw [← lintegral_add_right _ hm]
      refine lintegral_congr fun l => ?_
      split_ifs <;> simp
    rw [one, one, hexit (x + 1) (by omega) (by omega), hexit (x - 1) (by omega) (by omega)] at s
    have s' : H x = 2⁻¹ * (H (x + 1) + ENNReal.ofReal ((((x + 1 : ℤ) : ℝ) - lo) / h))
        + 2⁻¹ * (H (x - 1) + ENNReal.ofReal ((((x - 1 : ℤ) : ℝ) - lo) / h)) := s
    have t1 := hfin (x + 1) (by omega) (by omega)
    have t2 := hfin (x - 1) (by omega) (by omega)
    have p1 : (0 : ℝ) ≤ (((x + 1 : ℤ) : ℝ) - lo) / h := by
      have : (lo : ℝ) ≤ ((x + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : lo ≤ x + 1)
      exact div_nonneg (by linarith) hh0.le
    have p2 : (0 : ℝ) ≤ (((x - 1 : ℤ) : ℝ) - lo) / h := by
      have : (lo : ℝ) ≤ ((x - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : lo ≤ x - 1)
      exact div_nonneg (by linarith) hh0.le
    have n1 := ENNReal.add_ne_top.2 ⟨t1, ENNReal.ofReal_ne_top (r := (((x + 1 : ℤ) : ℝ) - lo) / h)⟩
    have n2 := ENNReal.add_ne_top.2 ⟨t2, ENNReal.ofReal_ne_top (r := (((x - 1 : ℤ) : ℝ) - lo) / h)⟩
    have s'' := congrArg ENNReal.toReal s'
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) n1) (ENNReal.mul_ne_top (by simp) n2),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add t1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_add t2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal p1,
      ENNReal.toReal_ofReal p2, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at s''
    rw [hf]
    dsimp only
    rw [s'']
    push_cast
    ring
  have hb : ∀ x, ¬ (lo < x ∧ x < hi) → f x = 0 := by
    intro x c
    have : H x = 0 := by
      rw [hH]
      dsimp only
      simp [(exit_out lo hi x c _).1]
    simp [hf, this]
  set v : ℕ → ℝ := fun k => (k : ℝ) * ((h : ℝ) ^ 2 - (k : ℝ) ^ 2) / (3 * h) with hv
  set D : ℕ → ℝ := fun k => f (lo + k) - v k with hD
  have hD0 : D 0 = 0 := by
    simp [hD, hv, hb lo (by omega)]
  have hDh : D h = 0 := by
    have : f (lo + h) = 0 := hb _ (by omega)
    simp [hD, hv, this]
  have hD2 : ∀ k : ℕ, k + 2 ≤ h → D (k + 2) = 2 * D (k + 1) - D k := by
    intro k hk
    have r := hrec (lo + (k + 1 : ℕ)) (by omega) (by omega)
    have e1 : lo + ((k + 1 : ℕ) : ℤ) + 1 = lo + ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    have e2 : lo + ((k + 1 : ℕ) : ℤ) - 1 = lo + (k : ℤ) := by push_cast; ring
    have e3 : (((lo + ((k + 1 : ℕ) : ℤ) : ℤ)) : ℝ) - lo = (k : ℝ) + 1 := by push_cast; ring
    rw [e1, e2, e3] at r
    have w : v (k + 2) + v k = 2 * v (k + 1) - 2 * (((k : ℝ) + 1) / h) := by
      rw [hv]
      dsimp only
      push_cast
      field_simp
      ring
    simp only [hD]
    linarith
  have hlin : ∀ k : ℕ, k ≤ h → D k = k * D 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases k with _ | _ | k
      · simp [hD0]
      · simp
      · rw [hD2 k hk, ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega)]
        push_cast; ring
  have hD1 : D 1 = 0 := by
    have := hlin h le_rfl
    rw [hDh] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hh0.ne'
  have hend := hlin (h - 1) (by omega)
  rw [hD1, mul_zero] at hend
  have e4 : lo + ((h - 1 : ℕ) : ℤ) = hi - 1 := by omega
  have e5 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have val : f (hi - 1) = ((h : ℝ) - 1) * (2 * h - 1) / (3 * h) := by
    simp only [hD, hv, e4, e5] at hend
    rw [sub_eq_zero.1 hend]
    ring
  change H (hi - 1) = _
  rw [← val, hf]
  exact (ENNReal.ofReal_toReal (hfin _ (by omega) (by omega))).symm

/-! ### The departures of one walk -/

lemma jump_mono (lo hi : ℤ) (l : Lists) (s : ℤ × (ℤ → ℕ)) (y : ℤ) (t : ℕ) :
    s.2 y ≤ ((jump lo hi l)^[t] s).2 y := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans ?_
    unfold jump
    split_ifs
    · dsimp only
      rw [Function.update_apply]
      split_ifs with h
      · rw [h]; omega
      · exact le_rfl
    · exact le_rfl

lemma sum_departures (lo hi x : ℤ) (l : Lists) (I : Finset ℤ) (hI : ∀ y, lo < y → y < hi → y ∈ I) :
    ∑ y ∈ I, (walk lo hi l (x, fun _ => 0)).2 y = exitTime lo hi x l := by
  have h : ∀ t, t ≤ exitTime lo hi x l →
      ∑ y ∈ I, ((jump lo hi l)^[t] (x, fun _ => 0)).2 y = t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have hin : lo < ((jump lo hi l)^[t] (x, fun _ => 0)).1 ∧
          ((jump lo hi l)^[t] (x, fun _ => 0)).1 < hi :=
        not_not.1 (Nat.notMem_of_lt_sInf (s := outTimes lo hi l (x, fun _ => 0))
          (show t < exitTime lo hi x l by omega))
      have ih' := ih (by omega)
      rw [Function.iterate_succ_apply']
      set s := (jump lo hi l)^[t] (x, fun _ => 0)
      have hm := hI _ hin.1 hin.2
      unfold jump
      rw [ite_eq_left hin]
      dsimp only
      rw [Finset.sum_update_of_mem hm]
      rw [← Finset.add_sum_erase I s.2 hm, Finset.erase_eq] at ih'
      omega
  exact h _ le_rfl

/-! ### One walker: its law -/

/-- The law of the walk from `x` between `a - 1` and `x + 1`. -/
noncomputable def law (a x : ℤ) : Measure (ℤ × (ℤ → ℕ)) :=
  fair.map fun l => walk (a - 1) (x + 1) l (x, fun _ => 0)

/-- The departures in `[a, a + m]`. -/
def len (m : ℕ) (a : ℤ) (z : ℤ × (ℤ → ℕ)) : ℝ := ∑ y ∈ Finset.Icc a (a + m), (z.2 y : ℝ)

lemma meas_len (m : ℕ) (a : ℤ) : Measurable (len m a) := by
  unfold len
  exact Finset.measurable_sum _ fun y _ =>
    (measurable_of_countable fun k : ℕ => (k : ℝ)).comp ((measurable_pi_apply y).comp
        measurable_snd)

lemma walker (hW : WalkFresh) (m : ℕ) (a x : ℤ) (hx1 : a ≤ x) (hx2 : x ≤ a + m) (h : ℕ)
    (hh : (h : ℤ) = x - a + 2) :
    IsProbabilityMeasure (law a x) ∧ (law a x).real {z | z.1 = x + 1} = ((h : ℝ) - 1) / h ∧
      MemLp (len m a) 2 (law a x) ∧
      ∫ z in {z | z.1 = x + 1}, len m a z ∂law a x = ((h : ℝ) - 1) * (2 * h - 1) / (3 * h) ∧
      ∫ z, len m a z ^ 2 ∂law a x ≤ (h : ℝ) ^ 2 * ((h : ℝ) - 1) / 2 := by
  have h2 : 2 ≤ h := by omega
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast h2
  set lo := a - 1 with hlo
  have ehi : x + 1 = lo + h := by omega
  have ex : x = lo + h - 1 := by omega
  have hw := meas_walk lo (x + 1) x
  have elaw : law a x = fair.map fun l => walk lo (x + 1) l (x, fun _ => 0) := rfl
  have hP : IsProbabilityMeasure (law a x) := (Measure.isProbabilityMeasure_map_iff
      hw.aemeasurable).2 inferInstance
  have hR : MeasurableSet {z : ℤ × (ℤ → ℕ) | z.1 = x + 1} :=
    measurable_fst (measurableSet_singleton (x + 1))
  have hlen : ∀ᵐ l ∂fair, len m a (walk lo (x + 1) l (x, fun _ => 0)) = (exitTime lo (x + 1) x l :
      ℝ) := by
    refine Filter.Eventually.of_forall fun l => ?_
    have := sum_departures lo (x + 1) x l (Finset.Icc a (a + m)) fun y p q =>
      Finset.mem_Icc.2 ⟨by omega, by omega⟩
    unfold len
    exact_mod_cast this
  have hsq : ∫⁻ z, ENNReal.ofReal (len m a z ^ 2) ∂law a x
      ≤ ENNReal.ofReal ((h : ℝ) ^ 2 * ((h : ℝ) - 1) / 2) := by
    rw [elaw, lintegral_map ((meas_len m a).pow_const 2).ennreal_ofReal hw]
    have e : ∫⁻ l, ENNReal.ofReal (len m a (walk lo (x + 1) l (x, fun _ => 0)) ^ 2) ∂fair
        = ∫⁻ l, (exitTime lo (x + 1) x l : ℝ≥0∞) ^ 2 ∂fair := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlen] with l hl
      rw [hl, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [e]
    refine (second_moment hW lo (x + 1) x (by omega) (by omega)).trans_eq (congrArg _ ?_)
    have e1 : ((x + 1 : ℤ) : ℝ) - lo = h := by
      rw [ehi]; push_cast; ring
    have e2 : (x : ℝ) - lo = (h : ℝ) - 1 := by
      have : ((x + 1 : ℤ) : ℝ) = ((lo + h : ℤ) : ℝ) := by rw [ehi]
      push_cast at this; linarith
    have e3 : ((x + 1 : ℤ) : ℝ) - x = 1 := by push_cast; ring
    unfold u
    rw [e1, e2, e3]; ring
  have hsqi : Integrable (fun z => len m a z ^ 2) (law a x) := by
    refine ⟨((meas_len m a).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => sq_nonneg _)]
    exact lt_of_le_of_lt hsq ENNReal.ofReal_lt_top
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · have p := (hW.1 lo x (x + 1) (by omega) (by omega)).2
    have e1 : (x : ℝ) - lo = (h : ℝ) - 1 := by
      have : ((x + 1 : ℤ) : ℝ) = ((lo + h : ℤ) : ℝ) := by rw [ehi]
      push_cast at this; linarith
    have e2 : ((x + 1 : ℤ) : ℝ) - lo = h := by rw [ehi]; push_cast; ring
    rw [e1, e2] at p
    rw [elaw, map_measureReal_apply hw hR]
    exact p
  · exact (memLp_two_iff_integrable_sq (meas_len m a).aestronglyMeasurable).2 hsqi
  · have hn : ∀ z, 0 ≤ len m a z := fun z => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
      (meas_len m a).aestronglyMeasurable, ← lintegral_indicator hR, elaw,
      lintegral_map ((meas_len m a).ennreal_ofReal.indicator hR) hw]
    have e : ∫⁻ l, Set.indicator {z : ℤ × (ℤ → ℕ) | z.1 = x + 1}
          (fun z => ENNReal.ofReal (len m a z)) (walk lo (x + 1) l (x, fun _ => 0)) ∂fair
        = ∫⁻ l, (if exitEnd lo (lo + h) (lo + h - 1) l = lo + h
            then (exitTime lo (lo + h) (lo + h - 1) l : ℝ≥0∞) else 0) ∂fair := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlen] with l hl
      rw [← ehi, show x + 1 - 1 = x by ring]
      rw [Set.indicator_apply]
      refine if_congr Iff.rfl ?_ rfl
      rw [hl, ENNReal.ofReal_natCast]
    rw [e, right_mean hW lo h h2, ENNReal.toReal_ofReal]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => sq_nonneg _)
      ((meas_len m a).pow_const 2).aestronglyMeasurable]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq).trans_eq (ENNReal.toReal_ofReal ?_)
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)

/-! ### The walkers together -/

lemma walks_sum (lo : ℤ) (l : Lists) (ws : List (ℤ × ℤ)) (c : ℤ → ℕ) :
    (walks lo l ws c).1.length = ws.length ∧
      ∀ y, (walks lo l ws c).2 y = c y + ((walks lo l ws c).1.map fun e => e.2 y).sum := by
  induction ws generalizing c with
  | nil => simp [walks]
  | cons w ws ih =>
    obtain ⟨il, is⟩ := ih (walk lo w.2 l (w.1, c)).2
    refine ⟨by simp [walks, il], fun y => ?_⟩
    have mono : c y ≤ (walk lo w.2 l (w.1, c)).2 y := jump_mono lo w.2 l (w.1, c) y _
    simp only [walks, List.map_cons, List.sum_cons]
    rw [is y]
    omega

/-- A second moment bound from below. -/
lemma second_below {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → ℝ) (hS : Measurable S) (hL : MemLp S 2 μ) (M Q : ℝ) (hM : 0 < M) (hQ : 0 < Q)
    (h1 : ∫ w, S w ∂μ = M) (h2 : ∫ w, S w ^ 2 ∂μ ≤ Q) :
    M ^ 2 / (4 * Q) ≤ μ.real {w | M / 2 ≤ S w} := by
  set A := {w | M / 2 ≤ S w} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hS
  set t : ℝ := M / (4 * Q) with ht
  have t0 : 0 < t := div_pos hM (by positivity)
  have hi : Integrable S μ := hL.integrable one_le_two
  have hi2 : Integrable (fun w => S w ^ 2) μ := hL.integrable_sq
  have hiA : Integrable (A.indicator fun _ => 1 / (4 * t)) μ := (integrable_const _).indicator hAm
  have pt : ∀ w, S w - M / 2 ≤ t * S w ^ 2 + A.indicator (fun _ => 1 / (4 * t)) w := by
    intro w
    by_cases h : w ∈ A
    · rw [Set.indicator_of_mem h]
      have key : S w ≤ t * S w ^ 2 + 1 / (4 * t) := by
        have e : t * S w ^ 2 + 1 / (4 * t) - S w = (2 * t * S w - 1) ^ 2 / (4 * t) := by
          field_simp
          ring
        have : 0 ≤ (2 * t * S w - 1) ^ 2 / (4 * t) := div_nonneg (sq_nonneg _) (by positivity)
        linarith
      linarith
    · rw [Set.indicator_of_notMem h]
      have : S w < M / 2 := not_le.1 h
      have : 0 ≤ t * S w ^ 2 := mul_nonneg t0.le (sq_nonneg _)
      linarith
  have key : ∫ w, (S w - M / 2) ∂μ
      ≤ ∫ w, (t * S w ^ 2 + A.indicator (fun _ => 1 / (4 * t)) w) ∂μ :=
    integral_mono (hi.sub (integrable_const _)) ((hi2.const_mul t).add hiA) pt
  rw [integral_sub hi (integrable_const _), integral_add (hi2.const_mul t) hiA, integral_const_mul,
    integral_indicator_const _ hAm, integral_const, probReal_univ, one_smul, smul_eq_mul, h1] at key
  have k2 : M / 2 ≤ t * Q + μ.real A * (1 / (4 * t)) := by
    have := mul_le_mul_of_nonneg_left h2 t0.le
    linarith
  have e1 : t * Q = M / 4 := by rw [ht]; field_simp
  have e2 : 1 / (4 * t) = Q / M := by rw [ht]; field_simp
  rw [e1, e2, ← mul_div_assoc] at k2
  have k3 : M / 4 ≤ μ.real A * Q / M := by linarith
  rw [le_div_iff₀ hM] at k3
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem many_long (hW : WalkFresh) : ManyLong := by
  refine ⟨Real.exp (-2) / 102404, 1 / 320, 8, by positivity, by norm_num, by norm_num, ?_⟩
  intro m a xs hm hxs hlow hup
  set ws : List (ℤ × ℤ) := xs.map fun x => (x, x + 1) with hws
  have hlenw : ws.length = xs.length := by rw [hws, List.length_map]
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  -- the walkers
  set z : Fin ws.length → ℤ := fun i => ws[i].1 with hz
  have hmem : ∀ i : Fin ws.length, z i ∈ xs ∧ ws[i].2 = z i + 1 := by
    intro i
    have hi : i.1 < xs.length := hlenw ▸ i.2
    have e : ws[i] = (xs[i.1], xs[i.1] + 1) := by simp [hws]
    refine ⟨?_, ?_⟩
    · have : z i = xs[i.1] := by simp only [hz, e]
      rw [this]
      exact List.getElem_mem hi
    · simp only [hz, e]
  have hrange : ∀ i, a ≤ z i ∧ z i ≤ a + m ∧ 4 * (z i - a) ≤ 3 * m ∧ (m : ℤ) ≤ 2 * (z i - a) := by
    intro i
    obtain ⟨p, q⟩ := hxs _ (hmem i).1
    exact ⟨by omega, by omega, q, p⟩
  set h : Fin ws.length → ℕ := fun i => (z i - a + 2).toNat with hh
  have hhZ : ∀ i, (h i : ℤ) = z i - a + 2 := by
    intro i
    have := (hrange i).1
    simp only [hh]
    omega
  have hhlo : ∀ i, ((m : ℝ) + 4) / 2 ≤ h i := by
    intro i
    have : (m : ℤ) + 4 ≤ 2 * (h i : ℤ) := by
      have := (hrange i).2.2.2
      have := hhZ i
      omega
    have : (m : ℝ) + 4 ≤ 2 * (h i : ℝ) := by exact_mod_cast this
    linarith
  have hhhi : ∀ i, (h i : ℝ) ≤ m := by
    intro i
    have : (h i : ℤ) ≤ m := by
      have := (hrange i).2.2.1
      have := hhZ i
      omega
    exact_mod_cast this
  have W := fun i => walker hW m a (z i) (hrange i).1 (hrange i).2.1 (h i) (hhZ i)
  set μ : Fin ws.length → Measure (ℤ × (ℤ → ℕ)) := fun i => law a (z i) with hμ
  set R : Fin ws.length → Set (ℤ × (ℤ → ℕ)) := fun i => {v | v.1 = z i + 1} with hR
  have hRm : ∀ i, MeasurableSet (R i) := fun i => measurable_fst (measurableSet_singleton _)
  have hμp : ∀ i, IsProbabilityMeasure (μ i) := fun i => (W i).1
  have hr : ∀ i, (μ i).real (R i) = ((h i : ℝ) - 1) / h i := fun i => (W i).2.1
  have hr1 : ∀ i, 1 - 2 / ((m : ℝ) + 4) ≤ (μ i).real (R i) := by
    intro i
    have a1 := hhlo i
    have a2 : (0 : ℝ) < h i := lt_of_lt_of_le (by positivity) a1
    have a3 : 1 / (h i : ℝ) ≤ 2 / ((m : ℝ) + 4) := by
      rw [div_le_div_iff₀ a2 (by positivity)]
      linarith
    rw [hr, sub_div, div_self a2.ne']
    linarith
  have hr2 : ∀ i, 1 / 2 ≤ (μ i).real (R i) := by
    intro i
    refine le_trans ?_ (hr1 i)
    have : 2 / ((m : ℝ) + 4) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hr0 : ∀ i, μ i (R i) ≠ 0 := by
    intro i c
    have := hr2 i
    rw [measureReal_def, c, ENNReal.toReal_zero] at this
    linarith
  set ν : Fin ws.length → Measure (ℤ × (ℤ → ℕ)) := fun i => (μ i)[|R i] with hν
  have hνp : ∀ i, IsProbabilityMeasure (ν i) := fun i => cond_isProbabilityMeasure (hr0 i)
  have hνint : ∀ (i) (g : ℤ × (ℤ → ℕ) → ℝ),
      ∫ v, g v ∂ν i = ((μ i).real (R i))⁻¹ * ∫ v in R i, g v ∂μ i := by
    intro i g
    rw [hν]
    unfold ProbabilityTheory.cond
    dsimp only
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
  have hL : ∀ i, MemLp (len m a) 2 (ν i) := by
    intro i
    refine ((W i).2.2.1.restrict (R i)).smul_measure ?_
    exact ENNReal.inv_ne_top.2 (hr0 i)
  -- mean and second moment of one length under the conditioning
  have hmean : ∀ i, (m : ℝ) / 8 ≤ ∫ v, len m a v ∂ν i := by
    intro i
    have e : ∫ v in R i, len m a v ∂μ i = ((h i : ℝ) - 1) * (2 * h i - 1) / (3 * h i) :=
      (W i).2.2.2.1
    rw [hνint, e]
    have a1 := hhlo i
    have a2 : (2 : ℝ) ≤ h i := by linarith
    have a3 : (h i : ℝ) / 4 ≤ ((h i : ℝ) - 1) * (2 * h i - 1) / (3 * h i) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 a2) (show (0 : ℝ) ≤ 5 * h i - 2 by linarith)]
    have a4 : (1 : ℝ) ≤ ((μ i).real (R i))⁻¹ := by
      rw [one_le_inv₀ (lt_of_lt_of_le (by norm_num) (hr2 i))]
      exact measureReal_le_one
    have a5 : (0 : ℝ) ≤ ((h i : ℝ) - 1) * (2 * h i - 1) / (3 * h i) := le_trans (by positivity) a3
    have := le_mul_of_one_le_left a5 a4
    linarith
  have hsecond : ∀ i, ∫ v, len m a v ^ 2 ∂ν i ≤ (m : ℝ) ^ 3 := by
    intro i
    rw [hνint]
    have a1 : ∫ v in R i, len m a v ^ 2 ∂μ i ≤ ∫ v, len m a v ^ 2 ∂μ i :=
      setIntegral_le_integral (W i).2.2.1.integrable_sq
        (Filter.Eventually.of_forall fun v => sq_nonneg _)
    have a2 : ∫ v, len m a v ^ 2 ∂μ i ≤ (h i : ℝ) ^ 2 * ((h i : ℝ) - 1) / 2 := (W i).2.2.2.2
    have a3 : ((μ i).real (R i))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) (hr2 i)) two_pos]
      simpa [one_div] using hr2 i
    have a4 : 0 ≤ ∫ v in R i, len m a v ^ 2 ∂μ i := integral_nonneg fun v => sq_nonneg _
    have a5 : (h i : ℝ) ^ 2 * ((h i : ℝ) - 1) / 2 ≤ (m : ℝ) ^ 3 / 2 := by
      have b1 := hhhi i
      have b2 : (0 : ℝ) ≤ h i := Nat.cast_nonneg _
      have b3 : (h i : ℝ) ^ 2 * ((h i : ℝ) - 1) ≤ (h i : ℝ) ^ 3 := by
        nlinarith [sq_nonneg (h i : ℝ)]
      have b4 : (h i : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ b2 b1 3
      linarith
    have := mul_le_mul a3 (a1.trans (a2.trans a5)) a4 two_pos.le
    linarith
  -- the sum of the lengths
  set S : (Fin ws.length → ℤ × (ℤ → ℕ)) → ℝ := fun w => ∑ i, len m a (w i) with hS
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun i _ => (meas_len m a).comp (measurable_pi_apply i)
  have hLi : ∀ i, MemLp (fun w : Fin ws.length → ℤ × (ℤ → ℕ) => len m a (w i)) 2 (Measure.pi ν) :=
    fun i => (hL i).comp_measurePreserving (measurePreserving_eval ν i)
  have hSL : MemLp S 2 (Measure.pi ν) := memLp_finsetSum _ fun i _ => hLi i
  set M := ∑ i, ∫ v, len m a v ∂ν i with hMdef
  have hSint : ∫ w, S w ∂Measure.pi ν = M := by
    rw [hS, integral_finsetSum _ fun i _ => (hLi i).integrable one_le_two]
    refine Finset.sum_congr rfl fun i _ => ?_
    have mp := measurePreserving_eval ν i
    rw [← mp.map_eq]
    exact (integral_map mp.measurable.aemeasurable
      (by rw [mp.map_eq]; exact (meas_len m a).aestronglyMeasurable)).symm
  have hn : (m : ℝ) / 20 ≤ ws.length := by
    have : (m : ℝ) ≤ 20 * ws.length := by rw [hlenw]; exact_mod_cast hlow
    linarith
  have hn2 : (ws.length : ℝ) ≤ m := by rw [hlenw]; exact_mod_cast hup
  have hM : (m : ℝ) ^ 2 / 160 ≤ M := by
    have a1 : ∑ _i : Fin ws.length, (m : ℝ) / 8 ≤ M := Finset.sum_le_sum fun i _ => hmean i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a1
    have := mul_le_mul_of_nonneg_right hn (show (0 : ℝ) ≤ m / 8 by positivity)
    nlinarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hS2 : ∫ w, S w ^ 2 ∂Measure.pi ν ≤ (m : ℝ) ^ 4 + M ^ 2 := by
    have v1 : variance S (Measure.pi ν) = ∑ i, variance (len m a) (ν i) := by
      have e : S = ∑ i : Fin ws.length, fun w => len m a (w i) := by
        funext w
        rw [Finset.sum_apply]
      rw [e]
      exact variance_sum_pi hL
    have v2 : variance S (Measure.pi ν) = ∫ w, S w ^ 2 ∂Measure.pi ν - M ^ 2 := by
      rw [variance_eq_sub hSL, hSint]
      rfl
    have v3 : ∑ i, variance (len m a) (ν i) ≤ ∑ _i : Fin ws.length, (m : ℝ) ^ 3 :=
      Finset.sum_le_sum fun i _ =>
        (variance_le_expectation_sq (meas_len m a).aestronglyMeasurable).trans (hsecond i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at v3
    have v4 := mul_le_mul_of_nonneg_right hn2 (show (0 : ℝ) ≤ (m : ℝ) ^ 3 by positivity)
    nlinarith
  have hPZ := second_below (Measure.pi ν) S hSm hSL M _ hM0 (by positivity) hSint hS2
  have hbig : 1 / 102404 ≤ (Measure.pi ν).real {w | M / 2 ≤ S w} := by
    refine le_trans ?_ hPZ
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have a1 := pow_le_pow_left₀ (by positivity) hM 2
    nlinarith
  -- all walkers leave to the right
  have hprod : Real.exp (-2) ≤ ∏ i, (μ i).real (R i) := by
    have b1 : Real.exp (-(2 / ((m : ℝ) + 2))) ≤ 1 - 2 / ((m : ℝ) + 4) := by
      have c1 := Real.add_one_le_exp (2 / ((m : ℝ) + 2))
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity) c1).trans_eq ?_
      have p1 : (0 : ℝ) < m + 2 := by positivity
      have p2 : (0 : ℝ) < m + 4 := by positivity
      have p3 : (0 : ℝ) < 2 + (m + 2) := by positivity
      field_simp
      ring
    have b2 : Real.exp (-2) ≤ Real.exp (-(2 / ((m : ℝ) + 2))) ^ ws.length := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have : (ws.length : ℝ) * (2 / ((m : ℝ) + 2)) ≤ 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      linarith
    refine b2.trans ?_
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin ws.length)))
      (f := fun _ => Real.exp (-(2 / ((m : ℝ) + 2)))) (g := fun i => (μ i).real (R i))
      (fun _ _ => (Real.exp_pos _).le) (fun i _ => b1.trans (hr1 i))
    simpa using this
  set G : Set (Fin ws.length → ℤ × (ℤ → ℕ)) := Set.univ.pi R ∩ {w | M / 2 ≤ S w} with hG
  have hGm : MeasurableSet G :=
    (MeasurableSet.univ_pi hRm).inter (measurableSet_le measurable_const hSm)
  have hGp : Real.exp (-2) / 102404 ≤ (Measure.pi μ).real G := by
    have e1 : Measure.pi (fun i => (μ i).restrict (R i))
        = (∏ i, μ i (R i)) • Measure.pi ν := by
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hν]
      unfold ProbabilityTheory.cond
      dsimp only
      rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (hr0 i) (measure_ne_top _ _), one_mul]
    have e2 : Measure.pi μ G = (∏ i, μ i (R i)) * Measure.pi ν {w | M / 2 ≤ S w} := by
      have r := Measure.restrict_apply (μ := Measure.pi μ) (s := Set.univ.pi R)
        (t := {w | M / 2 ≤ S w}) (measurableSet_le measurable_const hSm)
      rw [Set.inter_comm] at r
      rw [hG, ← r, Measure.restrict_pi_pi, e1, Measure.smul_apply, smul_eq_mul]
    have e3 : (Measure.pi μ).real G
        = (∏ i, (μ i).real (R i)) * (Measure.pi ν).real {w | M / 2 ≤ S w} := by
      rw [measureReal_def, e2, ENNReal.toReal_mul, ENNReal.toReal_prod]
      rfl
    rw [e3, div_eq_mul_one_div]
    exact mul_le_mul hprod hbig (by norm_num) (Finset.prod_nonneg fun _ _ => measureReal_nonneg)
  -- back to the walks on the same lists
  have hlaw := hW.2 (a - 1) ws (by
    intro w hw
    rw [hws, List.mem_map] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    have := (hxs x hx).1
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
  set f : Lists → (Fin ws.length → ℤ × (ℤ → ℕ)) × Lists := fun l =>
    (fun i : Fin ws.length => (walks (a - 1) l ws fun _ => 0).1[i.1]?.getD (0, fun _ => 0),
      unused l (walks (a - 1) l ws fun _ => 0).2) with hf
  have eμ : (fun i : Fin ws.length =>
      Measure.map (fun l => walk (a - 1) ws[i].2 l (ws[i].1, fun _ => 0)) fair) = μ := by
    funext i
    rw [(hmem i).2]
    rfl
  rw [eμ] at hlaw
  have hfm : AEMeasurable f fair := (meas_pair (a - 1) ws).aemeasurable
  have hpre : (Measure.pi μ).real G ≤ fair.real (f ⁻¹' (G ×ˢ Set.univ)) := by
    have a1 : (Measure.pi μ) G = (fair.map f) (G ×ˢ Set.univ) := by
      rw [hlaw, Measure.prod_prod, measure_univ, mul_one]
    rw [measureReal_def, measureReal_def, a1]
    rw [Measure.map_apply_of_aemeasurable hfm (hGm.prod MeasurableSet.univ)]
  refine hGp.trans (hpre.trans (measureReal_mono ?_ (measure_ne_top _ _)))
  intro l hl
  obtain ⟨⟨hright, hsum⟩, -⟩ := hl
  obtain ⟨il, is⟩ := walks_sum (a - 1) l ws fun _ => 0
  set r := walks (a - 1) l ws fun _ => 0 with hrdef
  have hget : ∀ i : Fin ws.length, (f l).1 i = r.1[i.1]'(by rw [il]; exact i.2) := by
    intro i
    have : i.1 < r.1.length := by rw [il]; exact i.2
    change r.1[i.1]?.getD (0, fun _ => 0) = _
    rw [List.getElem?_eq_getElem this, Option.getD_some]
  change r.1.map Prod.fst = (xs.map fun x => x + 1) ∧
    1 / 320 * (m : ℝ) ^ 2 ≤ ∑ y ∈ Finset.Icc a (a + m), (r.2 y : ℝ)
  refine ⟨?_, ?_⟩
  · refine List.ext_getElem (by rw [List.length_map, List.length_map, il, hlenw]) fun k k1 k2 => ?_
    have hk : k < ws.length := by rw [List.length_map, il] at k1; exact k1
    have h1 := hright ⟨k, hk⟩ trivial
    change ((f l).1 ⟨k, hk⟩).1 = z ⟨k, hk⟩ + 1 at h1
    rw [hget] at h1
    rw [List.getElem_map, List.getElem_map, h1]
    simp [hz, hws]
  · have e : ∑ y ∈ Finset.Icc a (a + m), (r.2 y : ℝ) = S (f l).1 := by
      have col : ∀ y, (r.2 y : ℝ) = ∑ i : Fin ws.length, (((f l).1 i).2 y : ℝ) := by
        intro y
        have e1 : (r.1.map fun e => e.2 y)
            = List.ofFn fun i : Fin ws.length => ((f l).1 i).2 y := by
          refine List.ext_getElem (by rw [List.length_map, List.length_ofFn, il])
            fun k k1 k2 => ?_
          rw [List.getElem_map, List.getElem_ofFn, hget]
        rw [is y, e1, List.sum_ofFn, zero_add, Nat.cast_sum]
      simp only [hS, len, col]
      exact Finset.sum_comm
    rw [e]
    change M / 2 ≤ S (f l).1 at hsum
    linarith

end Av.Many

theorem ManyPiece_holds : ManyPiece := Av.Many.many_long

#print axioms ManyPiece_holds

end ArwPaired
