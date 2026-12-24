/-
`WovenMapPiece`: the weaving with parity `0` at every site is measurable, and it carries
independent uniform directions to the law of the woven lists.

The proof that the law of a direction is a probability is copied from `ArwPoint/ArrowPush.lean`
of arw-point-source (commit ad3ed2e), where it is private.
-/
import SandpilePoint.Pieces

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

/-- The law of a direction is a probability. -/
private lemma woven_arrowLaw_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (arrowLaw d) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨?_⟩
  unfold arrowLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  field_simp

/-- The law of every entry of a woven list is a probability. -/
private lemma woven_stepLaw_prob (d : ℕ) [NeZero d] (i : ℕ) :
    IsProbabilityMeasure (stepLaw d i) := by
  have := woven_arrowLaw_prob d
  unfold stepLaw
  split_ifs
  · infer_instance
  · infer_instance

/-- Below `i` there are `2 i / 3` numbers which `3` does not divide. -/
private lemma woven_count (i : ℕ) :
    ((Finset.range i).filter fun j => (j + if false then 2 else 0) % 3 ≠ 0).card = 2 * i / 3 := by
  have hf : ((Finset.range i).filter fun j => (j + if false then 2 else 0) % 3 ≠ 0)
      = (Finset.range i).filter fun j => j % 3 ≠ 0 :=
    Finset.filter_congr fun j _ => by simp
  rw [hf]
  clear hf
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : n % 3 = 0
    · rw [ite_eq_right (not_not.2 h), ih]
      omega
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), ih]
      obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 3 * m + 1 ∨ n = 3 * m + 2 := ⟨n / 3, by omega⟩
      · have h1 : 2 * (3 * m + 1) / 3 = 2 * m := by omega
        have h2 : 2 * (3 * m + 1 + 1) / 3 = 2 * m + 1 := by omega
        omega
      · have h1 : 2 * (3 * m + 2) / 3 = 2 * m + 1 := by omega
        have h2 : 2 * (3 * m + 2 + 1) / 3 = 2 * m + 2 := by omega
        omega

/-- The number `3 (c / 2) + 1 + c % 2` with `c = 2 i / 3` gives back `i` when `3` does not
divide `i`: the direction number `c` sits at the entry `i`. -/
private lemma woven_pos (i : ℕ) (h : i % 3 ≠ 0) : 3 * (2 * i / 3 / 2) + 1 + 2 * i / 3 % 2 = i := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, i = 3 * m + 1 ∨ i = 3 * m + 2 := ⟨i / 3, by omega⟩
  · have h1 : 2 * (3 * m + 1) / 3 = 2 * m := by omega
    rw [h1]
    omega
  · have h1 : 2 * (3 * m + 2) / 3 = 2 * m + 1 := by omega
    rw [h1]
    omega

/-- With parity `0`, the entry `i` is a sleep attempt if `3` divides `i`, and otherwise the direction
number `2 i / 3`. -/
private lemma weaveSite_false {d : ℕ} (a : ℕ → Fin d × Bool) (i : ℕ) :
    weaveSite false a i = if i % 3 = 0 then none else some (a (2 * i / 3)) := by
  rw [weaveSite, woven_count]
  simp

private lemma measurable_weaveSite_false (d : ℕ) :
    Measurable (weaveSite (d := d) false) := by
  refine Measurable.of_eval fun i => ?_
  have e : (fun a : ℕ → Fin d × Bool => weaveSite false a i)
      = (fun x : Fin d × Bool => if i % 3 = 0 then (none : Instr d) else some x)
        ∘ fun a => a (2 * i / 3) := by
    funext a
    simp [weaveSite_false]
  rw [e]
  exact (measurable_of_finite _).comp (measurable_pi_apply _)

/-- At one site, weaving independent uniform directions gives independent entries with the laws
`stepLaw d i`. -/
private lemma site_map (d : ℕ) [NeZero d] :
    (Measure.infinitePi fun _ : ℕ => arrowLaw d).map (weaveSite false)
      = Measure.infinitePi (stepLaw d) := by
  have := woven_arrowLaw_prob d
  have := woven_stepLaw_prob d
  have hm := measurable_weaveSite_false d
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
    ← Finset.prod_filter_mul_prod_filter_not s (fun i => i % 3 = 0)]
  by_cases h0 : ∀ i ∈ s, i % 3 = 0 → none ∈ t i
  · have hpre : weaveSite false ⁻¹' Set.pi (s : Set ℕ) t
        = Set.pi (((s.filter fun i => ¬ i % 3 = 0).image fun i => 2 * i / 3 : Finset ℕ) : Set ℕ)
            (fun k => some ⁻¹' t (3 * (k / 2) + 1 + k % 2)) := by
      ext a
      simp only [Set.mem_preimage, Set.mem_pi]
      constructor
      · intro h k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hk)
        obtain ⟨his, hi3⟩ := Finset.mem_filter.1 hi
        have hw := h i (Finset.mem_coe.2 his)
        rw [weaveSite_false, ite_eq_right hi3] at hw
        show a (2 * i / 3) ∈ some ⁻¹' t (3 * (2 * i / 3 / 2) + 1 + 2 * i / 3 % 2)
        rw [woven_pos i hi3]
        exact hw
      · intro h i hi
        by_cases hi3 : i % 3 = 0
        · rw [weaveSite_false, ite_eq_left hi3]
          exact h0 i (Finset.mem_coe.1 hi) hi3
        · rw [weaveSite_false, ite_eq_right hi3]
          have hk : a (2 * i / 3) ∈ some ⁻¹' t (3 * (2 * i / 3 / 2) + 1 + 2 * i / 3 % 2) :=
            h (2 * i / 3) (Finset.mem_coe.2 (Finset.mem_image.2
              ⟨i, Finset.mem_filter.2 ⟨Finset.mem_coe.1 hi, hi3⟩, rfl⟩))
          rw [woven_pos i hi3] at hk
          exact hk
    have hA : ∏ i ∈ s with i % 3 = 0, stepLaw d i (t i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      obtain ⟨his, hi3⟩ := Finset.mem_filter.1 hi
      rw [stepLaw, ite_eq_left hi3]
      exact Measure.dirac_apply_of_mem (h0 i his hi3)
    have hinj : Set.InjOn (fun i => 2 * i / 3)
        ((s.filter fun i => ¬ i % 3 = 0 : Finset ℕ) : Set ℕ) := by
      intro i hi j hj e
      have hi3 := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have hj3 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      simp only at e
      calc i = 3 * (2 * i / 3 / 2) + 1 + 2 * i / 3 % 2 := (woven_pos i hi3).symm
        _ = 3 * (2 * j / 3 / 2) + 1 + 2 * j / 3 % 2 := by rw [e]
        _ = j := woven_pos j hj3
    rw [hpre, Measure.infinitePi_pi _ (fun k _ => (measurable_of_finite some) (ht _)),
      Finset.prod_image hinj, hA, one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi3 := (Finset.mem_filter.1 hi).2
    show arrowLaw d (some ⁻¹' t (3 * (2 * i / 3 / 2) + 1 + 2 * i / 3 % 2)) = stepLaw d i (t i)
    rw [woven_pos i hi3, stepLaw, ite_eq_right hi3,
      Measure.map_apply (measurable_of_finite some) (ht i)]
  · obtain ⟨i, hi, hi3, hn⟩ : ∃ i ∈ s, i % 3 = 0 ∧ none ∉ t i := by
      by_contra hc
      exact h0 fun i hi hi3 => by
        by_contra hn
        exact hc ⟨i, hi, hi3, hn⟩
    have hpre : weaveSite false ⁻¹' Set.pi (s : Set ℕ) t = ∅ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨i, Finset.mem_coe.2 hi, ?_⟩
      rw [weaveSite_false, ite_eq_left hi3]
      exact hn
    rw [hpre, measure_empty, Finset.prod_eq_zero (i := i) (Finset.mem_filter.2 ⟨hi, hi3⟩), zero_mul]
    rw [stepLaw, ite_eq_left hi3, Measure.dirac_apply' _ (ht i), Set.indicator_of_notMem hn]

/-- The weaving with parity `0` is measurable and carries independent uniform directions to the
law of the woven lists. -/
theorem WovenMapPiece_holds : WovenMapPiece := by
  intro WP d _
  refine ⟨(WP d 1 one_pos).1 (fun _ => false), ?_⟩
  have := woven_arrowLaw_prob d
  have e : (woven : (Site d → ℕ → Fin d × Bool) → Site d → ℕ → Instr d)
      = fun a y => weaveSite false (a y) := rfl
  unfold arrowMeasure wovenMeasure
  rw [e, Measure.infinitePi_map_pi _ (fun _ => measurable_weaveSite_false d)]
  exact congrArg Measure.infinitePi (funext fun _ => site_map d)

end SandpilePoint
