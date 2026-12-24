/-
The nested cubes (lines 173-175): the probability that a child has a bad half among its available
vertices, and that a first half misses the set of another child.
-/
import LongRange.Seed.CubeMiss

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Cube

variable {d : ℕ} {α a : ℝ} [IsProbabilityMeasure (coin a)] [IsProbabilityMeasure (stepLaw d α)]
  [IsProbabilityMeasure (coin (1 / 2))]

omit [IsProbabilityMeasure (coin (1 / 2))] in
lemma measurable_half_card (W : Finset (Site d)) (c : Bool) :
    Measurable fun β : Site d → Bool => (half β W c).card := by
  simp only [half, Finset.card_filter]
  exact Finset.measurable_sum _ fun v _ => Measurable.ite
    (measurableSet_eq_fun (measurable_pi_apply v) measurable_const) measurable_const
    measurable_const

/-- The halves of the available vertices of a child are both large with high probability. -/
lemma bad_halves (hC : ConnectPiece) (hd : 1 ≤ d) (m T : ℕ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ)
    (z : Site d) :
    (law d α a).real (⋃ o : Finset (Site d) × Finset (Site d),
        {x | cubeData m T A x.1 x.2 n z = some o} ∩
          {x | 3 * (half (x.2 n) o.2 true).card < o.2.card ∨
            3 * (half (x.2 n) o.2 false).card < o.2.card})
      ≤ 2 * Real.exp (-(A * (((8 : ℝ) ^ d - 1) / 3) ^ n / 18)) := by
  classical
  refine real_iUnion_inter_le _ _ _ (by positivity)
    (fun o => measurableSet_cubeData hC hd m T hA n z (some o))
    (fun o o' h => Set.disjoint_left.2 fun x h1 h2 =>
      h (Option.some.inj (h1.symm.trans h2))) fun o ⟨x0, hx0⟩ => ?_
  obtain ⟨-, -, -, -, hW, -⟩ := hC d hd m T A hA x0.1 x0.2 n z o.1 o.2 hx0
  have hπ : MeasurePreserving (fun x : Om d => x.2 n) (law d α a)
      (Measure.infinitePi fun _ : Site d => coin (1 / 2)) :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ => Measure.infinitePi fun _ : Site d => coin (1 / 2)) n).comp
      measurePreserving_snd
  have hm : ∀ c, MeasurableSet {β : Site d → Bool | 3 * (half β o.2 c).card < o.2.card} :=
    fun c => measurableSet_lt ((measurable_half_card o.2 c).const_mul 3) measurable_const
  have one : ∀ c, (law d α a).real {x | 3 * (half (x.2 n) o.2 c).card < o.2.card}
      ≤ Real.exp (-(A * (((8 : ℝ) ^ d - 1) / 3) ^ n / 18)) := by
    intro c
    have e : (law d α a).real {x | 3 * (half (x.2 n) o.2 c).card < o.2.card}
        = (Measure.infinitePi fun _ : Site d => coin (1 / 2)).real
          {β | 3 * (half β o.2 c).card < o.2.card} :=
      congrArg ENNReal.toReal (hπ.measure_preimage (hm c).nullMeasurableSet)
    rw [e]
    refine (coin_third o.2 c).trans (Real.exp_le_exp.2 ?_)
    linarith
  have hN : MeasurableSet {x : Om d | 3 * (half (x.2 n) o.2 true).card < o.2.card ∨
      3 * (half (x.2 n) o.2 false).card < o.2.card} :=
    ((hm true).preimage hπ.measurable).union ((hm false).preimage hπ.measurable)
  rw [real_inter (fun _ => False) (fun _ _ => False) (fun l _ => l = n)
    (measurableSet_cubeData hC hd m T hA n z (some o)) hN, mul_comm]
  · refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add (one true) (one false))
  · intro x y
    have e : cubeData m T A (splice (fun _ => False) (fun _ _ => False) (fun l _ => l = n) x y).1
        (splice (fun _ => False) (fun _ _ => False) (fun l _ => l = n) x y).2 n z
        = cubeData m T A x.1 x.2 n z :=
      cubeData_congr hC hd m T hA _ _ _ _ n z (fun v _ => ite_eq_right not_false)
        (fun v _ j _ _ => ite_eq_right not_false) (fun l hl v _ => ite_eq_right hl.ne)
    exact Iff.of_eq (congrArg (· = some o) e)
  · intro x y
    have e : (splice (fun _ => False) (fun _ _ => False) (fun l _ => l = n) x y).2 n = y.2 n :=
      funext fun v => ite_eq_left rfl
    simp only [Set.mem_ofPred_eq, e]

/-- The first half of one child has an edge into the set of another with high probability. -/
lemma missed_pair (hC : ConnectPiece) (hd : 1 ≤ d) (m T : ℕ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ)
    (h0 : ∀ y : Site d, 0 ≤ stepP α y) (heps : 0 ≤ eps d α) (hα : 0 ≤ α) {c : ℝ}
    (hc : c ≤ Real.sqrt d ^ (-((d : ℝ) + α)) / 6) {κ κ' : Fin d → Fin 8} (hκ : κ ≠ κ') :
    (law d α a).real (⋃ o : (Finset (Site d) × Finset (Site d)) ×
          (Finset (Site d) × Finset (Site d)),
        {x | cubeData m T A x.1 x.2 n (corner m n 0 κ) = some o.1 ∧
          cubeData m T A x.1 x.2 n (corner m n 0 κ') = some o.2} ∩ Missed T n o.1.2 o.2.1)
      ≤ Real.exp (-(c * T * eps d α * A ^ 2 * ((((8 : ℝ) ^ d - 1) ^ 2) / 3) ^ n
          / ((8 : ℝ) ^ (n + 1) * (m : ℝ)) ^ ((d : ℝ) + α))) := by
  classical
  refine real_iUnion_inter_le _ _ _ (Real.exp_nonneg _)
    (fun o => (measurableSet_cubeData hC hd m T hA n _ (some o.1)).inter
      (measurableSet_cubeData hC hd m T hA n _ (some o.2)))
    (fun o o' h => Set.disjoint_left.2 fun x h1 h2 =>
      h (Prod.ext (Option.some.inj (h1.1.symm.trans h2.1))
        (Option.some.inj (h1.2.symm.trans h2.2)))) fun o ⟨x0, hx0⟩ => ?_
  obtain ⟨⟨S, W⟩, ⟨S', W'⟩⟩ := o
  obtain ⟨hWS, hS, -, -, hW, -⟩ := hC d hd m T A hA x0.1 x0.2 n _ S W hx0.1
  obtain ⟨-, hS', -, hS'c, -, -⟩ := hC d hd m T A hA x0.1 x0.2 n _ S' W' hx0.2
  dsimp only
  have hWc : W ⊆ cube (corner m n 0 κ) (8 ^ n * m) := hWS.trans hS
  have hdis : ∀ v ∈ cube (corner m n 0 κ') (8 ^ n * m), v ∉ W := fun v hv hvW =>
    hκ (child_eq (hWc hvW) hv)
  set R : ℝ := (8 : ℝ) ^ (n + 1) * (m : ℝ) with hR
  have hR0 : 0 ≤ R := by positivity
  set p : ℝ := eps d α * (Real.sqrt d * R) ^ (-((d : ℝ) + α)) with hp
  have hp0 : 0 ≤ p := mul_nonneg heps (Real.rpow_nonneg (by positivity) _)
  have hstep : ∀ v ∈ W, ∀ w ∈ S', p ≤ stepP α (w - v) := by
    intro v hv w hw
    have hvw : w - v ≠ 0 := sub_ne_zero.2 fun e => hdis v (e ▸ hS' hw) hv
    refine stepP_ge hα heps hR0 hvw fun i => ?_
    have h1 := mem_cube.1 (child_sub m n 0 κ (hWc hv)) i
    have h2 := mem_cube.1 (child_sub m n 0 κ' (hS' hw)) i
    simp only [Pi.zero_apply, zero_add] at h1 h2
    have h3 : |(w - v) i| ≤ ((8 ^ (n + 1) * m : ℕ) : ℤ) := by
      rw [Pi.sub_apply, abs_le]
      omega
    have h4 : |(((w - v) i : ℤ) : ℝ)| ≤ (((8 ^ (n + 1) * m : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast h3
    refine h4.trans (le_of_eq ?_)
    simp [hR]
  obtain ⟨hMm, hMb⟩ := missed_bound (α := α) (a := a) h0 hp0 T n W S' hstep
  set p2 : Site d → ℕ → Prop := fun v j => v ∈ W ∧ T / 2 ≤ j with hp2
  set p3 : ℕ → Site d → Prop := fun l v => l = n ∧ v ∈ W with hp3
  have hone : ∀ u u' : Om d, u'.1.1 = u.1.1 → (∀ v j, ¬p2 v j → u'.1.2 v j = u.1.2 v j) →
      (∀ l v, l < n → u'.2 l v = u.2 l v) →
      cubeData m T A u.1 u.2 n (corner m n 0 κ) = some (S, W) →
      cubeData m T A u'.1 u'.2 n (corner m n 0 κ) = some (S, W) := by
    intro u u' e1 e2 e3 hu
    rw [← hu]
    refine cubeData_congr hC hd m T hA _ _ _ _ n _ (fun v _ => congrFun e1 v)
      (fun v _ j _ h => e2 v j fun hp => ?_) (fun l hl v _ => e3 l v hl)
    rcases h with h | h
    · rw [hu] at h
      exact h hp.1
    · exact absurd hp.2 (not_le.2 h)
  rw [show {x : Om d | cubeData m T A x.1 x.2 n (corner m n 0 κ) = some (S, W) ∧
        cubeData m T A x.1 x.2 n (corner m n 0 κ') = some (S', W')}
      = {x | cubeData m T A x.1 x.2 n (corner m n 0 κ) = some (S, W)} ∩
        {x | cubeData m T A x.1 x.2 n (corner m n 0 κ') = some (S', W')} from rfl]
  rw [real_inter (fun _ => False) p2 p3
    ((measurableSet_cubeData hC hd m T hA n _ (some (S, W))).inter
      (measurableSet_cubeData hC hd m T hA n _ (some (S', W')))) hMm, mul_comm]
  · refine mul_le_mul_of_nonneg_right (hMb.trans (Real.exp_le_exp.2 (neg_le_neg ?_)))
      measureReal_nonneg
    have hD : (1 : ℝ) ≤ (8 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hX : (0 : ℝ) ≤ A * (((8 : ℝ) ^ d - 1) / 3) ^ n :=
      mul_nonneg hA (pow_nonneg (by linarith) _)
    have hY : (0 : ℝ) ≤ A * ((8 : ℝ) ^ d - 1) ^ n := mul_nonneg hA (pow_nonneg (by linarith) _)
    have hpow : ((((8 : ℝ) ^ d - 1) ^ 2) / 3) ^ n
        = ((8 : ℝ) ^ d - 1) ^ n * (((8 : ℝ) ^ d - 1) / 3) ^ n := by
      rw [← mul_pow]
      ring
    have hpR : p = eps d α * Real.sqrt d ^ (-((d : ℝ) + α)) / R ^ ((d : ℝ) + α) := by
      rw [hp, Real.mul_rpow (Real.sqrt_nonneg _) hR0, Real.rpow_neg hR0, div_eq_mul_inv,
        mul_assoc]
    set r : ℝ := Real.sqrt d ^ (-((d : ℝ) + α)) with hr
    set Q : ℝ := R ^ ((d : ℝ) + α) with hQ
    have hQ0 : 0 ≤ Q := Real.rpow_nonneg hR0 _
    have hr0 : 0 ≤ r := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hZ : (0 : ℝ) ≤ eps d α / Q * T := mul_nonneg (div_nonneg heps hQ0) (Nat.cast_nonneg _)
    calc c * T * eps d α * A ^ 2 * ((((8 : ℝ) ^ d - 1) ^ 2) / 3) ^ n / Q
        = (eps d α / Q * T) * (c * ((A * ((8 : ℝ) ^ d - 1) ^ n)
            * (A * (((8 : ℝ) ^ d - 1) / 3) ^ n))) := by rw [hpow]; ring
      _ ≤ (eps d α / Q * T) * (r / 6 * ((S'.card : ℝ) * W.card)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul hS'c hW hX (Nat.cast_nonneg _))
            (mul_nonneg hY hX) (by positivity)) hZ
      _ = p * S'.card * T * W.card / 6 := by rw [hpR]; ring
  · intro x y
    set x' := splice (fun _ => False) p2 p3 x y with hx'
    have e1 : x'.1.1 = x.1.1 := funext fun v => ite_eq_right not_false
    have e2 : ∀ v j, ¬p2 v j → x'.1.2 v j = x.1.2 v j := fun v j h => ite_eq_right h
    have e3 : ∀ l v, l < n → x'.2 l v = x.2 l v := fun l v hl => ite_eq_right fun h => hl.ne h.1
    have e' : cubeData m T A x'.1 x'.2 n (corner m n 0 κ')
        = cubeData m T A x.1 x.2 n (corner m n 0 κ') :=
      cubeData_congr hC hd m T hA _ _ _ _ n _ (fun v _ => congrFun e1 v)
        (fun v hv j _ _ => e2 v j fun h => hdis v hv h.1)
        (fun l hl v _ => e3 l v hl)
    refine and_congr ⟨fun h => ?_, fun h => ?_⟩ (Iff.of_eq (congrArg (· = some (S', W')) e'))
    · exact hone x' x e1.symm (fun v j hp => (e2 v j hp).symm) (fun l v hl => (e3 l v hl).symm) h
    · exact hone x x' e1 e2 e3 h
  · intro x y
    set x' := splice (fun _ => False) p2 p3 x y with hx'
    have eh : half (x'.2 n) W true = half (y.2 n) W true := by
      refine Finset.filter_congr fun v hv => ?_
      have : x'.2 n v = y.2 n v := ite_eq_left ⟨rfl, hv⟩
      rw [this]
    have ee : Edge T x'.1 (half (y.2 n) W true) S' ↔ Edge T y.1 (half (y.2 n) W true) S' := by
      refine exists_congr fun v => and_congr_right fun hv => exists_congr fun j =>
        and_congr_right fun hj => and_congr_right fun _ => ?_
      have : x'.1.2 v j = y.1.2 v j := ite_eq_left ⟨(Finset.mem_filter.1 hv).1, hj⟩
      rw [this]
    simp only [Missed, Set.mem_ofPred_eq, eh, ee]

end Cube
end StageB
end ArwLongrange
