import StoredChipsThreshold.JumpCountFacts
import StoredChipsThreshold.KilledWalkGreenBounds

/-!
`HeldParticleVisits`. At most `B` particles are held at a site after the first stage, so the walks
that carry them on have mean visits at most `B` times the mean lifetime, which is at most `k/32`.
The numbers held on the cube take finitely many values and are read from the used directions; the
directions that follow are fresh. So the estimate for fixed starts holds for these starts too.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule)

namespace HeightStacks.Threshold.Held

variable {d : ℕ}

/-! ### The numbers held, read from the used directions -/

/-- The number of particles held at `x`, read from the numbers `p.1` of jumps and the directions
`p.2`. -/
noncomputable def held (B : ℕ) (V : Finset (Site d)) (t : Site d → ℕ)
    (p : (Site d → ℕ) × DirSt d) (x : Site d) : ℕ :=
  min (t x + deliver V p.2 p.1 x) B

theorem terminal_eq_held [NeZero d] (B : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    {x : Site d} (hx : x ∈ V) :
    (terminal V t (e, fun _ => store B) x : ℕ)
      = held B V t (madeJumps V t (e, fun _ => store B),
          usedDirs e (madeJumps V t (e, fun _ => store B))) x := by
  set u := madeJumps V t (e, fun _ => store B) with hu
  have h1 : deliver V (usedDirs e u) u x = deliver V e u x := by
    unfold deliver sentTo
    refine Finset.sum_congr rfl fun y _ => congrArg Finset.card (Finset.filter_congr fun k hk => ?_)
    have h : usedDirs e u y k = e y k := ite_eq_left (Finset.mem_range.1 hk)
    rw [h]
  have h2 : arrived V t (e, fun _ => store B) x = t x + deliver V e u x := ite_eq_left hx
  change min (arrived V t (e, fun _ => store B) x) B = min (t x + deliver V (usedDirs e u) u x) B
  rw [h1, h2]

theorem terminal_of_notMem (B : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    {x : Site d} (hx : x ∉ V) : (terminal V t (e, fun _ => store B) x : ℕ) = 0 := by
  have h : arrived V t (e, fun _ => store B) x = 0 := ite_eq_right hx
  change min (arrived V t (e, fun _ => store B) x) B = 0
  rw [h, Nat.zero_min]

/-- The number delivered is measurable in the numbers of jumps and the directions together. -/
theorem measurable_deliver (V : Finset (Site d)) (x : Site d) :
    Measurable fun p : (Site d → ℕ) × DirSt d => deliver V p.2 p.1 x := by
  refine Finset.measurable_sum _ fun y _ => ?_
  have he : ∀ k : ℕ, Measurable fun e : DirSt d => e y k := fun k =>
    (measurable_pi_apply k).comp (measurable_pi_apply y)
  have hs : ∀ n : ℕ, Measurable fun e : DirSt d => sentTo e y x n := by
    intro n
    simp only [sentTo, Finset.card_filter]
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (measurable_of_countable fun a : Fin d × Bool =>
      if nbr y a = x then (1 : ℕ) else 0).comp (he k)
  have h : Measurable fun q : ℕ × DirSt d => sentTo q.2 y x q.1 :=
    measurable_from_prod_countable_right hs
  have hp : Measurable fun p : (Site d → ℕ) × DirSt d => (p.1 y, p.2) :=
    ((measurable_pi_apply y).comp measurable_fst).prodMk measurable_snd
  have hc := h.comp hp
  exact hc

theorem measurable_held (B : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (x : Site d) :
    Measurable fun p : (Site d → ℕ) × DirSt d => held B V t p x := by
  have h := (measurable_of_countable fun n : ℕ => min (t x + n) B).comp (measurable_deliver V x)
  exact h

/-- What the first stage reads is measurable. -/
theorem measurable_read [NeZero d] (B : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) :
    Measurable fun e : DirSt d => (madeJumps V t (e, fun _ => store B),
      usedDirs e (madeJumps V t (e, fun _ => store B))) := by
  have hin : Measurable fun e : DirSt d =>
      ((t, e, fun _ => store B) : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1))) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hu : ∀ x, Measurable fun e : DirSt d => madeJumps V t (e, fun _ => store B) x := by
    intro x
    have h := (measurable_of_countable ENat.toNat).comp ((measurable_jumps V x).comp hin)
    exact h
  have he : ∀ (x : Site d) (k : ℕ), Measurable fun e : DirSt d => e x k := fun x k =>
    (measurable_pi_apply k).comp (measurable_pi_apply x)
  have hused : Measurable fun e : DirSt d =>
      usedDirs e (madeJumps V t (e, fun _ => store B)) := by
    refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
    have hk : MeasurableSet {e : DirSt d | k < madeJumps V t (e, fun _ => store B) x} :=
      measurableSet_lt measurable_const (hu x)
    exact Measurable.ite hk (he x k) measurable_const
  exact (Measurable.of_eval hu).prodMk hused

/-- If for all fixed numbers held the directions are bad with probability at most `β`, then the
directions after the first stage are bad for the numbers held after it with probability at most
`β`. -/
theorem held_split [NeZero d] (h7 : StoredStabilizationFinite) (B : ℕ) (V : Finset (Site d))
    (t : Site d → ℕ) (D : (V → Fin (B + 1)) → Set (DirSt d)) (β : ℝ≥0∞)
    (hβ : ∀ v, dirLaw d (D v) ≤ β) :
    dirLaw d {e | after e (madeJumps V t (e, fun _ => store B))
      ∈ D fun i => terminal V t (e, fun _ => store B) i} ≤ β := by
  have hprob : IsProbabilityMeasure (dirLaw d) := by
    unfold dirLaw
    infer_instance
  obtain ⟨Y, hY⟩ : ∃ Y : DirSt d → (Site d → ℕ) × DirSt d,
      Y = fun e => (madeJumps V t (e, fun _ => store B),
        usedDirs e (madeJumps V t (e, fun _ => store B))) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : DirSt d → V → Fin (B + 1),
      X = fun (e : DirSt d) (i : V) => terminal V t (e, fun _ => store B) i := ⟨_, rfl⟩
  have hYm : Measurable Y := hY ▸ measurable_read B V t
  let S : (V → Fin (B + 1)) → Set ((Site d → ℕ) × DirSt d) := fun v =>
    {p | ∀ i : V, held B V t p i = (v i : ℕ)}
  have hS : ∀ v, MeasurableSet (S v) := fun v => by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_singleton (v i : ℕ)).preimage (measurable_held B V t i)
  have hXY : ∀ v, X ⁻¹' {v} = Y ⁻¹' S v := fun v => by
    ext e
    have h : ∀ i : V, (X e i : ℕ) = held B V t (Y e) i := fun i => by
      rw [hX, hY]
      exact terminal_eq_held B V t e i.2
    change X e = v ↔ ∀ i : V, held B V t (Y e) i = (v i : ℕ)
    simp only [funext_iff, Fin.ext_iff, h]
  have hsum : ∑ v, dirLaw d (Y ⁻¹' S v) ≤ 1 := by
    simp only [← hXY]
    rw [sum_measure_preimage_singleton (μ := dirLaw d) Finset.univ fun v _ => by
      rw [hXY]
      exact hYm (hS v)]
    exact prob_le_one
  calc _ ≤ dirLaw d (⋃ v, {e | Y e ∈ S v ∧ after e (madeJumps V t (e, fun _ => store B))
          ∈ toMeasurable (dirLaw d) (D v)}) := by
        refine measure_mono fun e he => Set.mem_iUnion.2 ⟨X e, ?_, ?_⟩
        · have h : e ∈ X ⁻¹' {X e} := rfl
          rwa [hXY] at h
        · rw [hX]
          exact subset_toMeasurable _ _ he
    _ ≤ ∑ v, dirLaw d (Y ⁻¹' S v) * dirLaw d (D v) := by
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun v _ => le_of_eq ?_)
        rw [← measure_toMeasurable (D v), hY]
        exact (h7 d V B t).2.2 (S v) _ (hS v) (measurableSet_toMeasurable _ _)
    _ ≤ ∑ v, dirLaw d (Y ⁻¹' S v) * β :=
        Finset.sum_le_sum fun v _ => mul_le_mul_right (hβ v) _
    _ ≤ β := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_left hsum β).trans (one_mul β).le

/-! ### Fixed numbers held -/

theorem gBound_pos (d : ℕ) {m : ℕ} (hm : 1 ≤ m) : 0 < gBound d m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold gBound
  split_ifs
  · linarith
  · exact Real.log_pos (by linarith)

theorem card_moved_cube (z : Site d) (m : ℕ) :
    ((ArwDensity.shift d z (cube d m)).card : ℝ) = (m : ℝ) ^ d := by
  have h : (ArwDensity.shift d z (cube d m)).card = (cube d m).card := Finset.card_map _
  rw [h]
  simp [cube, Fintype.card_piFinset]

/-- The mean visits from at most `B` particles at every site are at most `B` times the mean
lifetime. -/
theorem gpot_le {V : Finset (Site d)} (hG : ∀ x y, 0 ≤ greenAt d V x y) {B : ℕ} {t : Site d → ℕ}
    (ht : ∀ y, t y ≤ B) {x : Site d} (hx : x ∈ V) :
    0 ≤ gpot V (fun y => (t y : ℝ)) x ∧ gpot V (fun y => (t y : ℝ)) x ≤ B * gpot V 1 x := by
  rw [gpot_eq_sum V _ hx, gpot_eq_sum V _ hx, Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg (hG x y) (Nat.cast_nonneg _),
    Finset.sum_le_sum fun y _ => ?_⟩
  have h : (t y : ℝ) ≤ B := Nat.cast_le.2 (ht y)
  calc greenAt d V x y * t y ≤ greenAt d V x y * B := mul_le_mul_of_nonneg_left h (hG x y)
    _ = B * (greenAt d V x y * (1 : Site d → ℝ) y) := by rw [Pi.one_apply]; ring

/-- The exponent for the deviation `k/64` from a mean of at most `k/32`. -/
theorem exponent_le {c g w k : ℝ} (hc : 0 < c) (hg : 0 < g) (hk : 0 < k) (hw : 0 ≤ w)
    (hwk : w ≤ k / 32) : c / 192 * k / g ≤ c * (k / 64) ^ 2 / (g * (w + k / 64)) := by
  rw [div_le_div_iff₀ hg (by positivity)]
  have h : 0 ≤ c / 192 * k * g := by positivity
  calc c / 192 * k * (g * (w + k / 64)) = c / 192 * k * g * (w + k / 64) := by ring
    _ ≤ c / 192 * k * g * (3 * k / 64) := mul_le_mul_of_nonneg_left (by linarith) h
    _ = c * (k / 64) ^ 2 * g := by ring

/-- The estimate for fixed numbers held: a union over the sites of the deviations of `k/64`. -/
theorem visits_fixed [NeZero d] {Q : Finset (Site d)} {B : ℕ} {c C g k n : ℝ} (hc : 0 < c)
    (hg : 0 < g) (hk : 0 < k) (hC : 2 ≤ C) (hn : (Q.card : ℝ) = n) {t : Site d → ℕ}
    (ht : ∀ y, t y ≤ B) (hG : ∀ x y, 0 ≤ greenAt d Q x y)
    (hB : ∀ x ∈ Q, (B : ℝ) * gpot Q 1 x ≤ k / 32)
    (hW : ∀ x ∈ Q, ∀ s : ℝ, 0 < s →
      dirLaw d {e | ¬ ∃ r : ℕ, walkVisits Q t e x = r ∧
          |(r : ℝ) - gpot Q (fun y => (t y : ℝ)) x| ≤ s}
        ≤ ENNReal.ofReal (2 * Real.exp
            (-(c * s ^ 2 / (g * (gpot Q (fun y => (t y : ℝ)) x + s)))))) :
    dirLaw d {e | ∃ x ∈ Q, ¬ ∃ r : ℕ, walkVisits Q t e x = r ∧ (r : ℝ) < k / 16}
      ≤ ENNReal.ofReal (C * n * Real.exp (-(c / 192 * k / g))) := by
  have hone : ∀ x ∈ Q, dirLaw d {e | ¬ ∃ r : ℕ, walkVisits Q t e x = r ∧ (r : ℝ) < k / 16}
      ≤ ENNReal.ofReal (2 * Real.exp (-(c / 192 * k / g))) := by
    intro x hx
    obtain ⟨hw0, hw⟩ := gpot_le hG ht hx
    have hw' := hw.trans (hB x hx)
    refine (measure_mono fun e he => ?_).trans ((hW x hx (k / 64) (by linarith)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (neg_le_neg (exponent_le hc hg hk hw0 hw'))) two_pos.le)))
    rintro ⟨r, hr, hdev⟩
    have := (abs_le.1 hdev).2
    exact he ⟨r, hr, by linarith⟩
  have hset : {e | ∃ x ∈ Q, ¬ ∃ r : ℕ, walkVisits Q t e x = r ∧ (r : ℝ) < k / 16}
      = ⋃ x ∈ Q, {e | ¬ ∃ r : ℕ, walkVisits Q t e x = r ∧ (r : ℝ) < k / 16} := by
    ext e
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hone).trans ?_)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  have hE := mul_nonneg hn0 (Real.exp_pos (-(c / 192 * k / g))).le
  linarith [mul_le_mul_of_nonneg_right hC hE]

/-- An estimate for all fixed numbers held is true for the numbers held after the first stage. -/
theorem visits_held [NeZero d] (h7 : StoredStabilizationFinite) {Q : Finset (Site d)} {B : ℕ}
    {h : Site d → ℕ} {k : ℝ}
    {β : ℝ≥0∞} (hD : ∀ t : Site d → ℕ, (∀ y, t y ≤ B) →
      dirLaw d {e | ∃ x ∈ Q, ¬ ∃ r : ℕ, walkVisits Q t e x = r ∧ (r : ℝ) < k / 16} ≤ β) :
    dirLaw d {e | ∃ x ∈ Q, ¬ ∃ r : ℕ,
      walkVisits Q (fun y => (terminal Q (fun u => h u / 2) (e, fun _ => store B) y : ℕ))
        (after e (firstJ B Q h e)) x = r ∧ (r : ℝ) < k / 16} ≤ β := by
  let num : (Q → Fin (B + 1)) → Site d → ℕ := fun v y => ((extend v 0 y : Fin (B + 1)) : ℕ)
  let D : (Q → Fin (B + 1)) → Set (DirSt d) := fun v =>
    {e | ∃ x ∈ Q, ¬ ∃ r : ℕ, walkVisits Q (num v) e x = r ∧ (r : ℝ) < k / 16}
  have hβ : ∀ v, dirLaw d (D v) ≤ β := fun v => hD (num v) fun y => (extend v 0 y).is_le
  refine le_trans (measure_mono fun e he => ?_) (held_split h7 B Q (fun u => h u / 2) D β hβ)
  have hnum : num (fun i => terminal Q (fun u => h u / 2) (e, fun _ => store B) i)
      = fun y => (terminal Q (fun u => h u / 2) (e, fun _ => store B) y : ℕ) := by
    funext y
    by_cases hy : y ∈ Q
    · exact congrArg Fin.val (dite_eq_left hy)
    · exact (congrArg Fin.val (dite_eq_right hy)).trans (terminal_of_notMem B Q _ e hy).symm
  change ∃ x ∈ Q, ¬ ∃ r : ℕ,
    walkVisits Q (num fun i => terminal Q (fun u => h u / 2) (e, fun _ => store B) i)
      (after e (firstJ B Q h e)) x = r ∧ (r : ℝ) < k / 16
  rw [hnum]
  exact he

end HeightStacks.Threshold.Held

namespace HeightStacks.Threshold

open Held

theorem heldParticleVisits_holds : KilledWalkGreenBounds → VisitDeviation →
    StoredStabilizationFinite → HeldParticleVisits := by
  intro killedWalkGreenBounds h10 h7 R d _
  obtain ⟨C0, hC0, hG⟩ := (killedWalkGreenBounds d).1
  obtain ⟨c, hc, hW⟩ := h10 d
  have hB : 0 ≤ 32 * (R.B : ℝ) * C0 := by positivity
  refine ⟨2 + 32 * R.B * C0, c / 192, by linarith, by linarith, fun m hm z => ?_⟩
  intro Q h k hk
  have hg := gBound_pos d hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
  have hk1 : (2 + 32 * R.B * C0) * (m : ℝ) ^ 2 ≤ k := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) hk
    linarith [mul_nonneg hg.le (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) d)]
  have hk0 : 0 < k := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hk1
  have hD : ∀ t : Site d → ℕ, (∀ y, t y ≤ R.B) →
      dirLaw d {e | ∃ x ∈ Q, ¬ ∃ r : ℕ, walkVisits Q t e x = r ∧ (r : ℝ) < k / 16}
        ≤ ENNReal.ofReal ((2 + 32 * R.B * C0) * (m : ℝ) ^ d
            * Real.exp (-(c / 192 * k / gBound d m))) := fun t ht =>
    visits_fixed hc hg hk0 (by linarith) (card_moved_cube z m) ht
      (fun x y => ((hG m hm z Q subset_rfl).2 x y).1)
      (fun x _ => by
        have h2 := mul_le_mul_of_nonneg_left ((hG m hm z Q subset_rfl).1 x).2
          (Nat.cast_nonneg (α := ℝ) R.B)
        have h3 : (2 + 32 * R.B * C0) * (m : ℝ) ^ 2
            = 2 * (m : ℝ) ^ 2 + 32 * (R.B * (C0 * (m : ℝ) ^ 2)) := by ring
        linarith)
      fun x hx => hW m hm z t x hx
  exact visits_held h7 hD

end HeightStacks.Threshold
