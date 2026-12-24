/-
Walks from the two ends with signed numbers of walkers, lines 457-458: first the positive
parts, then the inverse shift for the negative parts, which has the same law by invariance.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The signed exit counts of walks from the ends stay near their means, `scale:le:coarse`. -/
lemma CoarseRoute_ends (𝓜 : Set Model) (hP : WalkPreserve 𝓜) (hA : WalkAdd 𝓜) (hB : WalkBernstein 𝓜) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ (a c : ℤ) (t : ℝ), 1 ≤ t →
      lawTree lam n {ω | C * (Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t)
          < bigger (((exitsW n (endSrc n a c) ω).1 : ℝ) - ((a : ℝ) * n + c) / (n + 1),
              ((exitsW n (endSrc n a c) ω).2 : ℝ) - ((a : ℝ) + c * n) / (n + 1))}
        ≤ ENNReal.ofReal (8 * Real.exp (-t)) := by
  obtain ⟨C, hC, hB⟩ := hB
  refine ⟨2 * C, by positivity, fun lam hlam n hn a c t ht => ?_⟩
  set μ := lawTree lam n with hμ
  obtain ⟨a₁, ha₁⟩ : ∃ k : ℕ, k = a.toNat := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ k : ℕ, k = (-a).toNat := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ k : ℕ, k = c.toNat := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ k : ℕ, k = (-c).toNat := ⟨_, rfl⟩
  have ea : (a : ℝ) = a₁ - a₂ := by
    have : a = (a₁ : ℤ) - a₂ := by omega
    exact_mod_cast this
  have ec : (c : ℝ) = c₁ - c₂ := by
    have : c = (c₁ : ℤ) - c₂ := by omega
    exact_mod_cast this
  have aa : |(a : ℝ)| = a₁ + a₂ := by
    have : |a| = (a₁ : ℤ) + a₂ := by rcases abs_cases a with h | h <;> omega
    exact_mod_cast this
  have ac : |(c : ℝ)| = c₁ + c₂ := by
    have : |c| = (c₁ : ℤ) + c₂ := by rcases abs_cases c with h | h <;> omega
    exact_mod_cast this
  set v₁ := endSrc n a₁ c₁ with hv₁
  set v₂ := endSrc n a₂ c₂ with hv₂
  have hsum : endSrc n a c = v₁ + -v₂ := by
    funext x
    have h1 : a = (a₁ : ℤ) - a₂ := by omega
    have h2 : c = (c₁ : ℤ) - c₂ := by omega
    simp only [hv₁, hv₂, endSrc, Pi.add_apply, Pi.neg_apply]
    split_ifs <;> omega
  set R : ℝ := C * (Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t) with hR
  have hR₁ : C * (Real.sqrt (t * ((a₁ : ℝ) + c₁) / (n + 1)) + t) ≤ R := by
    rw [hR, aa, ac]
    have h1 : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
    have ht0 : 0 ≤ t := by linarith
    gcongr <;> linarith
  have hR₂ : C * (Real.sqrt (t * ((a₂ : ℝ) + c₂) / (n + 1)) + t) ≤ R := by
    rw [hR, aa, ac]
    have h1 : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have ht0 : 0 ≤ t := by linarith
    gcongr <;> linarith
  have pres := fun v => (hP lam hlam n v).1
  have meas := fun v => (hP lam hlam n v).2.2
  have hadd := hA lam hlam n hn
  -- the walks from the zero source have no exits
  have hzero : ∀ᵐ ω ∂μ, exitsW n 0 ω = 0 := by
    have h1 : ∀ᵐ ω ∂μ, exitsW n 0 (walkR n 0 ω) = 0 := by
      filter_upwards [hadd] with ω h
      have := (h 0 0).2.1
      rw [add_zero] at this
      exact left_eq_add.1 this
    have hs : MeasurableSet {ω : LineEnv | exitsW n 0 ω = 0} :=
      meas 0 (measurableSet_singleton 0)
    have hs' : MeasurableSet {ω : LineEnv | ¬exitsW n 0 ω = 0} := hs.compl
    rw [ae_iff] at h1 ⊢
    rw [← (pres 0).measure_preimage hs'.nullMeasurableSet]
    exact h1
  have hinv : ∀ᵐ ω ∂μ, exitsW n (-v₂) (walkR n v₂ ω) = -exitsW n v₂ ω := by
    filter_upwards [hadd, hzero] with ω h h0
    have := (h v₂ (-v₂)).2.1
    rw [add_neg_cancel, h0] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have hsplit : ∀ᵐ ω ∂μ, exitsW n (endSrc n a c) ω
      = exitsW n v₁ ω + exitsW n (-v₂) (walkR n v₁ ω) := by
    filter_upwards [hadd] with ω h
    rw [hsum]
    exact (h v₁ (-v₂)).2.1
  -- the inverse shift has the law of the forward one with the sign changed
  have hneg : ∀ f : ℤ × ℤ → Set ℝ, ∀ S : Set (ℤ × ℤ),
      μ {ω | exitsW n (-v₂) (walkR n v₁ ω) ∈ S} = μ {ω | -exitsW n v₂ ω ∈ S} := by
    intro _ S
    have hs : MeasurableSet {ω : LineEnv | exitsW n (-v₂) ω ∈ S} :=
      meas (-v₂) S.to_countable.measurableSet
    have h1 := (pres v₁).measure_preimage hs.nullMeasurableSet
    have h2 := (pres v₂).measure_preimage hs.nullMeasurableSet
    refine h1.trans (h2.symm.trans (measure_congr ?_))
    filter_upwards [hinv] with ω h
    change (exitsW n (-v₂) (walkR n v₂ ω) ∈ S) = (-exitsW n v₂ ω ∈ S)
    rw [h]
  have B₁ := hB lam hlam n hn a₁ c₁ t ht
  have B₂ := hB lam hlam n hn a₂ c₂ t ht
  have X₁ : μ {ω | R < |((exitsW n v₁ ω).1 : ℝ) - ((a₁ : ℝ) * n + c₁) / (n + 1)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-t)) :=
    le_trans (measure_mono fun ω h => lt_of_le_of_lt hR₁ h) B₁.1
  have Y₁ : μ {ω | R < |((exitsW n v₁ ω).2 : ℝ) - ((a₁ : ℝ) + c₁ * n) / (n + 1)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-t)) :=
    le_trans (measure_mono fun ω h => lt_of_le_of_lt hR₁ h) B₁.2
  have X₂ : μ {ω | R < |((exitsW n (-v₂) (walkR n v₁ ω)).1 : ℝ)
        + ((a₂ : ℝ) * n + c₂) / (n + 1)|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
    refine le_trans (le_of_eq (hneg (fun _ => ∅)
      {p | R < |(p.1 : ℝ) + ((a₂ : ℝ) * n + c₂) / (n + 1)|})) ?_
    refine le_trans (measure_mono fun ω h => ?_) B₂.1
    change R < |(((-exitsW n v₂ ω).1 : ℤ) : ℝ) + _| at h
    rw [Prod.fst_neg, Int.cast_neg, neg_add_eq_sub, abs_sub_comm] at h
    exact lt_of_le_of_lt hR₂ h
  have Y₂ : μ {ω | R < |((exitsW n (-v₂) (walkR n v₁ ω)).2 : ℝ)
        + ((a₂ : ℝ) + c₂ * n) / (n + 1)|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
    refine le_trans (le_of_eq (hneg (fun _ => ∅)
      {p | R < |(p.2 : ℝ) + ((a₂ : ℝ) + c₂ * n) / (n + 1)|})) ?_
    refine le_trans (measure_mono fun ω h => ?_) B₂.2
    change R < |(((-exitsW n v₂ ω).2 : ℤ) : ℝ) + _| at h
    rw [Prod.snd_neg, Int.cast_neg, neg_add_eq_sub, abs_sub_comm] at h
    exact lt_of_le_of_lt hR₂ h
  have h8 : ENNReal.ofReal (8 * Real.exp (-t))
      = ENNReal.ofReal (2 * Real.exp (-t)) + ENNReal.ofReal (2 * Real.exp (-t))
        + (ENNReal.ofReal (2 * Real.exp (-t)) + ENNReal.ofReal (2 * Real.exp (-t))) := by
    have h0 : (0 : ℝ) ≤ 2 * Real.exp (-t) := by positivity
    rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [h8]
  refine le_trans (measure_mono_ae ?_) (le_trans (measure_union_le _ _)
    (add_le_add (le_trans (measure_union_le _ _) (add_le_add X₁ X₂))
      (le_trans (measure_union_le _ _) (add_le_add Y₁ Y₂))))
  filter_upwards [hsplit] with ω h
  intro (hbig : 2 * C * (Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t) < _)
  have hbig' : R + R < bigger (((exitsW n (endSrc n a c) ω).1 : ℝ) - ((a : ℝ) * n + c) / (n + 1),
      ((exitsW n (endSrc n a c) ω).2 : ℝ) - ((a : ℝ) + c * n) / (n + 1)) := by
    refine lt_of_eq_of_lt ?_ hbig
    rw [hR]; ring
  have e1 : ((exitsW n (endSrc n a c) ω).1 : ℝ) - ((a : ℝ) * n + c) / (n + 1)
      = (((exitsW n v₁ ω).1 : ℝ) - ((a₁ : ℝ) * n + c₁) / (n + 1))
        + (((exitsW n (-v₂) (walkR n v₁ ω)).1 : ℝ) + ((a₂ : ℝ) * n + c₂) / (n + 1)) := by
    rw [h, Prod.fst_add, Int.cast_add, ea, ec]; ring
  have e2 : ((exitsW n (endSrc n a c) ω).2 : ℝ) - ((a : ℝ) + c * n) / (n + 1)
      = (((exitsW n v₁ ω).2 : ℝ) - ((a₁ : ℝ) + c₁ * n) / (n + 1))
        + (((exitsW n (-v₂) (walkR n v₁ ω)).2 : ℝ) + ((a₂ : ℝ) + c₂ * n) / (n + 1)) := by
    rw [h, Prod.snd_add, Int.cast_add, ea, ec]; ring
  have split : ∀ x y : ℝ, R + R < |x + y| → R < |x| ∨ R < |y| := by
    intro x y hxy
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact absurd (lt_of_lt_of_le hxy ((abs_add_le x y).trans (add_le_add hc.1 hc.2)))
      (lt_irrefl _)
  unfold bigger at hbig'
  dsimp only at hbig'
  rw [e1, e2, lt_max_iff] at hbig'
  rcases hbig' with h1 | h1
  · exact Or.inl (split _ _ h1)
  · exact Or.inr (split _ _ h1)

end ArwHyper
