import StoredChipsShape.ShapeFromClaims

/-!
# The shape theorem from the limits in the box and on the lattice (S l.56-73, 422)

The maps of the statement give the stacks of directions and heights. There the jump counts are
those of the whole lattice, and for large `n` those of the killing box. One almost sure event for
countably many tolerances serves all of them.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

/-- A site that emits is visited: without arrivals nothing is required. -/
private lemma emitting_free {R : Rule} {d : ℕ} [NeZero d] (h1 : JumpCountEquation) (n : ℕ)
    (ω : Env R d) :
    emitting (freeJumps n ω) ⊆ visited (source d n) ω.1 (freeJumps n ω) := by
  intro x hx
  have hx' : 0 < ⨆ V : Finset (Site d), jumps V (source d n) ω.1 ω.2 x := hx
  obtain ⟨V, hV⟩ := lt_iSup_iff.1 hx'
  have heq := congrFun ((h1 R d).1 V (source d n) ω.1 ω.2).1 x
  have hxV : x ∈ V := by
    by_contra h
    rw [((h1 R d).1 V (source d n) ω.1 ω.2).2 x h] at hV
    exact lt_irrefl _ hV
  rw [← heq] at hV
  unfold required at hV
  rw [ite_eq_left hxV] at hV
  unfold upto at hV
  obtain ⟨a, ha⟩ := lt_iSup_iff.1 hV
  obtain ⟨hale, hapos⟩ := lt_iSup_iff.1 ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [needed] at hapos
  show 0 < arrivals (source d n) ω.1 (freeJumps n ω) x
  unfold arrivals
  by_cases ht : source d n x = 0
  swap
  · exact lt_of_lt_of_le (by exact_mod_cast Nat.pos_of_ne_zero ht) le_self_add
  have hsum : ∃ y ∈ V, (⨆ (m : ℕ) (_ : (m : ℕ∞) ≤ jumps V (source d n) ω.1 ω.2 y),
      (sentTo ω.1 y x m : ℕ∞)) ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h, ht, Nat.cast_zero, add_zero, nonpos_iff_eq_zero,
      Nat.cast_eq_zero] at hale
    exact ha0 hale
  obtain ⟨y, -, hy⟩ := hsum
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 (pos_iff_ne_zero.2 hy)
  obtain ⟨hmle, hmpos⟩ := lt_iSup_iff.1 hm
  have hmpos' : 0 < sentTo ω.1 y x m := by exact_mod_cast hmpos
  obtain ⟨k, hk⟩ := Finset.card_pos.1 hmpos'
  rw [Finset.mem_filter, Finset.mem_range] at hk
  have hkU : (k : ℕ∞) < freeJumps n ω y :=
    lt_of_lt_of_le (by exact_mod_cast hk.1)
      (hmle.trans (le_iSup (fun W : Finset (Site d) => jumps W (source d n) ω.1 ω.2 y) V))
  refine lt_of_lt_of_le ?_ le_add_self
  rw [Set.encard_pos]
  exact ⟨(y, k), hkU, hk.2⟩

/-- Proof of `LimitsGiveShape` (S l.56-73, 422). -/
theorem limitsGiveShape_holds : LimitsGiveShape := by
  intro h7 h1a h8b _ h10 h17a h17b h18a h18b h19 R d _
  obtain ⟨hU, hr0, hrB, hC⟩ := h7 R d
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = StoredChips.rhoc R d := ⟨_, rfl⟩
  rw [← hρ] at hr0 hrB hC ⊢
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * radius d ρ + 4)
  have hs : Setting R d ρ J := ⟨hr0, hC, hJ⟩
  have hr : 0 < radius d ρ := by
    unfold radius ballVol
    exact Real.rpow_pos_of_pos (mul_pos (ENNReal.toReal_pos
      (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne) hr0) _
  obtain ⟨hmp, hfz, hjumps, -⟩ := h8b R d
  have tr := hmp.quasiMeasurePreserving
  obtain ⟨hbox, hfine, -⟩ := h17b R d ρ J hs
  have hpile : ∀ᵐ σ ∂StoredChips.stacksLaw R d, ∀ n : ℕ,
      pileJumps n σ = freeJumps n (σ.2, StoredChips.heightAfter σ) := by
    filter_upwards [tr.ae hfz] with σ hσ n
    funext x
    exact iSup_congr fun V => hjumps σ hσ V _ x
  have heq : ∀ᵐ σ ∂StoredChips.stacksLaw R d, ∀ᶠ n in atTop,
      scaledPile n σ = scaledJumps J n (σ.2, StoredChips.heightAfter σ) := by
    filter_upwards [hpile, tr.ae hbox] with σ hp hb
    filter_upwards [hb] with n hn
    funext x
    unfold scaledPile scaledJumps
    rw [(hp n).trans hn]
    rfl
  have hfin : FiniteRange R d := by
    filter_upwards [hpile, tr.ae hfine] with σ h1 h2 n
    unfold pileVisited
    rw [h1 n]
    exact h2 n
  have hin : ∀ ε : ℝ, 0 < ε → ε < radius d ρ → ∀ᵐ ω ∂stackLaw R d fun _ => 0,
      ∀ᶠ n in atTop, latBall d ((radius d ρ - ε) * scale d n) ⊆ emitting (boxJumps J n ω) := by
    intro ε hε hεr
    by_cases hd : d = 1
    · filter_upwards [h18a R d ρ J hs ε hε hεr] with ω hω
      filter_upwards [hω 1 one_pos] with n hn x hx
      exact pos_iff_ne_zero.2 (hn x (Or.inl hd) hx).1
    · have hd2 : 2 ≤ d := by
        have := NeZero.ne d
        omega
      obtain ⟨δ, hδ, h0⟩ := h18b R d ρ J hs hd2
      filter_upwards [h18a R d ρ J hs ε hε hεr, h0] with ω hω hω0
      filter_upwards [hω δ hδ, hω0] with n hn hn0 x hx
      rcases le_total (δ * scale d n) ‖toPt x‖ with h | h
      · exact pos_iff_ne_zero.2 (hn x (Or.inr h) hx).1
      · exact pos_iff_ne_zero.2 (hn0 x h).1
  have hincl : Inclusions R d ρ := by
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min 1 (radius d ρ) := ⟨_, rfl⟩
    have hm0 : 0 < m := by
      rw [hm]
      exact lt_min one_pos hr
    have hmr : m ≤ radius d ρ := hm.le.trans (min_le_right _ _)
    have he : ∀ k : ℕ, 0 < m / (k + 2) ∧ m / (k + 2) < m := fun k =>
      ⟨by positivity, div_lt_self hm0 (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith)⟩
    have h1 := ae_all_iff.2 fun k : ℕ =>
      hin (m / (k + 2)) (he k).1 ((he k).2.trans_le hmr)
    have h2 := ae_all_iff.2 fun k : ℕ =>
      (h17a R d).2 ρ J hs (m / (k + 2)) (he k).1 ((he k).2.trans_le hm.le)
    filter_upwards [hpile, tr.ae h1, tr.ae h2, tr.ae hbox] with σ hp h1 h2 hb ε hε _
    obtain ⟨k, hk⟩ := exists_nat_gt (m / ε)
    have hkε : m / (k + 2) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hk
      nlinarith
    filter_upwards [h1 k, h2 k, hb] with n a b c
    have hUn : pileJumps n σ = boxJumps J n (σ.2, StoredChips.heightAfter σ) := (hp n).trans c
    have hR : 0 ≤ scale d n := Real.rpow_nonneg (Nat.cast_nonneg n) _
    refine ⟨?_, ?_, ?_⟩
    · rw [hUn]
      intro x hx
      have hx' : ‖toPt x‖ < (radius d ρ - ε) * scale d n := hx
      exact a (lt_of_lt_of_le hx' (mul_le_mul_of_nonneg_right (by linarith) hR))
    · unfold pileVisited
      rw [hp n]
      exact emitting_free h1a n (σ.2, StoredChips.heightAfter σ)
    · unfold pileVisited
      rw [hUn]
      intro x hx
      exact lt_of_lt_of_le (b hx) (mul_le_mul_of_nonneg_right (by linarith) hR)
  have hlim := tr.ae (h10 R d ρ J hs)
  have hL1 : L1Limit R d ρ := by
    filter_upwards [hlim, heq] with σ h hq
    obtain ⟨⟨h1, -, -⟩, -⟩ := h
    refine h1.congr' ?_
    filter_upwards [hq] with n hn
    simp only [hn]
  have hloc : LocUnifLimit R d ρ := by
    filter_upwards [hlim, heq] with σ h hq K hK h0 δ hδ
    obtain ⟨⟨-, h2, -⟩, -⟩ := h
    have hsub : K ⊆ {0}ᶜ := by
      intro p hp hp0
      rw [Set.mem_singleton_iff] at hp0
      exact h0 (hp0 ▸ hp)
    have h3 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton).1 h2 K
      hsub hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h3 δ hδ, hq] with n hn hn' x hx
    rw [hn', abs_sub_comm, ← Real.dist_eq]
    exact hn x hx
  have huni : UniformOne R d ρ := by
    intro hd
    filter_upwards [hlim, heq] with σ h hq δ hδ
    obtain ⟨⟨-, -, h3⟩, -⟩ := h
    filter_upwards [Metric.tendstoUniformly_iff.1 (h3 hd) δ hδ, hq] with n hn hn' x
    rw [hn', abs_sub_comm, ← Real.dist_eq]
    exact hn x
  have hheights : WeakHeights R d ρ := by
    filter_upwards [tr.ae (h19 R d ρ J hs), hpile] with σ h hp f
    refine (h f).congr fun n => ?_
    simp only [pileHeights, hp n]
  exact ⟨hU, hr0, hrB, hC, hfin, hincl, hL1, hloc, huni, hheights⟩

end HeightStacks.Shape
