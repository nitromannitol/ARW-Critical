/-
The time limit is reached with probability `o(ε)`.

The counts of the generations of the tree are the widths of the generations of a branching process
with finitely many states. The drift estimate for each root state, with the Perron vector as the
Lyapunov function, bounds the expected exit time by a constant times `log M / ε²`, and Markov's
inequality at the time limit gives the claim.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.BranchLaplace

set_option autoImplicit false

open Filter Matrix MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped Topology ENNReal

namespace ArwHighDim.Seeded

namespace NoExit

variable {h : ℕ}

/-- The width of a state is a natural number. -/
private lemma width_nat (t : State h) : ∃ m : ℕ, stateWidth t = m := by
  classical
  refine ⟨∑ k : Fin (2 ^ h - 1), if gen k.val = h - 1 then
    (t.1 k).elim 0 (fun n => (n.kid 0).toNat + (n.kid 1).toNat) else 0, ?_⟩
  unfold stateWidth
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · cases t.1 k <;> simp
  · simp

private lemma width_le (t : State h) : stateWidth t ≤ (2 ^ h - 1 : ℕ) * 2 := by
  classical
  unfold stateWidth
  refine (Finset.sum_le_card_nsmul _ _ (2 : ℝ) fun k _ => ?_).trans_eq (by simp)
  split_ifs
  · cases t.1 k with
    | none => simp
    | some n =>
      have h1 : ∀ b : Bool, (b.toNat : ℝ) ≤ 1 := fun b => by cases b <;> simp
      simp only [Option.elim_some]
      linarith [h1 (n.kid 0), h1 (n.kid 1)]
  · norm_num

/-- The width of the generation `j` of a tree of states. -/
private noncomputable def wid (x : ℕ → Option (State h)) (j : ℕ) : ℝ :=
  ∑ v ∈ genSet j, (x v).elim 0 stateWidth

/-- The widths of the generations up to `n` stay in `(0, M)`. -/
private def stay (M n : ℕ) : Set (ℕ → Option (State h)) :=
  {x | ∀ j ≤ n, 0 < wid x j ∧ wid x j < M}

private lemma measurableSet_stay (M n : ℕ) : MeasurableSet (stay (h := h) M n) := by
  have hw : ∀ j, Measurable fun x : ℕ → Option (State h) => wid x j := fun j =>
    Finset.measurable_sum _ fun v _ =>
      (measurable_of_countable fun o : Option (State h) => o.elim 0 stateWidth).comp
        (measurable_pi_apply v)
  have he : stay (h := h) M n = ⋂ j ∈ Set.Iic n, {x | 0 < wid x j ∧ wid x j < M} := by
    ext x
    simp [stay]
  rw [he]
  refine MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
  exact (measurableSet_lt measurable_const (hw j)).inter
    (measurableSet_lt (hw j) measurable_const)

/-- Markov's inequality for the exit time, from the bound on the sum of its tails. -/
private lemma markov {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : ℕ → Set α)
    (hF : ∀ A n, n ≤ A → F A ⊆ F n) (A : ℕ) (K : ℝ≥0∞) (hK : ∑' n, μ (F n) ≤ K) :
    ((A + 1 : ℕ) : ℝ≥0∞) * μ (F A) ≤ K := by
  refine le_trans ?_ ((ENNReal.sum_le_tsum (Finset.range (A + 1))).trans hK)
  have h1 := Finset.card_nsmul_le_sum (Finset.range (A + 1)) (fun n => μ (F n)) (μ (F A))
    fun n hn => measure_mono (hF A n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))
  rwa [Finset.card_range, nsmul_eq_mul] at h1

/-- The bound for one `d`: the law of the tree is a mixture of branching processes, and each of
them leaves `(0, M)` in an expected time of at most `K`. -/
private lemma bound (hD : StateTreeStmt) (hC : CountStmt) {lam : ℝ} (hlam : 0 < lam)
    (hh : 1 ≤ h) {d : ℕ} (hd : 2 ^ (h + 1) ≤ d) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (M A : ℕ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ t : State h, (∑' n : ℕ, (gwLaw (offAt lam h r 1 (tauOf d)))
        {ξ | ∀ j ≤ n, 0 < genSum t ξ stateWidth j ∧ genSum t ξ stateWidth j < M})
      ≤ ENNReal.ofReal K) :
    (marksLaw d lam r 1).real {ω | NoExit h ω h M A} ≤ K / (A + 1) := by
  classical
  obtain ⟨hoff, -, hmap⟩ := hD lam hlam h hh d hd r hr 1 ⟨zero_le_one, le_rfl⟩ true
  set μ := marksLaw d lam r 1 with hμ
  set off := offAt lam h r 1 (tauOf d) with hoffd
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold marksLaw; infer_instance
  have := BranchLaplace.isProbabilityMeasure_gwLaw hoff
  set Φ : Marks d → ℕ → Option (State h) := fun ω k => vstate true h ω k with hΦ
  have hΦm : Measurable Φ :=
    Measurable.of_eval fun k => BranchLaplace.measurable_vstate true h d k
  have hmt : ∀ t : State h, Measurable fun ξ : ℕ → State h → Off (State h) => gwType t ξ :=
    fun t => Measurable.of_eval fun k => BranchLaplace.measurable_gwType t k
  set w : State h → ℝ≥0∞ := fun t => ENNReal.ofReal (initAt lam h true r 1 (tauOf d) t) with hw
  have hmix : ∀ E : Set (ℕ → Option (State h)), MeasurableSet E →
      μ (Φ ⁻¹' E) = ∑ t, w t * (gwLaw off) ((fun ξ => gwType t ξ) ⁻¹' E) := by
    intro E hE
    rw [← Measure.map_apply hΦm hE, hmap, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Measure.smul_apply, Measure.map_apply (hmt t) hE, smul_eq_mul]
  have hw1 : ∑ t, w t = 1 := by
    have h1 := hmix Set.univ MeasurableSet.univ
    simpa using h1.symm
  have hev : {ω | NoExit h ω h M A} = Φ ⁻¹' stay M A := by
    ext ω
    have hc : ∀ j, wid (Φ ω) j = (Ntr h ω (j + h) : ℝ) := fun j =>
      ((hC d h ω hh hd).2 j).symm
    simp only [NoExit, stay, Set.preimage_ofPred_eq, Set.mem_ofPred_eq, hc, Nat.cast_pos,
      Nat.cast_lt]
  have hone : ∀ t : State h, ((A + 1 : ℕ) : ℝ≥0∞) *
      (gwLaw off) ((fun ξ => gwType t ξ) ⁻¹' stay M A) ≤ ENNReal.ofReal K := by
    intro t
    refine markov (gwLaw off) (fun n => (fun ξ => gwType t ξ) ⁻¹' stay M n) ?_ A _ (hK t)
    intro a n hna ξ hξ j hj
    exact hξ j (hj.trans hna)
  have htot : ((A + 1 : ℕ) : ℝ≥0∞) * μ {ω | NoExit h ω h M A} ≤ ENNReal.ofReal K := by
    rw [hev, hmix _ (measurableSet_stay M A), Finset.mul_sum]
    calc _ ≤ ∑ t, w t * ENNReal.ofReal K := Finset.sum_le_sum fun t _ => by
          rw [mul_left_comm]
          exact mul_le_mul_right (hone t) _
      _ = ENNReal.ofReal K := by rw [← Finset.sum_mul, hw1, one_mul]
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hK0,
    Nat.cast_add_one] at h2
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h2

/-- The bound of the drift estimate, divided by `ε`, is at most a constant times `D⁻²`. -/
private lemma small (C ε D : ℝ) (k m : ℕ) (hC : 0 ≤ C) (hD : 1 ≤ D) (hε : (1 / D) ^ k ≤ ε) :
    C * Real.log (D ^ m) / ε ^ 2 / (D ^ (3 * k + 3) + 1) / ε ≤ C * m / D ^ 2 := by
  have hD0 : 0 < D := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have h1 : 1 ≤ ε * D ^ k := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)] at hε
    exact hε
  have h2 : 1 ≤ (ε * D ^ k) ^ 3 := one_le_pow₀ h1
  have hlog : Real.log (D ^ m) ≤ m * D := by
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self hD0.le) (Nat.cast_nonneg _)
  have hD3 : D ^ (3 * k + 3) = (D ^ k) ^ 3 * D ^ 3 := by ring
  have h3 : D ^ 3 ≤ ε ^ 3 * (D ^ (3 * k + 3) + 1) := by
    calc D ^ 3 = 1 * D ^ 3 := (one_mul _).symm
      _ ≤ (ε * D ^ k) ^ 3 * D ^ 3 := by gcongr
      _ = ε ^ 3 * D ^ (3 * k + 3) := by rw [hD3]; ring
      _ ≤ _ := by gcongr; linarith
  have h4 : C * Real.log (D ^ m) / ε ^ 2 / (D ^ (3 * k + 3) + 1) / ε
      = C * Real.log (D ^ m) / (ε ^ 3 * (D ^ (3 * k + 3) + 1)) := by
    field_simp
  rw [h4]
  calc C * Real.log (D ^ m) / (ε ^ 3 * (D ^ (3 * k + 3) + 1))
      ≤ C * (m * D) / D ^ 3 := by
        gcongr
    _ = C * m / D ^ 2 := by field_simp

end NoExit

open NoExit in
theorem NoExitStmt_holds : NoExitStmt := by
  intro hDr hST hPe hRh hCo hWi lam hlam k h hk h4 hbig ε hε hlow
  have hh4 : 4 ≤ h := by omega
  have hh1 : 1 ≤ h := by omega
  obtain ⟨C, ε₀, hC, hε₀, hdr⟩ := hDr (1 / 2) 2 (((2 ^ h - 1 : ℕ) : ℝ) * 2)
    (by norm_num) (by norm_num)
  obtain ⟨ρ, d₀, hρ, γP, VP, hP, -, -⟩ := hPe lam hlam h hh4
  obtain ⟨hrh, -, hder⟩ := hRh lam hlam h hh4
  set r : ℕ → ℝ := fun d => rh d lam h + ε d with hr
  have hrs : Tendsto r atTop (𝓝 (sOf lam)) := by
    simpa using hrh.add hε
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  have hεpos : ∀ᶠ d in atTop, 0 < ε d := by
    filter_upwards [hlow, eventually_ge_atTop 1] with d hd h1
    refine lt_of_lt_of_le (pow_pos ?_ _) hd
    unfold tauOf
    have : (0 : ℝ) < d := by exact_mod_cast h1
    positivity
  have hPD : ∀ᶠ d in atTop, PerronData lam h d (r d) (γP d (r d)) (VP d (r d)) := by
    filter_upwards [eventually_ge_atTop d₀,
      hrs.eventually (Metric.closedBall_mem_nhds _ hρ)] with d hd hb
    rw [Real.dist_eq] at hb
    exact hP d hd (r d) hb
  have hγ := hder ε (fun d => γP d (r d)) (fun d => VP d (r d)) hε
    (by filter_upwards [hεpos, hPD] with d h1 h2 using ⟨h1.ne', h2⟩)
  set c : ℝ := C * (m₀ k : ℕ) with hc
  have hlim : Tendsto (fun d : ℕ => c / (2 * (d : ℝ)) ^ 2) atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ((tendsto_pow_atTop two_ne_zero).comp ?_)
    exact Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hεpos] with d hd
    exact div_nonneg measureReal_nonneg hd.le
  filter_upwards [hεpos, hPD, hlow, hγ.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    hε.eventually (ge_mem_nhds hε₀), eventually_ge_atTop (2 ^ (h + 1)),
    hrs.eventually (Icc_mem_nhds hs0 hs1)] with d hpos hpd hlo hg hle hd hrI
  have hd1 : 1 ≤ d := le_trans Nat.one_le_two_pow hd
  have hD : (1 : ℝ) ≤ 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  set M : ℕ := (2 * d) ^ m₀ k with hM
  set A : ℕ := (2 * d) ^ a₀ k with hA
  have hM2 : 2 ≤ M := by
    have h1 : 2 ≤ 2 * d := by omega
    exact h1.trans (Nat.le_self_pow (by unfold m₀; omega) _)
  set K : ℝ := C * Real.log M / ε d ^ 2 with hKd
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log M := Real.log_natCast_nonneg M
    positivity
  have hstep : (marksLaw d lam (r d) 1).real {ω | NoExit h ω h M A} ≤ K / (A + 1) := by
    refine bound hST hCo hlam hh1 hd hrI M A K hK0 fun t => ?_
    obtain ⟨hoff, hmat, -⟩ := hST lam hlam h hh1 d hd (r d) hrI 1 ⟨zero_le_one, le_rfl⟩ true
    obtain ⟨-, heig, hV, -⟩ := hpd
    refine hdr (State h) (offAt lam h (r d) 1 (tauOf d)) (VP d (r d)) stateWidth (γP d (r d))
      (ε d) M t hoff (fun s => ?_) (fun s => ?_) (fun s c' hc' => ?_) hpos hle ?_ hM2
    · exact ⟨by linarith [(hV s).1], (hV s).2, width_le s, width_nat s⟩
    · have h1 := congrFun heig s
      rw [Pi.smul_apply, smul_eq_mul] at h1
      rw [← h1]
      have hel : ∀ o : Option (State h), o.elim 0 (VP d (r d))
          = ∑ t', (if o = some t' then 1 else 0) * VP d (r d) t' := by
        intro o
        cases o <;> simp
      simp only [mulVec, dotProduct, hmat, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [hel c'.1, hel c'.2, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t' _ => by ring
    · exact hWi lam h (r d) 1 (tauOf d) s c' hh1 hc'.ne'
    · have h1 : 1 / 2 * ε d < γP d (r d) - 1 := (lt_div_iff₀ hpos).1 hg
      linarith
  have hfin := small C (ε d) (2 * d) k (m₀ k) hC.le hD hlo
  have hcast : (M : ℝ) = (2 * (d : ℝ)) ^ m₀ k := by rw [hM]; push_cast; ring
  have hcastA : (A : ℝ) = (2 * (d : ℝ)) ^ (3 * k + 3) := by rw [hA]; unfold a₀; push_cast; ring
  rw [hKd, hcast, hcastA] at hstep
  exact (div_le_div_of_nonneg_right hstep hpos.le).trans hfin

end ArwHighDim.Seeded
