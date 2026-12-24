/-
The release estimate at one site: after the run which keeps one particle active there, every
neighbour is asleep or empty, so the bound on empty neighbours gives a bound on sleepers.
-/
import Threshold.RetentionNum
import Threshold.WeakRunMeas

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

namespace Retention

variable {d : ℕ}

lemma card_filter_eq (s : Finset (Site d)) (P : Site d → Env d → Prop)
    [∀ ω, DecidablePred fun w => P w ω] (ω : Env d) :
    ((s.filter fun w => P w ω).card : ℝ)
      = ∑ w ∈ s, ({ω' : Env d | P w ω'}).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun w _ => by simp [Set.indicator_apply]

lemma card_nbrs (K : Finset (Site d)) (v : Site d) :
    (allNbrsK K v).card ≤ 2 * d ∧ (allNbrsK K v).card ≤ (nbrsK K v).card + 1 := by
  classical
  refine ⟨?_, ?_⟩
  · have h : allNbrsK K v ⊆ Finset.univ.image (nbr v) := by
      intro w hw
      obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hw).2
      exact Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp.symm⟩
    refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
    simp [mul_comm]
  · have h : allNbrsK K v ⊆ insert 0 (nbrsK K v) := by
      intro w hw
      rw [Finset.mem_insert]
      by_cases h0 : w = 0
      · exact Or.inl h0
      · have hw' := Finset.mem_filter.1 hw
        exact Or.inr (Finset.mem_filter.2 ⟨hw'.1, h0, hw'.2⟩)
    exact (Finset.card_le_card h).trans (Finset.card_insert_le _ _)

/-- After the run which keeps one particle active at `v`, every neighbour of `v` is asleep or
empty. -/
lemma nbrs_le (hBS : BoxStablePiece) (hd : 1 ≤ d) (K : Finset (Site d)) (v : Site d) (ω : Env d)
    (hg : Good ω) [DecidablePred fun w => final (thr K {v}) ω w = none]
    [DecidablePred fun w => final (thr K {v}) ω w = some 0] :
    (nbrsK K v).card ≤ ((allNbrsK K v).filter fun w => final (thr K {v}) ω w = none).card
      + ((nbrsK K v).filter fun w => final (thr K {v}) ω w = some 0).card := by
  classical
  have hst := (Weak.stab_spec (hBS d hd K {v} ω hg)).2
  have h : nbrsK K v ⊆ ((allNbrsK K v).filter fun w => final (thr K {v}) ω w = none)
      ∪ ((nbrsK K v).filter fun w => final (thr K {v}) ω w = some 0) := by
    intro w hw
    have hw' := Finset.mem_filter.1 hw
    obtain ⟨p, hp⟩ := hw'.2.2
    have hwv : w ≠ v := by
      rw [hp]
      exact Weak.nbr_ne v p
    have h1 := hst w
    have e : thr K {v} w = 1 := by simp [thr, hw'.1, hwv]
    rw [e, Nat.cast_lt_one] at h1
    have h2 : final (thr K {v}) ω w = none ∨ final (thr K {v}) ω w = some 0 := by
      unfold final
      rcases hx : (runList ω (stabList (thr K {v}) ω)).1 w with _ | k
      · exact Or.inl rfl
      · rw [hx] at h1
        have : k = 0 := h1
        exact Or.inr (by rw [this])
    rw [Finset.mem_union]
    rcases h2 with h2 | h2
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hw'.1, p, hp⟩, h2⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hw, h2⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

/-- The release estimate at one site, with the empty neighbours averaged out. -/
lemma per_site (hM : MeasurePiece) (hLA : LeastActionPiece) (hBS : BoxStablePiece) (hd : 2 ≤ d)
    {lam ρ β : ℝ} (hlam : 0 < lam) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hgood : ∀ᵐ ω ∂law d lam ρ, Good ω) (K : Finset (Site d)) (v : Site d)
    (hβ : β ≤ sOf lam + sOf lam * uOf lam / (2 * d)
      - (2 + 2 * Real.sqrt (2 * d * Real.log (2 * d / uOf lam))) / (2 * (d : ℝ)) ^ 2)
    [∀ ω : Env d, DecidablePred fun w => final (thr K {v}) ω w = none]
    [∀ ω : Env d, DecidablePred fun w => final (thr K {v}) ω w = some 0]
    (hEM : ∫ ω in {ω | v ∈ visK K ω},
          (((nbrsK K v).filter fun w => final (thr K {v}) ω w = some 0).card : ℝ) ∂law d lam ρ
        ≤ (uOf lam * (nbrsK K v).card + 2 * Real.sqrt (2 * d * Real.log (2 * d / uOf lam)))
            * Pr d lam ρ {ω | v ∈ visK K ω})
    (hR : ∫ ω in {ω | v ∈ visK K ω},
          (sOf lam + uOf lam * (2 * d - (allNbrsK K v).card) / (2 * d)
            + sOf lam * uOf lam / (2 * d) ^ 2 * (uOf lam * (allNbrsK K v).card
              + (1 - uOf lam / (2 * d)) *
                (((allNbrsK K v).filter fun w => final (thr K {v}) ω w = none).card : ℝ)))
          ∂law d lam ρ
        ≤ Pr d lam ρ {ω | v ∈ visK K ω ∧ final (thr K ∅) ω v = none}
          + ∫ ω, (outK K ω v : ℝ) ∂law d lam ρ) :
    β * (law d lam ρ).real {ω | v ∈ visK K ω}
      ≤ (law d lam ρ).real ({ω | v ∈ visK K ω} ∩ {ω | final (thr K ∅) ω v = none})
        + ∫ ω, (outK K ω v : ℝ) ∂law d lam ρ := by
  classical
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hprob, -⟩ := hM d lam ρ hd1 hlam hρ
  have hfin := WeakMeasurablePiece_holds.1 hM hLA d hd1 (thr K {v}) (Weak.one_le_thr K {v})
  set μ := law d lam ρ with hμdef
  set E : Set (Env d) := {ω | v ∈ visK K ω} with hE
  set s := sOf lam with hs
  set u := uOf lam with hu
  set Q := Real.sqrt (2 * d * Real.log (2 * d / u)) with hQ
  set a : ℝ := ((allNbrsK K v).card : ℝ) with ha
  set m : ℝ := ((nbrsK K v).card : ℝ) with hm
  set Y : Env d → ℝ := fun ω =>
    (((nbrsK K v).filter fun w => final (thr K {v}) ω w = some 0).card : ℝ) with hY
  set Z : Env d → ℝ := fun ω =>
    (((allNbrsK K v).filter fun w => final (thr K {v}) ω w = none).card : ℝ) with hZ
  have hint : ∀ (t : Finset (Site d)) (o : Option ℕ), Integrable (fun ω =>
      ∑ w ∈ t, ({ω' : Env d | final (thr K {v}) ω' w = o}).indicator (fun _ => (1 : ℝ)) ω) μ :=
    fun t o => integrable_finsetSum t fun w _ => (integrable_const (1 : ℝ)).indicator (hfin w o)
  have hYi : Integrable Y μ := by
    refine (hint (nbrsK K v) (some 0)).congr (Filter.Eventually.of_forall fun ω => ?_)
    exact (card_filter_eq _ (fun w ω' => final (thr K {v}) ω' w = some 0) ω).symm
  have hZi : Integrable Z μ := by
    refine (hint (allNbrsK K v) none).congr (Filter.Eventually.of_forall fun ω => ?_)
    exact (card_filter_eq _ (fun w ω' => final (thr K {v}) ω' w = none) ω).symm
  have hs0 : 0 ≤ s := by
    rw [hs]
    unfold sOf
    positivity
  have hsu : s + u = 1 := by
    rw [hu, hs]
    unfold uOf
    ring
  have hu0 : 0 ≤ u := by
    rw [hu]
    unfold uOf sOf
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hD : (4 : ℝ) ≤ 2 * d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set D : ℝ := 2 * d with hDdef
  have hμ' : 0 ≤ 1 - u / D := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hκ : 0 ≤ s * u / D ^ 2 := by positivity
  set c := s + u * (D - a) / D + s * u / D ^ 2 * (u * a + (1 - u / D) * m) with hc
  set k := s * u / D ^ 2 * (1 - u / D) with hk
  have hk0 : 0 ≤ k := mul_nonneg hκ hμ'
  have hnum : β ≤ c - k * (u * m + 2 * Q) := by
    have h1 := card_nbrs K v
    have haD : a ≤ D := by
      rw [ha, hDdef]
      exact_mod_cast h1.1
    have ham : a ≤ m + 1 := by
      rw [ha, hm]
      exact_mod_cast h1.2
    refine hβ.trans ((num D s u Q a m hD hs0 hu0 hsu haD ham (Real.sqrt_nonneg _)).trans_eq ?_)
    have hs' : s = 1 - u := by linarith
    rw [hc, hk, hs']
    ring
  have hlow : ∫ ω in E, (c - k * Y ω) ∂μ
      ≤ ∫ ω in E, (s + u * (D - a) / D + s * u / D ^ 2 * (u * a + (1 - u / D) * Z ω)) ∂μ := by
    refine integral_mono_ae ((integrable_const c).sub (hYi.const_mul k)).integrableOn
      ((integrable_const _).add (((integrable_const _).add
        (hZi.const_mul _)).const_mul _)).integrableOn (ae_restrict_of_ae ?_)
    filter_upwards [hgood] with ω hg
    have h1 : m ≤ Z ω + Y ω := by
      have h := (Nat.cast_le (α := ℝ)).2 (nbrs_le hBS hd1 K v ω hg)
      rw [Nat.cast_add] at h
      exact h
    have h2 : s * u / D ^ 2 * (u * a + (1 - u / D) * (m - Y ω))
        ≤ s * u / D ^ 2 * (u * a + (1 - u / D) * Z ω) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hμ')) hκ
    have e : c - k * Y ω
        = s + u * (D - a) / D + s * u / D ^ 2 * (u * a + (1 - u / D) * (m - Y ω)) := by
      rw [hc, hk]
      ring
    linarith
  have hval : ∫ ω in E, (c - k * Y ω) ∂μ = c * μ.real E - k * ∫ ω in E, Y ω ∂μ := by
    rw [integral_sub (integrable_const c).integrableOn (hYi.const_mul k).integrableOn,
      setIntegral_const, integral_const_mul, smul_eq_mul, mul_comm]
  have hY' : ∫ ω in E, Y ω ∂μ ≤ (u * m + 2 * Q) * μ.real E := hEM
  have h1 := mul_le_mul_of_nonneg_left hY' hk0
  have h2 := mul_le_mul_of_nonneg_right hnum (measureReal_nonneg (μ := μ) (s := E))
  have h3 := hlow.trans hR
  rw [hval] at h3
  have e : (c - k * (u * m + 2 * Q)) * μ.real E
      = c * μ.real E - k * ((u * m + 2 * Q) * μ.real E) := by ring
  have h4 : Pr d lam ρ {ω | v ∈ visK K ω ∧ final (thr K ∅) ω v = none}
      = μ.real (E ∩ {ω | final (thr K ∅) ω v = none}) := rfl
  rw [h4] at h3
  linarith

end Retention

end ArwThreshold
