/-
Changing the phase: the discrete maps have the same limit in finite-dimensional law for every
choice of phases.

At the phases of the scales this is the convergence of the copies at deterministic points. For
other phases the change of phase of the input statement moves every input by `O(n)` and every
response by at most two, which the oscillation bound does not see.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.DiscreteMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

private theorem anyPhase_floor {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (a : ℝ) :
    Tendsto (fun j => (⌊t j * a⌋ : ℝ) / t j) atTop (𝓝 a) := by
  have h0 : Tendsto (fun j => a - (t j)⁻¹) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub ht.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [ht.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [ht.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm a]
    exact Int.floor_le _

private theorem anyPhase_ratIn {D : ℝ} (hD : 0 < D) (a : ℤ) : ⌊D * (ratIn D a : ℝ)⌋ = a := by
  have h : ∃ a' : ℚ, ⌊D * (a' : ℝ)⌋ = a := by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) / D < ((a : ℝ) + 1) / D by
      gcongr; linarith)
    rw [div_lt_iff₀ hD, mul_comm] at h1
    rw [lt_div_iff₀ hD, mul_comm] at h2
    exact ⟨q, Int.floor_eq_iff.2 ⟨h1.le, h2⟩⟩
  unfold ratIn
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The first site of the interval that starts at `x`, at level `j`. -/
private noncomputable def anyPhase_start (S : Scales) (x : ℚ) (j : ℕ) : ℤ := ⌊(S.n j : ℚ) * x⌋

/-- The number of sites of `(x, y]` at level `j`. -/
private noncomputable def anyPhase_len (S : Scales) (x y : ℚ) (j : ℕ) : ℕ :=
  (anyPhase_start S y j - anyPhase_start S x j).toNat

/-- Normalized responses of finitely many intervals. -/
private noncomputable def anyPhase_resp (lam : Model) (θ : ℝ) (S : Scales) (j : ℕ) {K : ℕ} (u : Fin K → ℤ)
    (m : Fin K → ℕ) (a c : Fin K → ℤ) (ω : LineEnv) : Fin K → ℝ × ℝ :=
  fun i => ((resp lam θ ω (u i) (m i) (a i) (c i)).1 / S.unit j,
    (resp lam θ ω (u i) (m i) (a i) (c i)).2 / S.unit j)

theorem AnyPhaseStmt_holds (𝓜 : Set Model) (hphase : PhaseChange 𝓜) (hshift : LineShiftStmt 𝓜) (hosc : OscStmt 𝓜)
    (hpts : PointsStmt 𝓜) : AnyPhaseStmt 𝓜 := by
  intro lam b B κ q S hS φ hφ r θ K e f
  obtain ⟨hmeas, htr, hsh⟩ := hshift lam hS.lam_mem
  set ρ : ℝ := lam.rho with hρ
  -- the shift of origin in the middle of an interval
  have hmove : ∀ (ϑ : ℝ) (ω : LineEnv) (u₀ : ℤ) (v m : ℕ) (a c : ℤ),
      resp lam ϑ ω (u₀ + v) m a c = resp lam (ϑ + u₀ * ρ) (trans u₀ ω) v m a c := by
    intro ϑ ω u₀ v m a c
    have htt : trans v (trans u₀ ω) = trans (u₀ + v) ω := by
      unfold ArwHyper.trans
      congr 1 <;> funext i k <;> dsimp only <;> ring_nf
    rw [hsh ϑ ω (u₀ + v), hsh (ϑ + u₀ * ρ) (trans u₀ ω) v, htt]
    congr 1
    push_cast
    ring
  -- the scales
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have hQ1 : ∀ j m, 1 ≤ m → S.Q j 1 ≤ S.Q j m := by
    intro j m hm
    have h1 : (((1 : ℕ) : ℝ) / m) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
      rw [div_le_one (by exact_mod_cast hm)]
      exact_mod_cast hm
    have h2 := (hS.ratio j 1 m le_rfl hm).2.trans h1
    rwa [div_le_one (hS.pos j m hm)] at h2
  have hU : Tendsto (fun j => S.unit j) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hS.low_top
    filter_upwards [hS.n_top.eventually_ge_atTop 1] with j hj
    exact hQ1 j _ hj
  have hD : Tendsto (fun j => S.inUnit j) atTop atTop := hn.atTop_mul_atTop₀ hU
  -- the intervals, the inputs, and an interval that contains them all
  set R : ℚ := 1 + ∑ i, (|(e i).x| + |(e i).y|) with hR
  have hxR : ∀ i, -R ≤ (e i).x ∧ (e i).y ≤ R := by
    intro i
    have h := Finset.single_le_sum (f := fun i => |(e i).x| + |(e i).y|)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    have h1 := neg_abs_le (e i).x
    have h2 := le_abs_self (e i).y
    have h3 := abs_nonneg (e i).x
    have h4 := abs_nonneg (e i).y
    constructor <;> linarith
  have hR0 : (0 : ℚ) ≤ R := by positivity
  set u₀ : ℕ → ℤ := fun j => anyPhase_start S (-R) j with hu₀
  set N : ℕ → ℕ := fun j => anyPhase_len S (-R) R j with hN
  set v : ℕ → Fin K → ℕ := fun j i => (anyPhase_start S (e i).x j - u₀ j).toNat with hv
  set m : ℕ → Fin K → ℕ := fun j i => anyPhase_len S (e i).x (e i).y j with hm
  set a : ℕ → Fin K → ℤ := fun j i => ⌊S.inUnit j * (e i).a⌋ with ha
  set c : ℕ → Fin K → ℤ := fun j i => ⌊S.inUnit j * (e i).c⌋ with hc
  have hmono : ∀ (j : ℕ) {x y : ℚ}, x ≤ y → anyPhase_start S x j ≤ anyPhase_start S y j := by
    intro j x y h
    exact Int.floor_le_floor (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  have hvcast : ∀ j i, u₀ j + (v j i : ℤ) = anyPhase_start S (e i).x j := by
    intro j i
    have h := hmono j (hxR i).1
    simp only [hv, hu₀]
    omega
  have hfit : ∀ j i, v j i + m j i ≤ N j := by
    intro j i
    have h1 := hmono j (hxR i).1
    have h2 := hmono j (e i).hxy.le
    have h3 := hmono j (hxR i).2
    simp only [hv, hm, hN, hu₀, anyPhase_len]
    omega
  have hfloor : ∀ (j : ℕ) (x : ℚ), anyPhase_start S x j = ⌊(S.n j : ℝ) * (x : ℝ)⌋ := by
    intro j x
    unfold anyPhase_start
    rw [← Rat.floor_cast (α := ℝ)]
    push_cast
    rfl
  have hNle : ∀ j, ((max 1 (N j) : ℕ) : ℝ) ≤ 2 * (R : ℝ) * S.n j + 2 := by
    intro j
    have h1 : (N j : ℤ) = anyPhase_start S R j - anyPhase_start S (-R) j := by
      have h := hmono j (show -R ≤ R by linarith)
      simp only [hN, anyPhase_len]
      omega
    have h2 : (N j : ℝ) = (anyPhase_start S R j : ℝ) - anyPhase_start S (-R) j := by
      exact_mod_cast h1
    have h3 : (anyPhase_start S R j : ℝ) ≤ S.n j * R := by
      rw [hfloor]; exact Int.floor_le _
    have h4 : (S.n j : ℝ) * ((-R : ℚ) : ℝ) - 1 ≤ anyPhase_start S (-R) j := by
      rw [hfloor]; exact (Int.sub_one_lt_floor _).le
    have h5 : max 1 (N j) ≤ N j + 1 := by omega
    have h6 : ((max 1 (N j) : ℕ) : ℝ) ≤ (N j : ℝ) + 1 := by exact_mod_cast h5
    push_cast at h4 h6 ⊢
    linarith
  -- the oscillation bound at one of the intervals
  have hper : ∀ (i : Fin K) (M η ε : ℝ), 0 < η → 0 < ε → ∀ᶠ j in atTop, ∀ ϑ : ℝ,
      ∃ Bad : Set LineEnv, lawLeft lam Bad ≤ ENNReal.ofReal ε ∧ ∀ ω ∉ Bad, ∀ a' c' : ℤ,
        |(a' : ℝ) - a j i| ≤ |M| * (2 * R * S.n j + 2) + 2 →
        |(c' : ℝ) - c j i| ≤ |M| * (2 * R * S.n j + 2) + 2 →
        bigger (resp lam ϑ ω (v j i) (m j i) (a j i) (c j i)
          - resp lam ϑ ω (v j i) (m j i) a' c') + 2 ≤ η * S.unit j := by
    intro i M η ε hη hε
    set l : ℝ := ((e i).y : ℝ) - (e i).x with hl
    have hl0 : 0 < l := sub_pos.2 (by exact_mod_cast (e i).hxy)
    have hmn : Tendsto (fun j => (m j i : ℝ) / S.n j) atTop (𝓝 l) := by
      refine ((anyPhase_floor hn ((e i).y : ℝ)).sub (anyPhase_floor hn ((e i).x : ℝ))).congr
        fun j => ?_
      have h : (m j i : ℤ) = anyPhase_start S (e i).y j - anyPhase_start S (e i).x j := by
        have h := hmono j (e i).hxy.le
        simp only [hm, anyPhase_len]
        omega
      have h' : (m j i : ℝ) = (anyPhase_start S (e i).y j : ℝ) - anyPhase_start S (e i).x j := by
        exact_mod_cast h
      rw [h', hfloor, hfloor, sub_div]
    have hmtop : Tendsto (fun j => m j i) atTop atTop := by
      rw [← tendsto_natCast_atTop_iff (R := ℝ)]
      refine (hmn.pos_mul_atTop hl0 hn).congr' ?_
      filter_upwards [hn.eventually_gt_atTop 0] with j hj
      exact div_mul_cancel₀ _ hj.ne'
    have hq : Tendsto (fun j => S.Q j (m j i) / S.unit j) atTop (𝓝 (q l)) :=
      hS.conv (fun j => m j i) l hl0 hmn
    have hq0 : 0 < q l := by
      have hlow : Tendsto (fun j => min (((m j i : ℝ) / S.n j) ^ B) (((m j i : ℝ) / S.n j) ^ b))
          atTop (𝓝 (min (l ^ B) (l ^ b))) :=
        (hmn.rpow_const (Or.inl hl0.ne')).min (hmn.rpow_const (Or.inl hl0.ne'))
      refine lt_of_lt_of_le (lt_min (Real.rpow_pos_of_pos hl0 _) (Real.rpow_pos_of_pos hl0 _))
        (le_of_tendsto_of_tendsto hlow hq ?_)
      filter_upwards [hmtop.eventually_ge_atTop 1, hS.n_top.eventually_ge_atTop 1] with j h1 h2
      rcases le_total (m j i) (S.n j) with h | h
      · exact (min_le_left _ _).trans (hS.ratio j _ _ h1 h).1
      · refine (min_le_right _ _).trans ?_
        have h3 := (hS.ratio j _ _ h2 h).2
        have h4 := inv_anti₀ (div_pos (hS.pos j _ h2) (hS.pos j _ h1)) h3
        rw [inv_div, ← Real.inv_rpow (by positivity), inv_div] at h4
        exact h4
    set D : ℕ → ℝ := fun j => bigD (S.Q j) (m j i) with hDdef
    have hDratio : Tendsto (fun j => D j / S.inUnit j) atTop (𝓝 (l * q l)) := by
      have h := (hmn.add hn.inv_tendsto_atTop).mul hq
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [hn.eventually_gt_atTop 0, hU.eventually_gt_atTop 0] with j h1 h2
      simp only [hDdef, bigD, Scales.inUnit, Pi.inv_apply]
      field_simp
    have hDtop : Tendsto D atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hS.low_top
      filter_upwards [hmtop.eventually_ge_atTop 1] with j h1
      refine (hQ1 j _ h1).trans ?_
      have h2 := hS.pos j _ h1
      have h3 : (0 : ℝ) ≤ (m j i : ℝ) := Nat.cast_nonneg _
      simp only [hDdef, bigD]
      nlinarith
    have hlq : l * q l ≠ 0 := (mul_pos hl0 hq0).ne'
    have hinput : ∀ t : ℝ, Tendsto (fun j => (⌊S.inUnit j * t⌋ : ℝ) / D j) atTop
        (𝓝 (t / (l * q l))) := by
      intro t
      refine ((anyPhase_floor hD t).div hDratio hlq).congr' ?_
      filter_upwards [hD.eventually_gt_atTop 0] with j h1
      exact div_div_div_cancel_right₀ h1.ne' _ _
    have hnD : Tendsto (fun j => (S.n j : ℝ) / D j) atTop (𝓝 0) := by
      have h := (hDratio.inv₀ hlq).mul hU.inv_tendsto_atTop
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [hn.eventually_gt_atTop 0, hU.eventually_gt_atTop 0] with j h1 h2
      simp only [Scales.inUnit, Pi.inv_apply]
      field_simp
    have herr : Tendsto (fun j => (|M| * (2 * R * S.n j + 2) + 2) / D j) atTop (𝓝 0) := by
      have h := (hnD.const_mul (|M| * (2 * R))).add
        (hDtop.inv_tendsto_atTop.const_mul (2 * |M| + 2))
      rw [mul_zero, mul_zero, add_zero] at h
      refine h.congr fun j => ?_
      simp only [Pi.inv_apply]
      ring
    set η' : ℝ := min (η / (q l + 1)) ε with hη'
    have hη'0 : 0 < η' := lt_min (div_pos hη (by linarith)) hε
    obtain ⟨δ, Q0, m0, hδ, hO⟩ := hosc lam b B ⟨hS.lam_mem, hS.b_pos, hS.b_le, hS.B_lt⟩
      ((e i).a / (l * q l)) ((e i).c / (l * q l)) η' hη'0
    have hwin : ∀ t : ℝ, ∀ᶠ j in atTop, |(⌊S.inUnit j * t⌋ : ℝ) / D j - t / (l * q l)|
        + (|M| * (2 * R * S.n j + 2) + 2) / D j < δ := by
      intro t
      have h := (((hinput t).sub_const (t / (l * q l))).abs).add herr
      rw [sub_self, abs_zero, add_zero] at h
      exact h.eventually_lt_const hδ
    have hresp : ∀ᶠ j in atTop, (η' * S.Q j (m j i) + 2) / S.unit j < η := by
      have h := (hq.const_mul η').add (hU.inv_tendsto_atTop.const_mul 2)
      rw [mul_zero, add_zero] at h
      have hlt : η' * q l < η := by
        have h1 : η' * q l ≤ η / (q l + 1) * q l :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hq0.le
        refine h1.trans_lt ?_
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      filter_upwards [h.eventually_lt_const hlt] with j hj
      refine lt_of_eq_of_lt ?_ hj
      simp only [Pi.inv_apply]
      ring
    filter_upwards [hwin (e i).a, hwin (e i).c, hresp, hmtop.eventually_ge_atTop (max m0 1),
      hS.low_top.eventually_ge_atTop Q0, hDtop.eventually_gt_atTop 0,
      hU.eventually_gt_atTop 0] with j hwa hwc hr hmj hQ0 hD0 hU0
    intro ϑ
    have hm1 : 1 ≤ m j i := (le_max_right _ _).trans hmj
    have hsc : ScalesUpTo lam b B (S.Q j) (m j i) :=
      ⟨fun k hk _ => hS.pos j k hk, fun k k' hk hkk _ => hS.ratio j k k' hk hkk,
        fun k hk _ ϑ => hS.moment j k hk ϑ⟩
    have hbound := hO (m j i) (S.Q j) hsc hQ0 (m j i) ((le_max_left _ _).trans hmj) hm1 le_rfl
      (ϑ + ((v j i : ℤ) : ℝ) * ρ)
    refine ⟨trans (v j i) ⁻¹' _, (Measure.le_map_apply (htr _).measurable.aemeasurable _).trans
      (by rw [(htr _).map_eq]; exact hbound.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))),
      fun ω hω a' c' ha' hc' => ?_⟩
    have hE0 : 0 ≤ |M| * (2 * R * S.n j + 2) + 2 := by
      have : (0 : ℝ) ≤ R := by exact_mod_cast hR0
      positivity
    have hclose : ∀ (t : ℝ) (z : ℤ), |(⌊S.inUnit j * t⌋ : ℝ) / D j - t / (l * q l)|
          + (|M| * (2 * R * S.n j + 2) + 2) / D j < δ →
        |(z : ℝ) - ⌊S.inUnit j * t⌋| ≤ |M| * (2 * R * S.n j + 2) + 2 →
        |(⌊S.inUnit j * t⌋ : ℝ) - t / (l * q l) * D j| ≤ δ * D j ∧
          |(z : ℝ) - t / (l * q l) * D j| ≤ δ * D j := by
      intro t z hw hz
      have h1 : |(⌊S.inUnit j * t⌋ : ℝ) - t / (l * q l) * D j|
          = |(⌊S.inUnit j * t⌋ : ℝ) / D j - t / (l * q l)| * D j := by
        have h0 : (⌊S.inUnit j * t⌋ : ℝ) - t / (l * q l) * D j
            = ((⌊S.inUnit j * t⌋ : ℝ) / D j - t / (l * q l)) * D j := by
          rw [sub_mul ((⌊S.inUnit j * t⌋ : ℝ) / D j), div_mul_cancel₀ _ hD0.ne']
        rw [h0, abs_mul, abs_of_pos hD0]
      have h2 := mul_lt_mul_of_pos_right hw hD0
      rw [add_mul, div_mul_cancel₀ _ hD0.ne', ← h1] at h2
      refine ⟨by linarith, ?_⟩
      have h3 := abs_sub_le (z : ℝ) (⌊S.inUnit j * t⌋ : ℝ) (t / (l * q l) * D j)
      linarith
    have hA := hclose (e i).a a' hwa ha'
    have hC := hclose (e i).c c' hwc hc'
    have hbig : bigger (resp lam (ϑ + ((v j i : ℤ) : ℝ) * ρ) (trans (v j i) ω) 0 (m j i)
          (a j i) (c j i)
        - resp lam (ϑ + ((v j i : ℤ) : ℝ) * ρ) (trans (v j i) ω) 0 (m j i) a' c')
        ≤ η' * S.Q j (m j i) := by
      by_contra h
      exact hω ⟨a j i, c j i, a', c', hA.1, hC.1, hA.2, hC.2, not_le.1 h⟩
    have hsame : ∀ a₁ c₁ : ℤ, resp lam ϑ ω (v j i) (m j i) a₁ c₁
        = resp lam (ϑ + ((v j i : ℤ) : ℝ) * ρ) (trans (v j i) ω) 0 (m j i) a₁ c₁ :=
      fun a₁ c₁ => hsh ϑ ω _ _ a₁ c₁
    rw [hsame, hsame]
    rw [div_lt_iff₀ hU0] at hr
    linarith
  -- the two vectors of responses, seen from the common origin
  set W : ℕ → LineEnv → Fin K → ℝ × ℝ := fun j =>
    anyPhase_resp lam (θ j + u₀ j * ρ) S j (fun i => (v j i : ℤ)) (m j) (a j) (c j) with hW
  set W₀ : ℕ → LineEnv → Fin K → ℝ × ℝ := fun j =>
    anyPhase_resp lam (S.θ j + u₀ j * ρ) S j (fun i => (v j i : ℤ)) (m j) (a j) (c j) with hW₀
  have hmeasR : ∀ (ϑ : ℝ) (j : ℕ) (u : Fin K → ℤ) (n : Fin K → ℕ) (a₁ c₁ : Fin K → ℤ),
      Measurable (anyPhase_resp lam ϑ S j u n a₁ c₁) := by
    intro ϑ j u n a₁ c₁
    refine Measurable.of_eval fun i => ?_
    exact ((hmeas ϑ (u i) (n i) (a₁ i) (c₁ i)).fst.div_const _).prodMk
      ((hmeas ϑ (u i) (n i) (a₁ i) (c₁ i)).snd.div_const _)
  have hdisc : ∀ (ϑ : ℝ) (j : ℕ) (ω : LineEnv), (fun i => disc lam ϑ S j (e i) ω)
      = anyPhase_resp lam (ϑ + u₀ j * ρ) S j (fun i => (v j i : ℤ)) (m j) (a j) (c j)
          (trans (u₀ j) ω) := by
    intro ϑ j ω
    funext i
    have h : resp lam ϑ ω (anyPhase_start S (e i).x j) (m j i) (a j i) (c j i)
        = resp lam (ϑ + u₀ j * ρ) (trans (u₀ j) ω) (v j i) (m j i) (a j i) (c j i) := by
      rw [← hvcast j i]
      exact hmove _ _ _ _ _ _ _
    unfold anyPhase_resp
    dsimp only
    rw [← h]
    rfl
  -- every interval has a site at all large levels
  have hsite : ∀ᶠ j in atTop, ∀ i, 1 ≤ m j i := by
    refine eventually_all.2 fun i => ?_
    have hl0 : (0 : ℝ) < ((e i).y : ℝ) - (e i).x := sub_pos.2 (by exact_mod_cast (e i).hxy)
    filter_upwards [(hn.atTop_mul_const hl0).eventually_ge_atTop 2] with j hj
    have h1 : (m j i : ℤ) = anyPhase_start S (e i).y j - anyPhase_start S (e i).x j := by
      have h := hmono j (e i).hxy.le
      simp only [hm, anyPhase_len]
      omega
    have h2 : (m j i : ℝ) = (anyPhase_start S (e i).y j : ℝ) - anyPhase_start S (e i).x j := by
      exact_mod_cast h1
    rw [hfloor, hfloor] at h2
    have h3 := Int.sub_one_lt_floor ((S.n j : ℝ) * ((e i).y : ℝ))
    have h4 := Int.floor_le ((S.n j : ℝ) * ((e i).x : ℝ))
    have h5 : (0 : ℝ) < (m j i : ℝ) := by nlinarith
    exact_mod_cast h5
  -- coupling the two phases
  have hkey : ∀ η ε : ℝ, 0 < η → 0 < ε → ∀ᶠ j in atTop, ∃ T : LineEnv → LineEnv,
      MeasurePreserving T (lawLeft lam) (lawLeft lam) ∧
      lawLeft lam {ω | η < dist (W j ω) (W₀ j (T ω))} ≤ ENNReal.ofReal ε := by
    intro η ε hη hε
    set ε₁ : ℝ := ε / (K + 1) with hε₁
    have hε₁0 : 0 < ε₁ := div_pos hε (by positivity)
    obtain ⟨M, hM⟩ := hphase lam hS.lam_mem ε₁ hε₁0
    filter_upwards [eventually_all.2 fun i => hper i M η ε₁ hη hε₁0,
      hU.eventually_gt_atTop 0, hsite] with j hj hU0 hm1
    obtain ⟨T, δ, k, hT, -, hk, hid, hdisp⟩ := hM (max 1 (N j)) (le_max_left _ _)
      (S.θ j + u₀ j * ρ) (θ j + u₀ j * ρ)
    refine ⟨T, hT, ?_⟩
    choose Bad hBad hgood using fun i => hj i (θ j + u₀ j * ρ)
    set Z : Set LineEnv := {ω | ¬ ∀ u n : ℕ, 1 ≤ n → u + n ≤ max 1 (N j) → ∀ a₁ c₁ : ℤ,
      resp lam (θ j + u₀ j * ρ) ω u n (a₁ + δ (u + 1) ω - k (u + 1)) (c₁ + δ (u + n + 1) ω)
        = resp lam (S.θ j + u₀ j * ρ) (T ω) u n a₁ c₁
          + (-(k (u + 1) : ℝ), (k (u + n + 1) : ℝ))} with hZ
    have hZ0 : lawLeft lam Z = 0 := ae_iff.1 hid
    set Far : Set LineEnv := {ω | ∃ i : ℕ, i ≤ max 1 (N j) + 1 ∧
      M * ((max 1 (N j) : ℕ) : ℝ) < |(δ i ω : ℝ)|} with hFar
    have hsub : {ω | η < dist (W j ω) (W₀ j (T ω))} ⊆ Z ∪ (Far ∪ ⋃ i, Bad i) := by
      intro ω hω
      by_contra h
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine not_le.2 hω ((dist_pi_le_iff hη.le).2 fun i => ?_)
      have hfit' : v j i + m j i ≤ max 1 (N j) := (hfit j i).trans (le_max_right _ _)
      have hid' := not_not.1 h1 (v j i) (m j i) (hm1 i) hfit' (a j i) (c j i)
      have hfar : ∀ n : ℕ, n ≤ max 1 (N j) + 1 →
          |(δ n ω : ℝ)| ≤ |M| * (2 * R * S.n j + 2) := by
        intro n hn'
        have h4 : |(δ n ω : ℝ)| ≤ M * ((max 1 (N j) : ℕ) : ℝ) :=
          not_lt.1 fun h => h2 ⟨n, hn', h⟩
        exact h4.trans (mul_le_mul (le_abs_self M) (hNle j) (Nat.cast_nonneg _) (abs_nonneg _))
      have hk' : ∀ n, |(k n : ℝ)| ≤ 2 := fun n => by exact_mod_cast hk n
      have hbig := hgood i ω (h3 i) (a j i + δ (v j i + 1) ω - k (v j i + 1))
        (c j i + δ (v j i + m j i + 1) ω)
        (by
          have h4 := hfar (v j i + 1) (by omega)
          push_cast
          rw [add_sub_assoc, add_sub_cancel_left]
          exact (abs_sub _ _).trans (add_le_add h4 (hk' _)))
        (by
          have h4 := hfar (v j i + m j i + 1) (by omega)
          push_cast
          rw [add_sub_cancel_left]
          linarith)
      rw [hid'] at hbig
      have hb1 := (le_max_left _ _).trans (le_sub_iff_add_le.2 hbig)
      have hb2 := (le_max_right _ _).trans (le_sub_iff_add_le.2 hbig)
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hb1 hb2
      have hk1 := abs_le.1 (hk' (v j i + 1))
      have hk2 := abs_le.1 (hk' (v j i + m j i + 1))
      rw [abs_le] at hb1 hb2
      simp only [hW, hW₀, anyPhase_resp, Prod.dist_eq, Real.dist_eq, div_sub_div_same, abs_div,
        abs_of_pos hU0]
      refine max_le ?_ ?_ <;> rw [div_le_iff₀ hU0, abs_le]
      · exact ⟨by linarith [hb1.1, hk1.1, hk1.2], by linarith [hb1.2, hk1.1, hk1.2]⟩
      · exact ⟨by linarith [hb2.1, hk2.1, hk2.2], by linarith [hb2.2, hk2.1, hk2.2]⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hZ0, zero_add]
    refine (measure_union_le _ _).trans ?_
    have hB : lawLeft lam (⋃ i, Bad i) ≤ ∑ _i : Fin K, ENNReal.ofReal ε₁ :=
      (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => hBad i)
    refine (add_le_add hdisp hB).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add hε₁0.le (mul_nonneg (Nat.cast_nonneg _) hε₁0.le)]
    congr 1
    rw [show ε₁ + K * ε₁ = (K + 1) * ε₁ by ring, hε₁]
    exact mul_div_cancel₀ _ (by positivity)
  -- the copies at the phases of the scales
  set V : r.Ω → Fin K → ℝ × ℝ := fun ω i => val (limF r) (limG r) (e i) ω with hV
  set Y : ℕ → r.Ω → Fin K → ℝ × ℝ := fun j ω i =>
    ydisc r j (e i).x (e i).y (a (φ j) i) (c (φ j) i) ω with hY
  have hVm : Measurable V := by
    have hFm : ∀ (x y : ℚ) (a c : ℝ), Measurable fun ω => limF r x y a c ω :=
      fun x y a c => Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limF r x y z.1.1 z.1.2 z.2)
        (f := fun ω => ((a, c), ω)) (measurable_limF r x y) measurable_prodMk_left
    have hGm : ∀ (x y : ℚ) (a c : ℝ), Measurable fun ω => limG r x y a c ω :=
      fun x y a c => Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r x y z.1.1 z.1.2 z.2)
        (f := fun ω => ((a, c), ω)) (measurable_limG r x y) measurable_prodMk_left
    exact Measurable.of_eval fun i => Measurable.prodMk (hFm _ _ _ _) (hGm _ _ _ _)
  have hYm : ∀ j, Measurable (Y j) := fun j => Measurable.of_eval fun i =>
    ((measurable_pi_apply _).comp (r.meas_d j)).prodMk
      ((measurable_pi_apply _).comp (r.meas_d j))
  have hYV : TendstoInMeasure r.P Y atTop V := by
    refine tendstoInMeasure_of_ne_top fun ε hε htop => ?_
    have ht : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    have h : ∀ i, Tendsto (fun j => r.P {ω | ε.toReal / 2 < bigger (Y j ω i - V ω i)}) atTop
        (𝓝 0) := fun i =>
      (hpts lam b B κ q S hS φ hφ r _ _ (e i).hxy (e i).a (e i).c).2 _ _
        ((anyPhase_floor hD (e i).a).comp hφ.tendsto_atTop)
        ((anyPhase_floor hD (e i).c).comp hφ.tendsto_atTop) _ (half_pos ht)
    have hsum := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => h i
    rw [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun j => ?_
    refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
    intro ω hω
    by_contra h'
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt] at h' hω
    have hd : dist (Y j ω) (V ω) ≤ ε.toReal / 2 :=
      (dist_pi_le_iff (half_pos ht).le).2 fun i => h' i
    have h1 : edist (Y j ω) (V ω) < ε := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg htop).2 (hd.trans_lt (half_lt_self ht))
    exact not_le.2 h1 hω
  have hYlaw := (hYV.tendstoInDistribution fun j => (hYm j).aemeasurable).tendsto
  have hint : ∀ T : LineEnv → LineEnv, MeasurePreserving T (lawLeft lam) (lawLeft lam) →
      ∀ g : LineEnv → ℝ, Measurable g →
        ∫ ω, g (T ω) ∂lawLeft lam = ∫ ω, g ω ∂lawLeft lam := by
    intro T hT g hg
    have h := integral_map (μ := lawLeft lam) hT.measurable.aemeasurable
      (f := g) hg.aestronglyMeasurable
    rw [hT.map_eq] at h
    exact h.symm
  have hWm : ∀ j, Measurable (W j) := fun j => hmeasR _ _ _ _ _ _
  have hW₀m : ∀ j, Measurable (W₀ j) := fun j => hmeasR _ _ _ _ _ _
  -- the law of the copies is the law of the discrete maps
  have hlaw : ∀ F : (Fin K → ℝ × ℝ) → ℝ, Measurable F → ∀ j, 0 < S.inUnit (φ j) →
      ∫ ω, F (Y j ω) ∂r.P = ∫ ω, F (W₀ (φ j) ω) ∂lawLeft lam := by
    intro F hF j hD0
    set G : (Coord → ℝ) → Fin K → ℝ × ℝ := fun z i =>
      (z (vc (e i).x (e i).y (ratIn (S.inUnit (φ j)) (a (φ j) i))
          (ratIn (S.inUnit (φ j)) (c (φ j) i)) false),
        z (vc (e i).x (e i).y (ratIn (S.inUnit (φ j)) (a (φ j) i))
          (ratIn (S.inUnit (φ j)) (c (φ j) i)) true)) with hG
    have hGm : Measurable G := Measurable.of_eval fun i =>
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hco : AEMeasurable (fun ω => coord lam S (φ j) ω) (lawLeft lam) :=
      (L5a_holds 𝓜 hshift lam S hS.lam_mem (φ j)).aemeasurable
    have hGco : ∀ ω, G (coord lam S (φ j) ω) = W₀ (φ j) (trans (u₀ (φ j)) ω) := by
      intro ω
      refine Eq.trans ?_ (hdisc (S.θ (φ j)) (φ j) ω)
      funext i
      simp only [hG, vc, coord, ite_eq_left (e i).hxy, ha, hc, anyPhase_ratIn hD0]
      rfl
    have h1 : ∫ ω, F (G (r.Yd j ω)) ∂r.P = ∫ z, F (G z) ∂(r.P.map (r.Yd j)) :=
      (integral_map (r.meas_d j).aemeasurable (hF.comp hGm).aestronglyMeasurable).symm
    have h2 : ∫ z, F (G z) ∂((lawLeft lam).map fun ω => coord lam S (φ j) ω)
        = ∫ ω, F (G (coord lam S (φ j) ω)) ∂lawLeft lam :=
      integral_map hco (hF.comp hGm).aestronglyMeasurable
    change ∫ ω, F (G (r.Yd j ω)) ∂r.P = _
    rw [h1, r.law j, h2]
    simp only [hGco]
    exact hint _ (htr _) (fun ω => F (W₀ (φ j) ω)) (hF.comp (hW₀m _))
  -- the limit for bounded Lipschitz functions
  have hmain : ∀ F : (Fin K → ℝ × ℝ) → ℝ, (∃ C : ℝ, ∀ x y, dist (F x) (F y) ≤ C) →
      (∃ L, LipschitzWith L F) →
      Tendsto (fun j => ∫ ω, F (W (φ j) ω) ∂lawLeft lam) atTop (𝓝 (∫ ω, F (V ω) ∂r.P)) := by
    rintro F ⟨C, hC⟩ ⟨L, hL⟩
    have hF : Measurable F := hL.continuous.measurable
    have hC0 : 0 ≤ C := dist_nonneg.trans (hC 0 0)
    have hi : ∀ g : LineEnv → Fin K → ℝ × ℝ, Measurable g →
        Integrable (fun ω => F (g ω)) (lawLeft lam) := by
      intro g hg
      refine Integrable.of_bound (hF.comp hg).aestronglyMeasurable (|F 0| + C)
        (ae_of_all _ fun ω => ?_)
      have h := hC (g ω) 0
      rw [Real.dist_eq] at h
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (F (g ω)) (F 0)]
    have hdiff : Tendsto (fun j => ∫ ω, F (W j ω) ∂lawLeft lam
        - ∫ ω, F (W₀ j ω) ∂lawLeft lam) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      set η : ℝ := ε / (2 * (L + 1)) with hη
      set ε₂ : ℝ := ε / (2 * (C + 1)) with hε₂
      have hη0 : 0 < η := div_pos hε (by positivity)
      have hε₂0 : 0 < ε₂ := div_pos hε (by positivity)
      filter_upwards [hkey η ε₂ hη0 hε₂0] with j hj
      obtain ⟨T, hT, hbad⟩ := hj
      set Bd : Set LineEnv := {ω | η < dist (W j ω) (W₀ j (T ω))} with hBd
      have hBm : MeasurableSet Bd :=
        measurableSet_lt measurable_const ((hWm j).dist ((hW₀m j).comp hT.measurable))
      have hpt : ∀ ω, |F (W j ω) - F (W₀ j (T ω))| ≤ L * η + Bd.indicator (fun _ => C) ω := by
        intro ω
        by_cases h : ω ∈ Bd
        · rw [Set.indicator_of_mem h]
          have h1 := hC (W j ω) (W₀ j (T ω))
          rw [Real.dist_eq] at h1
          linarith [mul_nonneg L.coe_nonneg hη0.le]
        · rw [Set.indicator_of_notMem h, add_zero]
          have h1 := hL.dist_le_mul (W j ω) (W₀ j (T ω))
          rw [Real.dist_eq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (not_lt.1 h) L.coe_nonneg)
      have h1 := hi (W j) (hWm j)
      have h2 : Integrable (fun ω => F (W₀ j (T ω))) (lawLeft lam) :=
        hi _ ((hW₀m j).comp hT.measurable)
      rw [dist_zero_right, Real.norm_eq_abs,
        ← hint T hT (fun ω => F (W₀ j ω)) (hF.comp (hW₀m j)), ← integral_sub h1 h2]
      have h3 : (lawLeft lam).real Bd ≤ ε₂ := ENNReal.toReal_le_of_le_ofReal hε₂0.le hbad
      have h4 : (L : ℝ) * η < ε / 2 := by
        rw [hη, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith
      have h5 : ε₂ * C ≤ ε / 2 := by
        rw [hε₂, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      calc |∫ ω, (F (W j ω) - F (W₀ j (T ω))) ∂lawLeft lam|
          ≤ ∫ ω, |F (W j ω) - F (W₀ j (T ω))| ∂lawLeft lam := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (L * η + Bd.indicator (fun _ => C) ω) ∂lawLeft lam :=
          integral_mono (h1.sub h2).abs
            ((integrable_const _).add ((integrable_const C).indicator hBm)) hpt
        _ = L * η + (lawLeft lam).real Bd * C := by
          rw [integral_add (integrable_const _) ((integrable_const C).indicator hBm),
            integral_const, integral_indicator_const _ hBm]
          simp
        _ < ε := by
          have h6 := mul_le_mul_of_nonneg_right h3 hC0
          linarith
    have hYF : Tendsto (fun j => ∫ ω, F (Y j ω) ∂r.P) atTop (𝓝 (∫ ω, F (V ω) ∂r.P)) := by
      have h := tendsto_iff_forall_lipschitz_integral_tendsto.1 hYlaw F ⟨C, hC⟩ ⟨L, hL⟩
      simp only [ProbabilityMeasure.coe_mk] at h
      rw [integral_map hVm.aemeasurable hF.aestronglyMeasurable] at h
      exact h.congr fun j => integral_map (hYm j).aemeasurable hF.aestronglyMeasurable
    have h := (hdiff.comp hφ.tendsto_atTop).add hYF
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [(hD.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with j hj
    simp only [Function.comp_apply]
    rw [hlaw F hF j hj, sub_add_cancel]
  -- back to the discrete maps at the given phases
  have hZW : ∀ j, (fun ω i => disc lam (θ j) S j (e i) ω) = fun ω => W j (trans (u₀ j) ω) :=
    fun j => funext fun ω => hdisc (θ j) j ω
  have hZm : ∀ j, Measurable fun ω i => disc lam (θ j) S j (e i) ω := by
    intro j
    rw [hZW]
    exact (hWm j).comp (htr _).measurable
  have hlim : Tendsto (β := ProbabilityMeasure (Fin K → ℝ × ℝ))
      (fun j => ⟨(lawLeft lam).map fun ω i => disc lam (θ (φ j)) S (φ j) (e i) ω,
        inferInstance⟩) atTop
      (𝓝 ⟨r.P.map V, inferInstance⟩) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_
    intro F hFb hFl
    have hF : Measurable F := hFl.choose_spec.continuous.measurable
    simp only [ProbabilityMeasure.coe_mk]
    rw [integral_map hVm.aemeasurable hF.aestronglyMeasurable]
    refine (hmain F hFb hFl).congr fun j => ?_
    rw [integral_map (hZm (φ j)).aemeasurable hF.aestronglyMeasurable]
    refine (hint _ (htr (u₀ (φ j))) (fun ω => F (W (φ j) ω)) (hF.comp (hWm _))).symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun ω =>
      congrArg F (hdisc (θ (φ j)) (φ j) ω).symm)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim f
  simp only [ProbabilityMeasure.coe_mk] at h
  rw [integral_map hVm.aemeasurable f.continuous.aestronglyMeasurable] at h
  exact h.congr fun j =>
    integral_map (hZm (φ j)).aemeasurable f.continuous.aestronglyMeasurable

end ArwHyper
