/-
Step 3 of the proof of the central limit theorem, `localization.tex` l.693-705: the asymptotic
variance of the odometer is positive.
-/
import Localization.Pieces
import Spread.P2
import Spread.P3
import ArwPoint.Toppling
import ArwPoint.TupleBalance
import ArwDensity.SquareEffect

open Filter MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwLocalization

variable {d : ℕ} {lam : ℝ}

/-! ### Redrawing the count at one site -/

/-- The data with the count at `i` replaced. -/
private def redraw (i : Site d) (q : ℕ × Stacks d) : Stacks d :=
  (Function.update q.2.1 i q.1, q.2.2)

private lemma resample (hd : 1 ≤ d) (hlam : 0 < lam) (p : ℝ≥0) (i : Site d) :
    MeasurePreserving (redraw i)
      ((poissonMeasure p).prod (stackMeasure d lam p)) (stackMeasure d lam p) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set π := poissonMeasure p
  set H : Measure (Site d → ℕ) := Measure.infinitePi fun _ => π with hH
  set I : Measure (Site d → ℕ → Instr d) :=
    Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam
  have hR : MeasurePreserving (fun q : ℕ × (Site d → ℕ) => Function.update q.2 i q.1)
      (π.prod H) H := by
    have hm : Measurable fun q : ℕ × (Site d → ℕ) => Function.update q.2 i q.1 := by
      refine Measurable.of_eval fun j => ?_
      by_cases hj : j = i
      · subst hj
        simpa only [Function.update_self] using measurable_fst
      · simp only [Function.update_of_ne hj]
        exact (measurable_pi_apply j).comp measurable_snd
    refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
    rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun j _ => ht j)]
    by_cases hi : i ∈ s
    · have e : (fun q : ℕ × (Site d → ℕ) => Function.update q.2 i q.1) ⁻¹' Set.pi s t
          = t i ×ˢ Set.pi (s.erase i) t := by
        ext q
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_erase, Set.mem_sdiff,
          Set.mem_singleton_iff, Finset.mem_coe]
        constructor
        · intro h
          refine ⟨by simpa using h i hi, fun j hj => ?_⟩
          simpa [Function.update_of_ne hj.2] using h j hj.1
        · intro h j hj
          by_cases hji : j = i
          · subst hji
            simpa using h.1
          · rw [Function.update_of_ne hji]
            exact h.2 j ⟨hj, hji⟩
      rw [e, Measure.prod_prod, hH, Measure.infinitePi_pi _ fun j _ => ht j]
      exact Finset.mul_prod_erase s (fun j => π (t j)) hi
    · have e : (fun q : ℕ × (Site d → ℕ) => Function.update q.2 i q.1) ⁻¹' Set.pi s t
          = Set.univ ×ˢ Set.pi s t := by
        ext q
        have : ∀ j ∈ s, Function.update q.2 i q.1 j = q.2 j := fun j hj =>
          Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Set.mem_univ, true_and,
          Finset.mem_coe]
        exact forall₂_congr fun j hj => by rw [this j hj]
      rw [e, Measure.prod_prod, measure_univ, one_mul, hH,
        Measure.infinitePi_pi _ fun j _ => ht j]
  exact (hR.prod (MeasurePreserving.id I)).comp (measurePreserving_prodAssoc π H I).symm

/-! ### The number of jumps against the count at one site -/

private lemma cap_le (ω : Stacks d) (x : Site d) {u v : ℕ∞} (h : u ≤ v) :
    (if u = ⊤ then ⊤ else (jumpsOut d ω x u.toNat : ℕ∞))
      ≤ if v = ⊤ then ⊤ else (jumpsOut d ω x v.toNat : ℕ∞) := by
  by_cases hv : v = ⊤
  · simp [hv]
  rw [ite_eq_right hv, ite_eq_right (ne_top_of_le_ne_top hv h)]
  exact_mod_cast Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_subset_range.2 (ENat.toNat_le_toNat h hv)))

private lemma jumps_mono (h h' : Site d → ℕ) (ins : Site d → ℕ → Instr d) (hh : h ≤ h')
    (x : Site d) : ArwSpread.jumpsInf d (h, ins) x ≤ ArwSpread.jumpsInf d (h', ins) x :=
  cap_le (h, ins) x (iSup_mono fun V =>
    (ArwSpread.JumpsMono_holds d V V h h' ins subset_rfl (fun y _ => hh y) x).1)

private lemma odometer_ne_top_of_jumps {ω : Stacks d} {x : Site d}
    (h : ArwSpread.jumpsInf d ω x ≠ ⊤) : odometer d ω x ≠ ⊤ := fun e => by
  simp [ArwSpread.jumpsInf, e] at h

/-- Two particles more at `i` give at least one jump more from `i`: at most one of them
can sleep there. -/
private lemma one_more_jump (i : Site d) (h : Site d → ℕ) (ins : Site d → ℕ → Instr d)
    (ht : ArwSpread.Tame d ins)
    (hf0 : ArwSpread.jumpsInf d (Function.update h i 0, ins) i ≠ ⊤)
    (hf2 : ArwSpread.jumpsInf d (Function.update h i 2, ins) i ≠ ⊤) :
    ArwSpread.jumpsInf d (Function.update h i 0, ins) i + 1
      ≤ ArwSpread.jumpsInf d (Function.update h i 2, ins) i := by
  set h0 := Function.update h i 0 with hh0
  set h2 := Function.update h i 2 with hh2
  have hle : ∀ y, h0 y ≤ h2 y := fun y => by
    by_cases hy : y = i
    · subst hy
      simp [hh0, hh2]
    · simp [hh0, hh2, Function.update_of_ne hy]
  have hfin := odometer_ne_top_of_jumps hf0
  obtain ⟨V0, hV0⟩ : ∃ V0, odoV d V0 (h0, ins) i = odometer d (h0, ins) i :=
    ENat.exists_eq_iSup_of_lt_top (f := fun V => odoV d V (h0, ins) i)
      (lt_top_iff_ne_top.2 hfin)
  set V := insert i V0 with hV
  have hodo : odoV d V (h0, ins) i = odometer d (h0, ins) i := by
    refine le_antisymm (le_iSup (fun W => odoV d W (h0, ins) i) V) ?_
    rw [← hV0]
    exact (ArwSpread.JumpsMono_holds d V0 V h0 h0 ins (Finset.subset_insert _ _)
      (fun _ _ => le_rfl) i).1
  obtain ⟨l0, hl0, hs0⟩ := exists_stable_list V (h0, ins) (ht.2 V h0)
  obtain ⟨l2, hl2, hs2⟩ := exists_stable_list V (h2, ins) (ht.2 V h2)
  have hcount : ∀ y, l0.count y ≤ l2.count y := fun y => by
    have := (ArwSpread.JumpsMono_holds d V V h0 h2 ins subset_rfl (fun y _ => hle y) y).1
    rw [odoV_eq_count V _ l0 hl0 hs0, odoV_eq_count V _ l2 hl2 hs2] at this
    exact_mod_cast this
  have hsum : ∑ y ∈ Finset.univ.image (nbr i), jumpsTo d (h0, ins) y i (l0.count y)
      ≤ ∑ y ∈ Finset.univ.image (nbr i), jumpsTo d (h2, ins) y i (l2.count y) :=
    Finset.sum_le_sum fun y _ => Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.range_subset_range.2 (hcount y)))
  have b0 := count_add_jumpsOut V (h0, ins) l0 hl0 i
  have b2 := count_add_jumpsOut V (h2, ins) l2 hl2 i
  have e0 : h0 i = 0 := by simp [hh0]
  have e2 : h2 i = 2 := by simp [hh2]
  simp only [e0, e2] at b0 b2
  have hc : ArwMonotonicity.count ((runList d (h2, ins) l2).1 i) ≤ 1 := by
    have := hs2 i (Finset.mem_insert_self _ _)
    cases e : (runList d (h2, ins) l2).1 i with
    | none => simp [ArwMonotonicity.count]
    | some k =>
      rw [e] at this
      simp [actives] at this
      simp [ArwMonotonicity.count, this]
  have key : jumpsOut d (h0, ins) i (l0.count i) + 1
      ≤ jumpsOut d (h2, ins) i (l2.count i) := by omega
  have j0 : ArwSpread.jumpsInf d (h0, ins) i = (jumpsOut d (h0, ins) i (l0.count i) : ℕ∞) := by
    unfold ArwSpread.jumpsInf
    rw [ite_eq_right hfin, ← hodo, odoV_eq_count V _ l0 hl0 hs0, ENat.toNat_natCast]
  have j2 : (jumpsOut d (h2, ins) i (l2.count i) : ℕ∞)
      ≤ ArwSpread.jumpsInf d (h2, ins) i := by
    have := cap_le (h2, ins) i (le_iSup (fun W => odoV d W (h2, ins) i) V)
    rw [odoV_eq_count V _ l2 hl2 hs2, ite_eq_right (ENat.natCast_ne_top _),
      ENat.toNat_natCast] at this
    exact this
  rw [j0]
  exact le_trans (by exact_mod_cast key) j2

/-! ### The Poisson count -/

private lemma integrable_shift {p : ℝ≥0} (hp : 0 < p) (g : ℕ → ℝ) (hg0 : ∀ m, 0 ≤ g m)
    (h : Integrable (fun m : ℕ => (m : ℝ) * g m) (poissonMeasure p)) :
    Integrable (fun m => g (m + 1)) (poissonMeasure p) := by
  have hp' : (0 : ℝ) < p := hp
  have hs := ((summable_nat_add_iff 1).2 (hasSum_pw_integral h).summable).mul_left (p : ℝ)⁻¹
  refine integrable_pw (hs.congr fun n => ?_)
  have e := pw_succ p n
  push_cast
  rw [abs_of_nonneg (hg0 _), ← mul_assoc (pw p (n + 1)), e]
  field_simp

/-- `E[(Z - p) g(Z)] = p E[g(Z + 1) - g(Z)]`. -/
private lemma poisson_diff {p : ℝ≥0} (hp : 0 < p) (g : ℕ → ℝ) (hg0 : ∀ m, 0 ≤ g m)
    (h1 : Integrable g (poissonMeasure p))
    (h2 : Integrable (fun m : ℕ => ((m : ℝ) - p) * g m) (poissonMeasure p)) :
    Integrable (fun m => g (m + 1) - g m) (poissonMeasure p) ∧
      ∫ m, ((m : ℝ) - p) * g m ∂poissonMeasure p
        = p * ∫ m, (g (m + 1) - g m) ∂poissonMeasure p := by
  have hm : Integrable (fun m : ℕ => (m : ℝ) * g m) (poissonMeasure p) :=
    (h2.add (h1.const_mul (p : ℝ))).congr (ae_of_all _ fun m => by
      simp only [Pi.add_apply]
      ring)
  have hs := integrable_shift hp g hg0 hm
  refine ⟨hs.sub h1, ?_⟩
  have e : (fun m : ℕ => ((m : ℝ) - p) * g m) = fun m : ℕ => (m : ℝ) * g m - p * g m := by
    funext m
    ring
  rw [e, integral_sub hm (h1.const_mul _), (poisson_stein p g hs).2, integral_const_mul,
    integral_sub hs h1, mul_sub]

/-! ### The variance -/

theorem Positive_holds : Positive := by
  intro hV d lam p β hd hlam hβ hp hL
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stackMeasure d lam p) := by
    unfold stackMeasure
    infer_instance
  obtain ⟨-, htend⟩ := hV d lam p β hd hlam hβ hL
  set P := stackMeasure d lam p with hP
  set π := poissonMeasure p with hπ
  set G : Site d → Stacks d → ℝ := fun x ω => uInf d ω x with hG
  set Y : Site d → Stacks d → ℝ := fun i ω => (ω.1 i : ℝ) - p with hY
  set c : ℝ := Real.exp (-p) * min 1 (p : ℝ) with hc
  have hp' : (0 : ℝ) < p := hp
  have hc0 : 0 ≤ c := mul_nonneg (Real.exp_pos _).le (le_min zero_le_one hp'.le)
  have hG2 : ∀ x, MemLp (G x) 2 P := fun x => (hL.memLp4 x).mono_exponent (by norm_num)
  have hsq : MemLp (fun m : ℕ => (m : ℝ) - p) 2 π :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
      (integral_sub_sq_poisson p).1
  have hY2 : ∀ i, MemLp (Y i) 2 P := fun i =>
    hsq.comp_measurePreserving
      ((measurePreserving_eval_infinitePi (fun _ : Site d => π) i).comp
        measurePreserving_fst)
  have hm1 : Integrable (fun m : ℕ => (m : ℝ) - p) π := hsq.integrable one_le_two
  have hm0 : ∫ m : ℕ, ((m : ℝ) - p) ∂π = 0 := by
    rw [integral_sub (integrable_cast_poisson p) (integrable_const _), integral_cast_poisson]
    simp
  have hYr : ∀ i m ω, Y i (redraw i (m, ω)) = (m : ℝ) - p := fun i m ω => by
    simp [hY, redraw]
  have key : ∀ i (F : Stacks d → ℝ), MemLp F 2 P →
      ∫ ω, Y i ω * F ω ∂P = ∫ ω, ∫ m, ((m : ℝ) - p) * F (redraw i (m, ω)) ∂π ∂P := by
    intro i F hF
    have hT := resample hd hlam p i
    have hint : Integrable (fun ω => Y i ω * F ω) P := (hY2 i).integrable_mul hF
    have h1 := hT.integrable_comp_of_integrable hint
    have h2 : ∫ q, Y i (redraw i q) * F (redraw i q) ∂(π.prod P) = ∫ ω, Y i ω * F ω ∂P := by
      have := integral_map hT.aemeasurable (f := fun ω => Y i ω * F ω)
        (by rw [hT.map_eq]; exact hint.aestronglyMeasurable)
      rw [hT.map_eq] at this
      exact this.symm
    rw [← h2, integral_prod_symm (fun q => Y i (redraw i q) * F (redraw i q)) h1]
    simp only [hYr]
    rfl
  have hYY : ∀ i j, ∫ ω, Y i ω * Y j ω ∂P = if j = i then (p : ℝ) else 0 := by
    intro i j
    rw [key i (Y j) (hY2 j)]
    split
    · next h =>
      subst h
      simp only [hYr, ← sq]
      rw [(integral_sub_sq_poisson p).2]
      simp
    · next h =>
      have e : ∀ (m : ℕ) (ω : Stacks d), Y j (redraw i (m, ω)) = Y j ω := fun m ω => by
        simp [hY, redraw, Function.update_of_ne h]
      simp only [e, integral_mul_const, hm0, zero_mul, integral_zero]
  have hY0 : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i => by
    have := key i (fun _ => 1) (memLp_const _)
    simpa only [mul_one, hm0, integral_zero] using this
  have htame : ∀ᵐ ω ∂P, ArwSpread.Tame d ω.2 := by
    have h := ArwSpread.TameAE_holds d lam hd hlam
    exact (Measure.quasiMeasurePreserving_snd
      (μ := Measure.infinitePi fun _ : Site d => π)).ae h
  have hfin : ∀ i, ∀ᵐ ω ∂P, ∀ m x, ArwSpread.jumpsInf d (redraw i (m, ω)) x ≠ ⊤ := by
    intro i
    have h1 := (resample hd hlam p i).quasiMeasurePreserving.ae hL.finite
    have h2 := (Measure.measurePreserving_swap (μ := P) (ν := π)).quasiMeasurePreserving.ae h1
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with ω hω m
    refine ae_iff_of_countable.1 hω m ?_
    rw [hπ, poissonMeasure_singleton]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  -- the covariance of a count with the number of jumps of a site
  have hcov : ∀ i x, (if x = i then (p : ℝ) * c else 0) ≤ ∫ ω, Y i ω * G x ω ∂P := by
    intro i x
    have hT := resample hd hlam p i
    have h1 : Integrable (fun q => G x (redraw i q)) (π.prod P) :=
      hT.integrable_comp_of_integrable ((hG2 x).integrable one_le_two)
    have h2 : Integrable (fun q => Y i (redraw i q) * G x (redraw i q)) (π.prod P) :=
      hT.integrable_comp_of_integrable ((hY2 i).integrable_mul (hG2 x))
    rw [key i (G x) (hG2 x)]
    have hae : ∀ᵐ ω ∂P, (if x = i then (p : ℝ) * c else 0)
        ≤ ∫ m, ((m : ℝ) - p) * G x (redraw i (m, ω)) ∂π := by
      filter_upwards [htame, hfin i, h1.prod_left_ae, h2.prod_left_ae] with ω ht hf i1 i2
      set g : ℕ → ℝ := fun m => G x (redraw i (m, ω)) with hg
      simp only [hYr] at i2
      obtain ⟨hdiff, he⟩ := poisson_diff hp g (fun m => Nat.cast_nonneg _) i1 i2
      have hmono : ∀ m n, m ≤ n → g m ≤ g n := fun m n hmn => by
        refine Nat.cast_le.2 (ENat.toNat_le_toNat (jumps_mono _ _ _ (fun y => ?_) x) (hf n x))
        by_cases hy : y = i
        · subst hy
          simpa using hmn
        · simp [Function.update_of_ne hy]
      have hnn : ∀ m, 0 ≤ g (m + 1) - g m := fun m => sub_nonneg.2 (hmono _ _ m.le_succ)
      change _ ≤ ∫ m, ((m : ℝ) - p) * g m ∂poissonMeasure p
      rw [he]
      split
      · next hxi =>
        refine mul_le_mul_of_nonneg_left ?_ hp'.le
        have hjump : g 0 + 1 ≤ g 2 := by
          have h := one_more_jump i ω.1 ω.2 ht (hxi ▸ hf 0 x) (hxi ▸ hf 2 x)
          have h' := ENat.toNat_le_toNat h (hxi ▸ hf 2 x)
          rw [ENat.toNat_add (hxi ▸ hf 0 x) ENat.one_ne_top, ENat.toNat_one] at h'
          simp only [hg, hG, uInf, hxi]
          exact_mod_cast h'
        have hset := setIntegral_le_integral (s := (({0, 1} : Finset ℕ) : Set ℕ)) hdiff
          (ae_of_all _ hnn)
        rw [setIntegral_finset _ hdiff.integrableOn, Finset.sum_pair zero_ne_one,
          poissonMeasure_real_singleton, poissonMeasure_real_singleton] at hset
        simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
          mul_one, div_one, smul_eq_mul, zero_add, Nat.reduceAdd] at hset
        refine le_trans ?_ hset
        have c0 : c ≤ Real.exp (-p) :=
          mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left _ _)
        have c1 : c ≤ Real.exp (-p) * p :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
        have a0 := mul_le_mul_of_nonneg_right c0 (hnn 0)
        have a1 := mul_le_mul_of_nonneg_right c1 (hnn 1)
        simp only [zero_add, Nat.reduceAdd] at a0 a1
        have a2 := mul_le_mul_of_nonneg_left
          (show 1 ≤ (g 1 - g 0) + (g 2 - g 1) by linarith) hc0
        linarith
      · exact mul_nonneg hp'.le (integral_nonneg hnn)
    have hi : Integrable (fun ω => ∫ m, ((m : ℝ) - p) * G x (redraw i (m, ω)) ∂π) P := by
      have h := h2.integral_prod_right
      simpa only [hYr] using h
    have h := integral_mono_ae (integrable_const _) hi hae
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hbound : ∀ R : ℕ, (p : ℝ) * c ^ 2
      ≤ variance (fun ω => ∑ x ∈ box d R, uInf d ω x) P / ((box d R).card : ℝ) := by
    intro R
    set B := box d R with hB
    have hBpos : (0 : ℝ) < (B.card : ℝ) := by
      refine Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, ?_⟩)
      simp [hB, box]
    rw [le_div_iff₀ hBpos]
    set S : Stacks d → ℝ := fun ω => ∑ x ∈ B, G x ω with hS
    set Z : Stacks d → ℝ := fun ω => ∑ i ∈ B, Y i ω with hZ
    have hS2 : MemLp S 2 P := memLp_finsetSum B fun x _ => hG2 x
    have hZ2 : MemLp Z 2 P := memLp_finsetSum B fun i _ => hY2 i
    have hprod : ∀ (F F' : Site d → Stacks d → ℝ), (∀ i, MemLp (F i) 2 P) →
        (∀ i, MemLp (F' i) 2 P) →
        ∫ ω, (∑ i ∈ B, F i ω) * (∑ j ∈ B, F' j ω) ∂P
          = ∑ i ∈ B, ∑ j ∈ B, ∫ ω, F i ω * F' j ω ∂P := by
      intro F F' hF hF'
      simp only [Finset.sum_mul_sum]
      have hi : ∀ i j, Integrable (fun ω => F i ω * F' j ω) P := fun i j =>
        (hF i).integrable_mul (hF' j)
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j
    have hZZ : ∫ ω, Z ω * Z ω ∂P = (B.card : ℝ) * p := by
      rw [hprod Y Y hY2 hY2, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hYY, Finset.sum_ite_eq', ite_eq_left hi]
    have hZS : (B.card : ℝ) * (p * c) ≤ ∫ ω, Z ω * S ω ∂P := by
      rw [hprod Y G hY2 hG2, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi => ?_
      refine le_trans ?_ (Finset.sum_le_sum fun x _ => hcov i x)
      simp only [Finset.sum_ite_eq', ite_eq_left hi, le_refl]
    have hZ0 : ∫ ω, Z ω ∂P = 0 := by
      rw [hZ, integral_finsetSum _ fun i _ => (hY2 i).integrable one_le_two]
      exact Finset.sum_eq_zero fun i _ => hY0 i
    set m := ∫ ω, S ω ∂P with hm
    set D : Stacks d → ℝ := fun ω => S ω - m with hD
    have hD2 : MemLp D 2 P := hS2.sub (memLp_const _)
    have hvar : variance S P = ∫ ω, D ω * D ω ∂P := by
      rw [variance_eq_integral hS2.aemeasurable]
      simp only [hD, hm, sq]
    have hZD : ∫ ω, Z ω * D ω ∂P = ∫ ω, Z ω * S ω ∂P := by
      have e : (fun ω => Z ω * D ω) = fun ω => Z ω * S ω - Z ω * m := by
        funext ω
        simp only [hD, mul_sub]
      have i1 : Integrable (fun ω => Z ω * S ω) P := hZ2.integrable_mul hS2
      have i2 : Integrable (fun ω => Z ω * m) P := (hZ2.integrable one_le_two).mul_const m
      rw [e, integral_sub i1 i2, integral_mul_const, hZ0, zero_mul, sub_zero]
    have hsquare : 0 ≤ ∫ ω, D ω * D ω ∂P - 2 * c * ∫ ω, Z ω * D ω ∂P
        + c ^ 2 * ∫ ω, Z ω * Z ω ∂P := by
      have i1 : Integrable (fun ω => D ω * D ω) P := hD2.integrable_mul hD2
      have i2 : Integrable (fun ω => 2 * c * (Z ω * D ω)) P :=
        (hZ2.integrable_mul hD2 : Integrable (fun ω => Z ω * D ω) P).const_mul _
      have i3 : Integrable (fun ω => c ^ 2 * (Z ω * Z ω)) P :=
        (hZ2.integrable_mul hZ2 : Integrable (fun ω => Z ω * Z ω) P).const_mul _
      have i12 : Integrable (fun ω => D ω * D ω - 2 * c * (Z ω * D ω)) P := i1.sub i2
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2,
        ← integral_add i12 i3]
      refine integral_nonneg fun ω => ?_
      have := mul_self_nonneg (D ω - c * Z ω)
      simp only [Pi.zero_apply]
      nlinarith
    rw [hZD, hZZ, ← hvar] at hsquare
    have h := mul_le_mul_of_nonneg_left hZS (show 0 ≤ 2 * c by positivity)
    change _ ≤ variance S P
    linarith
  have hlim := ge_of_tendsto htend (Eventually.of_forall hbound)
  refine lt_of_lt_of_le (mul_pos hp' (pow_pos ?_ 2)) hlim
  exact mul_pos (Real.exp_pos _) (lt_min one_pos hp')

end ArwLocalization
