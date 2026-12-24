/-
Lines 952-958: if `κ > 0`, some limiting response is not deterministic.

Suppose all are. The residuals on `(x, y]` are then constants that depend only on `y - x`
(input shift and spatial shift). Two equal adjacent intervals and the cut rule give
`u (2l) = u l + (u l + v l) / 2` and `v (2l) = v l + (u l + v l) / 2`. The sum doubles and the
difference stays, while both are bounded by `q l`; so both vanish at length one, and `κ = 0`.

The cut input is not used beyond the continuity that the cut rule states at it.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- What `ScaleHyp` says about the limit unit `q`. -/
private lemma L11c_unit (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (h : ScaleHyp 𝓜 lam b B κ q S)
    {l : ℝ} (hl : 0 < l) : 0 < q l ∧ (1 ≤ l → q l ≤ l ^ B) ∧ (l ≤ 1 → q l ≤ l ^ b) := by
  set m : ℕ → ℕ := fun j => ⌊l * (S.n j : ℝ)⌋₊ with hm
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.n_top
  have hr : Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 l) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hl.le).comp hn
  have hc := h.conv m l hl hr
  have hev : ∀ᶠ j in atTop, 1 ≤ S.n j ∧ 1 ≤ m j := by
    filter_upwards [h.n_top.eventually_ge_atTop 1, hn.eventually_ge_atTop (1 / l)] with j h1 h2
    refine ⟨h1, Nat.le_floor ?_⟩
    rw [div_le_iff₀ hl] at h2
    push_cast
    linarith [mul_comm (S.n j : ℝ) l]
  have hrp : ∀ e : ℝ, Tendsto (fun j => ((m j : ℝ) / S.n j) ^ e) atTop (𝓝 (l ^ e)) :=
    fun e => hr.rpow_const (Or.inl hl.ne')
  have big : 1 ≤ l → l ^ b ≤ q l ∧ q l ≤ l ^ B := by
    intro h1l
    have key : ∀ᶠ j in atTop, ((m j : ℝ) / S.n j) ^ b ≤ S.Q j (m j) / S.unit j ∧
        S.Q j (m j) / S.unit j ≤ ((m j : ℝ) / S.n j) ^ B := by
      filter_upwards [hev] with j hj
      have hnm : S.n j ≤ m j := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) h1l)
      obtain ⟨r1, r2⟩ := h.ratio j (S.n j) (m j) hj.1 hnm
      have hn0 : (0 : ℝ) < S.n j := by exact_mod_cast hj.1
      have hm0 : (0 : ℝ) < m j := by exact_mod_cast hj.2
      have hz : (0 : ℝ) ≤ (S.n j : ℝ) / m j := by positivity
      have hQn := h.pos j (S.n j) hj.1
      have hQm := h.pos j (m j) hj.2
      have e : ∀ e : ℝ, ((m j : ℝ) / S.n j) ^ e = (((S.n j : ℝ) / m j) ^ e)⁻¹ := by
        intro e
        rw [← Real.inv_rpow hz, inv_div]
      have e' : S.Q j (m j) / S.unit j = (S.Q j (S.n j) / S.Q j (m j))⁻¹ := by
        rw [inv_div]; rfl
      rw [e, e, e']
      exact ⟨inv_anti₀ (div_pos hQn hQm) r2,
        inv_anti₀ (Real.rpow_pos_of_pos (div_pos hn0 hm0) _) r1⟩
    exact ⟨le_of_tendsto_of_tendsto (hrp b) hc (key.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto hc (hrp B) (key.mono fun _ h => h.2)⟩
  have small : l ≤ 1 → l ^ B ≤ q l ∧ q l ≤ l ^ b := by
    intro h1l
    have key : ∀ᶠ j in atTop, ((m j : ℝ) / S.n j) ^ B ≤ S.Q j (m j) / S.unit j ∧
        S.Q j (m j) / S.unit j ≤ ((m j : ℝ) / S.n j) ^ b := by
      filter_upwards [hev] with j hj
      have hmn : m j ≤ S.n j :=
        Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) h1l)
      exact h.ratio j (m j) (S.n j) hj.2 hmn
    exact ⟨le_of_tendsto_of_tendsto (hrp B) hc (key.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto hc (hrp b) (key.mono fun _ h => h.2)⟩
  refine ⟨?_, fun h1 => (big h1).2, fun h1 => (small h1).2⟩
  rcases le_total 1 l with h1 | h1
  · exact lt_of_lt_of_le (Real.rpow_pos_of_pos hl _) (big h1).1
  · exact lt_of_lt_of_le (Real.rpow_pos_of_pos hl _) (small h1).1

/-- Two functions that agree at the rationals agree at a point where both are continuous. -/
private lemma L11c_atRat {f g : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ s : ℚ, f s = g s) : f x = g x := by
  have ht : Tendsto (fun n => ((dyadBelow n x : ℚ) : ℝ)) atTop (𝓝 x) :=
    (tendsto_dyadBelow x).mono_right nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hf.tendsto.comp ht) ((hg.tendsto.comp ht).congr fun n => (h _).symm)

theorem L11c_holds (𝓜 : Set Model) : L11c 𝓜 := by
  intro hcut hshift hinput hmom hone lam b B κ q S hS φ hφ r hκ
  by_contra hcon
  push Not at hcon
  have mval : ∀ (x y : ℚ) (a c : ℝ),
      Measurable fun ω => (limF r x y a c ω, limG r x y a c ω) := by
    intro x y a c
    exact (Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limF r x y z.1.1 z.1.2 z.2)
        (f := fun ω => ((a, c), ω)) (measurable_limF r x y) measurable_prodMk_left).prodMk
      (Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r x y z.1.1 z.1.2 z.2)
        (f := fun ω => ((a, c), ω)) (measurable_limG r x y) measurable_prodMk_left)
  have mres : ∀ (x y : ℚ) (a c : ℝ),
      Measurable fun ω => resid (limF r) (limG r) x y a c ω := by
    intro x y a c
    exact ((mval x y a c).fst.sub_const _).prodMk ((mval x y a c).snd.sub_const _)
  -- the constants, one pair for each length
  have hex : ∀ l : ℚ, ∃ v : ℝ × ℝ, 0 < l → ∀ᵐ ω ∂r.P,
      (limF r 0 l 0 0 ω, limG r 0 l 0 0 ω) = v := by
    intro l
    by_cases hl : 0 < l
    · obtain ⟨v, hv⟩ := hcon ⟨0, l, hl, 0, 0⟩
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose k hk using hex
  have hres : ∀ x y : ℚ, x < y → ∀ a c : ℝ, ∀ᵐ ω ∂r.P,
      resid (limF r) (limG r) x y a c ω = k (y - x) := by
    intro x y hxy a c
    have hl : 0 < y - x := sub_pos.2 hxy
    -- spatial shift
    have h0 : ∀ᵐ ω ∂r.P, (limF r x y 0 0 ω, limG r x y 0 0 ω) = k (y - x) := by
      set e : Fin 1 → Eval := fun _ => ⟨0, y - x, hl, 0, 0⟩ with he
      set e' : Fin 1 → Eval := fun i => ⟨(e i).x + x, (e i).y + x,
        add_lt_add_left (e i).hxy x, (e i).a, (e i).c⟩ with he'
      set f : r.Ω → Fin 1 → ℝ × ℝ := fun ω i => val (limF r) (limG r) (e i) ω with hf
      set g : r.Ω → Fin 1 → ℝ × ℝ := fun ω i => val (limF r) (limG r) (e' i) ω with hg
      have mf : Measurable f := Measurable.of_eval fun _ => mval _ _ _ _
      have mg : Measurable g := Measurable.of_eval fun _ => mval _ _ _ _
      have hs : r.P.map g = r.P.map f := hshift lam b B κ q S hS φ hφ r x 1 e
      have hT : MeasurableSet {v : Fin 1 → ℝ × ℝ | v 0 = k (y - x)} :=
        measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
      have h1 : ∀ᵐ v ∂r.P.map f, v 0 = k (y - x) :=
        (ae_map_iff mf.aemeasurable hT).2 (hk (y - x) hl)
      rw [← hs] at h1
      have h2 := (ae_map_iff mg.aemeasurable hT).1 h1
      filter_upwards [h2] with ω h
      have h' : (limF r (0 + x) (y - x + x) 0 0 ω, limG r (0 + x) (y - x + x) 0 0 ω)
          = k (y - x) := h
      rwa [zero_add, sub_add_cancel] at h'
    have h3 : ∀ᵐ ω ∂r.P, resid (limF r) (limG r) x y 0 0 ω = k (y - x) := by
      filter_upwards [h0] with ω h
      simpa [resid] using h
    -- input shift
    set f : r.Ω → ℝ × ℝ → ℝ × ℝ :=
      fun ω p => resid (limF r) (limG r) x y p.1 p.2 ω with hf
    set g : r.Ω → ℝ × ℝ → ℝ × ℝ :=
      fun ω p => resid (limF r) (limG r) x y (p.1 + a) (p.2 + c) ω with hg
    have mf : Measurable f := Measurable.of_eval fun p => mres x y p.1 p.2
    have mg : Measurable g := Measurable.of_eval fun p => mres x y (p.1 + a) (p.2 + c)
    have hi : r.P.map g = r.P.map f := hinput lam b B κ q S hS φ hφ r x y hxy a c
    have hT : MeasurableSet {v : ℝ × ℝ → ℝ × ℝ | v (0, 0) = k (y - x)} :=
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    have h4 : ∀ᵐ v ∂r.P.map f, v (0, 0) = k (y - x) := (ae_map_iff mf.aemeasurable hT).2 h3
    rw [← hi] at h4
    have h5 := (ae_map_iff mg.aemeasurable hT).1 h4
    filter_upwards [h5] with ω h
    simpa [hg] using h
  -- the values of the two responses
  have hval : ∀ x y : ℚ, x < y → ∀ a c : ℝ, ∀ᵐ ω ∂r.P,
      limF r x y a c ω = (a - c) / ((y : ℝ) - x) + (k (y - x)).1 ∧
      limG r x y a c ω = (c - a) / ((y : ℝ) - x) + (k (y - x)).2 := by
    intro x y hxy a c
    filter_upwards [hres x y hxy a c] with ω h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [resid] at h1 h2
    exact ⟨by linarith, by linarith⟩
  -- the bound
  have hbd : ∀ l : ℚ, 0 < l → |(k l).1| ≤ q l ∧ |(k l).2| ≤ q l := by
    intro l hl
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hq := (L11c_unit 𝓜 hS hl').1
    have h1 := (hmom lam b B κ q S hS φ hφ r).1 0 l hl 0 0
    have h2 : ∫⁻ ω, ENNReal.ofReal
          (Real.exp (bigger (resid (limF r) (limG r) 0 l 0 0 ω) / q ((l : ℝ) - (0 : ℚ)))) ∂r.P
        = ENNReal.ofReal (Real.exp (bigger (k l) / q l)) := by
      have : (fun ω => ENNReal.ofReal
            (Real.exp (bigger (resid (limF r) (limG r) 0 l 0 0 ω) / q ((l : ℝ) - (0 : ℚ)))))
          =ᵐ[r.P] fun _ => ENNReal.ofReal (Real.exp (bigger (k l) / q l)) := by
        filter_upwards [hres 0 l hl 0 0] with ω h
        rw [h]
        simp
      rw [lintegral_congr_ae this]
      simp
    rw [h2, ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_le_ofReal_iff (by norm_num),
      ← Real.le_log_iff_exp_le (by norm_num), div_le_iff₀ hq] at h1
    have h3 : bigger (k l) ≤ q l := by
      have hlog : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      exact h1.trans (mul_le_of_le_one_left hq.le hlog)
    exact ⟨(le_max_left _ _).trans h3, (le_max_right _ _).trans h3⟩
  -- doubling
  have hdbl : ∀ l : ℚ, 0 < l → (k (2 * l)).1 = (k l).1 + ((k l).1 + (k l).2) / 2 ∧
      (k (2 * l)).2 = (k l).2 + ((k l).1 + (k l).2) / 2 := by
    intro l hl
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have h2l : l < 2 * l := by linarith
    have e1 : l - 0 = l := sub_zero l
    have e2 : 2 * l - l = l := by ring
    have e3 : 2 * l - 0 = 2 * l := sub_zero _
    set s0 : ℝ := -(l : ℝ) * ((k (2 * l)).1 - (k l).1) with hs0
    have hcutω := (hcut.1 lam b B κ q S hS φ hφ r) 0 l (2 * l) hl h2l 0 0
    have hA : ∀ᵐ ω ∂r.P, ∀ s : ℚ,
        limF r 0 l 0 s ω = (0 - (s : ℝ)) / ((l : ℝ) - (0 : ℚ)) + (k (l - 0)).1 :=
      ae_all_iff.2 fun s => (hval 0 l hl 0 s).mono fun _ h => h.1
    have hB : ∀ᵐ ω ∂r.P, ∀ s : ℚ, limG r l (2 * l) s 0 ω
        = (0 - (s : ℝ)) / (((2 * l : ℚ) : ℝ) - l) + (k (2 * l - l)).2 :=
      ae_all_iff.2 fun s => (hval l (2 * l) h2l s 0).mono fun _ h => h.2
    obtain ⟨ω, ⟨-, hz, hF, hG, hcF, hcG⟩, hA, hB, hW, hC, hD⟩ :=
      (hcutω.and (hA.and (hB.and ((hval 0 (2 * l) (by linarith) 0 0).and
        ((hval 0 l hl 0 s0).and (hval l (2 * l) h2l s0 0)))))).exists
    set R := limR r 0 l (2 * l) 0 0 ω with hR
    have eL : ((l : ℝ) - (0 : ℚ)) = l := by simp
    have eL' : (((2 * l : ℚ) : ℝ) - l) = l := by push_cast; ring
    have eL2 : (((2 * l : ℚ) : ℝ) - (0 : ℚ)) = 2 * l := by push_cast; ring
    rw [e1, eL] at hA hC
    rw [e2, eL'] at hB hD
    rw [e3, eL2] at hW
    have hFR : limF r 0 l 0 R ω = (0 - R) / l + (k l).1 :=
      L11c_atRat (g := fun s => (0 - s) / (l : ℝ) + (k l).1) hcF (by fun_prop) hA
    have hGR : limG r l (2 * l) R 0 ω = (0 - R) / l + (k l).2 :=
      L11c_atRat (f := fun s => limG r l (2 * l) s 0 ω)
        (g := fun s => (0 - s) / (l : ℝ) + (k l).2) hcG (by fun_prop) hB
    have q1 : (k (2 * l)).1 = (0 - R) / l + (k l).1 := by
      have := hW.1
      rw [hF, hFR] at this
      simpa using this.symm
    have q2 : (k (2 * l)).2 = (0 - R) / l + (k l).2 := by
      have := hW.2
      rw [hG, hGR] at this
      simpa using this.symm
    have hRs : R = s0 := by
      have h' : (0 - R) / (l : ℝ) = (k (2 * l)).1 - (k l).1 := by linarith
      rw [div_eq_iff hl'.ne'] at h'
      rw [hs0]
      linarith
    rw [hRs, hC.2, hD.1] at hz
    have h3 : (s0 - 0) / (l : ℝ) = -((k (2 * l)).1 - (k l).1) := by
      rw [hs0, div_eq_iff hl'.ne']
      ring
    have h4 : (0 - R) / (l : ℝ) = (k (2 * l)).1 - (k l).1 := by linarith
    have h5 : (0 - s0) / (l : ℝ) = (k (2 * l)).1 - (k l).1 := by rw [← hRs]; exact h4
    rw [h3] at hz
    exact ⟨by linarith, by linarith⟩
  -- the sum doubles, so it vanishes; the difference stays, so it vanishes
  have hsum : (k 1).1 + (k 1).2 = 0 := by
    have hd : ∀ n : ℕ, (k (2 ^ n)).1 + (k (2 ^ n)).2 = 2 ^ n * ((k 1).1 + (k 1).2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨h1, h2⟩ := hdbl (2 ^ n) (by positivity)
        rw [pow_succ', h1, h2, pow_succ']
        linear_combination 2 * ih
    have hb : ∀ n : ℕ, |(k 1).1 + (k 1).2| ≤ 2 * ((2 : ℝ) ^ B / 2) ^ n := by
      intro n
      have h2n : (0 : ℚ) < 2 ^ n := by positivity
      obtain ⟨h1, h2⟩ := hbd (2 ^ n) h2n
      have h3 := (L11c_unit 𝓜 hS (l := (2 : ℝ) ^ n) (by positivity)).2.1
        (one_le_pow₀ (by norm_num))
      rw [← Real.rpow_pow_comm (by norm_num)] at h3
      push_cast at h1 h2
      have h4 := (abs_add_le _ _).trans (add_le_add (h1.trans h3) (h2.trans h3))
      rw [hd n, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)] at h4
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith [mul_comm ((2 : ℝ) ^ n) |(k 1).1 + (k 1).2|]
    have hlt : (2 : ℝ) ^ B / 2 < 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hS.B_lt
      rw [Real.rpow_one] at this
      linarith
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ) ^ B / 2)
      (by positivity) hlt).const_mul 2
    rw [mul_zero] at ht
    exact abs_nonpos_iff.1 (ge_of_tendsto' ht hb)
  have hdiff : (k 1).1 - (k 1).2 = 0 := by
    have hd : ∀ n : ℕ, (k ((1 / 2) ^ n)).1 - (k ((1 / 2) ^ n)).2 = (k 1).1 - (k 1).2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨h1, h2⟩ := hdbl ((1 / 2) ^ (n + 1)) (by positivity)
        have e : (2 : ℚ) * (1 / 2) ^ (n + 1) = (1 / 2) ^ n := by rw [pow_succ']; ring
        rw [e] at h1 h2
        linarith
    have hb : ∀ n : ℕ, |(k 1).1 - (k 1).2| ≤ 2 * ((1 / 2 : ℝ) ^ b) ^ n := by
      intro n
      have h2n : (0 : ℚ) < (1 / 2) ^ n := by positivity
      obtain ⟨h1, h2⟩ := hbd ((1 / 2) ^ n) h2n
      have h3 := (L11c_unit 𝓜 hS (l := (1 / 2 : ℝ) ^ n) (by positivity)).2.2
        (pow_le_one₀ (by norm_num) (by norm_num))
      rw [← Real.rpow_pow_comm (by norm_num)] at h3
      push_cast at h1 h2
      have h4 := (abs_sub _ _).trans (add_le_add (h1.trans h3) (h2.trans h3))
      rw [hd n] at h4
      linarith
    have hlt : (1 / 2 : ℝ) ^ b < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hS.b_pos
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ) ^ b)
      (by positivity) hlt).const_mul 2
    rw [mul_zero] at ht
    exact abs_nonpos_iff.1 (ge_of_tendsto' ht hb)
  -- the norm at length one is zero
  have h1 : (k 1).1 = 0 := by linarith
  have h2 : (k 1).2 = 0 := by linarith
  have hz : (fun ω => bigger (limF r 0 1 0 0 ω, limG r 0 1 0 0 ω)) =ᵐ[r.P] fun _ => (0 : ℝ) := by
    filter_upwards [hval 0 1 one_pos 0 0] with ω h
    obtain ⟨hF, hG⟩ := h
    rw [sub_zero] at hF hG
    simp [bigger, hF, hG, h1, h2]
  have hn : normExp r.P (fun ω => bigger (limF r 0 1 0 0 ω, limG r 0 1 0 0 ω)) = 0 := by
    have hs : {v : ℝ | 0 < v ∧ ∫⁻ ω, ENNReal.ofReal
          (Real.exp (bigger (limF r 0 1 0 0 ω, limG r 0 1 0 0 ω) / v)) ∂r.P ≤ 2} = Set.Ioi 0 := by
      ext v
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      have : (fun ω => ENNReal.ofReal
            (Real.exp (bigger (limF r 0 1 0 0 ω, limG r 0 1 0 0 ω) / v))) =ᵐ[r.P] fun _ => 1 := by
        filter_upwards [hz] with ω h
        rw [h]
        simp
      rw [lintegral_congr_ae this]
      simp
    rw [normExp, hs, csInf_Ioi]
  have h1L : normExp r.P (fun ω => bigger (limF r 0 1 0 0 ω, limG r 0 1 0 0 ω)) = κ :=
    hone lam b B κ q S hS φ hφ r
  exact hκ.ne (hn.symm.trans h1L)

end ArwHyper

#print axioms ArwHyper.L11c_holds
