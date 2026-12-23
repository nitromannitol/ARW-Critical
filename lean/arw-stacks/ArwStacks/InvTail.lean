/-
Part 2 of `le:inverse`: the sum of mean zero variables along a bounded adapted exploration.

Only the first `M` letters at each site are read, so everything is a finite sum over these
letters.  `exp (θ S - θ² Q)` has mean at most one, by induction on the steps of the exploration.
-/
import ArwStacks.InvMean

open MeasureTheory
open scoped ENNReal Classical

namespace ArwStacks

universe u v

namespace InvT

open ArwStacks.Inv

variable {W : Type u} [Fintype W] [DecidableEq W] {L : W → Type v}
  [∀ i, Fintype (L i)] [∀ i, MeasurableSpace (L i)] [∀ i, MeasurableSingletonClass (L i)]

/-! ### The supermartingale -/

lemma mean_le_one [∀ i, Nonempty (L i)] (net : Net W L) {s : Rule L} (had : Adapted s) {M : ℕ}
    (hrun : ∀ f n i, run s f n i ≤ M) (X : ∀ i, L i → ℝ) (σ : W → ℝ) (θ : ℝ)
    (hmgf : ∀ i, ∑ a, (net.p i a).toReal * Real.exp (θ * X i a - θ ^ 2 * σ i) ≤ 1) (n : ℕ) :
    ∑ a : Cfg L M, wt net a * Real.exp (θ * tot X (fill M a) (run s (fill M a) n)
      - θ ^ 2 * ∑ i, (run s (fill M a) n i : ℝ) * σ i) ≤ 1 := by
  induction n with
  | zero =>
    have h0 : ∀ a : Cfg L M, tot X (fill M a) (run s (fill M a) 0) = 0 := fun a => by
      simp [tot, run]
    simp only [h0]
    simp [run, sum_wt]
  | succ n ih =>
    refine le_trans ?_ ih
    let R : Cfg L M → W → ℕ := fun a => run s (fill M a) n
    let Z : Cfg L M → ℝ := fun a =>
      Real.exp (θ * tot X (fill M a) (R a) - θ ^ 2 * ∑ i, (R a i : ℝ) * σ i)
    let sel : Cfg L M → Option (W × Fin M) := fun a =>
      (s (fill M a) (R a)).bind fun i =>
        if h : R a i < M then some (i, ⟨R a i, h⟩) else none
    let H : Option (W × Fin M) → Cfg L M → ℝ := fun o a =>
      o.elim 1 fun c => Real.exp (θ * X c.1 (a c) - θ ^ 2 * σ c.1)
    have hstep : ∀ a, Real.exp (θ * tot X (fill M a) (run s (fill M a) (n + 1))
        - θ ^ 2 * ∑ i, (run s (fill M a) (n + 1) i : ℝ) * σ i) = Z a * H (sel a) a := by
      intro a
      cases hs : s (fill M a) (R a) with
      | none =>
        have e : run s (fill M a) (n + 1) = R a := by
          change (s (fill M a) (R a)).elim (R a) _ = R a
          rw [hs]
          rfl
        have e' : sel a = none := by
          change (s (fill M a) (R a)).bind _ = none
          rw [hs]
          rfl
        rw [e, e']
        exact (mul_one _).symm
      | some i =>
        have e : run s (fill M a) (n + 1) = Function.update (R a) i (R a i + 1) := by
          change (s (fill M a) (R a)).elim (R a) _ = _
          rw [hs]
          rfl
        have hlt : R a i < M := by
          have := hrun (fill M a) (n + 1) i
          rw [e, Function.update_self] at this
          omega
        have e' : sel a = some (i, ⟨R a i, hlt⟩) := by
          change (s (fill M a) (R a)).bind _ = _
          rw [hs]
          exact dite_eq_left hlt
        have hl : fill M a i (R a i) = a (i, ⟨R a i, hlt⟩) := dite_eq_left hlt
        rw [e, e', tot_update, weighted_update, hl]
        change _ = Z a * Real.exp _
        simp only [Z]
        rw [← Real.exp_add]
        congr 1
        ring
    have hinv : ∀ (c : W × Fin M) (a : Cfg L M) (b : L c.1), sel a = some c →
        sel (Function.update a c b) = some c ∧ Z (Function.update a c b) = Z a := by
      intro c a b hc
      obtain ⟨i, hs, h2⟩ := Option.bind_eq_some_iff.1 hc
      have hlt : R a i < M := by
        by_contra hn
        rw [dite_eq_right hn] at h2
        exact Option.some_ne_none c h2.symm
      rw [dite_eq_left hlt] at h2
      have hagree : ∀ j k, k < R a j → fill M a j k = fill M (Function.update a c b) j k := by
        intro j k hk
        unfold fill
        split
        · rename_i hkM
          rw [Function.update_of_ne]
          intro he
          rw [← Option.some.inj h2] at he
          obtain ⟨rfl, h3⟩ := Prod.mk.inj he
          have := Fin.mk.inj h3
          omega
        · rfl
      have hR : R (Function.update a c b) = R a := run_congr had hagree
      have hs' : s (fill M (Function.update a c b)) (R a) = some i := by
        rw [← hs]
        exact (had _ _ _ hagree).symm
      constructor
      · change (s (fill M (Function.update a c b)) (R (Function.update a c b))).bind _ = some c
        rw [hR, hs']
        change (if h : R a i < M then some (i, ⟨R a i, h⟩) else none) = some c
        rw [dite_eq_left hlt]
        exact h2
      · simp only [Z, hR, tot_congr X hagree]
    rw [Finset.sum_congr rfl fun a _ => by rw [hstep a],
      ← Finset.sum_fiberwise Finset.univ sel fun a => wt net a * (Z a * H (sel a) a),
      ← Finset.sum_fiberwise Finset.univ sel fun a => wt net a * Z a]
    refine Finset.sum_le_sum fun o _ => ?_
    have ho : ∀ a ∈ Finset.univ.filter fun a => sel a = o,
        wt net a * (Z a * H (sel a) a) = wt net a * (Z a * H o a) := fun a ha => by
      rw [(Finset.mem_filter.1 ha).2]
    rw [Finset.sum_congr rfl ho]
    cases o with
    | none => simp [H]
    | some c =>
      let G : Cfg L M → ℝ := fun a => if sel a = some c then Z a else 0
      have hG : ∀ a b, G (Function.update a c b) = G a := by
        intro a b
        by_cases hc : sel a = some c
        · obtain ⟨h1, h2⟩ := hinv c a b hc
          simp only [G, ite_eq_left h1, ite_eq_left hc, h2]
        · have hc' : sel (Function.update a c b) ≠ some c := by
            intro h1
            have := (hinv c _ (a c) h1).1
            rw [Function.update_idem, Function.update_eq_self] at this
            exact hc this
          simp only [G, ite_eq_right hc, ite_eq_right hc']
      have hGs : ∀ F : Cfg L M → ℝ,
          ∑ a ∈ Finset.univ.filter (fun a => sel a = some c), wt net a * (Z a * F a)
            = ∑ a, wt net a * G a * F a := by
        intro F
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hc : sel a = some c
        · simp only [G, ite_eq_left hc, mul_assoc]
        · simp only [G, ite_eq_right hc, mul_zero, zero_mul]
      have h1 := hGs fun _ => 1
      simp only [mul_one] at h1
      rw [hGs, h1]
      change ∑ a, wt net a * G a * Real.exp (θ * X c.1 (a c) - θ ^ 2 * σ c.1) ≤ _
      rw [average net c G hG fun b => Real.exp (θ * X c.1 b - θ ^ 2 * σ c.1)]
      refine mul_le_of_le_one_right (Finset.sum_nonneg fun a _ => ?_) (hmgf c.1)
      refine mul_nonneg (wt_nonneg net a) ?_
      simp only [G]
      split
      · exact (Real.exp_pos _).le
      · exact le_rfl

/-- The choice of the parameter. -/
lemma exponent {g B v : ℝ} (hg : 1 ≤ g) (hv : 1 ≤ v) (hB : 1 ≤ B) :
    ∃ θ : ℝ, 0 < θ ∧ θ * g ≤ 1 ∧
      v ≤ θ * (7 * (Real.sqrt (B * g * v) + g * v)) - θ ^ 2 * (10 * B * g) := by
  have hg0 : 0 < g := by linarith
  have hv0 : 0 < v := by linarith
  have hB0 : 0 < B := by linarith
  set V := 10 * B * g with hV
  have hV0 : 0 < V := by positivity
  set θ := min (1 / g) (Real.sqrt (v / V)) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
  have h1 : θ * g ≤ 1 := (le_div_iff₀ hg0).1 (min_le_left _ _)
  have h2 : θ ^ 2 * V ≤ v := by
    have h3 : θ ^ 2 ≤ v / V := by
      calc θ ^ 2 ≤ Real.sqrt (v / V) ^ 2 := pow_le_pow_left₀ hθ0.le (min_le_right _ _) 2
        _ = v / V := Real.sq_sqrt (by positivity)
    exact (le_div_iff₀ hV0).1 h3
  have h4 : 2 * v ≤ θ * (7 * (Real.sqrt (B * g * v) + g * v)) := by
    have hs := Real.sqrt_nonneg (B * g * v)
    rcases le_total (1 / g) (Real.sqrt (v / V)) with h | h
    · rw [hθ, min_eq_left h, one_div_mul_eq_div, le_div_iff₀ hg0]
      nlinarith [mul_nonneg hg0.le hv0.le]
    · rw [hθ, min_eq_right h]
      have h5 : Real.sqrt (v / V) * Real.sqrt (v * V) = v := by
        rw [← Real.sqrt_mul (by positivity), show v / V * (v * V) = v ^ 2 by
          field_simp, Real.sqrt_sq hv0.le]
      have h6 : Real.sqrt (v * V) ≤ 7 / 2 * Real.sqrt (B * g * v) := by
        have h7 : v * V ≤ (7 / 2) ^ 2 * (B * g * v) := by
          have : 0 ≤ B * g * v := by positivity
          rw [hV]
          nlinarith
        refine (Real.sqrt_le_sqrt h7).trans_eq ?_
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      calc 2 * v = Real.sqrt (v / V) * (2 * Real.sqrt (v * V)) := by
            rw [mul_left_comm, h5]
        _ ≤ Real.sqrt (v / V) * (7 * (Real.sqrt (B * g * v) + g * v)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            nlinarith [mul_nonneg hg0.le hv0.le]
  exact ⟨θ, hθ0, h1, by linarith⟩

end InvT

open InvT ArwStacks.Inv in
theorem InvTail_holds : InvTail.{u, v} := by
  intro W _ _ L _ _ _ net s had M N hrun X g B v hg hv hB hM hmean hXg hvar
  have : ∀ i, Nonempty (L i) := fun i => ⟨(net.p i).support_nonempty.choose⟩
  set t := 7 * (Real.sqrt (B * g * v) + g * v) with ht
  obtain ⟨θ, hθ0, hθg, hexp⟩ := exponent hg hv hB
  rw [← ht] at hexp
  -- one side, for `Y = X` and `Y = -X`
  have side : ∀ Y : ∀ i, L i → ℝ, (∀ i, ∑ a, (net.p i a).toReal * Y i a = 0) →
      (∀ i a, |Y i a| ≤ g) → ∑ i, ∑ a, (net.p i a).toReal * Y i a ^ 2 ≤ 2 * g →
      ∑ a ∈ Finset.univ.filter (fun a : Cfg L M =>
          t ≤ tot Y (fill M a) (run s (fill M a) N)), wt net a ≤ Real.exp (-v) := by
    intro Y hY0 hYg hYv
    set σ : W → ℝ := fun i => ∑ a, (net.p i a).toReal * Y i a ^ 2 with hσ
    have hσ0 : ∀ i, 0 ≤ σ i := fun i =>
      Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have h1 := mean_le_one net had hrun Y σ θ (fun i => mgf_le net i (Y i) θ (hY0 i) fun a => by
      rw [abs_mul, abs_of_pos hθ0]
      exact (mul_le_mul_of_nonneg_left (hYg i a) hθ0.le).trans hθg) N
    have h2 : ∀ a ∈ Finset.univ.filter (fun a : Cfg L M =>
          t ≤ tot Y (fill M a) (run s (fill M a) N)),
        wt net a * Real.exp v ≤ wt net a * Real.exp (θ * tot Y (fill M a) (run s (fill M a) N)
          - θ ^ 2 * ∑ i, (run s (fill M a) N i : ℝ) * σ i) := by
      intro a ha
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hexp.trans ?_)) (wt_nonneg net a)
      have h3 : ∑ i, (run s (fill M a) N i : ℝ) * σ i ≤ 10 * B * g := by
        calc ∑ i, (run s (fill M a) N i : ℝ) * σ i
            ≤ ∑ i, (M : ℝ) * σ i := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast hrun _ _ _) (hσ0 i)
          _ = M * ∑ i, σ i := (Finset.mul_sum _ _ _).symm
          _ ≤ (5 * B) * (2 * g) :=
              mul_le_mul hM hYv (Finset.sum_nonneg fun i _ => hσ0 i) (by linarith)
          _ = 10 * B * g := by ring
      exact sub_le_sub (mul_le_mul_of_nonneg_left (Finset.mem_filter.1 ha).2 hθ0.le)
        (mul_le_mul_of_nonneg_left h3 (sq_nonneg θ))
    have h4 := (Finset.sum_le_sum h2).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun a _ _ =>
        mul_nonneg (wt_nonneg net a) (Real.exp_pos _).le).trans h1)
    rw [← Finset.sum_mul] at h4
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos v)]
    exact h4
  have hneg : ∀ (f : Fut L) (r : W → ℕ), tot (fun i a => -X i a) f r = -tot X f r := by
    intro f r
    simp [tot, Finset.sum_neg_distrib]
  set Ep := Finset.univ.filter (fun a : Cfg L M => t ≤ tot X (fill M a) (run s (fill M a) N))
  set Em := Finset.univ.filter (fun a : Cfg L M =>
    t ≤ tot (fun i a => -X i a) (fill M a) (run s (fill M a) N))
  have hp : ∑ a ∈ Ep, wt net a ≤ Real.exp (-v) := side X hmean hXg hvar
  have hm : ∑ a ∈ Em, wt net a ≤ Real.exp (-v) :=
    side (fun i a => -X i a) (fun i => by simp [hmean i]) (fun i a => by simpa using hXg i a)
      (by simpa using hvar)
  have hsub : {f : Fut L | t < |tot X f (run s f N)|}
      ⊆ proj M ⁻¹' (Ep : Set (Cfg L M)) ∪ proj M ⁻¹' (Em : Set (Cfg L M)) := by
    intro f hf
    have hagree : ∀ i k, k < run s f N i → f i k = fill M (proj M f) i k := fun i k hk =>
      (show fill M (proj M f) i k = f i k from
        dite_eq_left (lt_of_lt_of_le hk (hrun f N i))).symm
    have hR : run s (fill M (proj M f)) N = run s f N := run_congr had hagree
    have hS : tot X (fill M (proj M f)) (run s (fill M (proj M f)) N) = tot X f (run s f N) := by
      rw [hR]
      exact (tot_congr X hagree).symm
    rcases lt_abs.1 (show t < |tot X f (run s f N)| from hf) with h | h
    · left
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hS]
      exact h.le
    · right
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hneg, hS]
      exact h.le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [futLaw_cfg, futLaw_cfg, two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add (ENNReal.ofReal_le_ofReal hp) (ENNReal.ofReal_le_ofReal hm)

end ArwStacks
