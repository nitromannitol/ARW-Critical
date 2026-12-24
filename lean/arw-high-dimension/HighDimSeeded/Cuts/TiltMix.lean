/-
Second cut of `TiltMixStmt` (steps 6-7 of Lemma P: rows of the tilted chain sum to `1`, and `h`
steps forget the start up to `O(1/D)`).

Three pieces:
* `OLumpStmt` (common part, `HighDimSeeded.Cuts.Oriented`): the lumped oriented mean offspring is `matAt`;
* `OCollideStmt`: one generation of the oriented exploration differs by `O(1/D)` from the free one,
  in which no site is met twice;
* `OFreeStmt`: `h` generations of the free exploration forget the state except for its width.

The assembly `tiltMix_of_cut` proves `TiltMixStmt` from the three.

Compiled as the module `HighDimSeeded.Cuts.TiltMix`.
-/
import HighDimSeeded.Cuts.Oriented

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal Matrix

namespace ArwHighDim.Seeded

/-! ## The free model -/

/-- Process a vertex as if its site had never been met. -/
def oFreeAdd {d : ℕ} (F : OForest d) (k : ℕ) (c : (Fin d × Bool) × Bool × Bool) : OForest d :=
  Function.update F k (some (c.1, c.2.2, c.2.1, true, !(c.2.1 && !c.2.2), c.2.2 && !c.2.1))

open scoped Classical in
/-- Mean offspring in the free model. -/
noncomputable def oFreeMat (d h : ℕ) (lam r : ℝ) : Matrix (OState d h) (OState d h) ℝ := fun t t' =>
  gExplore oFreeAdd lam r (fun F => ∑ w : Fin 2,
      if (F (w.val + 1)).isSome = true ∧ (fun j => F (subIx w.val j.val)) = t' then 1 else 0)
    (List.range' (2 ^ h - 1) (2 ^ h)) (oForest t)


/-! ## The pieces -/

/-- One generation: the two explorations differ only if some new vertex lands on a used site,
which has probability `O(1/D)`, from every state. -/
def OCollideStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h → ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : ℕ, 1 ≤ d → ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ (g : OState d h → ℝ) (B : ℝ), (∀ t, |g t| ≤ B) →
      ∀ t, |(oMat d h lam r).mulVec g t - (oFreeMat d h lam r).mulVec g t| ≤ C * B / d

/-- `h` generations of the free exploration: every vertex of the state reached is new, so its law
`ν` does not depend on the start, and there is one such state for each pending jump. -/
def OFreeStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h → ∀ d : ℕ, 1 ≤ d → ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ∃ ν : OState d h → ℝ, (∀ t, 0 ≤ ν t) ∧
      ∀ t : OState d h, IsState (oCanon t) → ∀ f : OState d h → ℝ,
        (oFreeMat d h lam r ^ h).mulVec f t = oW t * ∑ t', ν t' * f t'

open scoped Classical in
lemma oFreeMat_mulVec {d h : ℕ} (lam r : ℝ) (g : OState d h → ℝ) (t : OState d h) :
    (oFreeMat d h lam r).mulVec g t
      = gExplore oFreeAdd lam r (oKids g) (List.range' (2 ^ h - 1) (2 ^ h)) (oForest t) := by
  have e : (oKids g : OForest d → ℝ) = fun F => ∑ t' : OState d h, (∑ w : Fin 2,
      if (F (w.val + 1)).isSome = true ∧ (fun j => F (subIx w.val j.val)) = t' then (1 : ℝ)
      else 0) * g t' := funext (oKids_eq_sum g)
  rw [e, gExplore_sum]
  rfl

/-! ## Assembly -/

theorem tiltMix_of_cut (hL : OLumpStmt) (hC : OCollideStmt) (hF : OFreeStmt) : TiltMixStmt := by
  intro _ _ lam hlam h hh
  obtain ⟨C, hC0, hcol⟩ := hC lam hlam h hh
  set Bv : ℝ := 2 ^ (h + 2) with hBv
  set E : ℝ := h * 2 ^ h * C with hE
  set K : ℝ := 8 * Bv * E with hK
  have hBv0 : 0 < Bv := by positivity
  have hE0 : 0 ≤ E := by positivity
  have hK0 : 0 ≤ K := by positivity
  set ρ : ℝ := min (sOf lam) (1 - sOf lam) with hρ
  have hρ0 : 0 < ρ := lt_min (sOf_pos' hlam) (by linarith [sOf_lt_one' hlam])
  refine ⟨4 * K + 1, ρ, max (2 ^ (h + 1)) (⌈8 * E * Bv⌉₊ + 1), by positivity, hρ0, ?_⟩
  intro d hd r hr γ V hP
  have hdL : 2 ^ (h + 1) ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 1 ≤ d := le_trans Nat.one_le_two_pow hdL
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdE : 8 * E * Bv < d := by
    have h1 : ⌈8 * E * Bv⌉₊ + 1 ≤ d := le_trans (le_max_right _ _) hd
    have h2 : ((⌈8 * E * Bv⌉₊ : ℝ)) + 1 ≤ d := by exact_mod_cast h1
    linarith [Nat.le_ceil (8 * E * Bv)]
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 hr
    have h2 : ρ ≤ sOf lam := min_le_left _ _
    have h3 : ρ ≤ 1 - sOf lam := min_le_right _ _
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨hγ, heig, hVW, hγi⟩ := hP
  obtain ⟨hlump, hclosed, t₀, ht₀, hW₀⟩ := hL lam hlam h hh d hdL r
  obtain ⟨ν, hν0, hfree⟩ := hF lam hlam h hh d hd1 r hr01
  -- the weights of the oriented states
  have hoV : ∀ t : OState d h, ∀ ht : IsState (oCanon t), oV V t = V ⟨_, ht⟩ := fun t ht => by
    unfold oV; rw [dite_eq_left ht]
  have hoV0 : ∀ t : OState d h, 0 ≤ oV V t := by
    intro t
    unfold oV
    split
    · rename_i ht
      have h1 := (hVW ⟨_, ht⟩).1
      rw [stateWidth_oCanon t ht] at h1
      have : (0 : ℝ) ≤ oW t := by unfold oW; positivity
      linarith
    · exact le_rfl
  have hoVle : ∀ t : OState d h, oV V t ≤ Bv := by
    intro t
    unfold oV
    split
    · rename_i ht
      have h1 := (hVW ⟨_, ht⟩).2
      have h2 := stateWidth_le (⟨_, ht⟩ : State h)
      have h3 : Bv = 2 * 2 ^ (h + 1) := by rw [hBv, pow_succ]; ring
      linarith
    · exact hBv0.le
  -- a state with a pending jump
  have hW1 : ∀ t : OState d h, 0 < oW t → 1 ≤ oW t := by
    intro t ht
    unfold oW at ht ⊢
    exact_mod_cast (show 0 < _ by exact_mod_cast ht)
  have hVhalf : ∀ t : OState d h, IsState (oCanon t) → 0 < oW t → 1 / 2 ≤ oV V t := by
    intro t ht hw
    have h1 := (hVW ⟨_, ht⟩).1
    rw [stateWidth_oCanon t ht] at h1
    rw [hoV t ht]
    linarith [hW1 t hw]
  have hTSstate : ∀ s : TS (d := d) V, IsState (oCanon s.1) := by
    intro s
    by_contra hc
    have := s.2
    unfold oV at this
    rw [dite_eq_right hc] at this
    exact lt_irrefl _ this
  have hTSW : ∀ s : TS (d := d) V, 0 < oW s.1 := by
    intro s
    have ht := hTSstate s
    have h1 := s.2
    rw [hoV _ ht] at h1
    have h2 := (hVW ⟨_, ht⟩).2
    rw [stateWidth_oCanon _ ht] at h2
    linarith
  have hne : Nonempty (TS (d := d) V) :=
    ⟨⟨t₀, lt_of_lt_of_le (by norm_num) (hVhalf t₀ ht₀ hW₀)⟩⟩
  have htilt0 : ∀ s t : TS (d := d) V, 0 ≤ tiltMat d h lam r γ V s t := fun s t =>
    div_nonneg (mul_nonneg (oMat_nonneg hlam hd1 hr01 _ _) (hoV0 _))
      (mul_nonneg hγ.le (hoV0 _))
  -- the eigen-equation
  have heigO : ∀ t : OState d h, IsState (oCanon t) →
      (oMat d h lam r).mulVec (oV V) t = γ * oV V t := by
    intro t ht
    rw [hlump V t ht, heig, hoV t ht]
    rfl
  -- sums over states: only children which are states count
  have hcongr : ∀ (x y : OState d h → ℝ) (t : OState d h), IsState (oCanon t) →
      (∀ t', IsState (oCanon t') → x t' = y t') →
      (oMat d h lam r).mulVec x t = (oMat d h lam r).mulVec y t := by
    intro x y t ht hxy
    refine Finset.sum_congr rfl fun t' _ => ?_
    by_cases h0 : oMat d h lam r t t' = 0
    · simp [h0]
    · simp only [hxy t' (hclosed t t' ht h0)]
  have hsub : ∀ (s : TS (d := d) V) (y : OState d h → ℝ) (z : TS (d := d) V → ℝ),
      (∀ t' : TS (d := d) V, y t'.1 = oV V t'.1 * z t') →
      (∀ t' : OState d h, ¬ 0 < oV V t' → y t' = 0) →
      (oMat d h lam r).mulVec y s.1 = γ * oV V s.1 * (tiltMat d h lam r γ V).mulVec z s := by
    intro s y z h1 h2
    have hs : γ * oV V s.1 ≠ 0 := mul_ne_zero hγ.ne' s.2.ne'
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    symm
    refine Fintype.sum_of_injective (fun t' : TS (d := d) V => t'.1) Subtype.val_injective
      _ _ (fun t' ht' => ?_) (fun t' => ?_)
    · have : ¬ 0 < oV V t' := fun hp => ht' ⟨⟨t', hp⟩, rfl⟩
      rw [h2 t' this, mul_zero]
    · rw [h1 t']
      unfold tiltMat
      rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hs]
      ring
  have hrow : ∀ s : TS (d := d) V, ∑ t, tiltMat d h lam r γ V s t = 1 := by
    intro s
    have h1 := hsub s (oV V) (fun _ => 1) (fun t' => (mul_one _).symm)
      (fun t' ht' => le_antisymm (not_lt.1 ht') (hoV0 t'))
    rw [heigO _ (hTSstate s)] at h1
    have h2 : (tiltMat d h lam r γ V).mulVec (fun _ => 1) s = ∑ t, tiltMat d h lam r γ V s t := by
      simp [Matrix.mulVec, dotProduct]
    have hs : γ * oV V s.1 ≠ 0 := mul_ne_zero hγ.ne' s.2.ne'
    rw [h2] at h1
    exact mul_left_cancel₀ hs (by rw [mul_one]; exact h1.symm)
  refine ⟨hne, htilt0, hrow, fun φ => ?_⟩
  -- centring
  set c : ℝ := ⨅ s, φ s with hc
  set M : ℝ := osc φ with hM
  set φ' : TS (d := d) V → ℝ := fun s => φ s - c with hφ'
  have hφ'0 : ∀ s, 0 ≤ φ' s := fun s => by
    have : c ≤ φ s := ciInf_le (Set.finite_range φ).bddBelow s
    simp only [hφ']; linarith
  have hφ'M : ∀ s, φ' s ≤ M := fun s => by
    have : φ s ≤ ⨆ s, φ s := le_ciSup (Set.finite_range φ).bddAbove s
    simp only [hφ', hM, osc, ← hc]; linarith
  have hM0 : 0 ≤ M := by
    obtain ⟨s⟩ := hne
    exact le_trans (hφ'0 s) (hφ'M s)
  set g : OState d h → ℝ := fun t =>
    if ht : 0 < oV V t then oV V t * φ' ⟨t, ht⟩ else 0 with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t => by
    simp only [hg]; split
    · exact mul_nonneg (hoV0 _) (hφ'0 _)
    · exact le_rfl
  have hgV : ∀ t, g t ≤ M * oV V t := fun t => by
    simp only [hg]; split
    · rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hφ'M _) (hoV0 _)
    · exact mul_nonneg hM0 (hoV0 _)
  -- powers
  have hpowV : ∀ (k : ℕ) (t : OState d h), IsState (oCanon t) →
      (oMat d h lam r ^ k).mulVec (oV V) t = γ ^ k * oV V t := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
        intro t ht
        rw [pow_succ', ← Matrix.mulVec_mulVec,
          hcongr _ (γ ^ k • oV V) t ht (fun t' ht' => by simp [ih t' ht']),
          Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul, heigO t ht]
        ring
  have hpowbd : ∀ (k : ℕ) (t : OState d h), IsState (oCanon t) →
      0 ≤ (oMat d h lam r ^ k).mulVec g t ∧
      (oMat d h lam r ^ k).mulVec g t ≤ M * (γ ^ k * oV V t) := by
    intro k t ht
    have hpos : ∀ (k : ℕ) (a b : OState d h), 0 ≤ (oMat d h lam r ^ k) a b := by
      intro k
      induction k with
      | zero =>
          intro a b
          rw [pow_zero, Matrix.one_apply]
          split <;> norm_num
      | succ k ih =>
          intro a b
          rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun x _ => mul_nonneg (ih _ _) (oMat_nonneg hlam hd1 hr01 _ _)
    refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (hpos _ _ _) (hg0 _), ?_⟩
    rw [← hpowV k t ht]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hgV x) (hpos _ _ _)
  have hchain : ∀ (k : ℕ) (s : TS (d := d) V),
      (oMat d h lam r ^ k).mulVec g s.1
        = γ ^ k * oV V s.1 * (tiltMat d h lam r γ V ^ k).mulVec φ' s := by
    intro k
    induction k with
    | zero =>
        intro s
        simp only [pow_zero, Matrix.one_mulVec, one_mul, hg, dite_eq_left s.2]
    | succ k ih =>
        intro s
        set y : OState d h → ℝ := fun t =>
          if 0 < oV V t then (oMat d h lam r ^ k).mulVec g t else 0 with hy
        have h1 : (oMat d h lam r).mulVec ((oMat d h lam r ^ k).mulVec g) s.1
            = (oMat d h lam r).mulVec y s.1 := by
          refine hcongr _ _ _ (hTSstate s) fun t' ht' => ?_
          simp only [hy]
          split
          · rfl
          · rename_i h0
            have h00 : oV V t' = 0 := le_antisymm (not_lt.1 h0) (hoV0 t')
            have h2 := hpowbd k t' ht'
            rw [h00, mul_zero, mul_zero] at h2
            exact le_antisymm h2.2 h2.1
        have h2 := hsub s y (fun t' => γ ^ k * (tiltMat d h lam r γ V ^ k).mulVec φ' t')
          (fun t' => by simp only [hy, ite_eq_left t'.2, ih t']; ring)
          (fun t' ht' => by simp only [hy, ite_eq_right ht'])
        rw [pow_succ', ← Matrix.mulVec_mulVec, h1, h2, pow_succ' (tiltMat d h lam r γ V),
          ← Matrix.mulVec_mulVec]
        have e : (fun t' => γ ^ k * (tiltMat d h lam r γ V ^ k).mulVec φ' t')
            = γ ^ k • (tiltMat d h lam r γ V ^ k).mulVec φ' := rfl
        rw [e, Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
  -- comparison with the free exploration
  have hfreeB : ∀ (x : OState d h → ℝ) (B : ℝ), (∀ t, |x t| ≤ B) → ∀ (k : ℕ) (t : OState d h),
      |(oFreeMat d h lam r ^ k).mulVec x t| ≤ 2 ^ k * B := by
    intro x B hx k
    induction k with
    | zero => intro t; simpa using hx t
    | succ k ih =>
        intro t
        rw [pow_succ', ← Matrix.mulVec_mulVec, oFreeMat_mulVec]
        refine le_trans (abs_gExplore_kids_le hlam hd1 hr01 ih _ _) (le_of_eq ?_)
        ring
  have hdiff : ∀ (x : OState d h → ℝ) (B : ℝ), (∀ t, |x t| ≤ B) → ∀ (k : ℕ) (t : OState d h),
      |(oMat d h lam r ^ k).mulVec x t - (oFreeMat d h lam r ^ k).mulVec x t|
        ≤ k * 2 ^ k * (C * B / d) := by
    intro x B hx k
    have hB : 0 ≤ B := le_trans (abs_nonneg _) (hx fun _ => none)
    induction k with
    | zero => intro t; simp
    | succ k ih =>
        intro t
        set a := (oMat d h lam r ^ k).mulVec x with ha
        set b := (oFreeMat d h lam r ^ k).mulVec x with hb
        have h1 : |(oMat d h lam r).mulVec a t - (oMat d h lam r).mulVec b t|
            ≤ 2 * (k * 2 ^ k * (C * B / d)) := by
          have e : (oMat d h lam r).mulVec a t - (oMat d h lam r).mulVec b t
              = (oMat d h lam r).mulVec (a - b) t := by
            rw [Matrix.mulVec_sub]; rfl
          rw [e, oMat_mulVec]
          exact abs_gExplore_kids_le hlam hd1 hr01 (fun t' => ih t') _ _
        have h2 : |(oMat d h lam r).mulVec b t - (oFreeMat d h lam r).mulVec b t|
            ≤ C * (2 ^ k * B) / d :=
          hcol d hd1 r hr01 b (2 ^ k * B) (fun t' => hfreeB x B hx k t') t
        rw [pow_succ' (oMat d h lam r), pow_succ' (oFreeMat d h lam r), ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, ← ha, ← hb]
        refine le_trans (abs_sub_le _ ((oMat d h lam r).mulVec b t) _)
          (le_trans (add_le_add h1 h2) ?_)
        have hq : 0 ≤ 2 ^ k * (C * B / d) := by positivity
        have e1 : C * (2 ^ k * B) / d = 2 ^ k * (C * B / d) := by ring
        have e2 : ((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1) * (C * B / d)
            = 2 * (k * 2 ^ k * (C * B / d)) + 2 * (2 ^ k * (C * B / d)) := by
          push_cast; ring
        rw [e1, e2]
        linarith
  -- the two sums against `ν`
  set P : ℝ := ∑ t', ν t' * g t' with hPdef
  set Q : ℝ := ∑ t', ν t' * oV V t' with hQdef
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun t _ => mul_nonneg (hν0 _) (hg0 _)
  have hPQ : P ≤ M * Q := by
    rw [hQdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hgV t) (hν0 _)
  have hgB : ∀ t, |g t| ≤ M * Bv := fun t => by
    rw [abs_of_nonneg (hg0 t)]
    exact le_trans (hgV t) (mul_le_mul_of_nonneg_left (hoVle t) hM0)
  have hVB : ∀ t, |oV V t| ≤ Bv := fun t => by
    rw [abs_of_nonneg (hoV0 t)]; exact hoVle t
  have hEd : ∀ B : ℝ, (h : ℝ) * 2 ^ h * (C * B / d) = E * B / d := fun B => by
    rw [hE]; ring
  have hsmall : E * Bv / d < 1 / 8 := by
    rw [div_lt_iff₀ hdR]; linarith
  have hmain : ∀ s : TS (d := d) V,
      |(tiltMat d h lam r γ V ^ h).mulVec φ' s - P / Q| ≤ K * M / d := by
    intro s
    have hsS := hTSstate s
    set z := (tiltMat d h lam r γ V ^ h).mulVec φ' s with hz
    have hγh : 1 / 2 ≤ γ ^ h := (hγi h (by omega)).1
    have hVs := hVhalf s.1 hsS (hTSW s)
    set b : ℝ := γ ^ h * oV V s.1 with hb
    have hb4 : 1 / 4 ≤ b := by
      have := mul_le_mul hγh hVs (by norm_num) (le_trans (by norm_num) hγh)
      rw [hb]; linarith
    have hbpos : 0 < b := by linarith
    have h1 := hdiff g (M * Bv) hgB h s.1
    have h2 := hdiff (oV V) Bv hVB h s.1
    rw [hchain h s, ← hz, ← hb, hfree s.1 hsS, hEd, ← hPdef] at h1
    rw [hpowV h s.1 hsS, ← hb, hfree s.1 hsS, hEd, ← hQdef] at h2
    have h2' := abs_le.1 h2
    have hQpos : 0 < Q := by
      by_contra hQ
      have : oW s.1 * Q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hTSW s).le (not_lt.1 hQ)
      linarith [h2'.2]
    set q : ℝ := P / Q with hq
    have hq0 : 0 ≤ q := div_nonneg hP0 hQpos.le
    have hqM : q ≤ M := by rw [hq, div_le_iff₀ hQpos]; exact hPQ
    have hPq : P = q * Q := by rw [hq]; field_simp
    have h3 : |b * (z - q)| ≤ E * (M * Bv) / d + M * (E * Bv / d) := by
      have e : b * (z - q) = (b * z - oW s.1 * P) - q * (b - oW s.1 * Q) := by
        rw [hPq]; ring
      rw [e]
      refine le_trans (abs_sub _ _) (add_le_add h1 ?_)
      rw [abs_mul, abs_of_nonneg hq0]
      exact mul_le_mul hqM h2 (abs_nonneg _) hM0
    rw [abs_mul, abs_of_pos hbpos] at h3
    have h4 : 1 / 4 * |z - q| ≤ b * |z - q| := mul_le_mul_of_nonneg_right hb4 (abs_nonneg _)
    have e : K * M / d = 4 * (E * (M * Bv) / d + M * (E * Bv / d)) := by
      rw [hK]; ring
    rw [e]
    linarith
  -- conclusion
  have hshift : ∀ s, (tiltMat d h lam r γ V ^ h).mulVec φ s
      = (tiltMat d h lam r γ V ^ h).mulVec φ' s + c := by
    have hconst : ∀ k, (tiltMat d h lam r γ V ^ k).mulVec (fun _ => c) = fun _ => c := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
          funext s
          simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hrow s, one_mul]
    intro s
    have e : φ = φ' + fun _ => c := by
      funext s; simp [hφ']
    conv_lhs => rw [e, Matrix.mulVec_add, hconst]
    rfl
  have hsup : (⨆ s, (tiltMat d h lam r γ V ^ h).mulVec φ s) ≤ P / Q + K * M / d + c := by
    refine ciSup_le fun s => ?_
    rw [hshift s]
    have := (abs_le.1 (hmain s)).2
    linarith
  have hinf : P / Q - K * M / d + c ≤ ⨅ s, (tiltMat d h lam r γ V ^ h).mulVec φ s := by
    refine le_ciInf fun s => ?_
    rw [hshift s]
    have := (abs_le.1 (hmain s)).1
    linarith
  show (⨆ s, (tiltMat d h lam r γ V ^ h).mulVec φ s)
      - (⨅ s, (tiltMat d h lam r γ V ^ h).mulVec φ s) ≤ _
  refine le_trans (sub_le_sub hsup hinf) ?_
  have e : (4 * K + 1) / (2 * d) * M = 2 * (K * M / d) + M / (2 * d) := by
    field_simp
    ring
  have : 0 ≤ M / (2 * d) := by positivity
  rw [e]
  linarith

end ArwHighDim.Seeded
