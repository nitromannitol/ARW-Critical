/-
The gluing inequality of the limit.

For fixed inputs the event "strict slack at every interface, and the conclusion fails by a margin"
is open in the joint values of the responses. In the discrete system the inputs at the interfaces
can be moved by a few response units so that the concatenation of the pieces is a supersolution;
the moved inputs change the normalized responses by `o_P(1)`. Hence the discrete probability of the
open event tends to zero, and so the limit does not charge it. Rational inputs come first; real
inputs are reached from strictly below.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import PairedD1.LimitFamily.Basics
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-- The responses of the limit family are the outputs subtracted from the inputs. -/
private lemma GlueUpPiece_resp (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    resp lam θ ω u m a c
      = (((a - (outS (balanced (lam.rho) θ) ω u m a c).1 : ℤ) : ℝ),
        ((c - (outS (balanced (lam.rho) θ) ω u m a c).2 : ℤ) : ℝ)) := by
  unfold resp outS
  split_ifs
  · rfl
  · rfl

/-- The response unit is positive and tends to infinity. -/
private lemma GlueUpPiece_unit (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales}
    (hS : ScaleHyp 𝓜 lam b B κ q S) :
    (∀ᶠ j in atTop, 1 ≤ S.n j ∧ 0 < S.unit j) ∧ Tendsto S.unit atTop atTop := by
  have hn : ∀ᶠ j in atTop, 1 ≤ S.n j := hS.n_top.eventually_ge_atTop 1
  refine ⟨?_, ?_⟩
  · filter_upwards [hn] with j hj
    exact ⟨hj, hS.pos j _ hj⟩
  refine tendsto_atTop_mono' atTop ?_ hS.low_top
  filter_upwards [hn] with j hj
  have h := (hS.ratio j 1 (S.n j) le_rfl hj).2
  have h1 : (((1 : ℕ) : ℝ) / (S.n j : ℝ)) ^ b ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
    rw [Nat.cast_one, div_le_one (by exact_mod_cast hj)]
    exact_mod_cast hj
  have h2 := h.trans h1
  rwa [div_le_one (hS.pos j _ hj)] at h2

/-- Inputs moved by a bounded number of response units are the same in input units. -/
private lemma GlueUpPiece_inputs (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales}
    (hS : ScaleHyp 𝓜 lam b B κ q S) (α d : ℝ) (δ : ℕ → ℤ)
    (hδ : ∀ j, 0 ≤ S.unit j → |(δ j : ℝ)| ≤ S.unit j * |d| + 1) :
    Tendsto (fun j => ((⌊S.inUnit j * α⌋ + δ j : ℤ) : ℝ) / S.inUnit j) atTop (𝓝 α) := by
  obtain ⟨hev, htop⟩ := GlueUpPiece_unit 𝓜 hS
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have h0 : Tendsto (fun j => 2 * (S.unit j)⁻¹ + |d| * (S.n j : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (htop.inv_tendsto_atTop.const_mul 2).add (hn.inv_tendsto_atTop.const_mul |d|)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [hev] with j hj
  obtain ⟨hj1, hj2⟩ := hj
  have hnr : (1 : ℝ) ≤ S.n j := by exact_mod_cast hj1
  have hU : 0 < S.inUnit j := mul_pos (by linarith) hj2
  have h1 : |(⌊S.inUnit j * α⌋ : ℝ) - S.inUnit j * α| ≤ 1 := by
    have h3 := Int.floor_le (S.inUnit j * α)
    have h4 := Int.lt_floor_add_one (S.inUnit j * α)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |((⌊S.inUnit j * α⌋ + δ j : ℤ) : ℝ) - S.inUnit j * α| ≤ 2 + S.unit j * |d| := by
    have e : ((⌊S.inUnit j * α⌋ + δ j : ℤ) : ℝ) - S.inUnit j * α
        = ((⌊S.inUnit j * α⌋ : ℝ) - S.inUnit j * α) + (δ j : ℝ) := by
      push_cast
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := hδ j hj2.le
    linarith
  have e : ((⌊S.inUnit j * α⌋ + δ j : ℤ) : ℝ) / S.inUnit j - α
      = (((⌊S.inUnit j * α⌋ + δ j : ℤ) : ℝ) - S.inUnit j * α) / S.inUnit j := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hU, div_le_iff₀ hU]
  refine h2.trans ?_
  have e2 : (2 * (S.unit j)⁻¹ + |d| * (S.n j : ℝ)⁻¹) * S.inUnit j
      = 2 * S.n j + S.unit j * |d| := by
    have hn0 : (S.n j : ℝ) ≠ 0 := by linarith
    have hu0 : S.unit j ≠ 0 := hj2.ne'
    unfold Scales.inUnit
    field_simp
  rw [e2]
  linarith

/-- The concatenation of the pieces, whose interfaces are compatible, lies above the solution on
the union (induction on the number of pieces). -/
private lemma GlueUpPiece_chain (hglue : GlueLe) {ω : LineEnv} (hω : GoodEnv ω) (h : ℤ → ℤ)
    {k : ℕ} (u : Fin (k + 2) → ℤ) (hu : Monotone u) (A x : Fin (k + 2) → ℤ)
    (o : Fin (k + 1) → ℤ × ℤ)
    (ho : ∀ m : Fin (k + 1), o m = outS h ω (u m.castSucc) (u m.succ - u m.castSucc).toNat
      (x m.castSucc) (A m.succ))
    (hx0 : x 0 = A 0)
    (h1 : ∀ i : Fin k, (o i.castSucc).2 ≤ x i.castSucc.succ)
    (h2 : ∀ i : Fin k, (o i.succ).1 ≤ A i.castSucc.succ) :
    ∀ m : Fin (k + 1),
      (outS h ω (u 0) (u m.succ - u 0).toNat (A 0) (A m.succ)).1 ≤ (o 0).1 ∧
      (outS h ω (u 0) (u m.succ - u 0).toNat (A 0) (A m.succ)).2 ≤ (o m).2 := by
  intro m
  induction m using Fin.induction with
  | zero =>
    have e := ho 0
    rw [Fin.castSucc_zero, hx0] at e
    rw [← e]
    exact ⟨le_rfl, le_rfl⟩
  | succ i ih =>
    have hs : i.succ.castSucc = i.castSucc.succ := (Fin.succ_castSucc i).symm
    have hm1 : u 0 ≤ u i.castSucc.succ := hu (Fin.zero_le _)
    have hm2 : u i.castSucc.succ ≤ u i.succ.succ := by
      rw [← hs]
      exact hu (Fin.castSucc_lt_succ).le
    have ek : u 0 + ((u i.castSucc.succ - u 0).toNat : ℤ) = u i.castSucc.succ := by omega
    have el : (u i.castSucc.succ - u 0).toNat + (u i.succ.succ - u i.castSucc.succ).toNat
        = (u i.succ.succ - u 0).toNat := by omega
    have eo := ho i.succ
    rw [hs] at eo
    have hz : (outS h ω (u 0 + ((u i.castSucc.succ - u 0).toNat : ℤ))
        (u i.succ.succ - u i.castSucc.succ).toNat (x i.castSucc.succ) (A i.succ.succ)).1
        ≤ A i.castSucc.succ := by
      rw [ek, ← eo]
      exact h2 i
    have := hglue ω hω h (u 0) (u i.castSucc.succ - u 0).toNat
      (u i.succ.succ - u i.castSucc.succ).toNat (A 0) (A i.succ.succ) (x i.castSucc.succ)
      (A i.castSucc.succ) (ih.2.trans (h1 i)) hz
    rw [el, ek, ← eo] at this
    exact ⟨this.1.trans ih.1, this.2⟩

/-- The concatenation is a discrete supersolution, for rational inputs; then from strictly
below. -/
theorem GlueUpPiece_holds (𝓜 : Set Model) : GlueUpPiece 𝓜 := by
  intro hGood hMeas hGlue lam b B κ q S hS φ hφ Ω _ P _ F G R hL
  obtain ⟨hev, htop⟩ := GlueUpPiece_unit 𝓜 hS
  have hval : ∀ e : Eval, Measurable fun ω => val F G e ω := fun e =>
    Measurable.prodMk
      (Measurable.comp (g := fun z : (ℝ × ℝ) × Ω => F e.x e.y z.1.1 z.1.2 z.2)
        (f := fun ω => ((e.a, e.c), ω)) (hL.measF _ _ e.hxy) measurable_prodMk_left)
      (Measurable.comp (g := fun z : (ℝ × ℝ) × Ω => G e.x e.y z.1.1 z.1.2 z.2)
        (f := fun ω => ((e.a, e.c), ω)) (hL.measG _ _ e.hxy) measurable_prodMk_left)
  have hdisc : ∀ (j : ℕ) (e : Eval), Measurable fun ω => disc lam 0 S j e ω := by
    intro j e
    have h : ∀ (u : ℤ) (m : ℕ) (a c : ℤ), Measurable fun ω => resp lam 0 ω u m a c := by
      intro u m a c
      simp only [GlueUpPiece_resp]
      have h0 := (hMeas (balanced (lam.rho) 0) u m a c).1
      exact Measurable.prodMk
        ((measurable_of_countable fun z : ℤ => ((a - z : ℤ) : ℝ)).comp h0.fst)
        ((measurable_of_countable fun z : ℤ => ((c - z : ℤ) : ℝ)).comp h0.snd)
    unfold disc discAt
    exact ((h _ _ _ _).fst.div_const _).prodMk ((h _ _ _ _).snd.div_const _)
  -- the limit does not charge the open event
  have key : ∀ (k : ℕ) (p : Fin (k + 2) → ℚ), StrictMono p → ∀ (s : Fin (k + 2) → ℝ)
      (d : Fin k → ℝ) (η : ℝ), 0 < η → ∀ᵐ ω ∂P,
      ¬ ((∀ i : Fin k,
            -(G (p i.castSucc.castSucc) (p i.castSucc.succ) (s i.castSucc.castSucc)
              (s i.castSucc.succ) ω) + η < d i ∧
            d i < F (p i.castSucc.succ) (p i.succ.succ) (s i.castSucc.succ) (s i.succ.succ) ω - η) ∧
          (F (p 0) (p (Fin.last (k + 1))) (s 0) (s (Fin.last (k + 1))) ω + 2 * η
              < F (p 0) (p 1) (s 0) (s 1) ω ∨
            G (p 0) (p (Fin.last (k + 1))) (s 0) (s (Fin.last (k + 1))) ω + 2 * η
              < G (p (Fin.last k).castSucc) (p (Fin.last (k + 1))) (s (Fin.last k).castSucc)
                (s (Fin.last (k + 1))) ω)) := by
    intro k p hp s d η hη
    have hlast : p 0 < p (Fin.last (k + 1)) := hp (Fin.last_pos' (n := k + 1))
    let piece : Fin (k + 1) → Eval := fun m =>
      ⟨p m.castSucc, p m.succ, hp Fin.castSucc_lt_succ, s m.castSucc, s m.succ⟩
    let whole : Eval := ⟨p 0, p (Fin.last (k + 1)), hlast, s 0, s (Fin.last (k + 1))⟩
    let ev : Fin (k + 2) → Eval := Fin.cons whole piece
    have hev0 : ev 0 = whole := rfl
    have hevs : ∀ m : Fin (k + 1), ev m.succ = piece m := fun m => rfl
    let V : Set (Fin (k + 2) → ℝ × ℝ) :=
      {v | (∀ i : Fin k, -(v i.castSucc.succ).2 + η < d i ∧ d i < (v i.succ.succ).1 - η) ∧
        ((v 0).1 + 2 * η < (v (Fin.succ 0)).1 ∨ (v 0).2 + 2 * η < (v (Fin.last k).succ).2)}
    have hc1 : ∀ m : Fin (k + 2), Continuous fun v : Fin (k + 2) → ℝ × ℝ => (v m).1 :=
      fun m => (continuous_apply m).fst
    have hc2 : ∀ m : Fin (k + 2), Continuous fun v : Fin (k + 2) → ℝ × ℝ => (v m).2 :=
      fun m => (continuous_apply m).snd
    have hVo : IsOpen V := by
      have e : V = (⋂ i : Fin k, ({v | -(v i.castSucc.succ).2 + η < d i} ∩
            {v | d i < (v i.succ.succ).1 - η})) ∩
          ({v | (v 0).1 + 2 * η < (v (Fin.succ 0)).1} ∪
            {v | (v 0).2 + 2 * η < (v (Fin.last k).succ).2}) := by
        ext v
        simp only [V, mem_inter_iff, mem_iInter, mem_union, Set.mem_ofPred_eq]
      rw [e]
      refine IsOpen.inter (isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_)
        (IsOpen.union ?_ ?_)
      · exact isOpen_lt ((hc2 _).neg.add continuous_const) continuous_const
      · exact isOpen_lt continuous_const ((hc1 _).sub continuous_const)
      · exact isOpen_lt ((hc1 _).add continuous_const) (hc1 _)
      · exact isOpen_lt ((hc2 _).add continuous_const) (hc2 _)
    have hVne : (Vᶜ).Nonempty := by
      refine ⟨0, fun h => ?_⟩
      rcases h.2 with h | h <;> simp at h <;> linarith
    let f : BoundedContinuousFunction (Fin (k + 2) → ℝ × ℝ) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun v => min 1 (Metric.infDist v Vᶜ))
        (continuous_const.min (Metric.continuous_infDist_pt _)) 1 (fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one Metric.infDist_nonneg)]
          exact min_le_left _ _)
    have hf : ∀ v, f v = min 1 (Metric.infDist v Vᶜ) := fun _ => rfl
    have hf0 : ∀ v, 0 ≤ f v := fun v => by
      rw [hf]
      exact le_min zero_le_one Metric.infDist_nonneg
    have hfV : ∀ v, f v ≤ V.indicator 1 v := by
      intro v
      by_cases hv : v ∈ V
      · rw [indicator_of_mem hv, hf]
        exact min_le_left _ _
      · rw [indicator_of_notMem hv, hf, Metric.infDist_zero_of_mem (mem_compl hv)]
        exact min_le_right _ _
    let X : Ω → Fin (k + 2) → ℝ × ℝ := fun ω i => val F G (ev i) ω
    let Y : ℕ → LineEnv → Fin (k + 2) → ℝ × ℝ := fun j ω i => disc lam 0 S j (ev i) ω
    have hX : Measurable X := Measurable.of_eval fun i => hval (ev i)
    have hY : ∀ j, Measurable (Y j) := fun j => Measurable.of_eval fun i => hdisc j (ev i)
    -- the moved left inputs
    let δ : ℕ → Fin (k + 1) → ℤ := fun j => Fin.cons 0 fun i => ⌊S.unit j * d i⌋
    let dd : Fin (k + 1) → ℝ := Fin.cons 0 d
    have hδ : ∀ m j, 0 ≤ S.unit j → |(δ j m : ℝ)| ≤ S.unit j * |dd m| + 1 := by
      intro m j hj
      have e : δ j m = ⌊S.unit j * dd m⌋ := by
        refine Fin.cases ?_ (fun i => ?_) m
        · simp [δ, dd]
        · simp [δ, dd]
      rw [e, ← abs_of_nonneg hj, ← abs_mul, abs_of_nonneg hj]
      have h3 := Int.floor_le (S.unit j * dd m)
      have h4 := Int.lt_floor_add_one (S.unit j * dd m)
      have h5 := neg_abs_le (S.unit j * dd m)
      have h6 := le_abs_self (S.unit j * dd m)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    let E : ℕ → Fin (k + 1) → Set LineEnv := fun j m =>
      {ω | η / 2 < bigger (discAt lam 0 S j (p m.castSucc) (p m.succ)
          (⌊S.inUnit j * s m.castSucc⌋ + δ j m) ⌊S.inUnit j * s m.succ⌋ ω
        - discAt lam 0 S j (p m.castSucc) (p m.succ)
          ⌊S.inUnit j * s m.castSucc⌋ ⌊S.inUnit j * s m.succ⌋ ω)}
    have hE : ∀ m, Tendsto (fun j => lawLeft lam (E (φ j) m)) atTop (𝓝 0) := by
      intro m
      refine hL.inputCont (p m.castSucc) (p m.succ) (hp Fin.castSucc_lt_succ) (s m.castSucc)
        (s m.succ) (fun j => ⌊S.inUnit j * s m.castSucc⌋ + δ j m)
        (fun j => ⌊S.inUnit j * s m.succ⌋)
        (GlueUpPiece_inputs 𝓜 hS _ (dd m) (fun j => δ j m) (hδ m)) ?_ (fun _ => 0) (η / 2)
        (by linarith)
      simpa using (GlueUpPiece_inputs 𝓜) hS (s m.succ) 0 (fun _ => 0) (fun j _ => by simp)
    have hsub : ∀ᶠ j in atTop, ∀ ω, GoodEnv ω → Y j ω ∈ V → ∃ m, ω ∈ E j m := by
      filter_upwards [hev, htop.eventually_ge_atTop (2 / η)] with j hj hjη ω hω hV
      by_contra hcon
      push Not at hcon
      obtain ⟨hj1, hj2⟩ := hj
      have hQ : 1 ≤ S.unit j * (η / 2) := by
        rw [div_le_iff₀ hη] at hjη
        linarith
      let h : ℤ → ℤ := balanced (lam.rho) 0
      let u : Fin (k + 2) → ℤ := fun m => ⌊(S.n j : ℚ) * p m⌋
      let A : Fin (k + 2) → ℤ := fun m => ⌊S.inUnit j * s m⌋
      let x : Fin (k + 2) → ℤ := fun m => A m + Fin.lastCases (motive := fun _ => ℤ) 0 (δ j) m
      have hx : ∀ m : Fin (k + 1), x m.castSucc = A m.castSucc + δ j m := fun m => by
        simp only [x, Fin.lastCases_castSucc]
      have hu : Monotone u := fun m m' hm =>
        Int.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast hp.monotone hm)
          (Nat.cast_nonneg _))
      let o : Fin (k + 1) → ℤ × ℤ := fun m =>
        outS h ω (u m.castSucc) (u m.succ - u m.castSucc).toNat (x m.castSucc) (A m.succ)
      have hdA : ∀ (x' y' : ℚ) (a c : ℤ), discAt lam 0 S j x' y' a c ω
          = (((a - (outS h ω ⌊(S.n j : ℚ) * x'⌋
                (⌊(S.n j : ℚ) * y'⌋ - ⌊(S.n j : ℚ) * x'⌋).toNat a c).1 : ℤ) : ℝ) / S.unit j,
            ((c - (outS h ω ⌊(S.n j : ℚ) * x'⌋
                (⌊(S.n j : ℚ) * y'⌋ - ⌊(S.n j : ℚ) * x'⌋).toNat a c).2 : ℤ) : ℝ) / S.unit j) := by
        intro x' y' a c
        simp only [discAt, GlueUpPiece_resp, h]
      -- the actual and the unmoved responses of a piece
      have hcl : ∀ m : Fin (k + 1),
          |((x m.castSucc - (o m).1 : ℤ) : ℝ) / S.unit j - (Y j ω m.succ).1| ≤ η / 2 ∧
          |((A m.succ - (o m).2 : ℤ) : ℝ) / S.unit j - (Y j ω m.succ).2| ≤ η / 2 := by
        intro m
        have h3 := hcon m
        simp only [E, Set.mem_ofPred_eq, not_lt, bigger, max_le_iff, Prod.fst_sub,
          Prod.snd_sub] at h3
        rw [hdA, hx m |>.symm] at h3
        exact h3
      have hY0 : Y j ω 0 = discAt lam 0 S j (p 0) (p (Fin.last (k + 1))) (A 0)
          (A (Fin.last (k + 1))) ω := rfl
      have hx0 : x 0 = A 0 := by
        have := hx 0
        rw [Fin.castSucc_zero] at this
        rw [this]
        simp [δ]
      have hY1 : Y j ω (Fin.succ 0)
          = (((x (0 : Fin (k + 1)).castSucc - (o 0).1 : ℤ) : ℝ) / S.unit j,
            ((A (0 : Fin (k + 1)).succ - (o 0).2 : ℤ) : ℝ) / S.unit j) := by
        have e : Y j ω (Fin.succ 0) = discAt lam 0 S j (p (0 : Fin (k + 1)).castSucc)
            (p (0 : Fin (k + 1)).succ) (A (0 : Fin (k + 1)).castSucc)
            (A (0 : Fin (k + 1)).succ) ω := rfl
        have e' : A (0 : Fin (k + 1)).castSucc = x (0 : Fin (k + 1)).castSucc := by
          rw [Fin.castSucc_zero, hx0]
        rw [e, e', hdA]
      have hside : ∀ i : Fin k,
          (o i.castSucc).2 ≤ x i.castSucc.succ ∧ (o i.succ).1 ≤ A i.castSucc.succ := by
        intro i
        have hs : i.succ.castSucc = i.castSucc.succ := (Fin.succ_castSucc i).symm
        have hxi : x i.castSucc.succ = A i.castSucc.succ + ⌊S.unit j * d i⌋ := by
          rw [← hs, hx i.succ]
          simp [δ]
        have hfl := Int.floor_le (S.unit j * d i)
        have hfl' := Int.lt_floor_add_one (S.unit j * d i)
        obtain ⟨hv1, hv2⟩ := hV.1 i
        have c1 := (abs_le.1 (hcl i.castSucc).2).1
        have c2 := (abs_le.1 (hcl i.succ).1).1
        rw [hs] at c2
        constructor
        · have h3 : -d i + η / 2 < ((A i.castSucc.succ - (o i.castSucc).2 : ℤ) : ℝ) / S.unit j := by
            linarith
          rw [lt_div_iff₀ hj2] at h3
          have h4 : ((o i.castSucc).2 : ℝ) < ((x i.castSucc.succ : ℤ) : ℝ) := by
            rw [hxi]
            push_cast at h3 ⊢
            nlinarith
          exact_mod_cast h4.le
        · have h3 : d i + η / 2 < ((x i.castSucc.succ - (o i.succ).1 : ℤ) : ℝ) / S.unit j := by
            linarith
          rw [lt_div_iff₀ hj2, hxi] at h3
          have h4 : ((o i.succ).1 : ℝ) < ((A i.castSucc.succ : ℤ) : ℝ) := by
            push_cast at h3 ⊢
            nlinarith
          exact_mod_cast h4.le
      have hch := GlueUpPiece_chain hGlue hω h u hu A x o (fun m => rfl) hx0
        (fun i => (hside i).1) (fun i => (hside i).2) (Fin.last k)
      rw [Fin.succ_last] at hch
      set W := outS h ω (u 0) (u (Fin.last (k + 1)) - u 0).toNat (A 0) (A (Fin.last (k + 1)))
        with hW
      have hYW : Y j ω 0 = (((A 0 - W.1 : ℤ) : ℝ) / S.unit j,
          ((A (Fin.last (k + 1)) - W.2 : ℤ) : ℝ) / S.unit j) := by
        rw [hY0, hdA]
      rcases hV.2 with h3 | h3
      · have h4 : (Y j ω (Fin.succ 0)).1 ≤ (Y j ω 0).1 := by
          rw [hY1, hYW]
          dsimp only
          refine div_le_div_of_nonneg_right (Int.cast_le.2 ?_) hj2.le
          rw [Fin.castSucc_zero, hx0]
          exact sub_le_sub_left hch.1 _
        linarith
      · have c1 := (abs_le.1 (hcl (Fin.last k)).2).1
        have h4 : ((A (Fin.last k).succ - (o (Fin.last k)).2 : ℤ) : ℝ) / S.unit j
            ≤ (Y j ω 0).2 := by
          rw [hYW]
          dsimp only
          refine div_le_div_of_nonneg_right (Int.cast_le.2 ?_) hj2.le
          rw [Fin.succ_last]
          exact sub_le_sub_left hch.2 _
        linarith
    -- the discrete probabilities tend to zero
    have hbad : lawLeft lam {ω | ¬ GoodEnv ω} = 0 :=
      ae_iff.1 (hGood lam hS.lam_mem)
    have hzero : Tendsto (fun j => (lawLeft lam).real (Y (φ j) ⁻¹' V)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun j => ∑ m, lawLeft lam (E (φ j) m)) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun m _ => hE m
      have hm : Tendsto (fun j => lawLeft lam (Y (φ j) ⁻¹' V)) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
          (Eventually.of_forall fun _ => zero_le) ?_
        filter_upwards [hφ.tendsto_atTop.eventually hsub] with j hj
        have h3 : Y (φ j) ⁻¹' V ⊆ {ω | ¬ GoodEnv ω} ∪ ⋃ m, E (φ j) m := by
          intro ω hω
          by_cases hg : GoodEnv ω
          · exact Or.inr (mem_iUnion.2 (hj ω hg hω))
          · exact Or.inl hg
        refine (measure_mono h3).trans ((measure_union_le _ _).trans ?_)
        rw [hbad, zero_add]
        exact measure_iUnion_fintype_le _ _
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
    have hint : ∀ j, ∫ ω, f (Y j ω) ∂lawLeft lam ≤ (lawLeft lam).real (Y j ⁻¹' V) := by
      intro j
      have hms : MeasurableSet (Y j ⁻¹' V) := hY j hVo.measurableSet
      rw [← integral_indicator_one hms]
      refine integral_mono ?_ ((integrable_const 1).indicator hms) fun ω => ?_
      · exact (f.integrable ((lawLeft lam).map (Y j))).comp_measurable (hY j)
      · exact hfV (Y j ω)
    have hlim := hL.anyPhase (fun _ => 0) (k + 2) ev f
    have h0 : ∫ ω, f (X ω) ∂P = 0 := by
      have h3 : Tendsto (fun j => ∫ ω, f (Y (φ j) ω) ∂lawLeft lam) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
          (fun j => integral_nonneg fun ω => hf0 _) fun j => hint (φ j)
      exact tendsto_nhds_unique hlim h3
    have hfi : Integrable (fun ω => f (X ω)) P := (f.integrable (P.map X)).comp_measurable hX
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => hf0 (X ω)) hfi).1 h0
    filter_upwards [hae] with ω hω hcon
    have hmem : X ω ∈ V := by
      refine ⟨hcon.1, ?_⟩
      rw [Fin.succ_last]
      exact hcon.2
    have hpos : 0 < Metric.infDist (X ω) Vᶜ :=
      (hVo.isClosed_compl.notMem_iff_infDist_pos hVne).1 fun h => h hmem
    have : 0 < f (X ω) := by
      rw [hf]
      exact lt_min one_pos hpos
    exact this.ne' hω
  -- rational inputs
  have hrat : ∀ᵐ ω ∂P, ∀ (k : ℕ) (p : Fin (k + 2) → ℚ), StrictMono p → ∀ s : Fin (k + 2) → ℚ,
      (∀ i : Fin k, 0 <
        G (p i.castSucc.castSucc) (p i.castSucc.succ) (s i.castSucc.castSucc)
          (s i.castSucc.succ) ω
        + F (p i.castSucc.succ) (p i.succ.succ) (s i.castSucc.succ) (s i.succ.succ) ω) →
      F (p 0) (p 1) (s 0) (s 1) ω
          ≤ F (p 0) (p (Fin.last (k + 1))) (s 0) (s (Fin.last (k + 1))) ω ∧
        G (p (Fin.last k).castSucc) (p (Fin.last (k + 1))) (s (Fin.last k).castSucc)
            (s (Fin.last (k + 1))) ω
          ≤ G (p 0) (p (Fin.last (k + 1))) (s 0) (s (Fin.last (k + 1))) ω := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun p => ?_
    by_cases hp : StrictMono p
    swap
    · exact Eventually.of_forall fun _ h => absurd h hp
    refine (ae_all_iff.2 fun s : Fin (k + 2) → ℚ => ?_).mono fun ω h _ => h
    have h := ae_all_iff.2 fun d : Fin k → ℚ => ae_all_iff.2 fun n : ℕ =>
      key k p hp (fun i => (s i : ℝ)) (fun i => (d i : ℝ)) (1 / ((n : ℝ) + 1)) (by positivity)
    filter_upwards [h] with ω hω hslack
    have hd : ∀ i : Fin k, ∃ d : ℚ,
        -(G (p i.castSucc.castSucc) (p i.castSucc.succ) (s i.castSucc.castSucc)
          (s i.castSucc.succ) ω) < d ∧
        (d : ℝ) < F (p i.castSucc.succ) (p i.succ.succ) (s i.castSucc.succ) (s i.succ.succ) ω :=
      fun i => exists_rat_btwn (by linarith [hslack i])
    choose d hd1 hd2 using hd
    have hsmall : ∀ t : ℝ, 0 < t → ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < t := fun t ht =>
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds ht)
    have hm : ∀ᶠ n : ℕ in atTop, ∀ i : Fin k,
        -(G (p i.castSucc.castSucc) (p i.castSucc.succ) (s i.castSucc.castSucc)
          (s i.castSucc.succ) ω) + 1 / ((n : ℝ) + 1) < d i ∧
        (d i : ℝ) < F (p i.castSucc.succ) (p i.succ.succ) (s i.castSucc.succ)
          (s i.succ.succ) ω - 1 / ((n : ℝ) + 1) := by
      refine eventually_all.2 fun i => ?_
      filter_upwards [hsmall _ (sub_pos.2 (hd1 i)), hsmall _ (sub_pos.2 (hd2 i))] with n h1 h2
      exact ⟨by linarith, by linarith⟩
    have hbig : ∀ y z : ℝ, y < z → ∀ᶠ n : ℕ in atTop, y + 2 * (1 / ((n : ℝ) + 1)) < z := by
      intro y z hyz
      filter_upwards [hsmall ((z - y) / 2) (by linarith)] with n hn
      linarith
    constructor
    · by_contra hcon
      obtain ⟨n, h1, h2⟩ := (hm.and (hbig _ _ (not_le.1 hcon))).exists
      exact hω d n ⟨h1, Or.inl h2⟩
    · by_contra hcon
      obtain ⟨n, h1, h2⟩ := (hm.and (hbig _ _ (not_le.1 hcon))).exists
      exact hω d n ⟨h1, Or.inr h2⟩
  -- real inputs from strictly below
  have hbel : ∀ᵐ ω ∂P, ∀ x y : ℚ, x < y → ∀ a c : ℝ,
      Tendsto (fun w : ℝ × ℝ => (F x y w.1 w.2 ω, G x y w.1 w.2 ω))
        (𝓝[Iio a ×ˢ Iio c] (a, c)) (𝓝 (F x y a c ω, G x y a c ω)) := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun y => ?_
    by_cases h : x < y
    · exact (hL.fromBelow x y h).mono fun ω h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  unfold GlueProp
  filter_upwards [hrat, hbel] with ω hω hb k p hp s hslack
  have hex : ∀ (i : Fin (k + 2)) (n : ℕ), ∃ t : ℚ, s i - 1 / ((n : ℝ) + 1) < t ∧ (t : ℝ) < s i := by
    intro i n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_rat_btwn (by linarith)
  choose t ht1 ht2 using hex
  have ht : ∀ i, Tendsto (fun n => (t i n : ℝ)) atTop (𝓝 (s i)) := by
    intro i
    have h0 : Tendsto (fun n : ℕ => s i - 1 / ((n : ℝ) + 1)) atTop (𝓝 (s i)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
      (fun n => (ht1 i n).le) fun n => (ht2 i n).le
  have hFG : ∀ (x y : ℚ), x < y → ∀ i i' : Fin (k + 2),
      Tendsto (fun n => (F x y (t i n) (t i' n) ω, G x y (t i n) (t i' n) ω)) atTop
        (𝓝 (F x y (s i) (s i') ω, G x y (s i) (s i') ω)) := by
    intro x y hxy i i'
    refine (hb x y hxy (s i) (s i')).comp (f := fun n => ((t i n : ℝ), (t i' n : ℝ))) ?_
    exact tendsto_nhdsWithin_iff.2
      ⟨(ht i).prodMk_nhds (ht i'), Eventually.of_forall fun n => ⟨ht2 i n, ht2 i' n⟩⟩
  have hpc : ∀ m : Fin (k + 1), p m.castSucc < p m.succ := fun m => hp Fin.castSucc_lt_succ
  have hlast : p 0 < p (Fin.last (k + 1)) := hp (Fin.last_pos' (n := k + 1))
  have h01 : p 0 < p 1 := hp Fin.zero_lt_one
  have hl1 : p (Fin.last k).castSucc < p (Fin.last (k + 1)) := hp (Fin.castSucc_lt_last _)
  have hsl : ∀ᶠ n in atTop, ∀ i : Fin k, 0 <
      G (p i.castSucc.castSucc) (p i.castSucc.succ) (t i.castSucc.castSucc n)
        (t i.castSucc.succ n) ω
      + F (p i.castSucc.succ) (p i.succ.succ) (t i.castSucc.succ n) (t i.succ.succ n) ω := by
    refine eventually_all.2 fun i => ?_
    have h2 : p i.castSucc.succ < p i.succ.succ := by
      rw [Fin.succ_castSucc]
      exact hpc i.succ
    exact ((hFG _ _ (hpc i.castSucc) _ _).snd_nhds.add (hFG _ _ h2 _ _).fst_nhds).eventually
      (lt_mem_nhds (hslack i))
  have hres := hsl.mono fun n hn => hω k p hp (fun i => t i n) hn
  exact ⟨le_of_tendsto_of_tendsto (hFG _ _ h01 _ _).fst_nhds (hFG _ _ hlast _ _).fst_nhds
      (hres.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (hFG _ _ hl1 _ _).snd_nhds (hFG _ _ hlast _ _).snd_nhds
      (hres.mono fun _ h => h.2)⟩

end ArwHyper.Paths
