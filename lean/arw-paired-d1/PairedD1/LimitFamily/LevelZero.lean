/-
Line 940: level zero is almost surely not exceptional.

For almost every outcome only countably many levels are exceptional, so the exceptional pairs of
an outcome and a level form a null set. On the other hand every level is exceptional with the same
probability: translating the cut input by `d` adds, in law, `d (1 / l₁ + 1 / l₂)` to `H + J` and
constants to the two other functions, by input stationarity on each side and independence of the
two sides.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.ExceptionalSetMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

namespace L10bAux

open L10b0Aux

lemma tendsto_left_add {f : ℝ → ℝ} (hf : ∀ t, Tendsto f (𝓝[<] t) (𝓝 (f t))) (d t : ℝ) :
    Tendsto (fun s => f (s + d)) (𝓝[<] t) (𝓝 (f (t + d))) := by
  refine (hf (t + d)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_add_const d).tendsto t).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact add_lt_add_left (α := ℝ) hs d

variable {g p q h : ℝ → ℝ}

lemma regular_shift (R : Regular g p q h) (d : ℝ) :
    Regular (fun s => g (s + d)) (fun s => p (s + d)) (fun s => q (s + d))
      (fun s => h (s + d)) where
  lg := tendsto_left_add R.lg d
  lp := tendsto_left_add R.lp d
  lq := tendsto_left_add R.lq d
  lh := tendsto_left_add R.lh d
  ag := fun _ _ hst => R.ag (add_le_add_left hst d)
  ah := fun _ _ hst => R.ah (add_le_add_left hst d)
  usc := by
    have h1 := R.usc.comp (continuous_add_const d)
    exact h1
  small M ε hε := by
    obtain ⟨δ, hδ, H⟩ := R.small (M + |d|) ε hε
    refine ⟨δ, hδ, fun s s' hs hs' hss hd => ?_⟩
    exact H (s + d) (s' + d) ((abs_add_le _ _).trans (by linarith))
      ((abs_add_le _ _).trans (by linarith)) (by linarith) (by linarith)
  bot := R.bot.comp (tendsto_atBot_add_const_right _ d tendsto_id)
  top := R.top.comp (tendsto_atTop_add_const_right _ d tendsto_id)

lemma regular_const (R : Regular g p q h) (c₁ c₂ c₃ c₄ : ℝ) :
    Regular (fun s => g s + c₁) (fun s => p s + c₂) (fun s => q s + c₃) (fun s => h s + c₄) := by
  have e : (fun s => (p s + c₂) + (q s + c₃)) = fun s => (p s + q s) + (c₂ + c₃) := by
    funext s
    ring
  refine
    { lg := fun t => (R.lg t).add_const _
      lp := fun t => (R.lp t).add_const _
      lq := fun t => (R.lq t).add_const _
      lh := fun t => (R.lh t).add_const _
      ag := fun _ _ hst => add_le_add_left (R.ag hst) _
      ah := fun _ _ hst => add_le_add_left (R.ah hst) _
      usc := ?_
      small := fun M ε hε => ?_
      bot := ?_
      top := ?_ }
  · rw [e]
    exact R.usc.add (continuous_const (y := c₂ + c₃)).upperSemicontinuous
  · obtain ⟨δ, hδ, H⟩ := R.small M ε hε
    refine ⟨δ, hδ, fun s s' hs hs' hss hd => ?_⟩
    have := H s s' hs hs' hss hd
    linarith
  · rw [e]
    exact tendsto_atBot_add_const_right _ _ R.bot
  · rw [e]
    exact tendsto_atTop_add_const_right _ _ R.top

lemma sInf_shift {A : Set ℝ} (hn : A.Nonempty) (hb : BddBelow A) (d : ℝ) :
    sInf {s | s + d ∈ A} = sInf A - d := by
  have e : {s | s + d ∈ A} = (OrderIso.subRight d) '' A := by
    ext s
    constructor
    · exact fun hs => ⟨s + d, hs, add_sub_cancel_right s d⟩
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
  rw [e]
  exact ((OrderIso.subRight d).map_csInf' hn hb).symm

lemma exc_shift (R : Regular g p q h) (d u : ℝ) :
    Exc (fun s => g (s + d)) (fun s => p (s + d)) (fun s => q (s + d)) (fun s => h (s + d)) u ↔
      Exc g p q h u := by
  have h1 : sInf {s | u < p (s + d) + q (s + d)} = sInf {s | u < p s + q s} - d :=
    sInf_shift (nonempty_strict R u) (bdd_strict R u) d
  have h2 : sInf {s | u ≤ p (s + d) + q (s + d)} = sInf {s | u ≤ p s + q s} - d :=
    sInf_shift (nonempty_weak R u) (bdd_weak R u) d
  have hc : ∀ (f : ℝ → ℝ) (t : ℝ),
      ContinuousAt (fun s => f (s + d)) (t - d) ↔ ContinuousAt f t := by
    intro f t
    have := (Homeomorph.addRight d).comp_continuousAt_iff' f (t - d)
    simpa [Function.comp_def] using this
  unfold Exc
  rw [h1, h2, hc, hc, ne_eq, sub_left_inj]

lemma exc_const (c₁ c₂ c₃ c₄ u : ℝ) (hu : u + (c₂ + c₃) = 0) :
    Exc (fun s => g s + c₁) (fun s => p s + c₂) (fun s => q s + c₃) (fun s => h s + c₄) 0 ↔
      Exc g p q h u := by
  have h1 : {s | (0 : ℝ) < (p s + c₂) + (q s + c₃)} = {s | u < p s + q s} := by
    ext s
    constructor <;> intro hs <;> simp only [Set.mem_ofPred_eq] at hs ⊢ <;> linarith
  have h2 : {s | (0 : ℝ) ≤ (p s + c₂) + (q s + c₃)} = {s | u ≤ p s + q s} := by
    ext s
    constructor <;> intro hs <;> simp only [Set.mem_ofPred_eq] at hs ⊢ <;> linarith
  have hc : ∀ (f : ℝ → ℝ) (e t : ℝ), ContinuousAt (fun s => f s + e) t ↔ ContinuousAt f t := by
    intro f e t
    exact (Homeomorph.addRight e).comp_continuousAt_iff f t
  unfold Exc
  rw [h1, h2, hc, hc]

/-- Two independent pairs with the same marginal laws have the same joint law. -/
lemma map_pair_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsFiniteMeasure P] {X X' : Ω → α} {Y Y' : Ω → β} (hX : Measurable X)
    (hX' : Measurable X') (hY : Measurable Y) (hY' : Measurable Y') (h : IndepFun X Y P)
    (h' : IndepFun X' Y' P) (eX : P.map X = P.map X') (eY : P.map Y = P.map Y') :
    P.map (fun ω => (X ω, Y ω)) = P.map (fun ω => (X' ω, Y' ω)) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h,
    (indepFun_iff_map_prod_eq_prod_map_map hX'.aemeasurable hY'.aemeasurable).1 h', eX, eY]

section Paths

variable {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ) (x w y : ℚ) (a c : ℝ)

/-- The rational values with the cut input translated by `d`. -/
noncomputable def movedData (d : ℝ) (ω : r.Ω) : Data :=
  data (fun s => limF r x w a (s + d) ω) (fun s => limG r x w a (s + d) ω)
    (fun s => limF r w y (s + d) c ω) (fun s => limG r w y (s + d) c ω)

/-- The rational values with the constants of a translation by `d` added. -/
noncomputable def raisedData (d : ℝ) (ω : r.Ω) : Data :=
  data (fun s => limF r x w a s ω + -(d / (w - x)))
    (fun s => limG r x w a s ω + d / (w - x))
    (fun s => limF r w y s c ω + d / (y - w))
    (fun s => limG r w y s c ω + -(d / (y - w)))

lemma measurable_movedData (d : ℝ) : Measurable (movedData r x w y a c d) :=
  (Measurable.of_eval fun _ => measurable_limF r _ _ _ _).prodMk
    ((Measurable.of_eval fun _ => measurable_limG r _ _ _ _).prodMk
      ((Measurable.of_eval fun _ => measurable_limF r _ _ _ _).prodMk
        (Measurable.of_eval fun _ => measurable_limG r _ _ _ _)))

lemma measurable_raisedData (d : ℝ) : Measurable (raisedData r x w y a c d) :=
  (Measurable.of_eval fun _ => (measurable_limF r _ _ _ _).add_const _).prodMk
    ((Measurable.of_eval fun _ => (measurable_limG r _ _ _ _).add_const _).prodMk
      ((Measurable.of_eval fun _ => (measurable_limF r _ _ _ _).add_const _).prodMk
        (Measurable.of_eval fun _ => (measurable_limG r _ _ _ _).add_const _)))

lemma measurable_resid (u v : ℚ) (α γ : ℝ) :
    Measurable fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) u v (p.1 + α) (p.2 + γ) ω :=
  Measurable.of_eval fun _ =>
    ((measurable_limF r _ _ _ _).sub_const _).prodMk ((measurable_limG r _ _ _ _).sub_const _)

lemma map_moved (𝓜 : Set Model) (indep : IndepStmt 𝓜) (shiftIn : ShiftInputStmt 𝓜) {b B κ : ℝ} {q : ℝ → ℝ}
    (hS : ScaleHyp 𝓜 lam b B κ q S) (hφ : StrictMono φ) (hxw : x < w) (hwy : w < y) (d : ℝ) :
    r.P.map (movedData r x w y a c d) = r.P.map (raisedData r x w y a c d) := by
  set X : r.Ω → (ℚ → ℝ) × (ℚ → ℝ) := fun ω =>
    (fun s => limF r x w a (s + d) ω, fun s => limG r x w a (s + d) ω) with hXdef
  set X' : r.Ω → (ℚ → ℝ) × (ℚ → ℝ) := fun ω =>
    (fun s => limF r x w a s ω + -(d / (w - x)), fun s => limG r x w a s ω + d / (w - x))
    with hX'def
  set Y : r.Ω → (ℚ → ℝ) × (ℚ → ℝ) := fun ω =>
    (fun s => limF r w y (s + d) c ω, fun s => limG r w y (s + d) c ω) with hYdef
  set Y' : r.Ω → (ℚ → ℝ) × (ℚ → ℝ) := fun ω =>
    (fun s => limF r w y s c ω + d / (y - w), fun s => limG r w y s c ω + -(d / (y - w)))
    with hY'def
  have mX : Measurable X :=
    (Measurable.of_eval fun _ => measurable_limF r _ _ _ _).prodMk
      (Measurable.of_eval fun _ => measurable_limG r _ _ _ _)
  have mY : Measurable Y :=
    (Measurable.of_eval fun _ => measurable_limF r _ _ _ _).prodMk
      (Measurable.of_eval fun _ => measurable_limG r _ _ _ _)
  have mX' : Measurable X' :=
    (Measurable.of_eval fun _ => (measurable_limF r _ _ _ _).add_const _).prodMk
      (Measurable.of_eval fun _ => (measurable_limG r _ _ _ _).add_const _)
  have mY' : Measurable Y' :=
    (Measurable.of_eval fun _ => (measurable_limF r _ _ _ _).add_const _).prodMk
      (Measurable.of_eval fun _ => (measurable_limG r _ _ _ _).add_const _)
  -- input stationarity on each side
  have eX : r.P.map X = r.P.map X' := by
    have h := shiftIn lam b B κ q S hS φ hφ r x w hxw 0 d
    let Θ : (ℝ × ℝ → ℝ × ℝ) → (ℚ → ℝ) × (ℚ → ℝ) := fun f =>
      (fun s => (f (a, s)).1 + (a - (s + d)) / (w - x),
        fun s => (f (a, s)).2 + ((s + d) - a) / (w - x))
    have mΘ : Measurable Θ :=
      (Measurable.of_eval fun _ => (measurable_pi_apply _).fst.add_const _).prodMk
        (Measurable.of_eval fun _ => (measurable_pi_apply _).snd.add_const _)
    have m0 : Measurable fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) x w p.1 p.2 ω := by
      simpa using measurable_resid r x w 0 0
    have e1 : Θ ∘ (fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) x w (p.1 + 0) (p.2 + d) ω)
        = X := by
      funext ω
      refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;>
        simp only [Θ, hXdef, Function.comp_apply, resid, add_zero] <;> ring
    have e2 : Θ ∘ (fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) x w p.1 p.2 ω) = X' := by
      funext ω
      refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;>
        simp only [Θ, hX'def, Function.comp_apply, resid] <;> ring
    rw [← e1, ← e2, ← Measure.map_map mΘ (measurable_resid r x w 0 d),
      ← Measure.map_map mΘ m0, h]
  have eY : r.P.map Y = r.P.map Y' := by
    have h := shiftIn lam b B κ q S hS φ hφ r w y hwy d 0
    let Θ : (ℝ × ℝ → ℝ × ℝ) → (ℚ → ℝ) × (ℚ → ℝ) := fun f =>
      (fun s => (f (s, c)).1 + ((s + d) - c) / (y - w),
        fun s => (f (s, c)).2 + (c - (s + d)) / (y - w))
    have mΘ : Measurable Θ :=
      (Measurable.of_eval fun _ => (measurable_pi_apply _).fst.add_const _).prodMk
        (Measurable.of_eval fun _ => (measurable_pi_apply _).snd.add_const _)
    have m0 : Measurable fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) w y p.1 p.2 ω := by
      simpa using measurable_resid r w y 0 0
    have e1 : Θ ∘ (fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) w y (p.1 + d) (p.2 + 0) ω)
        = Y := by
      funext ω
      refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;>
        simp only [Θ, hYdef, Function.comp_apply, resid, add_zero] <;> ring
    have e2 : Θ ∘ (fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) w y p.1 p.2 ω) = Y' := by
      funext ω
      refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;>
        simp only [Θ, hY'def, Function.comp_apply, resid] <;> ring
    rw [← e1, ← e2, ← Measure.map_map mΘ (measurable_resid r w y d 0),
      ← Measure.map_map mΘ m0, h]
  -- independence of the two sides
  have hmono : StrictMono ![x, w, y] := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · simpa using hxw
    · simpa using hwy
  have hind := (indep lam b B κ q S hS φ hφ r 2 ![x, w, y] hmono).indepFun
    (i := 0) (j := 1) (by decide)
  let s₀ : {s : ℚ × ℚ // ![x, w, y] (Fin.castSucc (0 : Fin 2)) ≤ s.1 ∧ s.1 < s.2 ∧
      s.2 ≤ ![x, w, y] (Fin.succ (0 : Fin 2))} := ⟨(x, w), le_rfl, hxw, le_rfl⟩
  let s₁ : {s : ℚ × ℚ // ![x, w, y] (Fin.castSucc (1 : Fin 2)) ≤ s.1 ∧ s.1 < s.2 ∧
      s.2 ≤ ![x, w, y] (Fin.succ (1 : Fin 2))} := ⟨(w, y), le_rfl, hwy, le_rfl⟩
  have hXY : IndepFun X Y r.P := by
    refine hind.comp
      (φ := fun f => (fun s : ℚ => (f s₀ a (s + d)).1, fun s : ℚ => (f s₀ a (s + d)).2))
      (ψ := fun f => (fun s : ℚ => (f s₁ (s + d) c).1, fun s : ℚ => (f s₁ (s + d) c).2)) ?_ ?_
    all_goals refine (Measurable.of_eval fun _ => ?_).prodMk (Measurable.of_eval fun _ => ?_)
    all_goals fun_prop
  have hXY' : IndepFun X' Y' r.P := by
    refine hind.comp
      (φ := fun f => (fun s : ℚ => (f s₀ a s).1 + -(d / (w - x)),
        fun s : ℚ => (f s₀ a s).2 + d / (w - x)))
      (ψ := fun f => (fun s : ℚ => (f s₁ s c).1 + d / (y - w),
        fun s : ℚ => (f s₁ s c).2 + -(d / (y - w)))) ?_ ?_
    all_goals refine (Measurable.of_eval fun _ => ?_).prodMk (Measurable.of_eval fun _ => ?_)
    all_goals fun_prop
  have hpair := map_pair_eq mX mX' mY mY' hXY hXY' eX eY
  let Ψ : ((ℚ → ℝ) × (ℚ → ℝ)) × ((ℚ → ℝ) × (ℚ → ℝ)) → Data := fun z =>
    (z.1.1, z.1.2, z.2.1, z.2.2)
  have mΨ : Measurable Ψ :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
  have e1 : movedData r x w y a c d = Ψ ∘ fun ω => (X ω, Y ω) := rfl
  have e2 : raisedData r x w y a c d = Ψ ∘ fun ω => (X' ω, Y' ω) := rfl
  rw [e1, e2, ← Measure.map_map mΨ (mX.prodMk mY), ← Measure.map_map mΨ (mX'.prodMk mY'), hpair]

end Paths

end L10bAux

open L10b0Aux L10bAux in
/-- Level zero is almost surely not exceptional. -/
theorem L10b_holds (𝓜 : Set Model) : L10b 𝓜 := by
  intro ext rises indep shiftIn crossing box tails _ lam b B κ q S hS φ hφ r x w y hxw hwy a c
  have hreg := ae_regular 𝓜 ext rises box tails hS hφ r x w y hxw hwy a c
  set E : ℝ → Set r.Ω := fun u => {ω | (pathData r x w y a c ω, u) ∈ Phi} with hE
  -- every level is exceptional with the same probability
  have hsame : ∀ u, r.P (E u) = r.P (E 0) := by
    intro u
    have hxw' : (0 : ℝ) < w - x := sub_pos.2 (by exact_mod_cast hxw)
    have hwy' : (0 : ℝ) < y - w := sub_pos.2 (by exact_mod_cast hwy)
    set k : ℝ := 1 / (w - x) + 1 / (y - w) with hk
    have hk0 : 0 < k := by positivity
    set d : ℝ := -u / k with hd
    have hsum : u + (d / (w - x) + d / (y - w)) = 0 := by
      have : d / (w - x) + d / (y - w) = d * k := by rw [hk]; ring
      rw [this, hd, div_mul_cancel₀ _ hk0.ne', add_neg_cancel]
    have hA : MeasurableSet {z : Data | (z, (0 : ℝ)) ∈ Phi} :=
      (measurable_prodMk_right (y := (0 : ℝ))) measurableSet_Phi
    have h1 : r.P (E 0) = r.P (movedData r x w y a c d ⁻¹' {z | (z, (0 : ℝ)) ∈ Phi}) := by
      refine measure_congr ?_
      filter_upwards [hreg] with ω R
      refine propext ?_
      change (pathData r x w y a c ω, (0 : ℝ)) ∈ Phi ↔ (movedData r x w y a c d ω, (0 : ℝ)) ∈ Phi
      exact (exc_iff R 0).symm.trans ((exc_shift R d 0).symm.trans
        (exc_iff (regular_shift R d) 0))
    have h2 : r.P (raisedData r x w y a c d ⁻¹' {z | (z, (0 : ℝ)) ∈ Phi}) = r.P (E u) := by
      refine measure_congr ?_
      filter_upwards [hreg] with ω R
      refine propext ?_
      change (raisedData r x w y a c d ω, (0 : ℝ)) ∈ Phi ↔ (pathData r x w y a c ω, u) ∈ Phi
      exact (exc_iff (regular_const R _ _ _ _) 0).symm.trans
        ((exc_const _ _ _ _ u hsum).trans (exc_iff R u))
    rw [← h2, h1, ← Measure.map_apply (measurable_movedData r x w y a c d) hA,
      ← Measure.map_apply (measurable_raisedData r x w y a c d) hA,
      map_moved (𝓜 := 𝓜) r x w y a c indep shiftIn hS hφ hxw hwy d]
  -- the exceptional pairs are a null set
  have hm : Measurable fun z : r.Ω × ℝ => (pathData r x w y a c z.1, z.2) :=
    ((measurable_pathData r x w y a c).comp measurable_fst).prodMk measurable_snd
  have hzero : (r.P.prod volume) ((fun z : r.Ω × ℝ => (pathData r x w y a c z.1, z.2)) ⁻¹' Phi)
      = 0 := by
    rw [Measure.prod_apply (hm measurableSet_Phi), lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [hreg] with ω R
    have hcount := (crossing _ _ _ R.usc R.small R.bot R.top R.ag R.ah).2
    refine Set.Countable.measure_zero (hcount.mono fun u hu => ?_) volume
    exact (exc_iff R u).2 hu
  rw [Measure.prod_apply_symm (hm measurableSet_Phi)] at hzero
  have hconst : ∫⁻ u, r.P (E u) = 0 := hzero
  simp only [hsame] at hconst
  rw [lintegral_const, Real.volume_univ] at hconst
  have h0 : r.P (E 0) = 0 := by
    rcases mul_eq_zero.1 hconst with h | h
    · exact h
    · exact absurd h ENNReal.top_ne_zero
  filter_upwards [hreg, measure_eq_zero_iff_ae_notMem.1 h0] with ω R hω
  have hne : ¬ Exc (fun s => limF r x w a s ω) (fun s => limG r x w a s ω)
      (fun s => limF r w y s c ω) (fun s => limG r w y s c ω) 0 :=
    fun h => hω ((exc_iff R 0).1 h)
  simp only [Exc, not_or, not_not] at hne
  exact hne

end ArwHyper
