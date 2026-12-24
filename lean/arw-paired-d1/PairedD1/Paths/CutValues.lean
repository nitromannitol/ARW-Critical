/-
The path inequality at cut values: finite-dimensional convergence of the maps with the cut data,
the uniform bound on positive increases, and limits from below in the limit.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-! ### The discrete maps -/

lemma CutValuesStmt_resp (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    resp lam θ ω u m a c = respS (balanced (lam.rho) θ) ω u m a c := by
  unfold resp respS outS
  split_ifs <;> rfl

lemma CutValuesStmt_compZ {g : LineEnv → ℤ} (hg : Measurable g) (f : ℤ → LineEnv → ℤ)
    (hf : ∀ z, Measurable (f z)) : Measurable fun ω => f (g ω) ω := by
  intro s hs
  have e : (fun ω => f (g ω) ω) ⁻¹' s = ⋃ z : ℤ, (g ⁻¹' {z}) ∩ (f z ⁻¹' s) := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion fun z => (hg (measurableSet_singleton z)).inter (hf z hs)

lemma CutValuesStmt_count (s : ℤ) (T : Set Bool) (ℓ : ℤ) :
    Measurable fun ω : LineEnv => count (ω.1 s) T ℓ := by
  classical
  have h : ∀ k : ℤ, Measurable fun ω : LineEnv => if ω.1 s k ∈ T then (1 : ℤ) else 0 := by
    intro k
    have hm : Measurable fun ω : LineEnv => ω.1 s k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply s).comp measurable_fst)
    exact Measurable.ite (hm (MeasurableSet.of_discrete (s := T))) measurable_const
      measurable_const
  unfold count
  exact (Finset.measurable_sum _ fun k _ => h k).sub (Finset.measurable_sum _ fun k _ => h k)

lemma CutValuesStmt_ysol (hMeas : MeasOut) (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ) (i : Fin m) :
    Measurable fun ω => ysolS h ω u m a c i := by
  have hz : Measurable fun ω => zsolS h ω u m a c i :=
    (measurable_pi_apply i).comp (hMeas h u m a c).2
  have e : (fun ω => ysolS h ω u m a c i) = fun ω => zsolS h ω u m a c i
      - (fun z (ω : LineEnv) => if ω.2 (u + 1 + i.1) z = true then (1 : ℤ) else 0)
          (zsolS h ω u m a c i) ω := rfl
  rw [e]
  refine hz.sub (CutValuesStmt_compZ hz
    (fun z (ω : LineEnv) => if ω.2 (u + 1 + i.1) z = true then (1 : ℤ) else 0) fun z => ?_)
  have hm : Measurable fun ω : LineEnv => ω.2 (u + 1 + i.1) z :=
    (measurable_pi_apply z).comp ((measurable_pi_apply _).comp measurable_snd)
  exact Measurable.ite (hm (measurableSet_singleton true)) measurable_const measurable_const

lemma CutValuesStmt_discMeas (hMeas : MeasOut) (lam : Model) (θ : ℝ) (S : Scales) (j : ℕ) (e : Eval) :
    Measurable fun ω => disc lam θ S j e ω := by
  unfold disc discAt
  simp only [CutValuesStmt_resp, respS]
  refine Measurable.prodMk (Measurable.div_const ?_ _) (Measurable.div_const ?_ _)
  · exact (measurable_of_countable (fun z : ℤ × ℤ => (((⌊S.inUnit j * e.a⌋ - z.1 : ℤ)) : ℝ))).comp
      (hMeas _ _ _ _ _).1
  · exact (measurable_of_countable (fun z : ℤ × ℤ => (((⌊S.inUnit j * e.c⌋ - z.2 : ℤ)) : ℝ))).comp
      (hMeas _ _ _ _ _).1

lemma CutValuesStmt_cutMeas (hMeas : MeasOut) (lam : Model) (θ : ℝ) (S : Scales) (j : ℕ) (g : CutAt) :
    Measurable fun ω => discCut lam θ S j g ω := by
  unfold discCut
  dsimp only
  split_ifs with h
  · have hy : ∀ (i : Fin ((⌊(S.n j : ℚ) * g.y⌋ - ⌊(S.n j : ℚ) * g.x⌋).toNat)) (s : ℤ)
        (T : Set Bool), Measurable fun ω : LineEnv =>
        count (ω.1 s) T (sol lam θ ω ⌊(S.n j : ℚ) * g.x⌋
          (⌊(S.n j : ℚ) * g.y⌋ - ⌊(S.n j : ℚ) * g.x⌋).toNat ⌊S.inUnit j * g.a⌋
          ⌊S.inUnit j * g.c⌋ i) := by
      intro i s T
      exact CutValuesStmt_compZ (CutValuesStmt_ysol hMeas (balanced (lam.rho) θ) _ _ _ _ i)
        (fun z ω => count (ω.1 s) T z) fun z => CutValuesStmt_count s T z
    refine Measurable.prodMk (Measurable.div_const ?_ _) (Measurable.div_const ?_ _)
    · exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hy _ _ _)
    · exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp ((hy _ _ _).sub (hy _ _ _))
  · exact measurable_const

lemma CutValuesStmt_cut (lam : Model) (θ : ℝ) (S : Scales) (j : ℕ) (g : CutAt) (ω : LineEnv) (u : ℤ)
    (k m : ℕ) (hu : u = ⌊(S.n j : ℚ) * g.x⌋) (hk : k = (⌊(S.n j : ℚ) * g.w⌋ - u).toNat)
    (hm : m = (⌊(S.n j : ℚ) * g.y⌋ - u).toNat) (h0 : 0 < k) (h1 : k < m) :
    discCut lam θ S j g ω
      = ((cutL (balanced (lam.rho) θ) ω u m ⌊S.inUnit j * g.a⌋ ⌊S.inUnit j * g.c⌋ k : ℝ)
          / S.inUnit j,
        ((cutL (balanced (lam.rho) θ) ω u m ⌊S.inUnit j * g.a⌋ ⌊S.inUnit j * g.c⌋ k
          - cutR (balanced (lam.rho) θ) ω u m ⌊S.inUnit j * g.a⌋ ⌊S.inUnit j * g.c⌋ k : ℤ)
          : ℝ) / S.unit j) := by
  subst hk hm hu
  unfold discCut
  dsimp only
  rw [dite_eq_left ⟨h0, h1⟩]
  unfold cutL cutR
  rw [dite_eq_left h1, ite_eq_right (Nat.pos_iff_ne_zero.1 h0), dite_eq_left (lt_of_le_of_lt (Nat.sub_le _ _) h1)]
  rfl

/-- At one level: the cut data are the actual inputs of the portion `(s, t]`, up to the shift of
the left input by the cut flux, and the responses there are the two cut fluxes. -/
lemma CutValuesStmt_ids (hRes : Restriction) {ω : LineEnv} (hω : GoodEnv ω) (lam : Model)
    (S : Scales) (j : ℕ) (x y a c s t : ℚ) (hxy : x < y) (hst : s < t) (hxs : x ≤ s)
    (hty : t ≤ y) (hn : 0 < S.n j) (hQ : 0 < S.unit j)
    (F0 : ⌊(S.n j : ℚ) * x⌋ < ⌊(S.n j : ℚ) * y⌋)
    (F1 : x < s → ⌊(S.n j : ℚ) * x⌋ < ⌊(S.n j : ℚ) * s⌋)
    (F2 : ⌊(S.n j : ℚ) * s⌋ < ⌊(S.n j : ℚ) * y⌋)
    (F3 : ⌊(S.n j : ℚ) * x⌋ < ⌊(S.n j : ℚ) * t⌋)
    (F4 : t < y → ⌊(S.n j : ℚ) * t⌋ < ⌊(S.n j : ℚ) * y⌋)
    (e0 : Eval) (he0 : e0 = ⟨x, y, hxy, a, c⟩) (g0 g1 : CutAt)
    (hg0 : g0.x = x ∧ g0.y = y ∧ g0.a = a ∧ g0.c = c ∧ (x < s → g0.w = s))
    (hg1 : g1.x = x ∧ g1.y = y ∧ g1.a = a ∧ g1.c = c ∧ (t < y → g1.w = t))
    (α β U V : ℝ)
    (hα : α = if x < s then (discCut lam (S.θ j) S j g0 ω).1 else (a : ℝ))
    (hβ : β = if t < y then (discCut lam (S.θ j) S j g1 ω).1 else (c : ℝ))
    (hU : U = if x < s then (discCut lam (S.θ j) S j g0 ω).2
      else -(disc lam (S.θ j) S j e0 ω).1)
    (hV : V = if t < y then (discCut lam (S.θ j) S j g1 ω).2
      else (disc lam (S.θ j) S j e0 ω).2) :
    ∃ (X1 X2 : ℤ) (w : ℝ), |w| ≤ |U| ∧ X1 = ⌊S.inUnit j * (α - w / S.n j)⌋ ∧
      X2 = ⌊S.inUnit j * β⌋ ∧ discAt lam (S.θ j) S j s t X1 X2 ω = (-U, V) := by
  obtain ⟨hg0x, hg0y, hg0a, hg0c, hg0w⟩ := hg0
  obtain ⟨hg1x, hg1y, hg1a, hg1c, hg1w⟩ := hg1
  set u0 : ℤ := ⌊(S.n j : ℚ) * x⌋ with hu0
  set k : ℕ := (⌊(S.n j : ℚ) * s⌋ - u0).toNat with hk
  set k' : ℕ := (⌊(S.n j : ℚ) * t⌋ - u0).toNat with hk'
  set m : ℕ := (⌊(S.n j : ℚ) * y⌋ - u0).toNat with hm
  set h := balanced (lam.rho) (S.θ j) with hh
  set A : ℤ := ⌊S.inUnit j * (a : ℝ)⌋ with hA
  set C : ℤ := ⌊S.inUnit j * (c : ℝ)⌋ with hC
  have hxs' : u0 ≤ ⌊(S.n j : ℚ) * s⌋ :=
    Int.floor_le_floor (mul_le_mul_of_nonneg_left hxs (Nat.cast_nonneg _))
  have hst' : ⌊(S.n j : ℚ) * s⌋ ≤ ⌊(S.n j : ℚ) * t⌋ :=
    Int.floor_le_floor (mul_le_mul_of_nonneg_left hst.le (Nat.cast_nonneg _))
  have hty' : ⌊(S.n j : ℚ) * t⌋ ≤ ⌊(S.n j : ℚ) * y⌋ :=
    Int.floor_le_floor (mul_le_mul_of_nonneg_left hty (Nat.cast_nonneg _))
  have hkk' : k ≤ k' := by omega
  have hk'm : k' ≤ m := by omega
  have hkm : k < m := by omega
  have hm0 : 0 < m := by omega
  have hD : S.inUnit j = S.n j * S.unit j := rfl
  have hD0 : 0 < S.inUnit j := by
    rw [hD]
    exact mul_pos (Nat.cast_pos.2 hn) hQ
  have hL0 : cutL h ω u0 m A C 0 = (outS h ω u0 m A C).1 := by
    unfold cutL outS
    rw [dite_eq_left hm0, dite_eq_left hm0]
    simp only [Nat.cast_zero, add_zero]
  have hR0 : cutR h ω u0 m A C 0 = A := by
    unfold cutR
    rw [ite_eq_left rfl]
  have hLm : cutL h ω u0 m A C m = C := by
    unfold cutL
    rw [dite_eq_right (lt_irrefl m)]
  have hRm : cutR h ω u0 m A C m = (outS h ω u0 m A C).2 := by
    unfold cutR outS
    rw [ite_eq_right (Nat.pos_iff_ne_zero.1 hm0), dite_eq_left (Nat.sub_lt hm0 Nat.one_pos), dite_eq_left hm0]
  have he : disc lam (S.θ j) S j e0 ω
      = (((A - (outS h ω u0 m A C).1 : ℤ) : ℝ) / S.unit j,
        ((C - (outS h ω u0 m A C).2 : ℤ) : ℝ) / S.unit j) := by
    subst he0
    unfold disc discAt
    dsimp only
    rw [CutValuesStmt_resp]
    rfl
  have c0 : x < s → discCut lam (S.θ j) S j g0 ω
      = ((cutL h ω u0 m A C k : ℝ) / S.inUnit j,
        ((cutL h ω u0 m A C k - cutR h ω u0 m A C k : ℤ) : ℝ) / S.unit j) := by
    intro hx
    have hk0 : 0 < k := by
      have := F1 hx
      omega
    have := CutValuesStmt_cut lam (S.θ j) S j g0 ω u0 k m (by rw [hg0x]) (by rw [hg0w hx])
      (by rw [hg0y]) hk0 hkm
    rwa [hg0a, hg0c] at this
  have c1 : t < y → discCut lam (S.θ j) S j g1 ω
      = ((cutL h ω u0 m A C k' : ℝ) / S.inUnit j,
        ((cutL h ω u0 m A C k' - cutR h ω u0 m A C k' : ℤ) : ℝ) / S.unit j) := by
    intro hx
    have hk0 : 0 < k' := by omega
    have hk1 : k' < m := by
      have := F4 hx
      omega
    have := CutValuesStmt_cut lam (S.θ j) S j g1 ω u0 k' m (by rw [hg1x]) (by rw [hg1w hx])
      (by rw [hg1y]) hk0 hk1
    rwa [hg1a, hg1c] at this
  have hk0 : ¬ x < s → k = 0 := by
    intro hx
    have : s = x := le_antisymm (not_lt.1 hx) hxs
    rw [hk, this, ← hu0]
    simp
  have hk'm' : ¬ t < y → k' = m := by
    intro hx
    have : t = y := le_antisymm hty (not_lt.1 hx)
    rw [hk', hm, this]
  have eU : U = ((cutL h ω u0 m A C k - cutR h ω u0 m A C k : ℤ) : ℝ) / S.unit j := by
    rw [hU]
    split_ifs with hx
    · rw [c0 hx]
    · rw [he, hk0 hx, hL0, hR0]
      push_cast
      ring
  have eV : V = ((cutL h ω u0 m A C k' - cutR h ω u0 m A C k' : ℤ) : ℝ) / S.unit j := by
    rw [hV]
    split_ifs with hx
    · rw [c1 hx]
    · rw [he, hk'm' hx, hLm, hRm]
  have eX2 : cutL h ω u0 m A C k' = ⌊S.inUnit j * β⌋ := by
    rw [hβ]
    split_ifs with hx
    · rw [c1 hx]
      dsimp only
      rw [mul_div_cancel₀ _ hD0.ne', Int.floor_intCast]
    · rw [hk'm' hx, hLm]
  have hdisc : discAt lam (S.θ j) S j s t (cutR h ω u0 m A C k) (cutL h ω u0 m A C k') ω
      = (-U, V) := by
    have hs1 : ⌊(S.n j : ℚ) * s⌋ = u0 + k := by omega
    have hs2 : (⌊(S.n j : ℚ) * t⌋ - (u0 + k)).toNat = k' - k := by omega
    have hr := hRes ω hω h u0 m A C k k' hkk' hk'm
    unfold discAt
    dsimp only
    rw [hs1, hs2, CutValuesStmt_resp, ← hh]
    unfold respS
    rw [hr, eU, eV]
    refine Prod.ext ?_ rfl
    dsimp only
    push_cast
    ring
  by_cases hx : x < s
  · refine ⟨_, _, U, le_rfl, ?_, eX2, hdisc⟩
    have key : S.inUnit j * (α - U / S.n j) = (cutR h ω u0 m A C k : ℝ) := by
      rw [hα, ite_eq_left hx, c0 hx, eU, hD]
      dsimp only
      have hn0 : (S.n j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast
      field_simp
      ring
    rw [key, Int.floor_intCast]
  · refine ⟨_, _, 0, by rw [abs_zero]; exact abs_nonneg _, ?_, eX2, hdisc⟩
    rw [hk0 hx, hR0, hα, ite_eq_right hx, zero_div, sub_zero]

/-! ### Rounding of the inputs -/

lemma CutValuesStmt_floor {D z z' δ δ0 M : ℝ} (hD : 1 ≤ D) (hDδ : 2 ≤ D * δ) (hδ : 2 * δ ≤ δ0)
    (h0 : 0 ≤ z' - z) (h1 : z' - z ≤ 3 * δ / 2) (hz : |z| ≤ M) (hz' : |z'| ≤ M) :
    ⌊D * z⌋ ≤ ⌊D * z'⌋ ∧ (⌊D * z'⌋ : ℝ) - ⌊D * z⌋ ≤ δ0 * D ∧
      |(⌊D * z⌋ : ℝ)| ≤ (M + 1) * D ∧ |(⌊D * z'⌋ : ℝ)| ≤ (M + 1) * D := by
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hb : ∀ w : ℝ, |w| ≤ M → |(⌊D * w⌋ : ℝ)| ≤ (M + 1) * D := by
    intro w hw
    obtain ⟨l, u⟩ := abs_le.1 hw
    have a1 : D * w ≤ D * M := mul_le_mul_of_nonneg_left u hD0
    have a2 : D * (-M) ≤ D * w := mul_le_mul_of_nonneg_left l hD0
    have a3 := Int.floor_le (D * w)
    have a4 := Int.lt_floor_add_one (D * w)
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_left (by linarith) hD0), ?_, hb z hz,
    hb z' hz'⟩
  have a1 := Int.floor_le (D * z')
  have a2 := Int.lt_floor_add_one (D * z)
  have a3 : D * (z' - z) ≤ D * (3 * δ / 2) := mul_le_mul_of_nonneg_left h1 hD0
  have a4 : D * (2 * δ) ≤ D * δ0 := mul_le_mul_of_nonneg_left hδ hD0
  nlinarith

/-! ### The windows -/

/-- The open condition at one rational point `p`: cut inputs in a window on the side `σ` of `p`,
and a response at `p` on the wrong side of the cut flux. -/
def CutValuesStmt_Win (σ M0 K δ η ε : ℝ) (α β U V : ℝ) (p : ℚ × ℚ) (w : ℝ × ℝ) : Prop :=
  |α| < M0 ∧ |β| < M0 ∧ |U| < K ∧ |V| < K ∧
    η < σ * (α - p.1) ∧ σ * (α - p.1) < δ ∧ η < σ * (β - p.2) ∧ σ * (β - p.2) < δ ∧
    (ε < -σ * (w.1 + U) ∨ ε < -σ * (w.2 - V))

abbrev CutValuesStmt_E (N : ℕ) : Type := (ℝ × ℝ) × (ℝ × ℝ) × (Fin N → ℝ × ℝ)

def CutValuesStmt_set {N : ℕ} (σ M0 K δ ε : ℝ) (p : Fin N → ℚ × ℚ) (i : Fin N → ℕ) (k : Fin N) :
    Set (CutValuesStmt_E N) :=
  {z | CutValuesStmt_Win σ M0 K δ (δ / 2 ^ (i k + 1)) ε z.1.1 z.1.2 z.2.1.1 z.2.1.2 (p k)
    (z.2.2 k)}

lemma CutValuesStmt_open {N : ℕ} (σ M0 K δ ε : ℝ) (p : Fin N → ℚ × ℚ) (i : Fin N → ℕ)
    (k : Fin N) : IsOpen (CutValuesStmt_set σ M0 K δ ε p i k) := by
  unfold CutValuesStmt_set CutValuesStmt_Win
  simp only [ofPred_and, ofPred_or]
  repeat' first
    | apply IsOpen.inter
    | apply IsOpen.union
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

/-! ### One evaluation system -/

set_option maxHeartbeats 2000000 in
theorem CutValuesStmt_fixed (𝓜 : Set Model) (hGood : GoodAE 𝓜) (hMeas : MeasOut) (hRes : Restriction)
    {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ}
    {R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (hL : IsLimitFamily P F G R lam κ q S φ)
    (x y a c s t : ℚ) (hxy : x < y) (hxs : x ≤ s) (hst : s < t) (hty : t ≤ y) :
    ∀ᵐ ω ∂P, PathIneq F G ω s t (cutIn R x y a c s ω) (cutIn R x y a c t ω)
      (cutVal F G R x y a c s ω) (cutVal F G R x y a c t ω) := by
  set α : Ω → ℝ := fun ω => cutIn R x y a c s ω with hα
  set β : Ω → ℝ := fun ω => cutIn R x y a c t ω with hβ
  set U : Ω → ℝ := fun ω => cutVal F G R x y a c s ω with hU
  set V : Ω → ℝ := fun ω => cutVal F G R x y a c t ω with hV
  have hsy : s < y := lt_of_lt_of_le hst hty
  have hxt : x < t := lt_of_le_of_lt hxs hst
  -- the two dummy cuts stand where an end of `(s, t]` is an end of `(x, y]`
  set ws : ℚ := if x < s then s else (x + y) / 2 with hws
  set wt : ℚ := if t < y then t else (x + y) / 2 with hwt
  have hws1 : x < ws ∧ ws < y := by
    rw [hws]
    split_ifs with h
    · exact ⟨h, hsy⟩
    · constructor <;> linarith
  have hwt1 : x < wt ∧ wt < y := by
    rw [hwt]
    split_ifs with h
    · exact ⟨hxt, h⟩
    · constructor <;> linarith
  set e0 : Eval := ⟨x, y, hxy, a, c⟩ with he0
  set g : Fin 2 → CutAt := ![⟨x, ws, y, hws1.1, hws1.2, a, c⟩, ⟨x, wt, y, hwt1.1, hwt1.2, a, c⟩]
    with hg
  have hn : Tendsto (fun j => (S.n (φ j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hS.n_top.comp hφ.tendsto_atTop)
  have hnN : Tendsto (fun j => S.n (φ j)) atTop atTop := hS.n_top.comp hφ.tendsto_atTop
  have hunit : Tendsto S.unit atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hS.low_top
    filter_upwards [hS.n_top.eventually_ge_atTop 1] with j hj
    have hr := (hS.ratio j 1 (S.n j) le_rfl hj).2
    have h1 : (((1 : ℕ) : ℝ) / (S.n j : ℝ)) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
      rw [Nat.cast_one]
      exact div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg _)
    exact (div_le_one (hS.pos j _ hj)).1 (le_trans hr h1)
  have hD : Tendsto (fun j => S.inUnit (φ j)) atTop atTop :=
    hn.atTop_mul_atTop₀ (hunit.comp hφ.tendsto_atTop)
  have hfl : ∀ z w : ℚ, z < w → ∀ᶠ j in atTop,
      ⌊(S.n (φ j) : ℚ) * z⌋ < ⌊(S.n (φ j) : ℚ) * w⌋ := by
    intro z w hzw
    have : Tendsto (fun j => (S.n (φ j) : ℚ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hnN
    filter_upwards [this.eventually_ge_atTop (1 / (w - z))] with j hj
    have h1 : 1 ≤ (S.n (φ j) : ℚ) * (w - z) := by
      have := mul_le_mul_of_nonneg_right hj (sub_pos.2 hzw).le
      rwa [div_mul_cancel₀ _ (sub_pos.2 hzw).ne'] at this
    have h2 : (S.n (φ j) : ℚ) * z + 1 ≤ (S.n (φ j) : ℚ) * w := by
      rw [mul_sub] at h1
      linarith
    have h3 := Int.floor_le_floor h2
    rw [Int.floor_add_one] at h3
    omega
  -- the discrete and the limit vectors
  set Φ : ∀ N : ℕ, (Fin (N + 1) → ℝ × ℝ) × (Fin 2 → ℝ × ℝ) → CutValuesStmt_E N := fun N z =>
    ((if x < s then (z.2 0).1 else (a : ℝ), if t < y then (z.2 1).1 else (c : ℝ)),
      (if x < s then (z.2 0).2 else -(z.1 0).1, if t < y then (z.2 1).2 else (z.1 0).2),
      fun k => z.1 k.succ) with hΦ
  have hΦc : ∀ N, Continuous (Φ N) := by
    intro N
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_)
      (Continuous.prodMk (Continuous.prodMk ?_ ?_) (continuous_pi fun k => ?_))
    all_goals first
      | fun_prop
      | (split_ifs <;> fun_prop)
  set e : ∀ (N : ℕ), (Fin N → ℚ × ℚ) → Fin (N + 1) → Eval := fun N p =>
    Fin.cons e0 (fun k => ⟨s, t, hst, ((p k).1 : ℝ), ((p k).2 : ℝ)⟩) with he
  set Y : ∀ (N : ℕ), (Fin N → ℚ × ℚ) → ℕ → LineEnv → CutValuesStmt_E N := fun N p j ω =>
    Φ N (fun i => disc lam (S.θ (φ j)) S (φ j) (e N p i) ω,
      fun i => discCut lam (S.θ (φ j)) S (φ j) (g i) ω) with hY
  set X : ∀ (N : ℕ), (Fin N → ℚ × ℚ) → Ω → CutValuesStmt_E N := fun N p ω =>
    ((α ω, β ω), (U ω, V ω),
      fun k => (F s t (p k).1 (p k).2 ω, G s t (p k).1 (p k).2 ω)) with hX
  have hFm : ∀ (z w : ℚ), z < w → ∀ a' c' : ℝ, Measurable fun ω => F z w a' c' ω :=
    fun z w h a' c' => (hL.measF z w h).comp (measurable_prodMk_left (x := (a', c')))
  have hGm : ∀ (z w : ℚ), z < w → ∀ a' c' : ℝ, Measurable fun ω => G z w a' c' ω :=
    fun z w h a' c' => (hL.measG z w h).comp (measurable_prodMk_left (x := (a', c')))
  have hGR : ∀ (w : ℚ) (hw : x < w ∧ w < y),
      Measurable fun ω => G x w a (R x w y a c ω) ω := by
    intro w hw
    exact (hL.measG x w hw.1).comp
      ((measurable_const.prodMk (hL.measR x w y hw.1 hw.2 a c)).prodMk measurable_id)
  set Z : ∀ (N : ℕ), (Fin N → ℚ × ℚ) → Ω → (Fin (N + 1) → ℝ × ℝ) × (Fin 2 → ℝ × ℝ) :=
    fun N p ω => (fun i => val F G (e N p i) ω, fun i =>
      (R (g i).x (g i).w (g i).y (g i).a (g i).c ω,
        G (g i).x (g i).w (g i).a (R (g i).x (g i).w (g i).y (g i).a (g i).c ω) ω)) with hZ
  have hZm : ∀ N p, Measurable (Z N p) := by
    intro N p
    refine Measurable.prodMk (Measurable.of_eval fun i => ?_)
      (Measurable.of_eval fun i => ?_)
    · exact (hFm _ _ (e N p i).hxy _ _).prodMk (hGm _ _ (e N p i).hxy _ _)
    · exact (hL.measR _ _ _ (g i).hxw (g i).hwy _ _).prodMk (by
        fin_cases i
        · exact hGR ws hws1
        · exact hGR wt hwt1)
  have hXZ : ∀ N p ω, X N p ω = Φ N (Z N p ω) := by
    intro N p ω
    have hsx : ¬ x < s → s ≤ x := fun h => not_lt.1 h
    have e1 : α ω = if x < s then R x ws y a c ω else (a : ℝ) := by
      simp only [hα, cutIn, hws]
      by_cases h : x < s
      · rw [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 hsy), ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_left (hsx h), ite_eq_right h]
    have e2 : β ω = if t < y then R x wt y a c ω else (c : ℝ) := by
      simp only [hβ, cutIn, hwt]
      rw [ite_eq_right (not_le.2 hxt)]
      by_cases h : t < y
      · rw [ite_eq_right (not_le.2 h), ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_left (not_lt.1 h), ite_eq_right h]
    have e3 : U ω = if x < s then G x ws a (R x ws y a c ω) ω else -F x y a c ω := by
      simp only [hU, cutVal, cutIn, hws]
      by_cases h : x < s
      · simp only [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 hsy), ite_eq_left h]
      · rw [ite_eq_left (hsx h), ite_eq_right h]
    have e4 : V ω = if t < y then G x wt a (R x wt y a c ω) ω else G x y a c ω := by
      simp only [hV, cutVal, cutIn, hwt]
      rw [ite_eq_right (not_le.2 hxt)]
      by_cases h : t < y
      · simp only [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 hxt), ite_eq_left h]
      · rw [ite_eq_left (not_lt.1 h), ite_eq_right h]
    refine Prod.ext (Prod.ext e1 e2) (Prod.ext (Prod.ext e3 e4) rfl)
  have hXm : ∀ N p, Measurable (X N p) := by
    intro N p
    have : X N p = fun ω => Φ N (Z N p ω) := funext (hXZ N p)
    rw [this]
    exact (hΦc N).measurable.comp (hZm N p)
  have hYm : ∀ N p j, Measurable (Y N p j) := by
    intro N p j
    refine (hΦc N).measurable.comp (Measurable.prodMk (Measurable.of_eval fun i => ?_)
      (Measurable.of_eval fun i => ?_))
    · exact CutValuesStmt_discMeas hMeas _ _ _ _ _
    · exact CutValuesStmt_cutMeas hMeas _ _ _ _ _
  -- the open half of the portmanteau theorem
  have hport : ∀ N p (O : Set (CutValuesStmt_E N)), IsOpen O → ∀ r : ℝ≥0∞,
      (∀ᶠ j in atTop, lawLeft lam (Y N p j ⁻¹' O) ≤ r) → P (X N p ⁻¹' O) ≤ r := by
    intro N p O hO r hr
    let μ : ℕ → ProbabilityMeasure (CutValuesStmt_E N) := fun j =>
      ⟨(lawLeft lam).map (Y N p j), inferInstance⟩
    let ν : ProbabilityMeasure (CutValuesStmt_E N) :=
      ⟨P.map (X N p), inferInstance⟩
    have hconv : Tendsto μ atTop (𝓝 ν) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have h := hL.cutConv (N + 1) 2 (e N p) g (f.compContinuous ⟨Φ N, hΦc N⟩)
      have e1 : ∀ j, ∫ z, f z ∂(μ j : Measure (CutValuesStmt_E N))
          = ∫ ω, f (Y N p j ω) ∂lawLeft lam := fun j =>
        integral_map (hYm N p j).aemeasurable f.continuous.aestronglyMeasurable
      have e2 : ∫ z, f z ∂(ν : Measure (CutValuesStmt_E N)) = ∫ ω, f (Φ N (Z N p ω)) ∂P := by
        have e3 : ∫ z, f z ∂(ν : Measure (CutValuesStmt_E N)) = ∫ ω, f (X N p ω) ∂P :=
          integral_map (hXm N p).aemeasurable f.continuous.aestronglyMeasurable
        rw [e3]
        simp only [hXZ]
      simp only [e1, e2]
      exact h
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hO
    have e1 : (ν : Measure (CutValuesStmt_E N)) O = P (X N p ⁻¹' O) :=
      Measure.map_apply (hXm N p) hO.measurableSet
    have e2 : ∀ j, (μ j : Measure (CutValuesStmt_E N)) O = lawLeft lam (Y N p j ⁻¹' O) := fun j =>
      Measure.map_apply (hYm N p j) hO.measurableSet
    rw [e1] at h1
    simp only [e2] at h1
    exact le_trans h1 (liminf_le_of_frequently_le' hr.frequently)
  -- the windows have small probability
  have hbound : ∀ (σ M0 K ε : ℝ), σ = 1 ∨ σ = -1 → 0 ≤ K → 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (p : Fin N → ℚ × ℚ) (i : Fin N → ℕ),
        P (X N p ⁻¹' ⋃ k, CutValuesStmt_set σ M0 K δ ε p i k) ≤ ENNReal.ofReal ε := by
    intro σ M0 K ε hσ hK hε
    obtain ⟨δ0, hδ0, hrise⟩ := hL.discRise s t hst S.θ (M0 + 4) ε hε
    set δ : ℝ := min (δ0 / 2) 1 with hδdef
    have hδ : 0 < δ := lt_min (by linarith) one_pos
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδ2 : 2 * δ ≤ δ0 := by
      have := min_le_left (δ0 / 2) 1
      rw [← hδdef] at this
      linarith
    refine ⟨δ, hδ, fun N p i => ?_⟩
    refine hport N p _ (isOpen_iUnion fun k => CutValuesStmt_open _ _ _ _ _ _ _ _) _ ?_
    have hηpos : ∀ k : Fin N, 0 < δ / 2 ^ (i k + 1) := fun k => by positivity
    have hsmall : ∀ᶠ j in atTop, ∀ k : Fin N, K / S.n (φ j) ≤ (δ / 2 ^ (i k + 1)) / 2 := by
      rw [eventually_all]
      intro k
      have h2 : (0 : ℝ) < (δ / 2 ^ (i k + 1)) / 2 := half_pos (hηpos k)
      filter_upwards [hn.eventually_ge_atTop (K / ((δ / 2 ^ (i k + 1)) / 2)),
        hn.eventually_gt_atTop 0] with j hj hj0
      rw [div_le_iff₀ hj0]
      rw [div_le_iff₀ h2] at hj
      linarith
    have hF1 : ∀ᶠ j in atTop, x < s → ⌊(S.n (φ j) : ℚ) * x⌋ < ⌊(S.n (φ j) : ℚ) * s⌋ := by
      by_cases h : x < s
      · exact (hfl x s h).mono fun j hj _ => hj
      · exact Eventually.of_forall fun j h' => absurd h' h
    have hF4 : ∀ᶠ j in atTop, t < y → ⌊(S.n (φ j) : ℚ) * t⌋ < ⌊(S.n (φ j) : ℚ) * y⌋ := by
      by_cases h : t < y
      · exact (hfl t y h).mono fun j hj _ => hj
      · exact Eventually.of_forall fun j h' => absurd h' h
    filter_upwards [hrise, hsmall, hF1, hF4, hfl x y hxy, hfl s y hsy, hfl x t hxt,
      hnN.eventually_gt_atTop 0, (hunit.comp hφ.tendsto_atTop).eventually_gt_atTop 0,
      hD.eventually_ge_atTop 1, hD.eventually_ge_atTop (2 / δ)]
      with j hr hsm h1 h4 h0 h2 h3 hn0 hQ0 hD1 hD2
    have hDδ : 2 ≤ S.inUnit (φ j) * δ := by
      rw [div_le_iff₀ hδ] at hD2
      exact hD2
    refine le_trans (measure_mono_ae ?_) hr
    filter_upwards [hGood lam hS.lam_mem] with ω hω hmem
    change ω ∈ Y N p j ⁻¹' ⋃ k, CutValuesStmt_set σ M0 K δ ε p i k at hmem
    rw [mem_preimage, mem_iUnion] at hmem
    obtain ⟨k, hk⟩ := hmem
    obtain ⟨hA, hB, hUK, hVK, ha1, ha2, hb1, hb2, hbad⟩ := hk
    obtain ⟨X1, X2, w, hw, hX1, hX2, hd⟩ := CutValuesStmt_ids hRes hω lam S (φ j) x y a c s t
      hxy hst hxs hty hn0 hQ0 h0 h1 h2 h3 h4 e0 he0 (g 0) (g 1)
      ⟨rfl, rfl, rfl, rfl, fun h => by simp [hg, hws, h]⟩
      ⟨rfl, rfl, rfl, rfl, fun h => by simp [hg, hwt, h]⟩
      (Y N p j ω).1.1 (Y N p j ω).1.2 (Y N p j ω).2.1.1 (Y N p j ω).2.1.2 rfl rfl rfl rfl
    have hval : (Y N p j ω).2.2 k
        = discAt lam (S.θ (φ j)) S (φ j) s t ⌊S.inUnit (φ j) * ((p k).1 : ℝ)⌋
          ⌊S.inUnit (φ j) * ((p k).2 : ℝ)⌋ ω := by
      simp only [hY, hΦ, he, Fin.cons_succ]
      rfl
    rw [hval] at hbad
    set α' := (Y N p j ω).1.1
    set β' := (Y N p j ω).1.2
    set U' := (Y N p j ω).2.1.1
    set V' := (Y N p j ω).2.1.2
    set p1 : ℝ := ((p k).1 : ℝ) with hp1
    set p2 : ℝ := ((p k).2 : ℝ) with hp2
    set η : ℝ := δ / 2 ^ (i k + 1) with hη
    have hηδ : η ≤ δ / 2 := by
      have : (2 : ℝ) ≤ 2 ^ (i k + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
          _ ≤ 2 ^ (i k + 1) := pow_le_pow_right₀ one_le_two (by omega)
      exact div_le_div_of_nonneg_left hδ.le two_pos this
    have hwn : |w / (S.n (φ j) : ℝ)| ≤ η / 2 := by
      rw [abs_div, Nat.abs_cast]
      exact le_trans (div_le_div_of_nonneg_right (le_trans hw hUK.le) (Nat.cast_nonneg _)) (hsm k)
    obtain ⟨w1, w2⟩ := abs_le.1 hwn
    set z1 : ℝ := α' - w / (S.n (φ j) : ℝ) with hz1
    have hηp : 0 < η := hηpos k
    rcases hσ with rfl | rfl
    · rw [one_mul] at ha1 ha2 hb1 hb2
      simp only [neg_mul, one_mul] at hbad
      have hp1b : |p1| ≤ M0 + 3 := by
        obtain ⟨l, u⟩ := abs_lt.1 hA
        rw [abs_le]; constructor <;> linarith
      have hp2b : |p2| ≤ M0 + 3 := by
        obtain ⟨l, u⟩ := abs_lt.1 hB
        rw [abs_le]; constructor <;> linarith
      have hz1b : |z1| ≤ M0 + 3 := by
        obtain ⟨l, u⟩ := abs_lt.1 hA
        rw [abs_le]; constructor <;> linarith
      have hβb : |β'| ≤ M0 + 3 := by linarith
      obtain ⟨m1, m2, m3, m4⟩ := CutValuesStmt_floor (z := p1) (z' := z1) hD1 hDδ hδ2
        (by linarith) (by linarith) hp1b hz1b
      obtain ⟨n1, n2, n3, n4⟩ := CutValuesStmt_floor (z := p2) (z' := β') hD1 hDδ hδ2
        (by linarith) (by linarith) hp2b hβb
      rw [← hX1] at m1 m2 m4
      rw [← hX2] at n1 n2 n4
      have e4 : M0 + 3 + 1 = M0 + 4 := by ring
      rw [e4] at m3 m4 n3 n4
      refine ⟨_, _, X1, X2, m3, n3, m4, n4, m1, n1, m2, n2, ?_⟩
      rw [hd]
      dsimp only
      rcases hbad with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · simp only [neg_mul, one_mul, neg_neg] at ha1 ha2 hb1 hb2 hbad
      have hp1b : |p1| ≤ M0 + 3 := by
        obtain ⟨l, u⟩ := abs_lt.1 hA
        rw [abs_le]; constructor <;> linarith
      have hp2b : |p2| ≤ M0 + 3 := by
        obtain ⟨l, u⟩ := abs_lt.1 hB
        rw [abs_le]; constructor <;> linarith
      have hz1b : |z1| ≤ M0 + 3 := by
        obtain ⟨l, u⟩ := abs_lt.1 hA
        rw [abs_le]; constructor <;> linarith
      have hβb : |β'| ≤ M0 + 3 := by linarith
      obtain ⟨m1, m2, m3, m4⟩ := CutValuesStmt_floor (z := z1) (z' := p1) hD1 hDδ hδ2
        (by linarith) (by linarith) hz1b hp1b
      obtain ⟨n1, n2, n3, n4⟩ := CutValuesStmt_floor (z := β') (z' := p2) hD1 hDδ hδ2
        (by linarith) (by linarith) hβb hp2b
      rw [← hX1] at m1 m2 m3
      rw [← hX2] at n1 n2 n3
      have e4 : M0 + 3 + 1 = M0 + 4 := by ring
      rw [e4] at m3 m4 n3 n4
      refine ⟨X1, X2, _, _, m3, n3, m4, n4, m1, n1, m2, n2, ?_⟩
      rw [hd]
      dsimp only
      rcases hbad with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  -- a set covered by windows at every small level is null
  have hnull : ∀ (σ M0 K ε0 : ℝ), σ = 1 ∨ σ = -1 → 0 ≤ K → 0 < ε0 → ∀ Bad : Set Ω,
      (∀ ε δ : ℝ, 0 < ε → ε ≤ ε0 → 0 < δ → ∀ ω ∈ Bad, ∃ (p : ℚ × ℚ) (i : ℕ),
        CutValuesStmt_Win σ M0 K δ (δ / 2 ^ (i + 1)) ε (α ω) (β ω) (U ω) (V ω) p
          (F s t p.1 p.2 ω, G s t p.1 p.2 ω)) → P Bad = 0 := by
    intro σ M0 K ε0 hσ hK hε0 Bad hcov
    have hle : ∀ n : ℕ, P Bad ≤ ENNReal.ofReal (ε0 / (n + 1)) := by
      intro n
      have hε : 0 < ε0 / (n + 1) := by positivity
      have hεle : ε0 / (n + 1) ≤ ε0 :=
        div_le_self hε0.le (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      obtain ⟨δ, hδ, hb⟩ := hbound σ M0 K _ hσ hK hε
      obtain ⟨f, hf⟩ := exists_surjective_nat ((ℚ × ℚ) × ℕ)
      set A : ℕ → Set Ω := fun m => X m (fun k => (f k).1) ⁻¹'
        ⋃ k, CutValuesStmt_set σ M0 K δ (ε0 / (n + 1)) (fun k : Fin m => (f k).1)
          (fun k => (f k).2) k with hAdef
      have hmono : Monotone A := by
        intro m m' hmm ω hω
        simp only [hAdef, mem_preimage, mem_iUnion] at hω ⊢
        obtain ⟨k, hk⟩ := hω
        exact ⟨Fin.castLE hmm k, hk⟩
      have hsub : Bad ⊆ ⋃ m, A m := by
        intro ω hω
        obtain ⟨p, i, hw⟩ := hcov _ δ hε hεle hδ ω hω
        obtain ⟨m, hm⟩ := hf (p, i)
        rw [mem_iUnion]
        refine ⟨m + 1, ?_⟩
        simp only [hAdef, mem_preimage, mem_iUnion]
        refine ⟨Fin.last m, ?_⟩
        change CutValuesStmt_Win σ M0 K δ (δ / 2 ^ ((f m).2 + 1)) (ε0 / (n + 1)) (α ω) (β ω)
          (U ω) (V ω) (f m).1 (F s t (f m).1.1 (f m).1.2 ω, G s t (f m).1.1 (f m).1.2 ω)
        rw [hm]
        exact hw
      refine le_trans (measure_mono hsub) ?_
      rw [hmono.measure_iUnion]
      exact iSup_le fun m => hb m _ _
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (ε0 / (n + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ε0 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε0
        rw [mul_zero] at this
        simpa only [mul_one_div] using this
      have := ENNReal.tendsto_ofReal h1
      rwa [ENNReal.ofReal_zero] at this
    exact le_antisymm (ge_of_tendsto' hlim hle) bot_le
  -- the two bad sets
  have hfb := hL.fromBelow s t hst
  set Low : ℕ → ℕ → ℕ → Set Ω := fun M0 K m => {ω |
    (∀ a' c' : ℝ, Tendsto (fun z : ℝ × ℝ => (F s t z.1 z.2 ω, G s t z.1 z.2 ω))
      (𝓝[Iio a' ×ˢ Iio c'] (a', c')) (𝓝 (F s t a' c' ω, G s t a' c' ω))) ∧
    |α ω| < M0 ∧ |β ω| < M0 ∧ |U ω| < K ∧ |V ω| < K ∧
    (F s t (α ω) (β ω) ω + U ω < -(2 / (m + 1)) ∨
      G s t (α ω) (β ω) ω - V ω < -(2 / (m + 1)))} with hLow
  set High : ℕ → ℕ → ℕ → Set Ω := fun M0 K m => {ω |
    (∀ a' c' : ℝ, Tendsto (fun z : ℝ × ℝ => (F s t z.1 z.2 ω, G s t z.1 z.2 ω))
      (𝓝[Iio a' ×ˢ Iio c'] (a', c')) (𝓝 (F s t a' c' ω, G s t a' c' ω))) ∧
    |α ω| < M0 ∧ |β ω| < M0 ∧ |U ω| < K ∧ |V ω| < K ∧
    ¬ ∀ᶠ w in 𝓝[Ioi (α ω) ×ˢ Ioi (β ω)] (α ω, β ω),
      F s t w.1 w.2 ω + U ω ≤ 2 / (m + 1) ∧ G s t w.1 w.2 ω - V ω ≤ 2 / (m + 1)} with hHigh
  have hlow : ∀ M0 K m : ℕ, P (Low M0 K m) = 0 := by
    intro M0 K m
    refine hnull 1 M0 K (1 / (m + 1)) (Or.inl rfl) (Nat.cast_nonneg _) (by positivity) _ ?_
    intro ε δ hε hεle hδ ω hω
    obtain ⟨hf, hA, hB, hUK, hVK, hbad⟩ := hω
    have h2ε : 2 * ε ≤ 2 / (m + 1) := by
      have := mul_le_mul_of_nonneg_left hεle (show (0 : ℝ) ≤ 2 by norm_num)
      rwa [mul_one_div] at this
    have key : ∀ T : ℝ × ℝ → Prop, (∀ᶠ z in 𝓝[Iio (α ω) ×ˢ Iio (β ω)] (α ω, β ω), T z) →
        ∃ (p : ℚ × ℚ) (i : ℕ), δ / 2 ^ (i + 1) < α ω - p.1 ∧ α ω - p.1 < δ ∧
          δ / 2 ^ (i + 1) < β ω - p.2 ∧ β ω - p.2 < δ ∧ T ((p.1 : ℝ), (p.2 : ℝ)) := by
      intro T hT
      obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hT
      have hm0 : 0 < min ρ δ := lt_min hρ hδ
      obtain ⟨p1, a1, a2⟩ := exists_rat_btwn (show α ω - min ρ δ < α ω by linarith)
      obtain ⟨p2, b1, b2⟩ := exists_rat_btwn (show β ω - min ρ δ < β ω by linarith)
      have hmρ := min_le_left ρ δ
      have hmδ := min_le_right ρ δ
      have hmem : ((p1 : ℝ), (p2 : ℝ)) ∈ Metric.ball (α ω, β ω) ρ ∩ Iio (α ω) ×ˢ Iio (β ω) := by
        refine ⟨?_, a2, b2⟩
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have hgap : 0 < min (α ω - p1) (β ω - p2) := lt_min (by linarith) (by linarith)
      obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (div_pos hgap hδ) (show (1 / 2 : ℝ) < 1 by norm_num)
      have hi' : δ / 2 ^ (i + 1) < min (α ω - p1) (β ω - p2) := by
        have h1 : (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2) ^ i :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
        have h2 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hi) hδ
        rwa [mul_div_cancel₀ _ hδ.ne', one_div_pow, mul_one_div] at h2
      exact ⟨(p1, p2), i, lt_of_lt_of_le hi' (min_le_left _ _), by dsimp only; linarith,
        lt_of_lt_of_le hi' (min_le_right _ _), by dsimp only; linarith, hsub hmem⟩
    have ht := hf (α ω) (β ω)
    have t1 := (continuous_fst.tendsto _).comp ht
    have t2 := (continuous_snd.tendsto _).comp ht
    rcases hbad with h | h
    · have : ∀ᶠ z in 𝓝[Iio (α ω) ×ˢ Iio (β ω)] (α ω, β ω), F s t z.1 z.2 ω < -U ω - ε :=
        t1.eventually (eventually_lt_nhds (by dsimp only; linarith))
      obtain ⟨p, i, c1, c2, c3, c4, c5⟩ := key _ this
      dsimp only at c5
      refine ⟨p, i, hA, hB, hUK, hVK, by rw [one_mul]; exact c1, by rw [one_mul]; exact c2,
        by rw [one_mul]; exact c3, by rw [one_mul]; exact c4, Or.inl ?_⟩
      dsimp only
      linarith
    · have : ∀ᶠ z in 𝓝[Iio (α ω) ×ˢ Iio (β ω)] (α ω, β ω), G s t z.1 z.2 ω < V ω - ε :=
        t2.eventually (eventually_lt_nhds (by dsimp only; linarith))
      obtain ⟨p, i, c1, c2, c3, c4, c5⟩ := key _ this
      dsimp only at c5
      refine ⟨p, i, hA, hB, hUK, hVK, by rw [one_mul]; exact c1, by rw [one_mul]; exact c2,
        by rw [one_mul]; exact c3, by rw [one_mul]; exact c4, Or.inr ?_⟩
      dsimp only
      linarith
  have hhigh : ∀ M0 K m : ℕ, P (High M0 K m) = 0 := by
    intro M0 K m
    refine hnull (-1) M0 K (1 / (m + 1)) (Or.inr rfl) (Nat.cast_nonneg _) (by positivity) _ ?_
    intro ε δ hε hεle hδ ω hω
    obtain ⟨hf, hA, hB, hUK, hVK, hbad⟩ := hω
    have h2ε : 2 * ε ≤ 2 / (m + 1) := by
      have := mul_le_mul_of_nonneg_left hεle (show (0 : ℝ) ≤ 2 by norm_num)
      rwa [mul_one_div] at this
    have hw : ∃ w : ℝ × ℝ, α ω < w.1 ∧ w.1 < α ω + δ ∧ β ω < w.2 ∧ w.2 < β ω + δ ∧
        (2 / (m + 1) < F s t w.1 w.2 ω + U ω ∨ 2 / (m + 1) < G s t w.1 w.2 ω - V ω) := by
      by_contra hcon
      apply hbad
      rw [eventually_iff, Metric.mem_nhdsWithin_iff]
      refine ⟨δ, hδ, fun w hw => ?_⟩
      obtain ⟨hball, h1, h2⟩ := hw
      rw [Metric.mem_ball, Prod.dist_eq] at hball
      have d1 := lt_of_le_of_lt (le_max_left _ _) hball
      have d2 := lt_of_le_of_lt (le_max_right _ _) hball
      rw [Real.dist_eq, abs_lt] at d1 d2
      dsimp only at d1 d2
      by_contra hc
      refine hcon ⟨w, h1, by linarith [d1.2], h2, by linarith [d2.2], ?_⟩
      rcases not_and_or.1 hc with h | h
      · exact Or.inl (not_le.1 h)
      · exact Or.inr (not_le.1 h)
    obtain ⟨w, w1, w2, w3, w4, hwbad⟩ := hw
    have key : ∀ T : ℝ × ℝ → Prop, (∀ᶠ z in 𝓝[Iio w.1 ×ˢ Iio w.2] (w.1, w.2), T z) →
        ∃ (p : ℚ × ℚ) (i : ℕ), δ / 2 ^ (i + 1) < p.1 - α ω ∧ p.1 - α ω < δ ∧
          δ / 2 ^ (i + 1) < p.2 - β ω ∧ p.2 - β ω < δ ∧ T ((p.1 : ℝ), (p.2 : ℝ)) := by
      intro T hT
      obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hT
      have hm0 : 0 < min ρ (min (w.1 - α ω) (w.2 - β ω)) :=
        lt_min hρ (lt_min (by linarith) (by linarith))
      set r := min ρ (min (w.1 - α ω) (w.2 - β ω)) with hr
      have hrρ : r ≤ ρ := min_le_left _ _
      have hr1 : r ≤ w.1 - α ω := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr2 : r ≤ w.2 - β ω := le_trans (min_le_right _ _) (min_le_right _ _)
      obtain ⟨p1, a1, a2⟩ := exists_rat_btwn (show w.1 - r < w.1 by linarith)
      obtain ⟨p2, b1, b2⟩ := exists_rat_btwn (show w.2 - r < w.2 by linarith)
      have hmem : ((p1 : ℝ), (p2 : ℝ)) ∈ Metric.ball (w.1, w.2) ρ ∩ Iio w.1 ×ˢ Iio w.2 := by
        refine ⟨?_, a2, b2⟩
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have hgap : 0 < min (p1 - α ω) (p2 - β ω) := lt_min (by linarith) (by linarith)
      obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (div_pos hgap hδ) (show (1 / 2 : ℝ) < 1 by norm_num)
      have hi' : δ / 2 ^ (i + 1) < min (p1 - α ω) (p2 - β ω) := by
        have h1 : (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2) ^ i :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
        have h2 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hi) hδ
        rwa [mul_div_cancel₀ _ hδ.ne', one_div_pow, mul_one_div] at h2
      exact ⟨(p1, p2), i, lt_of_lt_of_le hi' (min_le_left _ _), by dsimp only; linarith,
        lt_of_lt_of_le hi' (min_le_right _ _), by dsimp only; linarith, hsub hmem⟩
    have ht := hf w.1 w.2
    have t1 := (continuous_fst.tendsto _).comp ht
    have t2 := (continuous_snd.tendsto _).comp ht
    rcases hwbad with h | h
    · have : ∀ᶠ z in 𝓝[Iio w.1 ×ˢ Iio w.2] (w.1, w.2), -U ω + ε < F s t z.1 z.2 ω :=
        t1.eventually (eventually_gt_nhds (by dsimp only; linarith))
      obtain ⟨p, i, c1, c2, c3, c4, c5⟩ := key _ this
      dsimp only at c5
      refine ⟨p, i, hA, hB, hUK, hVK, by linarith, by linarith, by linarith, by linarith,
        Or.inl ?_⟩
      dsimp only
      linarith
    · have : ∀ᶠ z in 𝓝[Iio w.1 ×ˢ Iio w.2] (w.1, w.2), V ω + ε < G s t z.1 z.2 ω :=
        t2.eventually (eventually_gt_nhds (by dsimp only; linarith))
      obtain ⟨p, i, c1, c2, c3, c4, c5⟩ := key _ this
      dsimp only at c5
      refine ⟨p, i, hA, hB, hUK, hVK, by linarith, by linarith, by linarith, by linarith,
        Or.inr ?_⟩
      dsimp only
      linarith
  have hout : ∀ᵐ ω ∂P, ∀ M0 K m : ℕ, ω ∉ Low M0 K m ∧ ω ∉ High M0 K m := by
    refine ae_all_iff.2 fun M0 => ae_all_iff.2 fun K => ae_all_iff.2 fun m => ?_
    exact (measure_eq_zero_iff_ae_notMem.1 (hlow M0 K m)).and
      (measure_eq_zero_iff_ae_notMem.1 (hhigh M0 K m))
  filter_upwards [hfb, hout] with ω hf hω
  obtain ⟨M0, hM⟩ := exists_nat_gt (max |α ω| |β ω|)
  obtain ⟨K, hK⟩ := exists_nat_gt (max |U ω| |V ω|)
  have hA : |α ω| < M0 := lt_of_le_of_lt (le_max_left _ _) hM
  have hB : |β ω| < M0 := lt_of_le_of_lt (le_max_right _ _) hM
  have hUK : |U ω| < K := lt_of_le_of_lt (le_max_left _ _) hK
  have hVK : |V ω| < K := lt_of_le_of_lt (le_max_right _ _) hK
  have hsm : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 2 / ((m : ℝ) + 1) < ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hm
    linarith
  have hlowF : ∀ m : ℕ, -(2 / ((m : ℝ) + 1)) ≤ F s t (α ω) (β ω) ω + U ω ∧
      -(2 / ((m : ℝ) + 1)) ≤ G s t (α ω) (β ω) ω - V ω := by
    intro m
    refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
    · exact (hω M0 K m).1 ⟨hf, hA, hB, hUK, hVK, Or.inl h⟩
    · exact (hω M0 K m).1 ⟨hf, hA, hB, hUK, hVK, Or.inr h⟩
  have hhighF : ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝[Ioi (α ω) ×ˢ Ioi (β ω)] (α ω, β ω),
      F s t w.1 w.2 ω + U ω ≤ ε ∧ G s t w.1 w.2 ω - V ω ≤ ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := hsm ε hε
    have h : ∀ᶠ w in 𝓝[Ioi (α ω) ×ˢ Ioi (β ω)] (α ω, β ω),
        F s t w.1 w.2 ω + U ω ≤ 2 / (m + 1) ∧ G s t w.1 w.2 ω - V ω ≤ 2 / (m + 1) :=
      not_not.1 fun h => (hω M0 K m).2 ⟨hf, hA, hB, hUK, hVK, h⟩
    exact h.mono fun w hw => ⟨le_trans hw.1 hm.le, le_trans hw.2 hm.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change -F s t (α ω) (β ω) ω ≤ U ω
    by_contra h
    obtain ⟨m, hm⟩ := hsm (-(F s t (α ω) (β ω) ω + U ω)) (by linarith [not_le.1 h])
    have := (hlowF m).1
    linarith
  · intro ε hε
    change ∀ᶠ w in 𝓝[Ioi (α ω) ×ˢ Ioi (β ω)] (α ω, β ω), F s t w.1 w.2 ω ≤ -U ω + ε
    exact (hhighF ε hε).mono fun w hw => by linarith [hw.1]
  · intro ε hε
    change ∀ᶠ w in 𝓝[Ioi (α ω) ×ˢ Ioi (β ω)] (α ω, β ω), G s t w.1 w.2 ω ≤ V ω + ε
    exact (hhighF ε hε).mono fun w hw => by linarith [hw.2]
  · change V ω ≤ G s t (α ω) (β ω) ω
    by_contra h
    obtain ⟨m, hm⟩ := hsm (V ω - G s t (α ω) (β ω) ω) (by linarith [not_le.1 h])
    have := (hlowF m).2
    linarith

theorem CutValuesStmt_holds (𝓜 : Set Model) : CutValuesStmt 𝓜 := by
  intro hGood hMeas hRes lam b B κ q S hS φ hφ Ω _ P _ F G R hL
  refine ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun a =>
    ae_all_iff.2 fun c => ?_
  by_cases hxy : x < y
  swap
  · exact Eventually.of_forall fun ω h => absurd h hxy
  have key : ∀ᵐ ω ∂P, ∀ s t : ℚ, x ≤ s → s < t → t ≤ y →
      PathIneq F G ω s t (cutIn R x y a c s ω) (cutIn R x y a c t ω)
        (cutVal F G R x y a c s ω) (cutVal F G R x y a c t ω) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun t => ?_
    by_cases h : x ≤ s ∧ s < t ∧ t ≤ y
    · exact (CutValuesStmt_fixed 𝓜 hGood hMeas hRes hS hφ hL x y a c s t hxy h.1 h.2.1 h.2.2).mono
        fun ω hω _ _ _ => hω
    · exact Eventually.of_forall fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  exact key.mono fun ω h _ => h

end ArwHyper.Paths

#print axioms ArwHyper.Paths.CutValuesStmt_holds
