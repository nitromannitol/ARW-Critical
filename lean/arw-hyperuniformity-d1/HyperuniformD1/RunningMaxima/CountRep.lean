import HyperuniformD1.RunningMaxima.Steps

/-!
Activated random walk in dimension one, the part on running maxima, the repeated trials, first half:
at one scale, the tail condition, the slope `h0` and the success event are measurable functions of
the maps of the three portions.

The quantifiers over real inputs become quantifiers over rationals by continuity from below.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-- An inequality with a left-continuous left side passes from the rationals of `[lo, u)` to `u`. -/
theorem CountRepPiece_left {f g : ℝ → ℝ} {u : ℝ} (hf : Tendsto f (𝓝[<] u) (𝓝 (f u)))
    (hg : Continuous g) {lo : ℝ} (hlo : lo < u)
    (h : ∀ q : ℚ, lo < (q : ℝ) → (q : ℝ) < u → f q ≤ g q) : f u ≤ g u := by
  have hq : ∀ n : ℕ, ∃ q : ℚ, max lo (u - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < u := by
    intro n
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_rat_btwn (max_lt hlo (by linarith))
  choose x hx using hq
  have hx1 : Tendsto (fun n => (x n : ℝ)) atTop (𝓝 u) := by
    have h1 : Tendsto (fun n : ℕ => u - 1 / ((n : ℝ) + 1)) atTop (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun n => ((le_max_right _ _).trans_lt (hx n).1).le) (fun n => (hx n).2.le)
  have hx2 : Tendsto (fun n => (x n : ℝ)) atTop (𝓝[<] u) :=
    tendsto_nhdsWithin_iff.2 ⟨hx1, Eventually.of_forall fun n => (hx n).2⟩
  exact le_of_tendsto_of_tendsto' (hf.comp hx2) ((hg.tendsto u).comp hx1)
    fun n => h (x n) ((le_max_left _ _).trans_lt (hx n).1) (hx n).2

theorem CountRepPiece_evmeas (hE : EvMeasurableStmt) :
    Measurable fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2 := hE

/-- A response of the map `d` of the interval `(x, y]`, minus the affine part, in units `rr`. -/
noncomputable def CountRepPiece_n (d : MapData) (D rr h s : ℝ) (x y : ℚ) (u v : ℝ) : ℝ × ℝ :=
  (((d.ev (s - x * h + u * D) (s - y * h + v * D)).1
      - ((s - x * h + u * D) - (s - y * h + v * D)) / ((y : ℝ) - x)) / rr,
   ((d.ev (s - x * h + u * D) (s - y * h + v * D)).2
      - ((s - y * h + v * D) - (s - x * h + u * D)) / ((y : ℝ) - x)) / rr)

theorem CountRepPiece_nmeas (hE : EvMeasurableStmt) (D rr s : ℝ) (x y : ℚ) (u v : ℝ) :
    Measurable fun p : ℝ × MapData => CountRepPiece_n p.2 D rr p.1 s x y u v := by
  have h1 : Measurable fun p : ℝ × MapData => s - (x : ℝ) * p.1 + u * D :=
    (measurable_const.sub (measurable_const.mul measurable_fst)).add measurable_const
  have h2 : Measurable fun p : ℝ × MapData => s - (y : ℝ) * p.1 + v * D :=
    (measurable_const.sub (measurable_const.mul measurable_fst)).add measurable_const
  have h3 : Measurable fun p : ℝ × MapData =>
      p.2.ev (s - (x : ℝ) * p.1 + u * D) (s - (y : ℝ) * p.1 + v * D) :=
    (CountRepPiece_evmeas hE).comp (measurable_snd.prodMk (h1.prodMk h2))
  exact ((h3.fst.sub ((h1.sub h2).div_const _)).div_const _).prodMk
    ((h3.snd.sub ((h2.sub h1).div_const _)).div_const _)

/-- The size of the two responses of an interval. -/
noncomputable def CountRepPiece_size (d : MapData) (D rr h s : ℝ) (x y : ℚ) (u v : ℝ) : ℝ :=
  |(CountRepPiece_n d D rr h s x y u v).1| + |(CountRepPiece_n d D rr h s x y u v).2|

theorem CountRepPiece_sizemeas (hE : EvMeasurableStmt) (D rr s : ℝ) (x y : ℚ) (u v : ℝ) :
    Measurable fun p : ℝ × MapData => CountRepPiece_size p.2 D rr p.1 s x y u v := by
  have h := CountRepPiece_nmeas hE D rr s x y u v
  exact h.fst.norm.add h.snd.norm

/-- Left continuity of both responses of a map in each input. -/
def CountRepPiece_Cont (d : MapData) : Prop :=
  ∀ a c : ℝ, Tendsto (fun c' => d.ev a c') (𝓝[<] c) (𝓝 (d.ev a c)) ∧
    Tendsto (fun a' => d.ev a' c) (𝓝[<] a) (𝓝 (d.ev a c))

theorem CountRepPiece_leftmap {D s t : ℝ} (hD : 0 < D) (u : ℝ) :
    Tendsto (fun u' => s - t + u' * D) (𝓝[<] u) (𝓝[<] (s - t + u * D)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun u' : ℝ => s - t + u' * D := by fun_prop
    exact (hc.tendsto u).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u' hu'
    have := mul_lt_mul_of_pos_right (show u' < u from hu') hD
    exact mem_Iio.2 (by linarith)

theorem CountRepPiece_sizeleft {d : MapData} (hd : CountRepPiece_Cont d) {D rr h s : ℝ}
    (hD : 0 < D) (x y : ℚ) (u v : ℝ) :
    Tendsto (fun u' => CountRepPiece_size d D rr h s x y u' v) (𝓝[<] u)
        (𝓝 (CountRepPiece_size d D rr h s x y u v)) ∧
      Tendsto (fun v' => CountRepPiece_size d D rr h s x y u v') (𝓝[<] v)
        (𝓝 (CountRepPiece_size d D rr h s x y u v)) := by
  have key : ∀ (l : Filter ℝ) (A C : ℝ → ℝ) (a c : ℝ), Tendsto A l (𝓝 a) → Tendsto C l (𝓝 c) →
      Tendsto (fun z => d.ev (A z) (C z)) l (𝓝 (d.ev a c)) →
      Tendsto (fun z => |((d.ev (A z) (C z)).1 - (A z - C z) / ((y : ℝ) - x)) / rr|
          + |((d.ev (A z) (C z)).2 - (C z - A z) / ((y : ℝ) - x)) / rr|) l
        (𝓝 (|((d.ev a c).1 - (a - c) / ((y : ℝ) - x)) / rr|
          + |((d.ev a c).2 - (c - a) / ((y : ℝ) - x)) / rr|)) := by
    intro l A C a c hA hC h
    exact ((((continuous_fst.tendsto _).comp h).sub ((hA.sub hC).div_const _)).div_const _).abs.add
      ((((continuous_snd.tendsto _).comp h).sub ((hC.sub hA).div_const _)).div_const _).abs
  constructor
  · have h1 := CountRepPiece_leftmap (s := s) (t := x * h) hD u
    exact key _ _ (fun _ => s - y * h + v * D) _ _ (h1.mono_right nhdsWithin_le_nhds)
      tendsto_const_nhds ((hd _ _).2.comp h1)
  · have h1 := CountRepPiece_leftmap (s := s) (t := y * h) hD v
    exact key _ (fun _ => s - x * h + u * D) _ _ _ tendsto_const_nhds
      (h1.mono_right nhdsWithin_le_nhds) ((hd _ _).1.comp h1)

/-- A bound for all real inputs is a bound for all rational inputs. -/
theorem CountRepPiece_outer {d : MapData} (hd : CountRepPiece_Cont d) {D rr h s : ℝ} (hD : 0 < D)
    (x y : ℚ) (g : ℝ → ℝ → ℝ) (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) :
    (∀ u v : ℝ, CountRepPiece_size d D rr h s x y u v ≤ g u v) ↔
      ∀ u v : ℚ, CountRepPiece_size d D rr h s x y u v ≤ g u v := by
  refine ⟨fun H u v => H u v, fun H u v => ?_⟩
  have h1 : ∀ (u : ℝ) (v : ℚ), CountRepPiece_size d D rr h s x y u v ≤ g u v := by
    intro u v
    exact CountRepPiece_left (f := fun u' => CountRepPiece_size d D rr h s x y u' v)
      (g := fun u' => g u' v) (CountRepPiece_sizeleft hd hD x y u v).1
      (hg.comp (continuous_id.prodMk continuous_const)) (sub_one_lt u) (fun q _ _ => H q v)
  exact CountRepPiece_left (f := fun v' => CountRepPiece_size d D rr h s x y u v')
    (g := fun v' => g u v') (CountRepPiece_sizeleft hd hD x y u v).2
    (hg.comp (continuous_const.prodMk continuous_id)) (sub_one_lt v) (fun q _ _ => h1 u q)

/-- The same on the square `[-1, 1] ^ 2`. -/
theorem CountRepPiece_small {d : MapData} (hd : CountRepPiece_Cont d) {D rr h s : ℝ} (hD : 0 < D)
    (x y : ℚ) (C : ℝ) :
    (∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → CountRepPiece_size d D rr h s x y u v ≤ C) ↔
      ∀ u v : ℚ, |(u : ℝ)| ≤ 1 → |(v : ℝ)| ≤ 1 → CountRepPiece_size d D rr h s x y u v ≤ C := by
  refine ⟨fun H u v => H u v, fun H u v hu hv => ?_⟩
  rw [abs_le] at hu hv
  have h1 : ∀ (u : ℝ) (v : ℚ), -1 ≤ u → u ≤ 1 → |(v : ℝ)| ≤ 1 →
      CountRepPiece_size d D rr h s x y u v ≤ C := by
    intro u v hu1 hu2 hv'
    rcases hu1.lt_or_eq with h0 | h0
    · refine CountRepPiece_left (f := fun u' => CountRepPiece_size d D rr h s x y u' v)
        (g := fun _ => C) (CountRepPiece_sizeleft hd hD x y u v).1 continuous_const h0 ?_
      intro q hq1 hq2
      exact H q v (abs_le.2 ⟨hq1.le, hq2.le.trans hu2⟩) hv'
    · have := H (-1) v (by norm_num) hv'
      rw [← h0]
      simpa using this
  rcases hv.1.lt_or_eq with h0 | h0
  · refine CountRepPiece_left (f := fun v' => CountRepPiece_size d D rr h s x y u v')
      (g := fun _ => C) (CountRepPiece_sizeleft hd hD x y u v).2 continuous_const h0 ?_
    intro q hq1 hq2
    exact h1 u q hu.1 hu.2 (abs_le.2 ⟨hq1.le, hq2.le.trans hv.2⟩)
  · have := h1 u (-1) hu.1 hu.2 (by norm_num)
    rw [← h0]
    simpa using this

theorem CountRepPiece_holds : CountRepPiece := by
  intro hE hD hCross Ω _ P _ F G q κ hU A₀ c₀ C₄ C₆ C₇ W M θ L j r T hL hr hrj hjT s b
  have hfam := hU.family
  have hmf := hfam.toFamilyPaths.toFamilyBase.toMapFamily
  have hR : (0 : ℚ) < dyad j := pow_pos (by norm_num) j
  have hL10 : (1 : ℚ) < (L : ℚ) ^ 10 := one_lt_pow₀ (by exact_mod_cast hL) (by norm_num)
  have hc0 : 0 < cut1 L j := div_pos hR (by linarith)
  have hcut : cut1 L j ≤ dyad j / 2 := by
    refine div_le_div_of_nonneg_left hR.le (by norm_num) ?_
    have h1 : (2 : ℚ) ≤ L := by exact_mod_cast hL
    have h2 : (2 : ℚ) ^ 10 ≤ (L : ℚ) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
    exact le_trans (by norm_num) h2
  have h12 : cut1 L j < cut1 L j + r := by linarith
  have h2R : cut1 L j + r < dyad j := by linarith
  have hRR : (0 : ℝ) < (dyad j : ℝ) := by exact_mod_cast hR
  have hq : 0 < q (dyad j) := hfam.toFamilyPaths.toFamilyBase.q_pos _ hRR
  have hDq : 0 < Dq q (dyad j) := mul_pos hRR hq
  obtain ⟨-, X, hX, hXae⟩ := hCross Ω P F G q κ hU (dyad j) T hR hjT A₀
  -- the functions of the maps
  set H : MapData → ℝ := fun d => (s - X (s, b, d)) / (dyad j : ℝ) with hH
  have hXm : Measurable fun d : MapData => X (s, b, d) :=
    hX.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hHm : Measurable H := (measurable_const.sub hXm).div_const _
  set J : MapData → ℝ → ℝ := fun d Y =>
    ((d.ev (X (s, b, d) + Y * Dq q (dyad j)) b).1 - H d) / q (dyad j) with hJ
  have hJm : ∀ Y : ℝ, Measurable fun d => J d Y := by
    intro Y
    have h1 : Measurable fun d : MapData => d.ev (X (s, b, d) + Y * Dq q (dyad j)) b :=
      (CountRepPiece_evmeas hE).comp (measurable_id.prodMk
          ((hXm.add_const _).prodMk measurable_const))
    exact (h1.fst.sub hHm).div_const _
  set Tl : Set MapData := {d | J d 0 = -A₀ ∧ ∀ y : ℚ, (y : ℝ) < -C₄ →
    (y : ℝ) + J d y ≤ -c₀ * Real.log (2 + |(y : ℝ)|) ^ 2} with hTl
  have hTlm : MeasurableSet Tl := by
    have hrw : Tl = {d | J d 0 = -A₀} ∩ ⋂ y : ℚ, ⋂ _ : (y : ℝ) < -C₄,
        {d | (y : ℝ) + J d y ≤ -c₀ * Real.log (2 + |(y : ℝ)|) ^ 2} := by
      ext d
      simp [hTl]
    rw [hrw]
    exact (measurableSet_eq_fun (hJm 0) measurable_const).inter
      (MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_const.add (hJm y)) measurable_const)
  -- the success event
  set D : ℝ := Dq q (dyad j) with hDdef
  set rr : ℝ := q (dyad j) with hrr
  set x1 : ℚ := cut1 L j with hx1
  set x2 : ℚ := cut1 L j + r with hx2
  set Su : Set (ℝ × MapData × MapData) := {p |
    (∀ u v : ℚ, CountRepPiece_size p.2.1 D rr p.1 s x1 x2 u v
        ≤ C₇ * θ ^ (9 / 20 : ℝ)
          * (kOf θ + Real.log (2 + (|(u : ℝ)| + |(v : ℝ)|) / θ ^ (31 / 20 : ℝ)))) ∧
    (∀ u v : ℚ, |(u : ℝ)| ≤ 1 → |(v : ℝ)| ≤ 1 →
      CountRepPiece_size p.2.1 D rr p.1 s x1 x2 u v ≤ C₇) ∧
    (2 * M ≤ (CountRepPiece_n p.2.1 D rr p.1 s x1 x2 (zeta L W M) (zeta L W M)).1 ∧
      2 * M ≤ (CountRepPiece_n p.2.1 D rr p.1 s x1 x2 (zeta L W M) (zeta L W M)).2) ∧
    (∀ u v : ℚ, CountRepPiece_size p.2.2 D rr p.1 s x2 (dyad j) u v
      ≤ C₆ * Lam (|(u : ℝ)| + |(v : ℝ)|))} with hSu
  have hSum : MeasurableSet Su := by
    have hA : ∀ u v : ℝ, Measurable fun p : ℝ × MapData × MapData =>
        CountRepPiece_size p.2.1 D rr p.1 s x1 x2 u v := fun u v =>
      (CountRepPiece_sizemeas hE D rr s x1 x2 u v).comp
        (f := fun p : ℝ × MapData × MapData => (p.1, p.2.1))
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hB : ∀ u v : ℝ, Measurable fun p : ℝ × MapData × MapData =>
        CountRepPiece_size p.2.2 D rr p.1 s x2 (dyad j) u v := fun u v =>
      (CountRepPiece_sizemeas hE D rr s x2 (dyad j) u v).comp
        (f := fun p : ℝ × MapData × MapData => (p.1, p.2.2))
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hN : Measurable fun p : ℝ × MapData × MapData =>
        CountRepPiece_n p.2.1 D rr p.1 s x1 x2 (zeta L W M) (zeta L W M) :=
      (CountRepPiece_nmeas hE D rr s x1 x2 (zeta L W M) (zeta L W M)).comp
        (f := fun p : ℝ × MapData × MapData => (p.1, p.2.1))
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have m1 : MeasurableSet {p : ℝ × MapData × MapData | ∀ u v : ℚ,
        CountRepPiece_size p.2.1 D rr p.1 s x1 x2 u v ≤ C₇ * θ ^ (9 / 20 : ℝ)
          * (kOf θ + Real.log (2 + (|(u : ℝ)| + |(v : ℝ)|) / θ ^ (31 / 20 : ℝ)))} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
        measurableSet_le (hA u v) measurable_const
    have m2 : MeasurableSet {p : ℝ × MapData × MapData | ∀ u v : ℚ, |(u : ℝ)| ≤ 1 →
        |(v : ℝ)| ≤ 1 → CountRepPiece_size p.2.1 D rr p.1 s x1 x2 u v ≤ C₇} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
        MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
          measurableSet_le (hA u v) measurable_const
    have m3 : MeasurableSet {p : ℝ × MapData × MapData |
        2 * M ≤ (CountRepPiece_n p.2.1 D rr p.1 s x1 x2 (zeta L W M) (zeta L W M)).1 ∧
        2 * M ≤ (CountRepPiece_n p.2.1 D rr p.1 s x1 x2 (zeta L W M) (zeta L W M)).2} :=
      (measurableSet_le measurable_const hN.fst).inter
        (measurableSet_le measurable_const hN.snd)
    have m4 : MeasurableSet {p : ℝ × MapData × MapData | ∀ u v : ℚ,
        CountRepPiece_size p.2.2 D rr p.1 s x2 (dyad j) u v ≤ C₆ * Lam (|(u : ℝ)| + |(v : ℝ)|)} :=
            by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
        measurableSet_le (hB u v) measurable_const
    exact m1.inter (m2.inter (m3.inter m4))
  refine ⟨Tl, H, Su, hTlm, hHm, hSum, ?_⟩
  -- the almost sure event
  have hdata := hD Ω P F G hmf
  filter_upwards [hXae, (hdata (dyad j) T hjT).2, (hdata x1 x2 h12).2, (hdata x2 (dyad j) h2R).2,
    hfam.toFamilyPaths.toFamilyBase.sepCont (dyad j) T hjT,
    hfam.toFamilyPaths.toFamilyBase.sepCont x1 x2 h12,
    hfam.toFamilyPaths.toFamilyBase.sepCont x2 (dyad j) h2R] with ω h1 h2 h3 h4 h5 h6 h7
  have hcont : ∀ x y : ℚ, (∀ a c : ℝ, (dataOf F G x y ω).ev a c = (F x y a c ω, G x y a c ω)) →
      (∀ a c : ℝ,
        Tendsto (fun c' => (F x y a c' ω, G x y a c' ω)) (𝓝[<] c) (𝓝 (F x y a c ω, G x y a c ω)) ∧
        Tendsto (fun a' => (F x y a' c ω, G x y a' c ω)) (𝓝[<] a)
          (𝓝 (F x y a c ω, G x y a c ω))) →
      CountRepPiece_Cont (dataOf F G x y ω) := by
    intro x y e c a c'
    simp only [e]
    exact c a c'
  have hx0 : X (s, b, dataOf F G (dyad j) T ω) = x0 F q A₀ (dyad j) T s b ω := h1 s b
  have hh0 : h0 F q A₀ (dyad j) T s b ω = H (dataOf F G (dyad j) T ω) := by
    simp only [hH, h0, hx0]
  have hJv : ∀ Y : ℝ, J (dataOf F G (dyad j) T ω) Y
      = (F (dyad j) T (x0 F q A₀ (dyad j) T s b ω + Y * D) b ω
          - h0 F q A₀ (dyad j) T s b ω) / rr := by
    intro Y
    simp only [hJ, hx0, h2, ← hh0]
  refine ⟨?_, hh0, fun h => ?_⟩
  · have hF : ∀ Y : ℝ, Tendsto (fun Y' => J (dataOf F G (dyad j) T ω) Y') (𝓝[<] Y)
        (𝓝 (J (dataOf F G (dyad j) T ω) Y)) := by
      intro Y
      have hm := CountRepPiece_leftmap (s := x0 F q A₀ (dyad j) T s b ω) (t := 0) hDq Y
      simp only [sub_zero] at hm
      have h8 := ((continuous_fst.tendsto _).comp
        ((h5 (x0 F q A₀ (dyad j) T s b ω + Y * D) b).2.comp hm))
      simp only [hJv]
      exact (h8.sub_const _).div_const _
    change (_ ∧ _) ↔ (_ ∧ _)
    have hJv' : ∀ Y : ℝ, J (dataOf F G (dyad j) T ω) Y
        = (F (dyad j) T (x0 F q A₀ (dyad j) T s b ω + Y * Dq q (dyad j)) b ω
            - h0 F q A₀ (dyad j) T s b ω) / q (dyad j) := hJv
    simp only [← hJv']
    refine and_congr Iff.rfl ⟨fun H1 y hy => H1 y hy.le, fun H1 Y hY => ?_⟩
    have h9 := CountRepPiece_left (f := fun Y' => Y' + J (dataOf F G (dyad j) T ω) Y')
      (g := fun Y' => -c₀ * Real.log (2 + |Y'|) ^ 2) (u := Y)
      ((tendsto_id.mono_left nhdsWithin_le_nhds).add (hF Y))
      (by
        refine continuous_const.mul (Continuous.pow (Continuous.log
          (continuous_const.add continuous_abs) fun z => ?_) 2)
        exact ne_of_gt (add_pos_of_pos_of_nonneg two_pos (abs_nonneg z)))
      (sub_one_lt Y) (fun y _ hy => H1 y (hy.trans_le hY))
    exact h9
  · have c1 := hcont x1 x2 h3 h6
    have c2 := hcont x2 (dyad j) h4 h7
    have n1 : ∀ u v : ℝ, nres F G D rr h s x1 x2 u v ω
        = CountRepPiece_n (dataOf F G x1 x2 ω) D rr h s x1 x2 u v := by
      intro u v
      simp only [nres, resid, CountRepPiece_n, h3]
    have n2 : ∀ u v : ℝ, nres F G D rr h s x2 (dyad j) u v ω
        = CountRepPiece_n (dataOf F G x2 (dyad j) ω) D rr h s x2 (dyad j) u v := by
      intro u v
      simp only [nres, resid, CountRepPiece_n, h4]
    have hθc : Continuous fun p : ℝ × ℝ => C₇ * θ ^ (9 / 20 : ℝ)
        * (kOf θ + Real.log (2 + (|p.1| + |p.2|) / θ ^ (31 / 20 : ℝ))) := by
      have ht : 0 ≤ θ ^ (31 / 20 : ℝ) := by
        rcases le_or_gt 0 θ with h0 | h0
        · exact Real.rpow_nonneg h0 _
        · rw [Real.rpow_def_of_neg h0]
          refine mul_nonneg (Real.exp_nonneg _) ?_
          rw [show (31 / 20 : ℝ) * Real.pi = -(9 / 20 * Real.pi) + 2 * Real.pi by ring,
            Real.cos_add_two_pi, Real.cos_neg]
          exact Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      refine continuous_const.mul (continuous_const.add (Continuous.log ?_ fun p => ?_))
      · exact continuous_const.add ((continuous_fst.abs.add continuous_snd.abs).div_const _)
      · have : 0 ≤ (|p.1| + |p.2|) / θ ^ (31 / 20 : ℝ) := div_nonneg (by positivity) ht
        positivity
    have hLc : Continuous fun p : ℝ × ℝ => C₆ * Lam (|p.1| + |p.2|) := by
      unfold Lam
      refine continuous_const.mul (continuous_const.add (Continuous.log (by fun_prop) fun p => ?_))
      positivity
    have e1 := CountRepPiece_outer (rr := rr) (h := h) (s := s) c1 hDq x1 x2
      (fun a c => C₇ * θ ^ (9 / 20 : ℝ)
        * (kOf θ + Real.log (2 + (|a| + |c|) / θ ^ (31 / 20 : ℝ)))) hθc
    have e2 := CountRepPiece_small (rr := rr) (h := h) (s := s) c1 hDq x1 x2 C₇
    have e4 := CountRepPiece_outer (rr := rr) (h := h) (s := s) c2 hDq x2 (dyad j)
      (fun a c => C₆ * Lam (|a| + |c|)) hLc
    unfold Success Crude Small Large Third Outer
    rw [← hDdef, ← hrr, ← hx1, ← hx2]
    simp only [n1, n2]
    exact and_congr e1 (and_congr e2 (and_congr Iff.rfl e4))

end ArwHyper.RunningMaxima
