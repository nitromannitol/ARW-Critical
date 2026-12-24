import StoredChips.Network
import ArwStacks.S1Root
import StoredChips.S1

/-
Taken from `lean/arw-stacks/ArwStacks/S1Root.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
The steps of `S1` give `TestARW` and `TestSSM`. The steps and the statements of `Sampler` and
`Green` which are used here are hypotheses; everything else is proved.
-/

open MeasureTheory Filter
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwDensity

open ArwStacks

namespace HeightStacks

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

/-- The statements of `Sampler` and `Green` which the proof below uses itself. -/
structure S1Rows (κ : Measure (Seq Ht)) : Prop where
  green : GreenBasicAll
  transient : GridTransient
  bits : ∀ (d : ℕ) (V : Finset (Site d)), Stationary (prodLaw κ V)
  meas : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), AllMeasurable Ht (gridNet d V)
  least : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (ν : Measure (Bits Ht V)),
    LeastExists (gridNet d V) ν
  popStops : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), PopStops (gridNet d V)
  popLaw : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (ν : Measure (Bits Ht V)),
    PopLaw (gridNet d V) ν
  terminal : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (ν : Measure (Bits Ht V)),
    TerminalLawSourceFree (gridNet d V) ν

/-- The steps, with the order in which they use each other. -/
structure S1Pieces (Ht : Type) [Alphabet Ht] [MeasurableSpace Ht] : Prop where
  a : S1a
  f : S1f
  b1 : S1a → S1f → S1b1 Ht
  b2 : S1f → S1b2
  b3 : S1a → S1b1 Ht → S1b2 → S1b3 Ht
  c1 : S1c1 Ht
  c2 : S1c2 Ht
  d1 : S1a → S1b1 Ht → S1b2 → S1d1 Ht
  d2 : S1a → S1d2 Ht
  e : S1a → S1e Ht

/-- A rate `δ → 0` from bounds with every `τ > 0`. -/
private lemma exists_rate (Good : ℕ → ℝ → Prop)
    (mono : ∀ r τ τ', τ ≤ τ' → Good r τ → Good r τ')
    (closed : ∀ r τ, (∀ τ', τ < τ' → Good r τ') → Good r τ)
    (h : ∀ τ, 0 < τ → ∃ r0, ∀ r, r0 ≤ r → Good r τ) :
    ∃ δ : ℕ → ℝ, (∀ r, 0 ≤ δ r) ∧ Tendsto δ atTop (𝓝 0) ∧ ∃ r1, ∀ r, r1 ≤ r → Good r (δ r) := by
  refine ⟨fun r => sInf {τ | 0 ≤ τ ∧ Good r τ}, fun r => Real.sInf_nonneg fun τ h => h.1, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨r0, h0⟩ := h (e / 2) (by positivity)
    refine ⟨r0, fun r hr => ?_⟩
    have h1 : sInf {τ | 0 ≤ τ ∧ Good r τ} ≤ e / 2 :=
      csInf_le ⟨0, fun x hx => hx.1⟩ ⟨by positivity, h0 r hr⟩
    have h2 : 0 ≤ sInf {τ | 0 ≤ τ ∧ Good r τ} := Real.sInf_nonneg fun τ h => h.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]
    linarith
  · obtain ⟨r1, h1⟩ := h 1 one_pos
    refine ⟨r1, fun r hr => closed r _ fun τ' hτ' => ?_⟩
    have ne : {τ | 0 ≤ τ ∧ Good r τ}.Nonempty := ⟨1, zero_le_one, h1 r hr⟩
    obtain ⟨x, hx, hxlt⟩ := exists_lt_of_csInf_lt ne hτ'
    exact mono r x τ' hxlt.le hx.2

private lemma le_add_ofReal_of_forall {a x : ℝ≥0∞} {c τ : ℝ}
    (h : ∀ τ', τ < τ' → a ≤ x + ENNReal.ofReal (c + τ')) : a ≤ x + ENNReal.ofReal (c + τ) := by
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  refine (h (τ + e) (by linarith)).trans ?_
  rw [← add_assoc c, add_assoc x]
  refine add_le_add le_rfl (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_coe_nnreal]

private lemma le_add_ofReal_of_forall' {a x : ℝ≥0∞} {τ : ℝ}
    (h : ∀ τ', τ < τ' → a ≤ x + ENNReal.ofReal τ') : a ≤ x + ENNReal.ofReal τ := by
  have := le_add_ofReal_of_forall (a := a) (x := x) (c := 0) (τ := τ) fun τ' hτ' => by
    rw [zero_add]; exact h τ' hτ'
  rwa [zero_add] at this

section Facts
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private lemma card_shift_cube (z : Site d) (r : ℕ) :
    (ArwDensity.shift d z (cube d r)).card = r ^ d := by
  simp [ArwDensity.shift, ArwDensity.cube, Fintype.card_piFinset, Int.card_Ico]

private lemma side_le_of_subset (z : Site d) (r N : ℕ) (hr : 1 ≤ r)
    (h : ArwDensity.shift d z (cube d r) ⊆ cube d N) : r ≤ N := by
  have mem : ∀ c : ℤ, 0 ≤ c → c < r → (fun _ => c) + z ∈ cube d N := by
    intro c h0 h1
    refine h ?_
    simp only [ArwDensity.shift, Finset.mem_map]
    refine ⟨fun _ => c, ?_, rfl⟩
    simp [ArwDensity.cube, Fintype.mem_piFinset, h0, h1]
  have h0 := mem 0 le_rfl (by exact_mod_cast hr)
  have h1 := mem ((r : ℤ) - 1) (by omega) (by omega)
  simp only [ArwDensity.cube, Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply] at h0 h1
  have a := h0 (0 : Fin d)
  have b := h1 (0 : Fin d)
  omega

omit [NeZero d] in
/-- `|G_A (ξ - ζ)| ≤ C0 m^2` on a part of a cube of side `m`. -/
private lemma abs_diffPot_le {C0 c0 : ℝ} (hC0c : C0 = topHgt Ht * c0) {V : Finset (Site d)} {m : ℕ}
    (h1 : ∀ i : V, pot d V (fun _ => 1) i ≤ c0 * (m : ℝ) ^ 2)
    (h0 : ∀ i j : V, 0 ≤ greenMat d V i j) (η ξ : V → Ht) (i : V) :
    |diffPot V η ξ i| ≤ C0 * (m : ℝ) ^ 2 := by
  have hb : ∀ a b : Ht, |bitReal a - bitReal b| ≤ (topHgt Ht : ℝ) := by
    intro a b
    have ha : bitReal a ≤ (topHgt Ht : ℝ) := Nat.cast_le.2 (hgt_le a)
    have hb : bitReal b ≤ (topHgt Ht : ℝ) := Nat.cast_le.2 (hgt_le b)
    have ha0 : 0 ≤ bitReal a := Nat.cast_nonneg _
    have hb0 : 0 ≤ bitReal b := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  rw [hC0c, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1 i) (Nat.cast_nonneg _))
  unfold diffPot pot
  simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 i j), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _ _) (h0 i j)

private lemma meas_ysol {V : Finset (Site d)} (h : AllMeasurable Ht (gridNet d V)) (t : V → ℤ)
    (i : V) : Measurable fun ω : GridEnv Ht d V => (gridNet d V).ysol ω t i := by
  have hz : Measurable fun ω : GridEnv Ht d V => (gridNet d V).zsol ω t := h.2.2.1 t
  have hzi : Measurable fun ω : GridEnv Ht d V => (gridNet d V).zsol ω t i := (measurable_pi_apply i).comp hz
  have hb : Measurable fun p : GridEnv Ht d V × ℤ => p.1.2 i p.2 :=
    measurable_from_prod_countable_left fun n => by
      exact (measurable_pi_apply n).comp
        ((comap_measurable Seq.val).comp ((measurable_pi_apply i).comp measurable_snd))
  have hbit : Measurable fun ω : GridEnv Ht d V => ω.2 i ((gridNet d V).zsol ω t i) :=
    hb.comp (measurable_id.prodMk hzi)
  have : Measurable fun ω : GridEnv Ht d V =>
      (gridNet d V).zsol ω t i - (hgt (ω.2 i ((gridNet d V).zsol ω t i)) : ℤ) :=
    hzi.sub ((measurable_of_countable fun c : Ht => (hgt c : ℤ)).comp hbit)
  exact this

private lemma meas_eta {V : Finset (Site d)} (h : AllMeasurable Ht (gridNet d V)) (t : V → ℤ) :
    Measurable fun ω : GridEnv Ht d V => (gridNet d V).eta ω t := by
  refine measurable_pi_iff.2 fun i => ?_
  have hz : Measurable fun ω : GridEnv Ht d V => (gridNet d V).zsol ω t := h.2.2.1 t
  have hb : Measurable fun p : GridEnv Ht d V × ℤ => p.1.2 i p.2 :=
    measurable_from_prod_countable_left fun n => by
      exact (measurable_pi_apply n).comp
        ((comap_measurable Seq.val).comp ((measurable_pi_apply i).comp measurable_snd))
  exact hb.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hz))

private lemma meas_EvA {A : Finset (Site d)} (h : AllMeasurable Ht (gridNet d A)) (ξ : A → Ht)
    (m k : ℕ) (err : ℝ) : MeasurableSet (EvA A ξ m k err) := by
  have hy : ∀ (t : A → ℤ) (i : A), Measurable fun ω : GridEnv Ht d A => ((gridNet d A).ysol ω t i : ℝ) :=
    fun t i => (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (meas_ysol h t i)
  refine MeasurableSet.inter (?_ : MeasurableSet {ω | ∀ i, _}) (?_ : MeasurableSet {ω | ∀ i, _})
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hy _ i) measurable_const
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hy _ i)

end Facts

theorem testFrom_of_pieces (κ : Measure (Seq Ht)) (hκ : SiteStationary κ) (hB : 1 ≤ topHgt Ht)
    (R : S1Rows κ) (P : S1Pieces Ht) (d : ℕ) [NeZero d] (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ∀ V : Finset (Site d), Measure (Bits Ht V), BitFamily κ ν →
      TestFrom d C ν := by
  obtain ⟨c0, hc0, hG⟩ := R.green d hd
  obtain ⟨C0, hC0c⟩ : ∃ C0 : ℝ, C0 = topHgt Ht * c0 := ⟨_, rfl⟩
  have hC0 : 0 < C0 := by
    rw [hC0c]
    exact mul_pos (Nat.cast_pos.2 hB) hc0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le one_pos hd1
  refine ⟨48 * d, by positivity, fun ν hν K0 hK0 ε hε hε1 => ?_⟩
  have hstat : ∀ V : Finset (Site d), Stationary (ν V) := by
    intro V
    rw [hν V]
    exact R.bits d V
  have hprob : ∀ V : Finset (Site d), IsProbabilityMeasure ((gridNet d V).law (ν V)) := by
    intro V
    have := (hstat V).prob
    unfold Net.law Net.dirLaw
    infer_instance
  have hpop : ∀ V : Finset (Site d), Measure.map ((gridNet d V).popped (Ht := Ht)) ((gridNet d V).law (ν V))
      = (gridNet d V).lawF (ν V) := by
    intro V
    have := hprob V
    have hm := R.meas d V
    have hk : Measurable fun ω : GridEnv Ht d V => (gridNet d V).kappa ω.1 :=
      hm.2.2.2.2.2.1.comp measurable_fst
    have hp : Measurable ((gridNet d V).popped (Ht := Ht)) := hm.2.2.2.2.2.2
    have : IsFiniteMeasure ((gridNet d V).lawF (ν V)) := by
      unfold Net.lawF
      infer_instance
    have h := congrArg (Measure.map Prod.snd)
      (R.popLaw d V (ν V) (hstat V) (R.transient d V))
    rw [Measure.map_map measurable_snd (hk.prodMk hp), Measure.map_snd_prod] at h
    have : IsProbabilityMeasure
        (Measure.map (fun ω : GridEnv Ht d V => (gridNet d V).kappa ω.1) ((gridNet d V).law (ν V))) :=
      (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 inferInstance
    rw [measure_univ, one_smul] at h
    exact h
  -- the terminal law is the law of the terminal state of the popped environment
  have hpi : ∀ (V : Finset (Site d)) (t : V → ℤ) (E : Set (V → Ht)),
      (gridNet d V).stat (ν V) E
        = (gridNet d V).law (ν V) {ω | (gridNet d V).eta ((gridNet d V).popped ω) t ∈ E} := by
    intro V t E
    have hm := R.meas d V
    have he := meas_eta hm t
    have hp : Measurable ((gridNet d V).popped (Ht := Ht)) := hm.2.2.2.2.2.2
    rw [← R.terminal d V (ν V) (hstat V) (R.transient d V) t, ← hpop V, Measure.map_map he hp,
      Measure.map_apply (he.comp hp) (Set.toFinite E).measurableSet]
    rfl
  have hpiprob : ∀ V : Finset (Site d), IsProbabilityMeasure ((gridNet d V).stat (ν V)) := by
    intro V
    have := hprob V
    refine ⟨?_⟩
    rw [hpi V 0]
    simp
  -- almost surely popping ends and least solutions exist
  have hae : ∀ V : Finset (Site d), ∀ᵐ ω ∂(gridNet d V).law (ν V),
      (∃ k, (gridNet d V).PopsTo ω.1 k) ∧
      ∀ s, (∃ w, IsLeast {x | (gridNet d V).Super ω s x} w) ∧
        ∃ w, IsLeast {x | (gridNet d V).Super ((gridNet d V).popped ω) s x} w := by
    intro V
    have := (hstat V).prob
    have h1 : ∀ᵐ ω ∂(gridNet d V).law (ν V), ∃ k, (gridNet d V).PopsTo ω.1 k :=
      Measure.quasiMeasurePreserving_fst.ae (R.popStops d V (R.transient d V))
    have h2 := R.least d V (ν V) (hstat V) (R.transient d V)
    have h3 : ∀ᵐ ω ∂(gridNet d V).lawF (ν V), ∀ t : V → ℤ,
        (∃ z, IsLeast {z | (gridNet d V).Super ω t z} z) ∧
        (∃ q, IsLeast {q | (gridNet d V).Super0 ω.1 t q} q) ∧
        (∃ z, IsLeast {z | t ≤ (gridNet d V).H ω z} z) :=
      ProbabilityTheory.cond_absolutelyContinuous.ae_le h2
    rw [← hpop V] at h3
    have h4 := ae_of_ae_map (R.meas d V).2.2.2.2.2.2.aemeasurable h3
    filter_upwards [h1, h2, h4] with ω a b c
    exact ⟨a, fun s => ⟨(b s).1, (c s).1⟩⟩
  -- constants
  set mOf : ℕ → ℕ → ℕ := fun r N =>
    ⌈10 * (C0 + 1) * ((if N ≤ K0 * r then N else r : ℕ) : ℝ) ^ 2 / (2 * d)⌉₊ with hmOf
  set kOf : ℕ → ℕ := fun r => ⌈5 * ε * (r : ℝ) ^ 2⌉₊ with hkOf
  set c2 : ℝ := 10 * (C0 + 1) * (K0 : ℝ) ^ 2 + 2 * d with hc2
  set big : Prop := (C0 + 1) / (5 * d) < ε with hbig
  set evA : ∀ (r N : ℕ), (cube d N → Ht) → ∀ z : Site d,
      Set (GridEnv Ht d (ArwDensity.shift d z (cube d r))) := fun r N ξ z =>
    if hz : ArwDensity.shift d z (cube d r) ⊆ cube d N then
      if big then Set.univ
      else EvA _ (fun x => ξ ⟨x, hz x.2⟩) (mOf r N) (kOf r) (ε * (r : ℝ) ^ 2)
    else Set.univ with hevA
  have hmeas : ∀ r N ξ z, MeasurableSet (evA r N ξ z) := by
    intro r N ξ z
    simp only [hevA]
    split_ifs
    · exact MeasurableSet.univ
    · exact meas_EvA (R.meas d _) _ _ _ _
    · exact MeasurableSet.univ
  obtain ⟨r1, hr1⟩ : ∃ r1 : ℕ, ∀ r, r1 ≤ r → 1 ≤ r ∧ 1 ≤ ε * (r : ℝ) ^ 2 := by
    refine ⟨⌈1 / ε⌉₊ + 1, fun r hr => ⟨le_trans (Nat.le_add_left 1 _) hr, ?_⟩⟩
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hr
    have h2 : 1 / ε ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) hr)
    rw [div_le_iff₀ hε] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ε * r by positivity)]
  -- the sizes of `m` and `k`
  have hsize : ∀ r N : ℕ, r1 ≤ r → r ≤ N →
      let M : ℕ := if N ≤ K0 * r then N else r
      10 * (C0 + 1) * (M : ℝ) ^ 2 ≤ 2 * d * mOf r N ∧
      10 * (C0 + 1) * (r : ℝ) ^ 2 ≤ 2 * d * mOf r N ∧
      (2 * d * mOf r N : ℝ) ≤ c2 * (r : ℝ) ^ 2 ∧
      4 * ε * (r : ℝ) ^ 2 ≤ kOf r ∧
      (2 * d * kOf r : ℝ) ≤ 12 * d * ε * (r : ℝ) ^ 2 ∧
      (kOf r : ℝ) ≤ 6 * ε * (r : ℝ) ^ 2 := by
    intro r N hr hrN M
    obtain ⟨hr', hεr⟩ := hr1 r hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr'
    have hMr : r ≤ M := by
      simp only [M]
      split_ifs with h
      · exact hrN
      · exact le_rfl
    have hMK : M ≤ K0 * r := by
      simp only [M]
      split_ifs with h
      · exact h
      · exact Nat.le_mul_of_pos_left r hK0
    have hMr' : (r : ℝ) ≤ M := by exact_mod_cast hMr
    have hMK' : (M : ℝ) ≤ K0 * r := by exact_mod_cast hMK
    set x : ℝ := 10 * (C0 + 1) * (M : ℝ) ^ 2 / (2 * d) with hx
    have hm : (mOf r N : ℝ) = ⌈x⌉₊ := rfl
    have hxm : x ≤ (mOf r N : ℝ) := hm ▸ Nat.le_ceil x
    have hmx : (mOf r N : ℝ) ≤ x + 1 := hm ▸ (Nat.ceil_lt_add_one (by positivity)).le
    have h2d : (0 : ℝ) < 2 * d := by positivity
    have hx2 : 2 * d * x = 10 * (C0 + 1) * (M : ℝ) ^ 2 := by
      rw [hx]; field_simp
    have e1 : 10 * (C0 + 1) * (M : ℝ) ^ 2 ≤ 2 * d * mOf r N := by
      rw [← hx2]; exact mul_le_mul_of_nonneg_left hxm h2d.le
    have hk1 : 5 * ε * (r : ℝ) ^ 2 ≤ kOf r := Nat.le_ceil _
    have hk2 : (kOf r : ℝ) ≤ 6 * ε * (r : ℝ) ^ 2 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 5 * ε * (r : ℝ) ^ 2 by positivity)).le
      change (kOf r : ℝ) ≤ _ at this
      linarith
    refine ⟨e1, le_trans ?_ e1, ?_, ?_, ?_, hk2⟩
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMr' 2) (by positivity)
    · have h1 : (2 * d * mOf r N : ℝ) ≤ 10 * (C0 + 1) * (M : ℝ) ^ 2 + 2 * d := by
        have := mul_le_mul_of_nonneg_left hmx h2d.le
        rw [mul_add, hx2, mul_one] at this
        exact this
      have h2 : (M : ℝ) ^ 2 ≤ (K0 : ℝ) ^ 2 * (r : ℝ) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hMK' 2
      have h3 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hrR
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 10 * (C0 + 1) by positivity)
      have h5 := mul_le_mul_of_nonneg_left h3 h2d.le
      rw [hc2, add_mul]
      linarith
    · have : 0 ≤ ε * (r : ℝ) ^ 2 := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_left hk2 h2d.le
      linarith
  -- the bounds on one cube
  set Good : ℕ → ℝ → Prop := fun r τ => r1 ≤ r → ∀ N : ℕ, ∀ ξ : cube d N → Ht,
    ∀ (z : Site d) (hz : ArwDensity.shift d z (cube d r) ⊆ cube d N),
      let A := ArwDensity.shift d z (cube d r)
      let P := (gridNet d A).law (ν A) (evA r N ξ z)
      let π := (gridNet d A).stat (ν A)
      let v : (A → Ht) → A → ℝ := fun ζ x => bitReal (ξ ⟨x, hz x.2⟩) - bitReal (ζ x)
      P ≤ π {ζ | dPos r A (v ζ) ≤ 48 * d * ε} + ENNReal.ofReal τ ∧
      P ≤ π {ζ | dNeg r A (v ζ) ≤ 48 * d * ε} + ENNReal.ofReal τ ∧
      ∀ b : ℝ, 0 < b → b ≤ 1 →
        P ≤ π {ζ | dAbs r A (v ζ) ≤ b} + ENNReal.ofReal (48 * d * ε / b + τ) with hGood
  have hmono : ∀ r τ τ', τ ≤ τ' → Good r τ → Good r τ' := by
    intro r τ τ' hτ h hr N ξ z hz
    have h0 := h hr N ξ z hz
    refine ⟨h0.1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hτ)),
      h0.2.1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hτ)), fun b hb hb1 => ?_⟩
    exact (h0.2.2 b hb hb1).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hτ)))
  have hclosed : ∀ r τ, (∀ τ', τ < τ' → Good r τ') → Good r τ := by
    intro r τ h hr N ξ z hz
    refine ⟨?_, ?_, fun b hb hb1 => ?_⟩
    · exact le_add_ofReal_of_forall' fun τ' hτ' => (h τ' hτ' hr N ξ z hz).1
    · exact le_add_ofReal_of_forall' fun τ' hτ' => (h τ' hτ' hr N ξ z hz).2.1
    · exact le_add_ofReal_of_forall fun τ' hτ' => (h τ' hτ' hr N ξ z hz).2.2 b hb hb1
  have hev : ∀ τ, 0 < τ → ∃ r0, ∀ r, r0 ≤ r → Good r τ := by
    intro τ hτ
    obtain ⟨r2, _, h2⟩ := P.d1 P.a (P.b1 P.a P.f) (P.b2 P.f) d hd (2 * c2) ε (τ / 2) hε
      (by positivity)
    refine ⟨r2, fun r hr hr1' N ξ z hz => ?_⟩
    intro A Pr π v
    obtain ⟨hrpos, hεr⟩ := hr1 r hr1'
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
    have hrN : r ≤ N := side_le_of_subset z r N hrpos hz
    have := hprob A
    have := hpiprob A
    obtain ⟨hpot, hgreen⟩ := hG r hrpos z A le_rfl
    have h0 : ∀ i j : A, 0 ≤ greenMat d A i j := fun i j => (hgreen i j).1
    have hone : ∀ (q : (A → Ht) → Prop), (∀ ζ, q ζ) → π {ζ | q ζ} = 1 := by
      intro q hq
      rw [Set.eq_univ_of_forall (s := {ζ | q ζ}) hq]
      exact measure_univ
    have htriv : ∀ (x y : ℝ≥0∞), 1 ≤ x → Pr ≤ x + y := fun x y hx =>
      le_trans prob_le_one (le_trans hx le_self_add)
    by_cases hb' : big
    · -- the tolerance is above a threshold: the potentials are bounded anyway
      have hC0ε : C0 ≤ 48 * d * ε := by
        have h1 : C0 + 1 < ε * (5 * d) := (div_lt_iff₀ (by positivity)).1 hb'
        linarith
      have hpotv : ∀ ζ x, |pot d A (v ζ) x| ≤ C0 * (r : ℝ) ^ 2 := by
        intro ζ x
        exact abs_diffPot_le hC0c hpot h0 (fun y : A => ξ ⟨y, hz y.2⟩) ζ x
      have hsum : ∀ (ζ : A → Ht) (f : A → ℝ), (∀ x, f x ≤ C0 * (r : ℝ) ^ 2) →
          (∑ x, f x) / (r : ℝ) ^ (d + 2) ≤ C0 := by
        intro ζ f hf
        rw [div_le_iff₀ (by positivity)]
        refine (Finset.sum_le_sum fun x _ => hf x).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_shift_cube, nsmul_eq_mul,
          Nat.cast_pow]
        ring
      refine ⟨htriv _ _ (le_of_eq (hone _ fun ζ => ?_).symm),
        htriv _ _ (le_of_eq (hone _ fun ζ => ?_).symm), fun b hb hb1 => ?_⟩
      · refine (hsum ζ _ fun x => ?_).trans hC0ε
        exact max_le (le_trans (le_abs_self _) (hpotv ζ x)) (by positivity)
      · refine (hsum ζ _ fun x => ?_).trans hC0ε
        exact max_le (le_trans (neg_le_abs _) (hpotv ζ x)) (by positivity)
      · by_cases hbC : C0 ≤ b
        · refine htriv _ _ (le_of_eq (hone _ fun ζ => ?_).symm)
          exact (hsum ζ _ fun x => hpotv ζ x).trans hbC
        · refine le_trans prob_le_one (le_trans ?_ le_add_self)
          rw [ENNReal.one_le_ofReal]
          have h1 : 1 ≤ 48 * d * ε / b := by
            rw [one_le_div hb]; linarith [not_le.1 hbC]
          linarith
    · have hεsmall : ε * (5 * d) ≤ C0 + 1 := by
        have := not_lt.1 hb'
        rwa [le_div_iff₀ (by positivity)] at this
      have hEvA : evA r N ξ z = EvA A (fun x => ξ ⟨x, hz x.2⟩) (mOf r N) (kOf r)
          (ε * (r : ℝ) ^ 2) := by
        simp only [hevA]
        rw [dite_eq_left hz, ite_eq_right hb']
      set ξA : A → Ht := fun x => ξ ⟨x, hz x.2⟩ with hξA
      set m := mOf r N with hm
      set k := kOf r with hk
      obtain ⟨_, e2, e3, e4, e5, e6⟩ := hsize r N hr1' hrN
      rw [← hm] at e2 e3
      rw [← hk] at e4 e5 e6
      have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hrR
      have h12 : (2 * d * k : ℝ) ≤ 12 / 5 * (C0 + 1) * (r : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hεsmall (show 0 ≤ (r : ℝ) ^ 2 by positivity)
        linarith
      have hC0r : 0 ≤ (C0 + 1) * (r : ℝ) ^ 2 := by positivity
      have hkm : k ≤ m := by
        have h1 : (2 * d * k : ℝ) ≤ 2 * d * m := by linarith
        exact_mod_cast le_of_mul_le_mul_left h1 (by positivity)
      have hcast : ((m - k : ℕ) : ℤ) = (m : ℤ) - k := Nat.cast_sub hkm
      have hcastR : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := Nat.cast_sub hkm
      have hlow : 7 * (C0 + 1) * (r : ℝ) ^ 2 ≤ 2 * d * ((m : ℝ) - k) := by
        rw [mul_sub]; linarith
      have h4r : 4 * (r : ℝ) ^ 2 ≤ 2 * d * ((m : ℝ) - k) := by
        refine le_trans ?_ hlow
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hdiff : ∀ (ζ : A → Ht) (i : A), |diffPot A ζ ξA i| ≤ d * ((m : ℝ) - k) := by
        intro ζ i
        refine (abs_diffPot_le hC0c hpot h0 ζ ξA i).trans ?_
        have h1 : C0 * (r : ℝ) ^ 2 ≤ (C0 + 1) * (r : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hkm0 : (0 : ℝ) ≤ 2 * d * k := by positivity
      have hGm : (gridNet d A).law (ν A)
          {ω | ¬ LocalGood A ω (src A ξA (m + k)) (ε * (r : ℝ) ^ 2)} ≤ ENNReal.ofReal (τ / 2) := by
        have hc : (((m + k : ℕ)) : ℤ) = (m : ℤ) + k := Nat.cast_add m k
        rw [← hc]
        refine h2 r hr z A le_rfl (ν A) (hstat A) ξA (m + k) ?_ ?_ fun ζ i => ?_
        · push_cast
          rw [mul_add]; rw [mul_sub] at h4r; linarith
        · have h1 : (2 * d * k : ℝ) ≤ 2 * d * m := by rw [mul_sub] at h4r; linarith
          push_cast
          rw [mul_add, mul_assoc 2 c2]; linarith
        · refine (hdiff ζ i).trans ?_
          push_cast
          exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k]) hd0.le
      have hGp : (gridNet d A).law (ν A)
          {ω | ¬ LocalGood A ω (src A ξA (m - k)) (ε * (r : ℝ) ^ 2)} ≤ ENNReal.ofReal (τ / 2) := by
        rw [← hcast]
        refine h2 r hr z A le_rfl (ν A) (hstat A) ξA (m - k) ?_ ?_ fun ζ i => ?_
        · rw [hcastR]; exact h4r
        · have h1 : (0 : ℝ) ≤ 2 * d * m := by positivity
          rw [hcastR, mul_sub, mul_assoc 2 c2]; linarith
        · rw [hcastR]; exact hdiff ζ i
      -- the two bad events
      set Bm := {ω : GridEnv Ht d A | ¬ LocalGood A ω (src A ξA (m + k)) (ε * (r : ℝ) ^ 2)} with hBm
      set Bp := {ω : GridEnv Ht d A | ¬ LocalGood A ω (src A ξA (m - k)) (ε * (r : ℝ) ^ 2)} with hBp
      have hbad : (gridNet d A).law (ν A) (Bm ∪ Bp) ≤ ENNReal.ofReal τ := by
        refine (measure_union_le _ _).trans ((add_le_add hGm hGp).trans (le_of_eq ?_))
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      have hD := fun ω (hmem : ω ∈ EvA A ξA m k (ε * (r : ℝ) ^ 2))
          (g1 : LocalGood A ω (src A ξA (m + k)) (ε * (r : ℝ) ^ 2))
          (g2 : LocalGood A ω (src A ξA (m - k)) (ε * (r : ℝ) ^ 2))
          (a1 : ∃ k', (gridNet d A).PopsTo ω.1 k')
          (a2 : ∀ s, (∃ w, IsLeast {x | (gridNet d A).Super ω s x} w) ∧
            ∃ w, IsLeast {x | (gridNet d A).Super ((gridNet d A).popped ω) s x} w) =>
        P.d2 P.a d hd r hrpos z A rfl ξA m k ε ω hε hε1 h4r hdiff e5 hmem g1 g2 a1 a2
      have main : ∀ (T : Set (GridEnv Ht d A)),
          (∀ ω ∈ EvA A ξA m k (ε * (r : ℝ) ^ 2),
            LocalGood A ω (src A ξA (m + k)) (ε * (r : ℝ) ^ 2) →
            LocalGood A ω (src A ξA (m - k)) (ε * (r : ℝ) ^ 2) →
            (∃ k', (gridNet d A).PopsTo ω.1 k') →
            (∀ s, (∃ w, IsLeast {x | (gridNet d A).Super ω s x} w) ∧
              ∃ w, IsLeast {x | (gridNet d A).Super ((gridNet d A).popped ω) s x} w) → ω ∈ T) →
          Pr ≤ (gridNet d A).law (ν A) T + ENNReal.ofReal τ := by
        intro T hT
        have hle : Pr ≤ (gridNet d A).law (ν A) (T ∪ (Bm ∪ Bp)) := by
          refine measure_mono_ae ?_
          filter_upwards [hae A] with ω ha hmem
          have hmem' : ω ∈ EvA A ξA m k (ε * (r : ℝ) ^ 2) := hEvA ▸ hmem
          by_cases g1 : LocalGood A ω (src A ξA (m + k)) (ε * (r : ℝ) ^ 2)
          · by_cases g2 : LocalGood A ω (src A ξA (m - k)) (ε * (r : ℝ) ^ 2)
            · exact Or.inl (hT ω hmem' g1 g2 ha.1 ha.2)
            · exact Or.inr (Or.inr g2)
          · exact Or.inr (Or.inl g1)
        exact hle.trans ((measure_union_le _ _).trans (add_le_add le_rfl hbad))
      have h48 : (12 * (d : ℝ) + 5) * ε ≤ 48 * d * ε :=
        mul_le_mul_of_nonneg_right (by linarith) hε.le
      refine ⟨?_, ?_, fun b hb hb1 => ?_⟩
      · have hT := main {ω | (gridNet d A).eta ((gridNet d A).popped ω) (src A ξA (m + k)) ∈
            {ζ | dPos r A (v ζ) ≤ 48 * d * ε}} fun ω a1 a2 a3 a4 a5 =>
          (hD ω a1 a2 a3 a4 a5).1.trans h48
        rwa [← hpi A (src A ξA (m + k))] at hT
      · have hT := main {ω | (gridNet d A).eta ((gridNet d A).popped ω) (src A ξA (m - k)) ∈
            {ζ | dNeg r A (v ζ) ≤ 48 * d * ε}} fun ω a1 a2 a3 a4 a5 =>
          (hD ω a1 a2 a3 a4 a5).2.1.trans h48
        rwa [← hpi A (src A ξA (m - k))] at hT
      · by_cases hbs : b ≤ 2 * ((12 * d + 9) * ε)
        · refine le_trans prob_le_one (le_trans ?_ le_add_self)
          rw [ENNReal.one_le_ofReal]
          have h1 : 1 ≤ 48 * d * ε / b := by
            rw [one_le_div hb]
            have h2' : (24 * (d : ℝ) + 18) * ε ≤ 48 * d * ε :=
              mul_le_mul_of_nonneg_right (by linarith) hε.le
            linarith
          linarith
        · set X : Set (GridEnv Ht d A) := {ω | b / 2 ≤
            (∑ i, (((gridNet d A).ysol ((gridNet d A).popped ω) (src A ξA (m - k)) i : ℝ)
              - ((gridNet d A).ysol ((gridNet d A).popped ω) (src A ξA (m + k)) i : ℝ)))
                / (r : ℝ) ^ (d + 2)} with hX
          have hXle : (gridNet d A).law (ν A) X ≤ ENNReal.ofReal (48 * d * ε / b) := by
            refine (P.e P.a d hd r hrpos z A rfl (ν A) (hstat A) ξA m k b hb).trans
              (ENNReal.ofReal_le_ofReal ?_)
            have hr0 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
            rw [div_le_div_iff₀ (mul_pos hb hr0) hb]
            have := mul_le_mul_of_nonneg_left e6 (show (0 : ℝ) ≤ 8 * d * b by positivity)
            linarith
          have hT := main (X ∪ {ω | (gridNet d A).eta ((gridNet d A).popped ω) (src A ξA (m + k)) ∈
              {ζ | dAbs r A (v ζ) ≤ b}}) fun ω a1 a2 a3 a4 a5 => by
            by_cases hω : ω ∈ X
            · exact Or.inl hω
            · refine Or.inr ?_
              have h1 := (hD ω a1 a2 a3 a4 a5).2.2
              change ¬ (b / 2 ≤ _) at hω
              have h2' := not_le.1 hω
              have h3 := not_le.1 hbs
              exact le_trans h1 (by linarith)
          refine hT.trans ?_
          rw [ENNReal.ofReal_add (by positivity) hτ.le, ← add_assoc]
          refine add_le_add ((measure_union_le _ _).trans ?_) le_rfl
          rw [← hpi A (src A ξA (m + k)), add_comm]
          exact add_le_add le_rfl hXle
  obtain ⟨δ, hδ0, hδ, r3, hr3⟩ := exists_rate Good hmono hclosed hev
  obtain ⟨r4, hr4, h4⟩ := P.b3 P.a (P.b1 P.a P.f) (P.b2 P.f) d hd K0 c2 ε hK0 hε hε1
  refine ⟨δ, hδ0, hδ, max (max r1 r3) r4, le_trans hr4 (le_max_right _ _),
    fun r N hr hN hcase ξ => ?_⟩
  have hr1' : r1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hr3' : r3 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hr4' : r4 ≤ r := le_trans (le_max_right _ _) hr
  obtain ⟨hrpos, hεr⟩ := hr1 r hr1'
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
  refine ⟨evA r N ξ, hmeas r N ξ, ?_, fun z hz => hr3 r hr3' hr1' N ξ z hz⟩
  intro Z hZ hdisj E hfit hglob
  have := hpiprob (cube d N)
  have h1le : (gridNet d (cube d N)).stat (ν (cube d N)) E ≤ 2 :=
    le_trans prob_le_one one_le_two
  have hprod1 : (∀ z ∈ Z, evA r N ξ z = Set.univ) →
      ∏ z ∈ Z, (gridNet d (ArwDensity.shift d z (cube d r))).law
        (ν (ArwDensity.shift d z (cube d r))) (evA r N ξ z) = 1 := by
    intro h
    refine Finset.prod_eq_one fun z hz => ?_
    have := hprob (ArwDensity.shift d z (cube d r))
    rw [h z hz]
    exact measure_univ
  rcases Z.eq_empty_or_nonempty with hZe | ⟨z1, hz1⟩
  · rw [hZe, Finset.prod_empty, mul_one]
    exact h1le
  have hrN : r ≤ N := side_le_of_subset z1 r N hrpos (hZ z1 hz1)
  by_cases hb' : big
  · rw [hprod1 fun z hz => by
      simp only [hevA]; rw [dite_eq_left (hZ z hz), ite_eq_left hb'], mul_one]
    exact h1le
  have hεsmall : ε * (5 * d) ≤ C0 + 1 := by
    have := not_lt.1 hb'
    rwa [le_div_iff₀ (by positivity)] at this
  set m := mOf r N with hm
  set k := kOf r with hk
  set t := src (cube d N) ξ m with ht
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsize r N hr1' hrN
  rw [← hm] at e1 e2 e3
  rw [← hk] at e4 e5 e6
  have := hprob (cube d N)
  have hN' : N ≤ K0 * bigSide d r := by
    rcases hcase with h | h
    · exact h.trans (Nat.mul_le_mul_left K0 (le_bigSide d hrpos))
    · exact h.trans (Nat.le_mul_of_pos_left _ hK0)
  have hVsub : (cube d N) ⊆ ArwDensity.shift d 0 (cube d N) := by
    intro x hx
    simp only [ArwDensity.shift, Finset.mem_map]
    exact ⟨x, hx, by simp⟩
  have hdm : 5 * (C0 + 1) * (r : ℝ) ^ 2 ≤ d * m := by linarith
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hrR
  have h4m : 4 * (r : ℝ) ^ 2 ≤ 2 * d * m :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) e2
  have hglobal : ∀ η ∈ E, ∀ i, |diffPot (cube d N) η ξ i| ≤ d * m := by
    intro η hη i
    by_cases hc : N ≤ K0 * r
    · obtain ⟨hpot, hgreen⟩ := hG N hN 0 (cube d N) hVsub
      refine (abs_diffPot_le hC0c hpot (fun i j => (hgreen i j).1) η ξ i).trans ?_
      rw [ite_eq_left hc] at e1
      have h1 : C0 * (N : ℝ) ^ 2 ≤ 5 * (C0 + 1) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    · have h := (hglob.resolve_left hc) η hη i
      refine le_trans h (le_trans ?_ hdm)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
  set W : Set (cube d N) :=
    {i | ∃ z ∈ Z, i ∈ nearSet (cube d N) (ArwDensity.shift d z (cube d r))} with hW
  have hfitW : ∀ η ∈ E, ∀ i ∈ W, |diffPot (cube d N) η ξ i| ≤ ε * (r : ℝ) ^ 2 := by
    rintro η hη i ⟨z, hz, hi⟩
    exact hfit η hη z hz i hi
  set Q : Set (GridEnv Ht d (cube d N)) := {ω | NearGood (cube d N) ω t m W (ε * (r : ℝ) ^ 2)} with hQ
  set S : ((cube d N) → Ht) → Set (GridEnv Ht d (cube d N)) := fun η =>
    {ω | (gridNet d (cube d N)).eta ((gridNet d (cube d N)).popped ω) t = η} with hS
  have hSm : ∀ η, MeasurableSet (S η) := by
    intro η
    have h := (meas_eta (R.meas d (cube d N)) t).comp (R.meas d (cube d N)).2.2.2.2.2.2
    exact h (measurableSet_singleton η)
  have hstep : ∀ η ∈ E, (gridNet d (cube d N)).stat (ν (cube d N)) {η}
      ≤ 2 * (gridNet d (cube d N)).law (ν (cube d N)) (S η ∩ Q) := by
    intro η hη
    exact h4 r N hr4' hrN hN' 0 (cube d N) hVsub (ν (cube d N)) (hstat (cube d N)) ξ η m h4m e3
      (hglobal η hη) W (hfitW η hη)
  have hsum : (gridNet d (cube d N)).stat (ν (cube d N)) E
      ≤ 2 * (gridNet d (cube d N)).law (ν (cube d N)) Q := by
    have hfin : E.Finite := Set.toFinite E
    conv_lhs => rw [← hfin.coe_toFinset]
    rw [← sum_measure_singleton]
    refine (Finset.sum_le_sum fun η hη => hstep η (hfin.mem_toFinset.1 hη)).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ 2
    have h1 : ∀ η, (gridNet d (cube d N)).law (ν (cube d N)) (S η ∩ Q)
        = ((gridNet d (cube d N)).law (ν (cube d N))).restrict Q (S η) := fun η =>
      (Measure.restrict_apply (hSm η)).symm
    rw [Finset.sum_congr rfl fun η _ => h1 η, ← measure_biUnion_finset ?_ fun η _ => hSm η]
    · exact (measure_mono (Set.subset_univ _)).trans (le_of_eq (Measure.restrict_apply_univ _))
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun ω ha hb => hab (ha.symm.trans hb)
  obtain ⟨hres, hprod⟩ := P.c2 κ hκ d ν hν (cube d N)
  have haeV := hae (cube d N)
  have haeA : ∀ᵐ ω ∂(gridNet d (cube d N)).law (ν (cube d N)), ∀ z ∈ Z,
      ∀ hz : ArwDensity.shift d z (cube d r) ⊆ (cube d N), ∀ s,
        ∃ w, IsLeast
          {x | (gridNet d (ArwDensity.shift d z (cube d r))).Super (resEnv hz ω) s x} w := by
    rw [eventually_all_finset]
    intro z hz
    have h := (hres _ (hZ z hz)).quasiMeasurePreserving.ae (hae (ArwDensity.shift d z (cube d r)))
    filter_upwards [h] with ω hω _ s
    exact (hω.2 s).1
  have hQle : (gridNet d (cube d N)).law (ν (cube d N)) Q
      ≤ (gridNet d (cube d N)).law (ν (cube d N))
        (⋂ z, ⋂ hz : z ∈ Z, resEnv (hZ z hz) ⁻¹' evA r N ξ z) := by
    refine measure_mono_ae ?_
    filter_upwards [haeV, haeA] with ω hω hωA hωQ
    refine Set.mem_iInter₂.2 fun z hz => ?_
    have hzV : ArwDensity.shift d z (cube d r) ⊆ (cube d N) := hZ z hz
    show resEnv hzV ω ∈ evA r N ξ z
    have hEvA : evA r N ξ z = EvA _ (fun x => ξ ⟨x, hzV x.2⟩) m k (ε * (r : ℝ) ^ 2) := by
      simp only [hevA]
      rw [dite_eq_left hzV, ite_eq_right hb']
    rw [hEvA]
    obtain ⟨w, hw⟩ := (hω.2 t).1
    have hzsol : (gridNet d (cube d N)).zsol ω t = w := by
      have h : ∃ z, IsLeast {z | (gridNet d (cube d N)).Super ω t z} z := ⟨w, hw⟩
      unfold Net.zsol least
      rw [dite_eq_left h]
      exact h.choose_spec.unique hw
    have hy : ∀ i, (gridNet d (cube d N)).ysol ω t i = dep ω.2 w i := fun i => by
      unfold Net.ysol
      rw [hzsol]
    have hmemW : ∀ i ∈ nearSet (cube d N) (ArwDensity.shift d z (cube d r)), i ∈ W := fun i hi =>
      ⟨z, hz, hi⟩
    have hc := P.c1 d (cube d N) _ hzV ω ξ m k (4 * (ε * (r : ℝ) ^ 2)) w (hωA z hz hzV) hw
      (fun i hi a => by
        rw [← hy i]
        exact (hωQ i (hmemW i hi)).2 a)
      (by linarith)
    have hyx : ∀ x : ArwDensity.shift d z (cube d r),
        |(dep ω.2 w ⟨x, hzV x.2⟩ : ℝ) + 2 * d * m| ≤ 3 * (ε * (r : ℝ) ^ 2) := by
      intro x
      have h := (hωQ ⟨x, hzV x.2⟩ (hmemW _ (Or.inl x.2))).1
      rwa [hy] at h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have h1 : ((gridNet d _).ysol (resEnv hzV ω)
          (src _ (fun x => ξ ⟨x, hzV x.2⟩) (m + k)) x : ℝ) ≤ (dep ω.2 w ⟨x, hzV x.2⟩ : ℝ) := by
        exact_mod_cast (hc x).1
      have h2 := (abs_le.1 (hyx x)).2
      linarith
    · have h1 : (dep ω.2 w ⟨x, hzV x.2⟩ : ℝ) ≤ ((gridNet d _).ysol (resEnv hzV ω)
          (src _ (fun x => ξ ⟨x, hzV x.2⟩) (m - k)) x : ℝ) := by
        exact_mod_cast (hc x).2
      have h2 := (abs_le.1 (hyx x)).1
      linarith
  refine hsum.trans (mul_le_mul_right (hQle.trans (le_of_eq ?_)) 2)
  exact hprod Z (fun z => ArwDensity.shift d z (cube d r)) hZ hdisj (evA r N ξ) (hmeas r N ξ)

end HeightStacks
