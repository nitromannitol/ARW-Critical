/-
For every model whose instruction lists push forward to the law of independent jump directions,
the conditions (T1)-(T5) hold along sequences which avoid a countable list of events, each of
exponentially small probability. The levels of a step profile enter a box of radius `A R` only
through the values on a finite set of cells which does not depend on `R`, so countably many events
suffice. The events of the Poisson field have the same probability under every model.
-/
import HighDim.Ident.Pieces
import ArwDensity.StackProb

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

variable {d : ℕ}

/-- The cells of side `1 / n` which meet the box of radius `⌈A R⌉`, for every `R ≥ 1`. -/
private noncomputable def cells (d : ℕ) (A : ℝ) (n : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ => Finset.Icc (-((n * ⌈A⌉₊ : ℕ) : ℤ)) (n * ⌈A⌉₊ : ℕ)

private lemma cell_mem (A : ℝ) (n R : ℕ) (hR : 1 ≤ R) {y : Site d}
    (hy : y ∈ nbox (0 : Site d) ⌈A * R⌉₊) :
    (fun i => ⌊(n : ℝ) * (y i : ℝ) / R⌋) ∈ cells d A n := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  have hN : ⌈A * R⌉₊ ≤ ⌈A⌉₊ * R := Nat.ceil_le.2 (by
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil A) (Nat.cast_nonneg R))
  have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hy i)
  simp only [Pi.zero_apply, zero_sub, zero_add] at h
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : -((⌈A⌉₊ : ℝ) * R) ≤ (y i : ℝ) := by
    have : -((⌈A⌉₊ * R : ℕ) : ℤ) ≤ y i := le_trans (neg_le_neg (Int.ofNat_le.2 hN)) h.1
    exact_mod_cast this
  have h2 : (y i : ℝ) ≤ (⌈A⌉₊ : ℝ) * R := by
    have : y i ≤ ((⌈A⌉₊ * R : ℕ) : ℤ) := le_trans h.2 (Int.ofNat_le.2 hN)
    exact_mod_cast this
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩
  · push_cast
    rw [le_div_iff₀ hR0]
    nlinarith [mul_le_mul_of_nonneg_left h1 hn]
  · push_cast
    refine lt_of_le_of_lt ?_ (lt_add_one _)
    rw [div_le_iff₀ hR0]
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]

private lemma stepLevel_congr (A : ℝ) (n R : ℕ) (hR : 1 ≤ R) {lev lev' : Site d → ℚ}
    (h : ∀ c ∈ cells d A n, lev c = lev' c) {y : Site d}
    (hy : y ∈ nbox (0 : Site d) ⌈A * R⌉₊) : stepLevel n lev R y = stepLevel n lev' R y := by
  rw [stepLevel, stepLevel, h _ (cell_mem A n R hR hy)]

private lemma expSmall_empty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {B : ℕ → Set Ω}
    (h : ∀ R, B R = ∅) : ExpSmall P B :=
  ⟨1, one_pos, 0, fun R _ => by simp [h R]⟩

/-- A bound with `R ^ d` in the exponent is exponentially small. -/
private lemma expSmall_of_pow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {B : ℕ → Set Ω}
    (hd : d ≠ 0) {c C : ℝ} (hc : 0 < c)
    (h : ∀ R : ℕ, 1 ≤ R → P (B R) ≤ ENNReal.ofReal (C * Real.exp (-c * (R : ℝ) ^ d))) :
    ExpSmall P B := by
  refine ⟨c, hc, max C 0, fun R hR => (h R hR).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_max_right C 0))
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hR1 hd) hc.le

/-- An event of the jump directions has under the Poisson field and the instruction lists of the
model at most the probability it has under independent jump directions. -/
private lemma arrow_event [NeZero d] (m : Model d) (hm : ModelFacts m) (p : ℝ≥0)
    (F : Set (Site d → ℕ → Fin d × Bool)) :
    poissonInput m p {x | m.arrow x.2 ∈ F} ≤ arrowMeasure d F := by
  have := hm.prob
  have hf : Measurable fun x : (Site d → ℕ) × (Site d → m.α) => m.arrow x.2 :=
    hm.push.measurable.comp measurable_snd
  have e : (poissonInput m p).map (fun x => m.arrow x.2) = arrowMeasure d := by
    rw [← hm.push.map_eq, show (fun x : (Site d → ℕ) × (Site d → m.α) => m.arrow x.2)
      = m.arrow ∘ Prod.snd from rfl, ← Measure.map_map hm.push.measurable measurable_snd,
      poissonInput, Measure.map_snd_prod, measure_univ, one_smul]
  rw [← e]
  exact Measure.le_map_apply hf.aemeasurable F

/-- An event of the Poisson field alone has its Poisson probability under every model whose
instruction lists have a probability law. -/
private lemma poisson_fst (m : Model d) [IsProbabilityMeasure m.μ] (p : ℝ≥0)
    (S : Set (Site d → ℕ)) :
    poissonInput m p {x | x.1 ∈ S}
      = Measure.infinitePi (fun _ : Site d => poissonMeasure p) S := by
  rw [show {x : (Site d → ℕ) × (Site d → m.α) | x.1 ∈ S} = S ×ˢ Set.univ by ext; simp,
    poissonInput, Measure.prod_prod, measure_univ, mul_one]

/-- The conditions (T1)-(T5) hold outside countably many exponentially small events, where (T5) is
asked for `j ≥ J b γ` only, and is given for these `j`. On the line (T5) is known only for small
intervals, so `J` cannot be `0` there. -/
theorem condList_core [NeZero d] (hT1 : DirLpProb) (hT3 : StepDirProb) (hT4 : FluctDirProb)
    (hT2 : PoissonPotC) (hd : 1 ≤ d) {m : Model d} (hm : ModelFacts m) {A M : ℝ} (hA : 0 < A)
    (hM : 1 ≤ M) {p : ℝ≥0} {ρ : ℝ} (J : ℚ → ℚ → ℕ)
    (hT5 : ∀ b γ : ℚ, 0 < b → 0 < γ → ∀ j : ℕ, J b γ ≤ j →
      ExpSmall (poissonInput m p) fun R => {ω | ∃ t : Tuple d,
        Stabilizes m ⌈A * R⌉₊ M R ω.1 ω.2 t ∧ ¬ T5 ⌈A * R⌉₊ R b γ (1 / (j + 1)) ρ t})
    {D : Set (E d → ℝ)} (hD : D.Countable) (htest : ∀ φ ∈ D, IsTest A φ) :
    ∃ C6 : ℝ, ∃ T : ℕ → ℕ → Set ((Site d → ℕ) × (Site d → m.α)),
      (∀ i, ExpSmall (poissonInput m p) (T i)) ∧
      ∀ s : Seq m, Tendsto s.R atTop atTop → (∀ k, 1 ≤ s.R k) →
        (∀ k, Stabilizes m ⌈A * s.R k⌉₊ M (s.R k) (s.ν0 k) (s.ω k) (s.t k)) →
        (∀ i, ∀ᶠ k in atTop, (s.ν0 k, s.ω k) ∉ T i (s.R k)) →
        s.Basic A M p ∧ T3cond s A M D ∧ T4cond s A M C6 ∧
          ∀ b γ : ℚ, 0 < b → 0 < γ → ∀ j : ℕ, J b γ ≤ j → ∀ᶠ k in atTop,
            T5 ⌈A * s.R k⌉₊ (s.R k) b γ (1 / (j + 1)) ρ (s.t k) := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have : Countable D := hD.to_subtype
  have := hm.prob
  have : IsProbabilityMeasure (instrMeasure d 1) := by
    have := isProbabilityMeasure_instrLaw d 1 (Nat.one_le_iff_ne_zero.2 hd0) one_pos
    unfold instrMeasure
    infer_instance
  have : IsProbabilityMeasure (arwModel d 1).μ := this
  obtain ⟨c1, hc1, C, C1, h1⟩ := hT1 d hd A M hA hM
  obtain ⟨C6, h4⟩ := hT4 d hd A M hA hM
  set P := poissonInput m p
  let Adm (n : ℕ) (g : cells d A n → ℚ) (lev : Site d → ℚ) : Prop :=
    (∀ c, 0 ≤ lev c ∧ (lev c : ℝ) ≤ M) ∧ ∀ c : cells d A n, lev c = g c
  let B1 (R : ℕ) : Set ((Site d → ℕ) × (Site d → m.α)) :=
    {x | ¬ T1 (m.arrow x.2) ⌈A * R⌉₊ M R C1}
  let B2 (j R : ℕ) : Set ((Site d → ℕ) × (Site d → m.α)) :=
    {x | ¬ T2 ⌈A * R⌉₊ R p (1 / (j + 1)) x.1}
  let B3 (n : ℕ) (g : cells d A n → ℚ) (φ : D) (j R : ℕ) :
      Set ((Site d → ℕ) × (Site d → m.α)) :=
    {x | 1 ≤ n ∧ ∃ lev, Adm n g lev ∧ (1 / (j + 1) : ℝ) <
      |stepSum (m.arrow x.2) ⌈A * R⌉₊ R (stepLevel n lev R) φ.1|}
  let B4 (n : ℕ) (g : cells d A n → ℚ) (h : ℚ) (R : ℕ) :
      Set ((Site d → ℕ) × (Site d → m.α)) :=
    {x | 1 ≤ n ∧ 0 < h ∧ ∃ lev, Adm n g lev ∧ C6 * Real.sqrt h * (R : ℝ) ^ d <
      ∑ y ∈ nbox (0 : Site d) ⌈A * R⌉₊, psiDir (m.arrow x.2) M h R (stepLevel n lev R y) y}
  let B5 (b γ : ℚ) (j R : ℕ) : Set ((Site d → ℕ) × (Site d → m.α)) :=
    {x | 0 < b ∧ 0 < γ ∧ J b γ ≤ j ∧ ∃ t : Tuple d,
      Stabilizes m ⌈A * R⌉₊ M R x.1 x.2 t ∧ ¬ T5 ⌈A * R⌉₊ R b γ (1 / (j + 1)) ρ t}
  have e1 : ExpSmall P B1 :=
    ⟨c1, hc1, C, fun R hR => (arrow_event m hm p
      {a | ¬ T1 a ⌈A * R⌉₊ M R C1}).trans (h1 R hR)⟩
  -- the events of the Poisson field are carried over from activated random walk
  have e2 : ∀ j, ExpSmall P (B2 j) := fun j => by
    obtain ⟨c, hc, C', h⟩ := hT2 d hd 1 one_pos A hA p (1 / (j + 1)) (by positivity)
    refine ⟨c, hc, C', fun R hR => ?_⟩
    calc P (B2 j R) = _ := poisson_fst m p {ν | ¬ T2 ⌈A * R⌉₊ R p (1 / (j + 1)) ν}
      _ = _ := (poisson_fst (arwModel d 1) p {ν | ¬ T2 ⌈A * R⌉₊ R p (1 / (j + 1)) ν}).symm
      _ ≤ _ := h R hR
  have e3 : ∀ n g φ j, ExpSmall P (B3 n g φ j) := by
    intro n g φ j
    by_cases h : 1 ≤ n ∧ ∃ lev, Adm n g lev
    · obtain ⟨hn, lev0, h0⟩ := h
      obtain ⟨c, hc, C', hb⟩ := hT3 d hd A M hA hM n hn φ.1 (htest _ φ.2)
        (1 / (j + 1)) (by positivity)
      refine expSmall_of_pow (d := d) P hd0 (C := C') hc fun R hR => ?_
      refine le_trans (measure_mono ?_) ((arrow_event m hm p _).trans (hb lev0 h0.1 R hR))
      rintro x ⟨_, lev, hl, hx⟩
      have e : stepSum (m.arrow x.2) ⌈A * R⌉₊ R (stepLevel n lev R) φ.1
          = stepSum (m.arrow x.2) ⌈A * R⌉₊ R (stepLevel n lev0 R) φ.1 := by
        unfold stepSum
        congr 1
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [stepLevel_congr A n R hR
          (fun c hc => (hl.2 ⟨c, hc⟩).trans (h0.2 ⟨c, hc⟩).symm) hy]
      rw [e] at hx
      exact hx
    · exact expSmall_empty P fun R => Set.eq_empty_of_forall_notMem fun x hx =>
        h ⟨hx.1, hx.2.imp fun _ h => h.1⟩
  have e4 : ∀ n g h, ExpSmall P (B4 n g h) := by
    intro n g h
    by_cases hh : 1 ≤ n ∧ 0 < h ∧ ∃ lev, Adm n g lev
    · obtain ⟨hn, hh0, lev0, h0⟩ := hh
      obtain ⟨c, hc, C', hb⟩ := h4 h (by exact_mod_cast hh0) n hn
      refine expSmall_of_pow (d := d) P hd0 (C := C') hc fun R hR => ?_
      refine le_trans (measure_mono ?_) ((arrow_event m hm p _).trans (hb lev0 h0.1 R hR))
      rintro x ⟨_, _, lev, hl, hx⟩
      have e : ∑ y ∈ nbox (0 : Site d) ⌈A * R⌉₊,
            psiDir (m.arrow x.2) M h R (stepLevel n lev R y) y
          = ∑ y ∈ nbox (0 : Site d) ⌈A * R⌉₊,
            psiDir (m.arrow x.2) M h R (stepLevel n lev0 R y) y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [stepLevel_congr A n R hR
          (fun c hc => (hl.2 ⟨c, hc⟩).trans (h0.2 ⟨c, hc⟩).symm) hy]
      rw [e] at hx
      exact hx
    · exact expSmall_empty P fun R => Set.eq_empty_of_forall_notMem fun x hx =>
        hh ⟨hx.1, hx.2.1, hx.2.2.imp fun _ h => h.1⟩
  have e5 : ∀ b γ j, ExpSmall P (B5 b γ j) := by
    intro b γ j
    by_cases h : 0 < b ∧ 0 < γ ∧ J b γ ≤ j
    · obtain ⟨c, hc, C', hb⟩ := hT5 b γ h.1 h.2.1 j h.2.2
      exact ⟨c, hc, C', fun R hR => le_trans (measure_mono fun x hx => hx.2.2.2) (hb R hR)⟩
    · exact expSmall_empty P fun R => Set.eq_empty_of_forall_notMem fun x hx =>
        h ⟨hx.1, hx.2.1, hx.2.2.1⟩
  -- one enumeration of all the events
  let ι := Unit ⊕ ℕ ⊕ (Σ n : ℕ, (cells d A n → ℚ) × D × ℕ)
    ⊕ (Σ n : ℕ, (cells d A n → ℚ) × ℚ) ⊕ (ℚ × ℚ × ℕ)
  let B : ι → ℕ → Set ((Site d → ℕ) × (Site d → m.α)) :=
    Sum.elim (fun _ => B1) <| Sum.elim B2 <|
      Sum.elim (fun i => B3 i.1 i.2.1 i.2.2.1 i.2.2.2) <|
        Sum.elim (fun i => B4 i.1 i.2.1 i.2.2) fun i => B5 i.1 i.2.1 i.2.2
  have eB : ∀ i, ExpSmall P (B i) := by
    rintro (_ | j | ⟨n, g, φ, j⟩ | ⟨n, g, h⟩ | ⟨b, γ, j⟩)
    exacts [e1, e2 j, e3 n g φ j, e4 n g h, e5 b γ j]
  have : Nonempty ι := ⟨Sum.inl ()⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat ι
  refine ⟨C6, fun i => B (en i), fun i => eB (en i), fun s hR hR1 hst hav => ?_⟩
  have av : ∀ i : ι, ∀ᶠ k in atTop, (s.ν0 k, s.ω k) ∉ B i (s.R k) := by
    intro i
    obtain ⟨n, rfl⟩ := hen i
    exact hav n
  have small : ∀ δ : ℝ, 0 < δ → ∃ j : ℕ, (1 / (j + 1) : ℝ) ≤ δ := fun δ hδ =>
    (exists_nat_one_div_lt hδ).imp fun _ h => h.le
  refine ⟨⟨hR, hR1, hst, ⟨C1, ?_⟩, fun δ hδ => ?_⟩, ?_, ?_, ?_⟩
  · exact (av (Sum.inl ())).mono fun k hk => not_not.1 hk
  · obtain ⟨j, hj⟩ := small δ hδ
    refine (av (Sum.inr (Sum.inl j))).mono fun k hk x => ?_
    exact (not_not.1 hk x).trans (mul_le_mul_of_nonneg_right hj (sq_nonneg _))
  · intro n hn lev hlev φ hφ δ hδ
    obtain ⟨j, hj⟩ := small δ hδ
    refine (av (Sum.inr (Sum.inr (Sum.inl ⟨n, fun c => lev c, ⟨φ, hφ⟩, j⟩)))).mono
      fun k hk => le_trans (not_lt.1 fun h => hk ?_) hj
    exact ⟨hn, lev, ⟨hlev, fun _ => rfl⟩, h⟩
  · intro n hn lev hlev h hh
    refine (av (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨n, fun c => lev c, h⟩))))).mono
      fun k hk => not_lt.1 fun hlt => hk ?_
    exact ⟨hn, hh, lev, ⟨hlev, fun _ => rfl⟩, hlt⟩
  · intro b γ hb hγ j hj
    refine (av (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, γ, j)))))).mono
      fun k hk => by_contra fun h => hk ?_
    exact ⟨hb, hγ, hj, s.t k, hst k, h⟩

/-- **CondGen.** For every model with the facts used of activated random walk, the conditions
(T1)-(T5) hold outside countably many exponentially small events. -/
theorem CondGen_holds : CondGen := by
  intro hT1 hT3 hT4 hT2 d _ hd m hm hT5 A M hA hM p ρ hρ hconc D hD htest
  obtain ⟨C6, T, hT, h⟩ := condList_core hT1 hT3 hT4 hT2 (by omega) hm hA hM (fun _ _ => 0)
    (fun b γ hb hγ j _ => hT5 A M hA hM p ρ hρ hconc b γ (1 / (j + 1))
      (by exact_mod_cast hb) (by exact_mod_cast hγ) (by positivity)) hD htest
  refine ⟨C6, T, hT, fun s hR hR1 hst hav => ?_⟩
  obtain ⟨h1, h3, h4, h5⟩ := h s hR hR1 hst hav
  exact ⟨h1, h3, h4, fun b γ hb hγ => Eventually.of_forall fun j =>
    h5 b γ hb hγ j (Nat.zero_le _)⟩

end ArwHighDim
