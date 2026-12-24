import StoredChips.Network
import StoredChips.S1
import StoredChips.Shared

/-
Taken from `lean/arw-stacks/ArwStacks/S1b3.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
`S1b3`: a terminal state for which the potential is under control forces, with probability at least
one half, the raw departures on `W`. The other statements which are used are hypotheses.

The environment is popped. The counts of popped letters and the popped environment are independent,
and the latter has the conditioned law. So the two properties "few popped letters" and "the popped
environment has the terminal state and good departures" hold together with probability at least
`(3/4)^2` times that of the terminal state, and on this event the raw departures are read off.
-/

open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity

open ArwStacks

namespace HeightStacks

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

private lemma isLeast_least {V : Type*} {S : Set (V → ℤ)} (h : ∃ z, IsLeast S z) :
    IsLeast S (least S) := by
  unfold least
  rw [dite_eq_left h]
  exact h.choose_spec

/-- `S1b3`. -/
theorem S1b3_holds (ha : S1a) (hb1 : S1b1 Ht) (hb2 : S1b2)
    (hpop : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (ν : Measure (Bits Ht V)),
      PopLaw (gridNet d V) ν)
    (hcomp : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), PopCompare Ht (gridNet d V))
    (hleast : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (ν : Measure (Bits Ht V)),
      LeastExists (gridNet d V) ν)
    (hterm : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (ν : Measure (Bits Ht V)),
      TerminalLawSourceFree (gridNet d V) ν)
    (htr : GridTransient)
    (hmeas : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), AllMeasurable Ht (gridNet d V))
    (hstops : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), PopStops (gridNet d V)) : S1b3 Ht := by
  intro d _ hd K0 c2 ε hK0 hε hε1
  obtain ⟨r1, hr1, H1⟩ := hb1 d hd K0 c2 ε (1 / 4) hK0 hε (by norm_num)
  obtain ⟨r2, _, H2⟩ := hb2 d hd K0 ε (1 / 4) hK0 hε (by norm_num)
  refine ⟨max r1 r2, le_trans hr1 (le_max_left _ _), ?_⟩
  intro r N hr hrN hN z0 V hV ν hν ξ η m hm1 hm2 hpotV W hpotW
  have hνp : IsProbabilityMeasure ν := hν.prob
  set net := gridNet d V with hnet
  set t : V → ℤ := src V ξ (m : ℤ) with ht
  set err : ℝ := ε * (r : ℝ) ^ 2 with herr
  have hr' : 1 ≤ r := le_trans hr1 (le_trans (le_max_left _ _) hr)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hr')
  have herr0 : 0 ≤ err := by positivity
  have herr1 : err < 2 * (r : ℝ) ^ 2 := by rw [herr]; nlinarith
  have hdm : (0 : ℝ) ≤ d * m := by positivity
  have hdm2 : 2 * (r : ℝ) ^ 2 ≤ d * m := by linarith
  -- the potential of `η' - t`
  have hpot : ∀ (η' : V → Ht) (i : V),
      ∑ j, greenMat d V i j * (bitReal (η' j) - (t j : ℝ)) = diffPot V η' ξ i + 2 * d * m := by
    intro η' i
    have h3 := (ha d V).2.2 i
    have hj : ∀ j, greenMat d V i j * (bitReal (η' j) - (t j : ℝ))
        = greenMat d V i j * (bitReal (η' j) - bitReal (ξ j))
          + (m : ℝ) * (greenMat d V i j * (exits V j : ℝ)) := by
      intro j
      rw [ht]
      simp only [src, bitReal]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib, ← Finset.mul_sum, h3]
    unfold diffPot pot Matrix.mulVec dotProduct
    ring
  -- the three measures
  have hdir : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have hlaw : IsProbabilityMeasure (net.law ν) := by unfold Net.law; infer_instance
  have hF : IsFiniteMeasure (net.lawF ν) := by unfold Net.lawF; infer_instance
  set F := net.lawF ν with hFdef
  have hetam : Measurable fun ω : GridEnv Ht d _ => net.eta ω t :=
    measurable_terminal net (hmeas d V).2.2.1 t
  have hκm : Measurable fun ω : GridEnv Ht d V => net.kappa ω.1 :=
    (hmeas d V).2.2.2.2.2.1.comp measurable_fst
  have hpm : Measurable (net.popped (Ht := Ht)) := (hmeas d V).2.2.2.2.2.2
  set E : Set (GridEnv Ht d V) := {ω | net.eta ω t = η} with hE
  have hEm : MeasurableSet E := hetam (measurableSet_singleton η)
  have hstat : net.stat ν {η} = F E := by
    rw [← hterm d V ν hν (htr d V) t, Measure.map_apply hetam (measurableSet_singleton _)]
    rfl
  -- the bad part of `E`
  set bad : Set (GridEnv Ht d V) := {ω | net.eta ω t = η ∧ ¬ InvGood V ω t err} with hbad
  have hbadle : F bad ≤ ENNReal.ofReal (1 / 4) * F E :=
    H1 r N (le_trans (le_max_left _ _) hr) hrN hN z0 V hV ν hν t η (2 * d * m) hm1 hm2 fun i => by
      rw [hpot]
      have := abs_le.1 (hpotV i)
      constructor <;> linarith [this.1, this.2]
  set M := toMeasurable F bad with hM
  set G : Set (GridEnv Ht d V) := E \ M with hG
  have hGm : MeasurableSet G := hEm.diff (measurableSet_toMeasurable _ _)
  have hEG : F E ≤ F bad + F G := by
    calc F E ≤ F (E ∩ M) + F (E \ M) := measure_le_inter_add_sdiff _ _ _
      _ ≤ F M + F G := by gcongr; exact Set.inter_subset_right
      _ = F bad + F G := by rw [hM, measure_toMeasurable]
  -- few popped letters
  set S : Set (Dirs fun _ : V => Fin d × Bool) := {e | ∀ i, (net.kappa e i : ℝ) ≤ err} with hS
  have hSle : (1 : ℝ≥0∞) ≤ net.dirLaw S + ENNReal.ofReal (1 / 4) := by
    have h2 := H2 r N (le_trans (le_max_right _ _) hr) hrN hN z0 V hV
    calc (1 : ℝ≥0∞) = net.dirLaw Set.univ := measure_univ.symm
      _ ≤ net.dirLaw (S ∪ {e | ∃ i, err < (net.kappa e i : ℝ)}) := by
          refine measure_mono fun e _ => ?_
          by_cases h : ∀ i, (net.kappa e i : ℝ) ≤ err
          · exact Or.inl h
          · push Not at h
            exact Or.inr h
      _ ≤ net.dirLaw S + net.dirLaw {e | ∃ i, err < (net.kappa e i : ℝ)} := measure_union_le _ _
      _ ≤ net.dirLaw S + ENNReal.ofReal (1 / 4) := by gcongr
  -- independence
  have hp := hpop d V ν hν (htr d V)
  rw [← hnet, ← hFdef] at hp
  have hκprob : IsProbabilityMeasure (Measure.map (fun ω => net.kappa ω.1) (net.law ν)) :=
    (Measure.isProbabilityMeasure_map_iff hκm.aemeasurable).2 hlaw
  set K : Set (V → ℕ) := {k | ∀ i, (k i : ℝ) ≤ err} with hK
  have hKm : MeasurableSet K := (Set.to_countable K).measurableSet
  have hKS : Measure.map (fun ω => net.kappa ω.1) (net.law ν) K = net.dirLaw S := by
    rw [Measure.map_apply hκm hKm]
    have : (fun ω : GridEnv Ht d V => net.kappa ω.1) ⁻¹' K = S ×ˢ Set.univ := by
      ext ω
      simp [hK, hS]
    rw [this, Net.law, Measure.prod_prod, measure_univ, mul_one]
  set H : Set (GridEnv Ht d V) := (fun ω => (net.kappa ω.1, (net.popped (Ht := Ht)) ω)) ⁻¹' (K ×ˢ G) with hH
  have hHG : net.law ν H = net.dirLaw S * F G := by
    rw [hH, ← Measure.map_apply (hκm.prodMk hpm) (hKm.prod hGm), hp, Measure.prod_prod, hKS]
  -- the law of the popped environment
  have hpopped : Measure.map (net.popped (Ht := Ht)) (net.law ν) = F := by
    have h1 := congrArg (Measure.map Prod.snd) hp
    rw [Measure.map_map measurable_snd (hκm.prodMk hpm), Measure.map_snd_prod, measure_univ,
      one_smul] at h1
    exact h1
  -- the almost sure properties
  have hA : ∀ᵐ ω ∂net.law ν, ∃ k, net.PopsTo ω.1 k :=
    (Measure.quasiMeasurePreserving_fst (μ := net.dirLaw) (ν := ν)).ae (hstops d V (htr d V))
  have hB := hleast d V ν hν (htr d V)
  rw [← hnet] at hB
  have hC : ∀ᵐ ω ∂net.law ν, ∃ z, IsLeast {z | net.Super ((net.popped (Ht := Ht)) ω) t z} z := by
    have h1 : ∀ᵐ ω ∂F, ∃ z, IsLeast {z | net.Super ω t z} z := by
      have hac : F ≪ net.law ν := cond_absolutelyContinuous
      exact hac.ae_le (hB.mono fun ω h => (h t).1)
    rw [← hpopped] at h1
    exact ae_of_ae_map hpm.aemeasurable h1
  have htarget : net.law ν H ≤ net.law ν
      ({ω | net.eta ((net.popped (Ht := Ht)) ω) t = η} ∩ {ω | NearGood V ω t m W err}) := by
    refine measure_mono_ae ?_
    filter_upwards [hA, hB, hC] with ω h1 h2 h3 hω
    have hκ : ∀ i, (net.kappa ω.1 i : ℝ) ≤ err := hω.1
    have hω2 : (net.popped (Ht := Ht)) ω ∈ G := hω.2
    have hη : net.eta ((net.popped (Ht := Ht)) ω) t = η := hω2.1
    have hinv : InvGood V ((net.popped (Ht := Ht)) ω) t err := by
      by_contra h
      exact hω2.2 (subset_toMeasurable F bad ⟨hη, h⟩)
    have hz : IsLeast {x | net.Super ω t x} (net.zsol ω t) := isLeast_least (h2 t).1
    have hz' : IsLeast {x | net.Super ((net.popped (Ht := Ht)) ω) t x} (net.zsol ((net.popped (Ht := Ht)) ω) t) :=
      isLeast_least h3
    have hyh : ∀ i, |(net.ysol ((net.popped (Ht := Ht)) ω) t i : ℝ) + (diffPot V η ξ i + 2 * d * m)| ≤ err := by
      intro i
      have := (hinv i).1
      rw [← hnet, hη, hpot] at this
      exact this
    have hy' : dep ((net.popped (Ht := Ht)) ω).2 (net.zsol ((net.popped (Ht := Ht)) ω) t) ≤ 0 := by
      intro i
      have h4 := (abs_le.1 (hyh i)).2
      have h5 := (abs_le.1 (hpotV i)).1
      have : (net.ysol ((net.popped (Ht := Ht)) ω) t i : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    have hc := (hcomp d V ω t _ _ h1 hz hz').1
    obtain ⟨hy, -, hcount⟩ := hc hy'
    refine ⟨hη, fun i hi => ?_⟩
    have hyi : (net.ysol ω t i : ℝ)
        = (net.ysol ((net.popped (Ht := Ht)) ω) t i : ℝ) - (net.kappa ω.1 i : ℝ) := by
      have h4 : net.ysol ω t i = net.ysol ((net.popped (Ht := Ht)) ω) t i - (net.kappa ω.1 i : ℤ) :=
        congrFun hy i
      rw [h4]
      push_cast
      ring
    have h4 := abs_le.1 (hyh i)
    have h5 := abs_le.1 (hpotW i hi)
    have h6 := hκ i
    have h7 : (0 : ℝ) ≤ net.kappa ω.1 i := Nat.cast_nonneg _
    rw [← hnet]
    refine ⟨?_, fun a => ?_⟩
    · rw [hyi, abs_le]
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
    · have hc1 : |(count (ω.1 i) {a} (net.ysol ω t i) : ℝ)
          - (count (((net.popped (Ht := Ht)) ω).1 i) {a} (net.ysol ((net.popped (Ht := Ht)) ω) t i) : ℝ)|
          ≤ (net.kappa ω.1 i : ℝ) := by
        exact_mod_cast hcount i {a}
      have hc2 := (hinv i).2 a
      rw [← hnet] at hc2
      have hprob : (net.p i a).toReal = 1 / (2 * d) := by
        simp [hnet, gridNet, ArwStacks.gridNet, PMF.uniformOfFintype_apply, mul_comm]
      rw [hprob] at hc2
      set y' : ℝ := (net.ysol ((net.popped (Ht := Ht)) ω) t i : ℝ) with hydef
      have hd0 : (0 : ℝ) < 2 * d := by linarith
      have h8 : |1 / (2 * (d : ℝ)) * y' + m| ≤ err := by
        have e : 1 / (2 * (d : ℝ)) * y' + m = (y' + 2 * d * m) / (2 * d) := by
          field_simp
        rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
        have h9 : |y' + 2 * d * m| ≤ 2 * err := by
          rw [abs_le]
          constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
        nlinarith
      have h10 := abs_le.1 hc1
      have h11 := abs_le.1 hc2
      have h12 := abs_le.1 h8
      rw [abs_le]
      constructor <;> linarith [h10.1, h10.2, h11.1, h11.2, h12.1, h12.2]
  -- the numbers
  have key : F E ≤ 2 * (net.dirLaw S * F G) := by
    have hfin : ∀ X, F X ≠ ⊤ := fun X => measure_ne_top _ _
    have hSfin : net.dirLaw S ≠ ⊤ := measure_ne_top _ _
    have h4 : (1 : ℝ) / 4 ≥ 0 := by norm_num
    have e1 : (F E).toReal ≤ 1 / 4 * (F E).toReal + (F G).toReal := by
      have h := le_trans hEG (add_le_add_left hbadle _)
      have h' := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _), hfin _⟩) h
      rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)) (hfin _),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal h4] at h'
    have e2 : (1 : ℝ) ≤ (net.dirLaw S).toReal + 1 / 4 := by
      have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hSfin, ENNReal.ofReal_ne_top⟩) hSle
      rwa [ENNReal.toReal_add hSfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h4,
        ENNReal.toReal_one] at h'
    rw [← ENNReal.toReal_le_toReal (hfin _)
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hSfin (hfin _))),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    have e3 : 0 ≤ (F G).toReal := ENNReal.toReal_nonneg
    have e4 : 0 ≤ (F E).toReal := ENNReal.toReal_nonneg
    nlinarith
  rw [hstat]
  refine le_trans key ?_
  rw [← hHG]
  gcongr

end HeightStacks
