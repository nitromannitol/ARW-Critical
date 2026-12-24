/-
Two sites in the stationary state: both are full with probability at most `5/16`.

The full occupation is read off the bits at time zero under the law conditioned on minimality.
That event has probability `det (I - P) = 3/4`; both bits are `true` with probability `1/4`; and
then `w = (2, 2)` can be taken back when the last two arrows of each site point to the other
site, which has probability `1/16`.
-/
import PairedD1.Common.CoinHalf
import PairedD1.FullWindows.Statements
import ArwStacks.SelectionProb
import ArwStacks.TerminalLawSourceFree
import ArwStacks.BitLawsStationary

open MeasureTheory ProbabilityTheory Filter ArwStacks ArwDensity ArwHyper
open scoped Topology ENNReal Classical

namespace ArwPaired

namespace PairFullProof

lemma line_p (i j : Fin 2) : (lineZ 2).P i j = if i = j then 0 else 1 / 2 := by
  have h : ∀ b : Bool, ((coin (1 / 2)) b).toReal = 1 / 2 := by
    intro b
    rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), coin_apply_half]
    simp
  simp only [Net.P, Matrix.of_apply, Fintype.sum_bool, lineZ, h]
  fin_cases i <;> fin_cases j <;> simp

lemma line_transient : (lineZ 2).Transient := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have key : ∀ (n : ℕ) (i j : Fin 2),
      0 ≤ ((lineZ 2).P ^ n) i j ∧ ((lineZ 2).P ^ n) i j ≤ (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro i j
      rw [pow_zero, pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, line_p, line_p]
      have h0 := ih i 0
      have h1 := ih i 1
      fin_cases j <;> norm_num <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  exact squeeze_zero (fun n => (key n i j).1) (fun n => (key n i j).2)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

lemma line_det : (1 - (lineZ 2).P).det = 3 / 4 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, line_p]
  norm_num

/-- The bits of the two sites are `true` at the times `0` and `-2`. -/
def bitsE : Set (Bits (Fin 2)) := {b | ∀ i, b i 0 = true ∧ b i (-2) = true}

/-- The last two arrows of each site point to the other site. -/
def arrowsB : Set (Dirs (fun _ : Fin 2 => Bool)) :=
  {e | e 0 (-1) = true ∧ e 0 0 = true ∧ e 1 (-1) = false ∧ e 1 0 = false}

lemma measurable_parity :
    Measurable fun h : Fin 2 → Bool => fun i (k : ℤ) => xor (h i) (decide (Odd k)) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
    (measurable_of_countable fun c : Bool => xor c (decide (Odd k))).comp (measurable_pi_apply i)

lemma measurable_bit (i : Fin 2) (k : ℤ) : Measurable fun b : Bits (Fin 2) => b i k :=
  (measurable_pi_apply k).comp (measurable_pi_apply i)

lemma measurableSet_bitsE : MeasurableSet bitsE := by
  have h : bitsE = ⋂ i, (fun b : Bits (Fin 2) => b i 0) ⁻¹' {true}
      ∩ (fun b : Bits (Fin 2) => b i (-2)) ⁻¹' {true} := by
    ext b; simp [bitsE]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_bit i 0 (measurableSet_singleton _)).inter
    (measurable_bit i (-2) (measurableSet_singleton _))

lemma full_parity :
    (Measure.infinitePi fun _ : Fin 2 => (coin (1 / 2)).toMeasure)
      (Set.pi (↑(Finset.univ : Finset (Fin 2))) fun _ => {true}) = 2⁻¹ * 2⁻¹ := by
  rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  simp only [coin_apply_half, Fin.prod_univ_two]

lemma parity_bitsE : parityBits (V := Fin 2) bitsE = 2⁻¹ * 2⁻¹ := by
  rw [parityBits, Measure.map_apply measurable_parity measurableSet_bitsE, ← full_parity]
  congr 1
  ext h
  have h2 : ¬ Odd (-2 : ℤ) := by rw [Int.not_odd_iff_even]; exact even_two.neg
  simp [bitsE, h2]

lemma parity_diff :
    parityBits (V := Fin 2) ({b | ∀ i, b i 0 = true} \ bitsE) = 0 := by
  have hm : MeasurableSet {b : Bits (Fin 2) | ∀ i, b i 0 = true} := by
    have h : {b : Bits (Fin 2) | ∀ i, b i 0 = true}
        = ⋂ i, (fun b : Bits (Fin 2) => b i 0) ⁻¹' {true} := by
      ext b; simp
    rw [h]
    exact MeasurableSet.iInter fun i => measurable_bit i 0 (measurableSet_singleton _)
  rw [parityBits, Measure.map_apply measurable_parity (hm.diff measurableSet_bitsE)]
  have h2 : ¬ Odd (-2 : ℤ) := by rw [Int.not_odd_iff_even]; exact even_two.neg
  refine measure_mono_null (fun h hh => ?_) measure_empty
  simp [bitsE, h2] at hh

lemma arrowsB_eq : arrowsB = Set.pi (↑(Finset.univ : Finset (Fin 2))) fun i =>
    Set.pi (↑({-1, 0} : Finset ℤ)) fun _ => {decide (i = 0)} := by
  ext e
  simp [arrowsB, Fin.forall_fin_two, and_assoc]

lemma measurableSet_arrowsB : MeasurableSet arrowsB := by
  rw [arrowsB_eq]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ =>
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _

lemma dir_arrowsB : (lineZ 2).dirLaw arrowsB = (2⁻¹ * 2⁻¹) * (2⁻¹ * 2⁻¹) := by
  have hone : ∀ i : Fin 2,
      (Measure.infinitePi fun _ : ℤ => ((lineZ 2).p i).toMeasure)
        (Set.pi (↑({-1, 0} : Finset ℤ)) fun _ => {decide (i = 0)}) = 2⁻¹ * 2⁻¹ := by
    intro i
    change (Measure.infinitePi fun _ : ℤ => (coin (1 / 2)).toMeasure) _ = _
    rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _,
      Finset.prod_pair (by norm_num), coin_apply_half]
  rw [arrowsB_eq, Net.dirLaw, Measure.infinitePi_pi _ fun _ _ =>
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _]
  simp only [hone, Fin.prod_univ_two]

/-- With full sites and these arrows, `w = (2, 2)` can be taken back. -/
lemma not_mem_Gev {ω : Env (fun _ : Fin 2 => Bool)} (hb : ω.2 ∈ bitsE) (ha : ω.1 ∈ arrowsB) :
    ω ∉ (lineZ 2).Gev := by
  intro hG
  obtain ⟨j, hj⟩ := hG (fun _ => 2) (fun h => two_ne_zero (congrFun h 0))
  have hd : dep ω.2 (fun _ : Fin 2 => -((2 : ℕ) : ℤ)) - dep ω.2 0 = fun _ => -2 := by
    funext i
    simp [dep, bit, (hb i).1, (hb i).2]
  have hI : Finset.Ioc (-2 : ℤ) 0 = {-1, 0} := by decide
  have hI' : Finset.Ioc (0 : ℤ) (-2) = ∅ := by decide
  obtain ⟨h1, h2, h3, h4⟩ := ha
  rw [hd] at hj
  simp only [Net.arr, count, hI, hI', Finset.sum_empty, zero_sub, Fin.sum_univ_two,
    Finset.sum_pair (show (-1 : ℤ) ≠ 0 by norm_num), h1, h2, h3, h4, Set.mem_ofPred_eq] at hj
  fin_cases j <;> simp [lineZ] at hj

end PairFullProof

open PairFullProof in
theorem PairFull_holds : PairFull := by
  unfold PairFull
  have hstat : Stationary (parityBits (V := Fin 2)) :=
    (BitLawsStationary_holds (V := Fin 2)).2
  have htr : (lineZ 2).Transient := line_transient
  have : IsProbabilityMeasure (parityBits (V := Fin 2)) := hstat.prob
  have : IsProbabilityMeasure (lineZ 2).dirLaw := by unfold Net.dirLaw; infer_instance
  have hmeas : AllMeasurable (lineZ 2) := AllMeasurable_holds (lineZ 2)
  have hsp : ShiftsPreserve (lineZ 2) parityBits := ShiftsPreserve_holds (lineZ 2) parityBits
  have hbij : ShiftBijection (lineZ 2) parityBits :=
    ShiftBijection_holds CountCocycle_holds hsp hmeas
  have hPhi : Measurable ((lineZ 2).Phi 0) :=
    (Bij.measure_inter_preimage_Phi CountCocycle_holds hsp hmeas hstat htr 0).1
  set g : Env (fun _ : Fin 2 => Bool) → (Fin 2 → Bool) := fun ω i => ω.2 i 0 with hg
  have hgm : Measurable g := measurable_pi_iff.2 fun i =>
    (measurable_bit i 0).comp measurable_snd
  have hlaw : (lineZ 2).stat parityBits = Measure.map g ((lineZ 2).lawG parityBits) := by
    have heta : (fun ω => (lineZ 2).eta ω 0) = g ∘ (lineZ 2).Phi 0 := by
      funext ω i
      simp only [Function.comp_apply, hg, Net.Phi, ArwStacks.shift, shiftBits, add_zero, Net.eta]
    rw [← TerminalLawSourceFree_holds (lineZ 2) parityBits hbij hmeas hstat htr 0, heta,
      ← Measure.map_map hgm hPhi, hbij hstat htr 0]
  set F : Set (Fin 2 → Bool) := {x | ∀ i, x i = true} with hF
  have hFm : MeasurableSet F := (Set.toFinite F).measurableSet
  have hsub : (lineZ 2).Gev ∩ g ⁻¹' F
      ⊆ arrowsBᶜ ×ˢ bitsE ∪ Set.univ ×ˢ ({b | ∀ i, b i 0 = true} \ bitsE) := by
    rintro ω ⟨hG, hfull⟩
    by_cases hb : ω.2 ∈ bitsE
    · exact Or.inl ⟨fun ha => not_mem_Gev hb ha hG, hb⟩
    · exact Or.inr ⟨Set.mem_univ _, hfull, hb⟩
  have hnum : (lineZ 2).law parityBits ((lineZ 2).Gev ∩ g ⁻¹' F)
      ≤ (lineZ 2).dirLaw arrowsBᶜ * (2⁻¹ * 2⁻¹) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (le_of_eq ?_))
    rw [Net.law, Measure.prod_prod, Measure.prod_prod, parity_bitsE, parity_diff, mul_zero,
      add_zero]
  have hcompl : (lineZ 2).dirLaw arrowsBᶜ
      = 1 - (2⁻¹ * 2⁻¹) * (2⁻¹ * 2⁻¹) := by
    rw [prob_compl_eq_one_sub measurableSet_arrowsB, dir_arrowsB]
  have hG : (lineZ 2).law parityBits (lineZ 2).Gev = ENNReal.ofReal (3 / 4) := by
    rw [(SelectionProb_holds hstat htr).2.2, line_det]
  have htop : (1 - (2⁻¹ * 2⁻¹) * (2⁻¹ * 2⁻¹) : ℝ≥0∞) * (2⁻¹ * 2⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
      (ENNReal.mul_ne_top (by simp) (by simp))
  have hle := ENNReal.toReal_mono htop (hcompl ▸ hnum)
  have hval : ((1 - (2⁻¹ * 2⁻¹) * (2⁻¹ * 2⁻¹) : ℝ≥0∞) * (2⁻¹ * 2⁻¹)).toReal = 15 / 64 := by
    have h1 : (2⁻¹ * 2⁻¹ : ℝ≥0∞) * (2⁻¹ * 2⁻¹) ≤ 1 := by
      have h : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 one_le_two
      exact mul_le_one' (mul_le_one' h h) (mul_le_one' h h)
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_one]
    norm_num
  rw [hval] at hle
  rw [hlaw, measureReal_def, Measure.map_apply hgm hFm, Net.lawG, cond_apply hmeas.2.1, hG,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
  linarith

end ArwPaired

#print axioms ArwPaired.PairFull_holds
