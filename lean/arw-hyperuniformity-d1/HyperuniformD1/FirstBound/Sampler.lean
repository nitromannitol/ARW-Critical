import HyperuniformD1.FirstBound.Steps
import ArwStacks.TerminalLawARW
import ArwStacks.AllMeasurable
import ArwMonotonicity.Absorption
import ArwMonotonicity.Grid
import ArwMonotonicity.Relabel

/-!
Under the tree law the terminal bits at zero source have the law of the wired chain. The sampler
itself is the terminal law of the finite network; here the line is identified with the wired
interval.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

private theorem p1s_segSite (n : ℕ) : Function.Bijective (segSite n) := by
  constructor
  · intro i j h
    have h0 := congrFun (congrArg Subtype.val h) 0
    change 1 + (i.1 : ℤ) = 1 + (j.1 : ℤ) at h0
    exact Fin.ext (by omega)
  · rintro ⟨v, hv⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hv
    rw [Finset.mem_Ico] at hz
    refine ⟨⟨(z - 1).toNat, by omega⟩, Subtype.ext (funext fun _ => ?_)⟩
    change 1 + (((z - 1).toNat : ℕ) : ℤ) = z
    omega

/-- The fair walk on the line of `n` sites is the wired walk on the interval. -/
private theorem p1s_matrix (lam : ℝ) (n : ℕ) (e : Fin n ≃ seg 1 n)
    (he : ∀ i, e i = segSite n i) :
    (lineZ n).P = ((grid 1 lam (seg 1 n)).relabel e).P := by
  ext i j
  have hc : ∀ a : Bool, (coin (1 / 2) a).toReal = 1 / 2 := by
    intro a
    have h1 : min (ENNReal.ofReal 2⁻¹) 1 = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      exact min_eq_left (ENNReal.inv_le_one.2 one_le_two)
    cases a <;> simp only [coin, PMF.ofFintype_apply, Bool.cond_true, Bool.cond_false, one_div,
      h1, ENNReal.one_sub_inv_two, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hadj : Adj (segSite n i : Site 1) (segSite n j : Site 1) ↔
      i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    unfold Adj
    rw [Fin.sum_univ_one]
    change (1 + (i.1 : ℤ) - (1 + (j.1 : ℤ))).natAbs = 1 ↔ _
    omega
  have hr : ((grid 1 lam (seg 1 n)).relabel e).P i j
      = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 2 else 0 := by
    change (if Adj (e i : Site 1) (e j : Site 1) then (1 : ℝ) / (2 * ((1 : ℕ) : ℝ)) else 0) = _
    simp only [he, hadj, Nat.cast_one, mul_one]
  have hup : (lineZ n).head i true = some j ↔ i.1 + 1 = j.1 := by
    change (if h : i.1 + 1 < n then some (⟨i.1 + 1, h⟩ : Fin n) else none) = some j ↔ _
    split_ifs with h
    · rw [Option.some_inj, Fin.ext_iff]
    · have := j.2
      exact iff_of_false (by simp) (by omega)
  have hdown : (lineZ n).head i false = some j ↔ j.1 + 1 = i.1 := by
    change (if i.1 = 0 then none
      else some (⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin n)) = some j ↔ _
    split_ifs with h
    · exact iff_of_false (by simp) (by omega)
    · rw [Option.some_inj, Fin.ext_iff]
      change i.1 - 1 = j.1 ↔ _
      omega
  have hp : ∀ a, ((lineZ n).p i a).toReal = 1 / 2 := fun a => hc a
  rw [hr]
  change ∑ a : Bool, (if (lineZ n).head i a = some j then ((lineZ n).p i a).toReal else 0) = _
  rw [Fintype.sum_bool]
  simp only [hup, hdown, hp]
  by_cases h1 : i.1 + 1 = j.1
  · have h2 : ¬ j.1 + 1 = i.1 := by omega
    simp [h1, h2]
  · by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]

theorem P1_Sampler_holds : P1_Sampler := by
  intro _ _ hsel lam hlam n A
  classical
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ seg 1 n, ∀ i, e i = segSite n i :=
    ⟨Equiv.ofBijective _ (p1s_segSite n), fun _ => rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N, (grid 1 lam (seg 1 n)).relabel e = N := ⟨_, rfl⟩
  have hN : Admissible N := hNdef ▸ (gridAdmissible 1 le_rfl lam hlam _).relabel e
  have hP : (lineZ n).P = N.P := hNdef ▸ p1s_matrix lam n e he
  have hNlam : (fun i => N.lam i / (1 + N.lam i)) = fun _ => lam / (1 + lam) := by
    subst hNdef; rfl
  have hlaw : ∀ x : Fin n → Bool,
      (lineZ n).lawF (iidBits fun _ => lam / (1 + lam)) {ω | (lineZ n).eta ω 0 = x}
        = ENNReal.ofReal (ArwMonotonicity.law N (fun _ => 1) x) := by
    intro x
    have := TerminalLawARW_holds (lineZ n) N hN hP 0 x
    rwa [hNlam] at this
  have hpos : ∀ x, 0 ≤ ArwMonotonicity.law N (fun _ => 1) x :=
    (lawIsProbability.{0} (Fin n) N hN fun _ => 1).1
  have heta : Measurable fun ω => (lineZ n).eta ω 0 := by
    have hmeas : AllMeasurable (lineZ n) := AllMeasurable_holds (net := lineZ n)
    refine Measurable.of_eval fun i => ?_
    have hb : Measurable fun p : ℤ × Env (fun _ : Fin n => Bool) => p.2.2 i p.1 :=
      measurable_from_prod_countable_right fun k =>
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)
    exact hb.comp (((measurable_pi_apply i).comp (hmeas.2.2.1 0)).prodMk measurable_id)
  have hrestr : Measurable (restr 0 n) := by
    refine Measurable.prodMk ?_ ?_
    · exact Measurable.of_eval fun i => Measurable.of_eval fun k =>
        (measurable_pi_apply k).comp ((measurable_pi_apply _).comp measurable_fst)
    · exact Measurable.of_eval fun i => Measurable.of_eval fun k =>
        (measurable_pi_apply k).comp ((measurable_pi_apply _).comp measurable_snd)
  have hA : MeasurableSet {ω : Env (fun _ : Fin n => Bool) | (lineZ n).eta ω 0 ∈ A} :=
    heta (Set.toFinite A).measurableSet
  have hmap : lawTree lam n {ω | termBits ω n ∈ A}
      = ∑ x ∈ Finset.univ.filter (fun x => x ∈ A),
          ENNReal.ofReal (ArwMonotonicity.law N (fun _ => 1) x) := by
    have h1 : lawTree lam n {ω | termBits ω n ∈ A}
        = (lineZ n).lawF (iidBits fun _ => lam / (1 + lam)) {ω | (lineZ n).eta ω 0 ∈ A} := by
      rw [← hsel lam hlam n, Measure.map_apply hrestr hA]
      rfl
    have h2 : {ω : Env (fun _ : Fin n => Bool) | (lineZ n).eta ω 0 ∈ A}
        = (fun ω => (lineZ n).eta ω 0) ⁻¹' ↑(Finset.univ.filter fun x => x ∈ A) := by
      ext ω; simp
    rw [h1, h2, ← sum_measure_preimage_singleton _ fun x _ => heta (measurableSet_singleton x)]
    exact Finset.sum_congr rfl fun x _ => hlaw x
  have hpi : piFin lam n A
      = ∑ x ∈ Finset.univ.filter (fun x => x ∈ A), ArwMonotonicity.law N (fun _ => 1) x := by
    unfold piFin
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun y => ?_
    have hy : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) y = y ∘ e := rfl
    have hys : (fun i => y (segSite n i)) = y ∘ e := funext fun i => by simp [he]
    have hw : wired 1 lam (seg 1 n) y = ArwMonotonicity.law N (fun _ => 1) (y ∘ e) := by
      subst hNdef
      exact (law_relabel (grid 1 lam (seg 1 n)) e (fun _ => 1) y).symm
    simp only [hy, hys, hw]
  rw [measureReal_def, hmap, hpi, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun x _ => ENNReal.toReal_ofReal (hpos x)

end ArwHyper
