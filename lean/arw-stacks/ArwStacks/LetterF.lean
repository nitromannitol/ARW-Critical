/-
The mean number of jumps through one letter under the first conditioned law.

For a source `t ≤ 0` the shift by the solution turns the signed count of a letter into minus the
count of that letter along an ordinary walk solution `q ≥ 0`, whose source depends on the bits
alone.
-/
import ArwStacks.LetterFCount

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

namespace Rest

universe u v

theorem PieceLetterF_holds : PieceLetterF.{u, v} := by
  intro V _ _ A _ _ _ net ν hstat htr t ht i a
  have := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law ν) := by unfold Net.law; infer_instance
  have hmeas : AllMeasurable net := AllMeasurable_holds net
  obtain ⟨hFm, hGm, -, -, hqm, -⟩ := id hmeas
  have hsel : SelectionProb net ν := SelectionProb_holds
  obtain ⟨hdet, hFv⟩ := hsel hstat htr
  have hF0 : net.law ν net.Fev ≠ 0 := by
    rw [hFv.1]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have hG0 : net.law ν net.Gev ≠ 0 := (hFv.1.trans hFv.2.symm) ▸ hF0
  have hPF : IsProbabilityMeasure (net.lawF ν) := cond_isProbabilityMeasure hF0
  have hPG : IsProbabilityMeasure (net.lawG ν) := cond_isProbabilityMeasure hG0
  have hPhim := (Bij.measure_inter_preimage_Phi (net := net) (ν := ν) CountCocycle_holds
    (ShiftsPreserve_holds (net := net) (ν := ν)) hmeas hstat htr t).1
  have hmap : Measure.map (net.Phi t) (net.lawF ν) = net.lawG ν :=
    ShiftBijection_holds CountCocycle_holds (ShiftsPreserve_holds (net := net) (ν := ν)) hmeas
      hstat htr t
  have hfresh := FreshDirections_holds (net := net) (ν := ν) hsel hmeas hstat htr
  have hdir : Measure.map (fun (ω : Env A) i (k : ℕ) => ω.1 i (k + 1)) (net.law ν)
      = Measure.map (fun (e : Dirs A) i (k : ℕ) => e i (k + 1)) net.dirLaw := by
    have hfutd : Measurable fun (e : Dirs A) i (k : ℕ) => e i (k + 1) :=
      Measurable.of_eval fun i => Measurable.of_eval fun k =>
        (measurable_pi_apply _).comp (measurable_pi_apply i)
    have h : (fun (ω : Env A) i (k : ℕ) => ω.1 i (k + 1))
        = (fun (e : Dirs A) i (k : ℕ) => e i (k + 1)) ∘ Prod.fst := rfl
    rw [h, ← Measure.map_map hfutd measurable_fst]
    unfold Net.law
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  set σ : Env A → V → Bool := fun ω j => ω.2 j 0 with hσ
  set src : (V → Bool) → V → ℤ := fun τ j => (if τ j then 1 else 0) - t j with hsrcdef
  have hsrc : ∀ τ, 0 ≤ src τ := fun τ j => by
    have := ht j
    simp only [Pi.zero_apply] at this ⊢
    simp only [hsrcdef]
    split_ifs <;> omega
  have hσm : Measurable σ := Measurable.of_eval fun j => (measurable_pi_apply (0 : ℤ)).comp
    ((measurable_pi_apply j).comp measurable_snd)
  set H : Env A → V → ℤ := fun ω => net.qsol ω.1 (src (σ ω)) with hHdef
  have hHm : Measurable H := by
    have h1 : Measurable fun p : (V → ℤ) × Env A => net.qsol p.2.1 p.1 :=
      measurable_from_prod_countable_right fun s => (hqm s).comp measurable_fst
    exact h1.comp (((measurable_of_finite src).comp hσm).prodMk measurable_id)
  have hy : ∀ᵐ ω ∂net.lawF ν, ∀ j, net.ysol ω t j ≤ 0 := by
    have hex : ∀ᵐ ω ∂net.lawF ν, ∃ z, IsLeast {z | net.Super ω t z} z := by
      refine cond_absolutelyContinuous.ae_le ?_
      filter_upwards [LeastExists_holds net ν hstat htr] with ω h
      exact (h t).1
    filter_upwards [hex] with ω ⟨z, hz⟩ j
    have hsup : net.Super ω t 0 := by
      intro l
      have h : dep ω.2 0 ≤ 0 := fun m => by
        simp only [dep, bit, Pi.sub_apply, Pi.zero_apply]
        split_ifs <;> norm_num
      have h1 := (Least.arr_mono net ω.1 h l).trans_eq (congrFun (Mean.arr_zero net ω.1) l)
      simpa using add_nonpos (ht l) h1
    have hz0 : net.zsol ω t = z := by
      have hex' : ∃ x, IsLeast {x | net.Super ω t x} x := ⟨z, hz⟩
      unfold Net.zsol least
      rw [dite_eq_left hex']
      exact hex'.choose_spec.unique hz
    have h1 : z j ≤ 0 := hz.2 hsup j
    simp only [Net.ysol, hz0, dep, bit, Pi.sub_apply]
    split_ifs <;> omega
  have hHF : ∀ᵐ ω ∂net.lawF ν, H (net.Phi t ω) = -(net.ysol ω t) ∧ 0 ≤ -(net.ysol ω t) ∧
      IsLeast {x | net.Super0 (net.Phi t ω).1 (src (σ (net.Phi t ω))) x} (-(net.ysol ω t)) := by
    filter_upwards [InverseEquation_holds (net := net) (ν := ν) hstat htr, hy] with ω h hneg
    have hs : src (σ (net.Phi t ω)) = bit ω.2 (net.zsol ω t) - t := by
      funext j
      simp [hsrcdef, hσ, Net.Phi, shift, shiftBits, bit]
    have hl := h t
    rw [← hs] at hl
    refine ⟨Ord.qsol_eq net hl, fun j => ?_, hl⟩
    have := hneg j
    simp only [Pi.zero_apply, Pi.neg_apply]
    omega
  have hHG : ∀ᵐ ω ∂net.lawG ν, 0 ≤ H ω ∧
      IsLeast {x | net.Super0 ω.1 (src (σ ω)) x} (H ω) := by
    have h1 : ∀ᵐ ω ∂net.lawG ν, ∃ q, IsLeast {x | net.Super0 ω.1 (src (σ ω)) x} q := by
      refine cond_absolutelyContinuous.ae_le ?_
      filter_upwards [LeastExists_holds net ν hstat htr] with ω h
      exact (h _).2.1
    have h2 : ∀ᵐ ω ∂net.lawG ν, 0 ≤ H ω := by
      rw [← hmap]
      refine (ae_map_iff hPhim.aemeasurable
        (hHm (MeasurableSet.of_discrete (s := {x : V → ℤ | 0 ≤ x})))).2 ?_
      filter_upwards [hHF] with ω h
      rw [h.1]
      exact h.2.1
    filter_upwards [h1, h2] with ω ⟨q, hq⟩ h
    have hH : H ω = q := Ord.qsol_eq net hq
    exact ⟨h, by rwa [hH]⟩
  have hind : IndepFun (fun (ω : Env A) i (k : ℕ) => ω.1 i (k + 1)) σ (net.lawG ν) := by
    have hg : Measurable fun p : (∀ i, ℕ → A i) × Bits V => fun j => p.2 j 0 :=
      Measurable.of_eval fun j => (measurable_pi_apply (0 : ℤ)).comp
        ((measurable_pi_apply j).comp measurable_snd)
    exact (hfresh net.Gev (by simp)).1.comp measurable_id hg
  have hfm := ((hfresh net.Gev (by simp)).2).trans hdir
  obtain ⟨hci, hcv⟩ := letter_integral_count net htr (net.lawG ν) src hsrc σ H hσm hind hfm hHG i a
  have hHi := (Mean.integral_sol net htr (net.lawG ν) src hsrc σ H hσm hind hfm hHG i).1
  have hcount : ∀ᵐ ω ∂net.lawF ν, (count (ω.1 i) {a} (net.ysol ω t i) : ℝ)
      = -(count ((net.Phi t ω).1 i) {a} (H (net.Phi t ω) i) : ℝ) := by
    filter_upwards [hHF] with ω h
    have h1 := CountCocycle_holds (ω.1 i) {a} (net.ysol ω t i) (-(net.ysol ω t i))
    have h0 : count (ω.1 i) {a} 0 = 0 := by simp [count]
    rw [add_neg_cancel, h0] at h1
    have h2 : count ((net.Phi t ω).1 i) {a} (H (net.Phi t ω) i)
        = count (fun k => ω.1 i (net.ysol ω t i + k)) {a} (-(net.ysol ω t i)) := by
      rw [h.1]
      rfl
    have h3 : count (ω.1 i) {a} (net.ysol ω t i)
        = -count ((net.Phi t ω).1 i) {a} (H (net.Phi t ω) i) := by omega
    exact_mod_cast h3
  have hyH : ∀ᵐ ω ∂net.lawF ν, (net.ysol ω t i : ℝ) = -(H (net.Phi t ω) i : ℝ) := by
    filter_upwards [hHF] with ω h
    rw [h.1]
    simp
  have htrans : ∀ f : Env A → ℝ, Integrable f (net.lawG ν) →
      Integrable (fun ω => f (net.Phi t ω)) (net.lawF ν) ∧
        ∫ ω, f (net.Phi t ω) ∂net.lawF ν = ∫ ω, f ω ∂net.lawG ν := by
    intro f hf
    rw [← hmap] at hf
    refine ⟨(integrable_map_measure hf.aestronglyMeasurable hPhim.aemeasurable).1 hf, ?_⟩
    rw [← hmap]
    exact (integral_map hPhim.aemeasurable hf.aestronglyMeasurable).symm
  obtain ⟨hc1, hc2⟩ := htrans _ hci
  obtain ⟨-, hH2⟩ := htrans _ hHi
  refine ⟨hc1.neg.congr (hcount.mono fun ω h => h.symm), ?_⟩
  rw [integral_congr_ae hcount, integral_congr_ae hyH, integral_neg, integral_neg, hc2, hH2, hcv,
    mul_neg]

end Rest

end ArwStacks
