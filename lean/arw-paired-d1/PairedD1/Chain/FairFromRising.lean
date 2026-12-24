/-
l.173: the terminal pattern dominates independent fair bits.

The terminal pattern of the stationary state is the bits at time zero under the law conditioned on
minimality. For fixed directions that event increases with the phases, which are fair and
independent of the directions, so Harris's inequality applies.
-/
import PairedD1.Chain.LineTransient
import PairedD1.Common.CoinHalf
import PairedD1.Pile.Statements
import ArwStacks.SelectionProb
import ArwStacks.TerminalLawSourceFree
import ArwStacks.BitLawsStationary
import Mathlib.Combinatorics.SetFamily.FourFunctions

open MeasureTheory ProbabilityTheory Filter ArwStacks ArwDensity ArwHyper
open scoped Topology ENNReal Classical Matrix

namespace ArwPaired

namespace FairProof

/-! ### The walk on an interval leaves it -/

/-! ### Harris's inequality for fair bits -/

/-- Independent fair bits. -/
noncomputable def fair (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.infinitePi fun _ : Fin n => (coin (1 / 2)).toMeasure

instance (n : ℕ) : IsProbabilityMeasure (fair n) := by unfold fair; infer_instance

lemma fair_apply (n : ℕ) (S : Set (Fin n → Bool)) :
    fair n S = (Finset.univ.filter (· ∈ S)).card * (2⁻¹ : ℝ≥0∞) ^ n := by
  have h1 : ∀ x : Fin n → Bool, fair n {x} = (2⁻¹ : ℝ≥0∞) ^ n := by
    intro x
    have h : ({x} : Set (Fin n → Bool))
        = Set.pi (↑(Finset.univ : Finset (Fin n))) fun i => {x i} := by
      ext y
      simp [funext_iff]
    rw [h, fair, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
    simp only [coin_apply_half, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hS : S = ↑(Finset.univ.filter (· ∈ S)) := by
    ext x
    simp
  conv_lhs => rw [hS]
  rw [← sum_measure_singleton]
  simp only [h1, Finset.sum_const, nsmul_eq_mul]

/-- The count behind Harris's inequality. -/
lemma card_harris {n : ℕ} (A G : Set (Fin n → Bool)) (hA : IsLowerSet A) (hG : IsUpperSet G) :
    (Finset.univ.filter (· ∈ A ∩ G)).card * 2 ^ n
      ≤ (Finset.univ.filter (· ∈ A)).card * (Finset.univ.filter (· ∈ G)).card := by
  set f : (Fin n → Bool) → ℤ := fun x => if x ∈ G then 1 else 0 with hf
  set g : (Fin n → Bool) → ℤ := fun x => if x ∈ A then 0 else 1 with hg
  have hfm : Monotone f := by
    intro x y hxy
    simp only [hf]
    by_cases hx : x ∈ G
    · simp [hx, hG hxy hx]
    · simp only [ite_eq_right hx]
      split_ifs <;> norm_num
  have hgm : Monotone g := by
    intro x y hxy
    simp only [hg]
    by_cases hy : y ∈ A
    · simp [hy, hA hxy hy]
    · simp only [ite_eq_right hy]
      split_ifs <;> norm_num
  have h := fkg (μ := fun _ : Fin n → Bool => (1 : ℤ)) (f := f) (g := g)
    (fun _ => zero_le_one) (fun x => by simp only [hf, Pi.zero_apply]; split_ifs <;> norm_num)
    (fun x => by simp only [hg, Pi.zero_apply]; split_ifs <;> norm_num) hfm hgm
    (fun _ _ => le_rfl)
  have e1 : ∑ x, f x = ((Finset.univ.filter (· ∈ G)).card : ℤ) := by
    simp only [hf, Finset.sum_boole]
  have e2 : ∑ x, g x
      = (2 : ℤ) ^ n - ((Finset.univ.filter (· ∈ A)).card : ℤ) := by
    have : ∀ x, g x = 1 - if x ∈ A then (1 : ℤ) else 0 := by
      intro x
      simp only [hg]
      split_ifs <;> norm_num
    simp only [this, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    simp
  have e3 : ∑ x, f x * g x = ((Finset.univ.filter (· ∈ G)).card : ℤ)
      - ((Finset.univ.filter (· ∈ A ∩ G)).card : ℤ) := by
    have : ∀ x, f x * g x
        = (if x ∈ G then (1 : ℤ) else 0) - if x ∈ A ∩ G then (1 : ℤ) else 0 := by
      intro x
      by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ G <;> simp [hf, hg, h1, h2]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_boole]
  have e4 : ∑ _x : Fin n → Bool, (1 : ℤ) = 2 ^ n := by simp
  simp only [one_mul] at h
  rw [e1, e2, e3, e4] at h
  have h' : ((Finset.univ.filter (· ∈ A ∩ G)).card : ℤ) * 2 ^ n
      ≤ ((Finset.univ.filter (· ∈ A)).card : ℤ) * ((Finset.univ.filter (· ∈ G)).card : ℤ) := by
    nlinarith [h]
  exact_mod_cast h'

lemma harris {n : ℕ} (A G : Set (Fin n → Bool)) (hA : IsLowerSet A) (hG : IsUpperSet G) :
    fair n (A ∩ G) ≤ fair n A * fair n G := by
  have h2 : ((2 : ℝ≥0∞) ^ n) * (2⁻¹) ^ n = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  have key : ∀ a g c : ℕ, c * 2 ^ n ≤ a * g →
      (c : ℝ≥0∞) * (2⁻¹) ^ n ≤ (a : ℝ≥0∞) * (2⁻¹) ^ n * ((g : ℝ≥0∞) * (2⁻¹) ^ n) := by
    intro a g c h
    set q : ℝ≥0∞ := (2⁻¹) ^ n with hq
    calc (c : ℝ≥0∞) * q = (c : ℝ≥0∞) * q * (2 ^ n * q) := by rw [h2, mul_one]
      _ = ((c * 2 ^ n : ℕ) : ℝ≥0∞) * (q * q) := by push_cast; ring
      _ ≤ ((a * g : ℕ) : ℝ≥0∞) * (q * q) := by gcongr
      _ = (a : ℝ≥0∞) * q * ((g : ℝ≥0∞) * q) := by push_cast; ring
  rw [fair_apply, fair_apply, fair_apply]
  exact key _ _ _ (by convert card_harris A G hA hG)

/-! ### The conditioned law -/

/-- The bits with the phases `h`. -/
def phi {n : ℕ} (h : Fin n → Bool) : Bits (Fin n) := fun i k => xor (h i) (decide (Odd k))

lemma parity_eq (n : ℕ) : parityBits (V := Fin n) = Measure.map phi (fair n) := rfl

lemma measurable_phi (n : ℕ) : Measurable (phi (n := n)) := measurable_of_countable _

/-- The bits at time zero. -/
def now {n : ℕ} (ω : Env (fun _ : Fin n => Bool)) : Fin n → Bool := fun i => ω.2 i 0

lemma now_phi {n : ℕ} (e : Dirs fun _ : Fin n => Bool) (h : Fin n → Bool) :
    now (e, phi h) = h := by
  funext i
  simp [now, phi]

lemma measurable_now (n : ℕ) : Measurable (now (n := n)) :=
  measurable_pi_iff.2 fun i =>
    (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd)

/-- For fixed directions. -/
lemma section_le (hR : RisingGo) {n : ℕ} (e : Dirs fun _ : Fin n => Bool)
    (A : Set (Fin n → Bool)) (hA : IsLowerSet A) :
    parityBits (V := Fin n) (Prod.mk e ⁻¹' ((lineZ n).Gev ∩ now ⁻¹' A))
      ≤ fair n A * parityBits (V := Fin n) (Prod.mk e ⁻¹' (lineZ n).Gev) := by
  have hG : MeasurableSet (lineZ n).Gev := (AllMeasurable_holds (lineZ n)).2.1
  have hAm : MeasurableSet (now ⁻¹' A) :=
    measurable_now n (Set.toFinite A).measurableSet
  rw [parity_eq, Measure.map_apply (measurable_phi n) (measurable_prodMk_left (hG.inter hAm)),
    Measure.map_apply (measurable_phi n) (measurable_prodMk_left hG)]
  set G : Set (Fin n → Bool) := phi ⁻¹' (Prod.mk e ⁻¹' (lineZ n).Gev) with hGdef
  have heq : phi ⁻¹' (Prod.mk e ⁻¹' ((lineZ n).Gev ∩ now ⁻¹' A)) = A ∩ G := by
    ext h
    simp only [hGdef, Set.mem_preimage, Set.mem_inter_iff, now_phi]
    exact and_comm
  have hup : IsUpperSet G := by
    intro h h' hle hh
    exact hR (Fin n) (fun _ => Bool) (lineZ n) e h h' (fun i hi => hle i hi) hh
  rw [heq]
  exact harris A G hA hup

end FairProof

open FairProof in
theorem FairFromRising_holds : FairFromRising := by
  intro hR n A hA
  have hstat : Stationary (parityBits (V := Fin n)) :=
    (BitLawsStationary_holds (V := Fin n)).2
  have htr : (lineZ n).Transient := LineAux.transient_lineZ n
  have : IsProbabilityMeasure (parityBits (V := Fin n)) := hstat.prob
  have : IsProbabilityMeasure (lineZ n).dirLaw := by unfold Net.dirLaw; infer_instance
  have hmeas : AllMeasurable (lineZ n) := AllMeasurable_holds (lineZ n)
  have hsp : ShiftsPreserve (lineZ n) parityBits := ShiftsPreserve_holds (lineZ n) parityBits
  have hbij : ShiftBijection (lineZ n) parityBits :=
    ShiftBijection_holds CountCocycle_holds hsp hmeas
  have hPhi : Measurable ((lineZ n).Phi 0) :=
    (Bij.measure_inter_preimage_Phi CountCocycle_holds hsp hmeas hstat htr 0).1
  have hlaw : (lineZ n).stat parityBits = Measure.map now ((lineZ n).lawG parityBits) := by
    have heta : (fun ω => (lineZ n).eta ω 0) = now ∘ (lineZ n).Phi 0 := by
      funext ω i
      simp only [Function.comp_apply, now, Net.Phi, ArwStacks.shift, shiftBits, add_zero, Net.eta]
    rw [← TerminalLawSourceFree_holds (lineZ n) parityBits hbij hmeas hstat htr 0, heta,
      ← Measure.map_map (measurable_now n) hPhi, hbij hstat htr 0]
  have hAm : MeasurableSet A := (Set.toFinite A).measurableSet
  have hG : MeasurableSet (lineZ n).Gev := hmeas.2.1
  have hNm : MeasurableSet (now (n := n) ⁻¹' A) := measurable_now n hAm
  have hkey : (lineZ n).law parityBits ((lineZ n).Gev ∩ now ⁻¹' A)
      ≤ fair n A * (lineZ n).law parityBits (lineZ n).Gev := by
    unfold Net.law
    rw [Measure.prod_apply (hG.inter hNm), Measure.prod_apply hG,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hG)]
    exact lintegral_mono fun e => section_le hR e A hA
  have hcond : (lineZ n).lawG parityBits (now ⁻¹' A) ≤ fair n A := by
    unfold Net.lawG
    rw [cond_apply hG]
    calc _ ≤ ((lineZ n).law parityBits (lineZ n).Gev)⁻¹
          * (fair n A * (lineZ n).law parityBits (lineZ n).Gev) := mul_le_mul_right hkey _
      _ = fair n A * (((lineZ n).law parityBits (lineZ n).Gev)⁻¹
          * (lineZ n).law parityBits (lineZ n).Gev) := by ring
      _ ≤ fair n A * 1 := mul_le_mul_right (ENNReal.inv_mul_le_one _) _
      _ = fair n A := mul_one _
  change ((lineZ n).stat parityBits).real A ≤ (fair n).real A
  rw [hlaw, measureReal_def, measureReal_def, Measure.map_apply (measurable_now n) hAm]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hcond

end ArwPaired

#print axioms ArwPaired.FairFromRising_holds
