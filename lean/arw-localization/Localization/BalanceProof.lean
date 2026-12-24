/-
The mass balance in expectation: the mean number of jumps from the sites of a finite set is
the Green function applied to the input minus the occupation.
-/
import Localization.BalanceFacts
import ArwDensity.SquareEffect
import Localization.StackLawProof
import Localization.Pieces
import ArwPoint.EventMeas

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwLocalization

variable {d : ℕ} {lam : ℝ}

/-- The mean jumps of the truncated stabilization are bounded by the Green function applied to
the numbers of particles. -/
private lemma capM_le [NeZero d] (hlam : 0 < lam) (V : Finset (Site d)) (H : Site d → ℕ) (K : ℕ)
    (x : V) : capM d lam V K H x ≤ ∑ y : V, green d lam V y x * H y := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  set μ := instrMeasure d lam with hμ
  set c : Site d → (Site d → ℕ → Instr d) → ℕ :=
    fun y ins => (capCount d V K (H, ins) y).toNat with hc
  set A : Site d → (Site d → ℕ → Instr d) → ℕ := fun y ins => capJumps d V K (H, ins) y with hA
  have hcm : ∀ y, Measurable (c y) := fun y =>
    (measurable_of_countable ENat.toNat).comp (measurable_capCount V K H y)
  have hint : ∀ f : (Site d → ℕ → Instr d) → ℕ, Measurable f → (∀ᵐ ins ∂μ, f ins ≤ K) →
      Integrable (fun ins => (f ins : ℝ)) μ := by
    intro f hf hle
    refine Integrable.of_bound
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hf).aestronglyMeasurable (K : ℝ) ?_
    filter_upwards [hle] with ins hins
    simpa using hins
  have hAK : ∀ y, ∀ᵐ ins ∂μ, A y ins ≤ K := fun y => by
    filter_upwards [ae_infinite_jumps hd hlam] with ins hins
    exact ((CapStab_holds d V K H ins hins).1 y).2
  have hAi : ∀ y, Integrable (fun ins => (A y ins : ℝ)) μ := fun y =>
    hint _ (measurable_capJumps V K H y) (hAK y)
  set m : Site d → ℝ := fun y => capM d lam V K H y with hm
  have hm0 : ∀ y ∉ V, m y = 0 := by
    intro y hy
    have : ∀ ins, capJumps d V K (H, ins) y = 0 := fun ins => by
      have h0 : capCount d V K (H, ins) y = 0 := by
        refine le_antisymm ?_ zero_le
        refine le_trans (iSup₂_le fun l hl => le_iSup₂_of_le l hl.1 le_rfl)
          (odoV_eq_zero_of_notMem (H, ins) hy).le
      simp [capJumps, h0, jumpsOut]
    simp [hm, capM, this]
  have hstep : ∀ z : V, m z - ∑ w : V, (grid d lam V).P z w * m w ≤ H z := by
    intro z
    rw [sum_grid_P_mul V z m hm0]
    have hT : ∀ p, Integrable (fun ins => (jumpsTo d (H, ins) (nbr (z : Site d) p) z
        (c (nbr (z : Site d) p) ins) : ℝ)) μ ∧
        ∫ ins, (jumpsTo d (H, ins) (nbr (z : Site d) p) z (c (nbr (z : Site d) p) ins) : ℝ) ∂μ
          = m (nbr (z : Site d) p) / (2 * d) := by
      intro p
      refine ⟨hint _ ?_ ?_, ?_⟩
      · have h2 : Measurable fun q : ℕ × (Site d → ℕ → Instr d) =>
            jumpsTo d (H, q.2) (nbr (z : Site d) p) z q.1 :=
          measurable_from_prod_countable_right fun n => measurable_jumpsTo H _ _ n
        exact h2.comp ((hcm _).prodMk measurable_id)
      · filter_upwards [hAK (nbr (z : Site d) p)] with ins hins
        refine le_trans ?_ hins
        change jumpsTo d (H, ins) (nbr (z : Site d) p) z (c (nbr (z : Site d) p) ins)
          ≤ capJumps d V K (H, ins) (nbr (z : Site d) p)
        unfold capJumps jumpsTo jumpsOut
        simp only [hc]
        refine Finset.card_le_card fun j hj => ?_
        rw [Finset.mem_filter] at hj ⊢
        obtain ⟨q, hq, -⟩ := hj.2
        exact ⟨hj.1, by rw [hq]; exact Option.some_ne_none q⟩
      · have := integral_jumpsTo hd hlam V K H (nbr (z : Site d) p) (p.1, !p.2)
        rwa [nbr_back] at this
    have hle : ∀ᵐ ins ∂μ, (A z ins : ℝ) ≤ H z + ∑ p,
        (jumpsTo d (H, ins) (nbr (z : Site d) p) z (c (nbr (z : Site d) p) ins) : ℝ) := by
      filter_upwards [ae_infinite_jumps hd hlam] with ins hins
      obtain ⟨l, hl, hcl⟩ := exists_capCount (V := V) (K := K) (h := H) hins
      have hul : ∀ y, c y ins = l.count y := fun y => by
        simp only [hc, hcl y, ENat.toNat_natCast]
      have hbal := count_add_jumpsOut V (H, ins) l hl.1 z
      rw [Finset.sum_image fun a _ b _ e => ArwStacks.Trap.nbr_inj _ e] at hbal
      have h : A z ins ≤ H z + ∑ p,
          jumpsTo d (H, ins) (nbr (z : Site d) p) z (c (nbr (z : Site d) p) ins) := by
        have e : A z ins = jumpsOut d (H, ins) z (l.count (z : Site d)) := by
          rw [← hul]
          rfl
        rw [e]
        simp only [hul]
        exact le_trans (Nat.le_add_left _ _) hbal.le
      exact_mod_cast h
    have hs : Integrable (fun ins => ∑ p,
        (jumpsTo d (H, ins) (nbr (z : Site d) p) z (c (nbr (z : Site d) p) ins) : ℝ)) μ :=
      integrable_finsetSum _ fun p _ => (hT p).1
    have h := integral_mono_ae (hAi z) ((integrable_const (H z : ℝ)).fun_add hs) hle
    rw [integral_add (integrable_const _) hs, integral_finsetSum _ fun p _ => (hT p).1,
      integral_const, probReal_univ, one_smul,
      Finset.sum_congr rfl fun p _ => (hT p).2, ← Finset.sum_div] at h
    change m z ≤ _ at h
    linarith
  have e := eq_sum_green hN (GreenBoxAux.grid_symm lam V) (fun z : V => m z) x
  change m x ≤ _
  rw [e]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hstep y) ?_
  exact tsum_nonneg fun n => GreenBoxAux.pow_entry_nonneg hN n y x

/-- The balance for fixed numbers of particles. -/
private lemma balance_fixed [NeZero d] (hlam : 0 < lam) (V : Finset (Site d)) (H : Site d → ℕ)
    (x : V) : Integrable (fun ins => (stJumps V (H, ins) x : ℝ)) (instrMeasure d lam) ∧
    ∫ ins, (stJumps V (H, ins) x : ℝ) ∂instrMeasure d lam
      = ∑ y : V, ((H y : ℝ) - ∫ ins, occAt d V y (finalConf d V (H, ins)) ∂instrMeasure d lam)
          * green d lam V y x := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  set μ := instrMeasure d lam with hμ
  set m : Site d → ℝ := fun y => ∫ ins, (stJumps V (H, ins) y : ℝ) ∂μ with hm
  have hmj : ∀ (y : Site d) (p : Fin d × Bool),
      (Integrable (fun ins => (stJumps V (H, ins) y : ℝ)) μ) ∧
      (Integrable (fun ins => (stJumpsTo V (H, ins) y (nbr y p) : ℝ)) μ) ∧
      ∫ ins, (stJumpsTo V (H, ins) y (nbr y p) : ℝ) ∂μ = m y / (2 * d) := by
    intro y p
    by_cases hy : y ∈ V
    · exact mean_stJumps hlam V H y p _ fun K => capM_le hlam V H K ⟨y, hy⟩
    · refine mean_stJumps hlam V H y p 0 fun K => le_of_eq ?_
      have : ∀ ins, capJumps d V K (H, ins) y = 0 := fun ins => by
        have h0 : capCount d V K (H, ins) y = 0 := by
          refine le_antisymm ?_ zero_le
          refine le_trans (iSup₂_le fun l hl => le_iSup₂_of_le l hl.1 le_rfl)
            (odoV_eq_zero_of_notMem (H, ins) hy).le
        simp [capJumps, h0, jumpsOut]
      simp [capM, this]
  have hUi : ∀ y, Integrable (fun ins => (stJumps V (H, ins) y : ℝ)) μ := fun y =>
    (hmj y (⟨0, hd⟩, true)).1
  refine ⟨hUi x, ?_⟩
  have hm0 : ∀ y ∉ V, m y = 0 := fun y hy => by
    simp [hm, stJumps_eq_zero V _ hy]
  have htame : ∀ᵐ ins ∂μ, ∀ z, odoV d V (H, ins) z ≠ ⊤ :=
    (ArwSpread.TameAE_holds d lam hd hlam).mono fun ins h => h.2 V H
  have hstep : ∀ z : V, m z - ∑ w : V, (grid d lam V).P z w * m w
      = H z - ∫ ins, occAt d V z (finalConf d V (H, ins)) ∂μ := by
    intro z
    rw [sum_grid_P_mul V z m hm0]
    have hJ : ∀ p, Integrable (fun ins => (stJumpsTo V (H, ins) (nbr (z : Site d) p) z : ℝ)) μ ∧
        ∫ ins, (stJumpsTo V (H, ins) (nbr (z : Site d) p) z : ℝ) ∂μ
          = m (nbr (z : Site d) p) / (2 * d) := by
      intro p
      have h := (hmj (nbr (z : Site d) p) (p.1, !p.2)).2
      rwa [nbr_back] at h
    have hs : Integrable (fun ins => ∑ p, (stJumpsTo V (H, ins) (nbr (z : Site d) p) z : ℝ)) μ :=
      integrable_finsetSum _ fun p _ => (hJ p).1
    have h1 : Integrable (fun ins => (H z : ℝ)
        + ∑ p, (stJumpsTo V (H, ins) (nbr (z : Site d) p) z : ℝ)) μ :=
      (integrable_const _).fun_add hs
    have e : (fun ins => occAt d V z (finalConf d V (H, ins)))
        =ᵐ[μ] fun ins => (H z : ℝ) + ∑ p, (stJumpsTo V (H, ins) (nbr (z : Site d) p) z : ℝ)
          - stJumps V (H, ins) z := by
      filter_upwards [htame] with ins h
      have := occ_add_jumps V (H, ins) h z
      change _ = ((H, ins).1 z : ℝ) + _ - _
      linarith
    rw [integral_congr_ae e, integral_sub h1 (hUi z), integral_add (integrable_const _) hs,
      integral_finsetSum _ fun p _ => (hJ p).1, integral_const, probReal_univ, one_smul,
      Finset.sum_congr rfl fun p _ => (hJ p).2, ← Finset.sum_div]
    change m z - _ = _ - (_ + _ - m z)
    ring
  have e := eq_sum_green hN (GreenBoxAux.grid_symm lam V) (fun z : V => m z) x
  change m x = _
  rw [e]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hstep y, mul_comm]
  rfl

theorem Balance_holds : Balance := by
  intro d lam hd hlam V q x
  have : NeZero d := ⟨by omega⟩
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  set ν := Measure.infinitePi fun x : Site d => poissonMeasure (q x) with hν
  set μ := instrMeasure d lam with hμ
  have hstack : stackP d lam q = ν.prod μ := rfl
  -- the numbers of particles
  have hH : ∀ y : Site d, Integrable (fun H : Site d → ℕ => (H y : ℝ)) ν ∧
      ∫ H, (H y : ℝ) ∂ν = q y := by
    intro y
    have hmp : MeasurePreserving (Function.eval y) ν (poissonMeasure (q y)) :=
      measurePreserving_eval_infinitePi _ y
    refine ⟨hmp.integrable_comp_of_integrable (integrable_cast_poisson (q y)), ?_⟩
    have h := integral_map (μ := ν) (φ := Function.eval y) (f := fun k : ℕ => (k : ℝ))
      hmp.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable
    rw [hmp.map_eq, integral_cast_poisson] at h
    exact h.symm
  -- the occupation
  have hocc : ∀ y : V,
      Integrable (fun H => ∫ ins, occAt d V y (finalConf d V (H, ins)) ∂μ) ν ∧
      ∫ H, ∫ ins, occAt d V y (finalConf d V (H, ins)) ∂μ ∂ν
        = muP d lam V (fun v => q v) (occAt d V y) := by
    intro y
    have h := (StackLaw_holds d lam hd hlam V q).2 (occAt d V y)
    rw [hstack] at h
    refine ⟨h.1.integral_prod_left, ?_⟩
    rw [h.2, integral_prod _ h.1]
  have hfix := fun H => balance_fixed (lam := lam) hlam V H x
  have hae : (fun ω => uV d V ω x) =ᵐ[ν.prod μ] fun ω => (stJumps V ω x : ℝ) := by
    have h := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae
      (ArwSpread.TameAE_holds d lam hd hlam)
    filter_upwards [h] with ω hω
    have : odoV d V ω x ≠ ⊤ := hω.2 V ω.1 x
    simp [uV, ArwSpread.jumpsV, this, stJumps]
  have hm : Measurable fun ω : Stacks d => uV d V ω x :=
    (measurable_of_countable fun n : ℕ∞ => (n.toNat : ℝ)).comp (measurable_jumps (lam := lam) V x)
  have hI : ∀ y : V, Integrable (fun H => ((H y : ℝ)
      - ∫ ins, occAt d V y (finalConf d V (H, ins)) ∂μ) * green d lam V y x) ν :=
    fun y => ((hH y).1.sub (hocc y).1).mul_const _
  have hsum := integrable_finsetSum Finset.univ fun y _ => hI y
  have hjU : Integrable (fun ω : Stacks d => (stJumps V ω x : ℝ)) (ν.prod μ) := by
    refine (integrable_prod_iff (hm.aestronglyMeasurable.congr hae)).2
      ⟨.of_forall fun H => (hfix H).1, hsum.congr (.of_forall fun H => ?_)⟩
    dsimp only
    rw [← (hfix H).2]
    exact integral_congr_ae (.of_forall fun ins => (Real.norm_natCast _).symm)
  rw [hstack]
  refine ⟨hjU.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_prod _ hjU,
    integral_congr_ae (.of_forall fun H => (hfix H).2),
    integral_finsetSum _ fun y _ => hI y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_mul_const, integral_sub (hH y).1 (hocc y).1, (hH y).2, (hocc y).2]

end ArwLocalization
