/-
The environment built from the marks has the law of the model with density `rOf lam`, and the marks
are good outside a null set (Lemma 3).
-/
import LongRange.StepLaw
import LongRange.EnvLevels
import LongRange.MarkLaws

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

open Env

variable {d : ℕ}

/-! ## One instruction -/

/-- The step of level `0` built from the top level `N` has the step law. -/
private lemma env_law_low (hsplit : SplitPiece) {lam c₀ C₀ α : ℝ} (hS : Setting d lam c₀ C₀ α)
    (x : Site d) (N : ℕ) :
    let sc := scaleOf d lam c₀ α
    ((Measure.infinitePi fun i : ℕ => levelLaw d sc (i + 1) x).prod (dLaw d sc N)).map
        (fun p => env_low sc x p.1 N p.2)
      = stepLaw d α := by
  intro sc
  have hQ : MarkLaws.Probs d lam sc := MarkLaws.probs_of_split hsplit hS
  have hν : ∀ i : ℕ, IsProbabilityMeasure (levelLaw d sc (i + 1) x) := fun i => hQ.level i x
  have hD : ∀ N, IsProbabilityMeasure (dLaw d sc N) := hQ.dP
  have hchain : ∀ N, ((Measure.infinitePi fun i : ℕ => levelLaw d sc (i + 1) x).prod
        (dLaw d sc N)).map (fun p => env_low sc x p.1 N p.2) = dLaw d sc 0 := by
    intro N
    induction N with
    | zero =>
      have := hD 0
      show ((Measure.infinitePi fun i : ℕ => levelLaw d sc (i + 1) x).prod
        (dLaw d sc 0)).map Prod.snd = _
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    | succ m ih =>
      have := hD (m + 1)
      rw [env_peel sc x (fun i => levelLaw d sc (i + 1) x) m (dLaw d sc (m + 1)),
        env_mix hsplit hS m x]
      exact ih
  rw [hchain]
  -- the law of level zero is the step law
  obtain ⟨-, -, ⟨-, -, -, hW⟩, hSm⟩ := hS
  obtain ⟨-, hhas, -, -, hP, -⟩ := hW α hSm.1
  have := StepLawFacts.prob α (fun y => (hP y).1) hhas
  have hset : {y : Site d | rho d 0 < euclNorm y} = {0}ᶜ := by
    ext y
    have h0 : rho d 0 = 0 := by simp [rho]
    rw [Set.mem_ofPred_eq, h0, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro h rfl
      simp [euclNorm] at h
    · intro h
      obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      refine Real.sqrt_pos.2 (Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨i, Finset.mem_univ _, ?_⟩)
      exact pow_two_pos_of_ne_zero (by exact_mod_cast hi)
  have h1 : stepLaw d α {0}ᶜ = 1 := by
    rw [measure_compl .of_discrete (measure_ne_top _ _), StepLawFacts.zero, measure_univ, tsub_zero]
  show cond (stepLaw d α) {y : Site d | rho d 0 < euclNorm y} = stepLaw d α
  rw [hset, ProbabilityTheory.cond, h1, inv_one, one_smul]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  have : {a : Site d | a ∉ ({0}ᶜ : Set (Site d))} = {0} := by
    ext a
    simp
  rw [this, StepLawFacts.zero α]

/-- The jump built from the top level `N` has the step law. -/
private lemma env_law_jump (hsplit : SplitPiece) {lam c₀ C₀ α : ℝ} (hS : Setting d lam c₀ C₀ α)
    (x : Site d) (N : ℕ) :
    let sc := scaleOf d lam c₀ α
    (jumpLaw d lam sc x).map (fun m => (m.1, env_low sc x m.2.1 N (m.2.2 N)))
      = (coin (sOf lam)).prod (stepLaw d α) := by
  intro sc
  have hQ : MarkLaws.Probs d lam sc := MarkLaws.probs_of_split hsplit hS
  have := hQ.coinS
  have hν : ∀ i : ℕ, IsProbabilityMeasure (levelLaw d sc (i + 1) x) := fun i => hQ.level i x
  have hD : ∀ N, IsProbabilityMeasure (dLaw d sc N) := hQ.dP
  set P := Measure.infinitePi fun i : ℕ => levelLaw d sc (i + 1) x with hP
  set T := Measure.infinitePi fun N : ℕ => dLaw d sc N with hT
  set f : (ℕ → LevelMark d) × (ℕ → Site d) → Site d :=
    fun q => env_low sc x q.1 N (q.2 N) with hf
  have he : Measurable fun T : ℕ → Site d => T N := measurable_pi_apply N
  have hpair : Measurable (Prod.map (id : (ℕ → LevelMark d) → _) fun T : ℕ → Site d => T N) :=
    measurable_id.prodMap he
  have hfm : Measurable f := (env_low_meas sc x N).comp hpair
  have h1 : (P.prod T).map f = stepLaw d α := by
    have e : f = (fun p => env_low sc x p.1 N p.2) ∘ Prod.map id fun T : ℕ → Site d => T N := rfl
    rw [e, ← Measure.map_map (env_low_meas sc x N) hpair,
      ← Measure.map_prod_map _ _ measurable_id he, Measure.map_id, hT,
      Measure.infinitePi_map_eval]
    exact env_law_low hsplit hS x N
  have e : (fun m : JumpMark d => (m.1, env_low sc x m.2.1 N (m.2.2 N))) = Prod.map id f := rfl
  show ((coin (sOf lam)).prod (P.prod T)).map _ = _
  rw [e, ← Measure.map_prod_map _ _ measurable_id hfm, Measure.map_id, h1]

/-- The instruction built from the marks of one instruction. -/
private noncomputable def env_ins (sc : Scale) (N : ℕ) (x : Site d) (m : JumpMark d) : Step d :=
  if m.1 then none else some (env_low sc x m.2.1 N (m.2.2 N))

private lemma env_low_top_meas (sc : Scale) (x : Site d) (N : ℕ) :
    Measurable fun m : JumpMark d => (m.1, env_low sc x m.2.1 N (m.2.2 N)) :=
  measurable_fst.prodMk ((env_low_meas sc x N).comp
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_apply N).comp (measurable_snd.comp measurable_snd))))

private lemma env_ins_meas (sc : Scale) (N : ℕ) (x : Site d) :
    Measurable (env_ins sc N x) := by
  have h : Measurable fun p : Bool × Site d => (if p.1 then none else some p.2 : Step d) :=
    .of_discrete
  exact h.comp (env_low_top_meas sc x N)

private lemma env_law_ins (hsplit : SplitPiece) {lam c₀ C₀ α : ℝ} (hS : Setting d lam c₀ C₀ α)
    (x : Site d) (N : ℕ) :
    (jumpLaw d lam (scaleOf d lam c₀ α) x).map (env_ins (scaleOf d lam c₀ α) N x)
      = instrLawP d lam α := by
  set sc := scaleOf d lam c₀ α with hsc
  have h : Measurable fun p : Bool × Site d => (if p.1 then none else some p.2 : Step d) :=
    .of_discrete
  have e : env_ins sc N x = (fun p : Bool × Site d => (if p.1 then none else some p.2 : Step d)) ∘
      fun m => (m.1, env_low sc x m.2.1 N (m.2.2 N)) := rfl
  obtain ⟨-, -, ⟨-, -, -, hW⟩, hSm⟩ := id hS
  obtain ⟨-, hhas, -, -, hP, -⟩ := hW α hSm.1
  have := StepLawFacts.prob α (fun y => (hP y).1) hhas
  rw [e, ← Measure.map_map h (env_low_top_meas sc x N), env_law_jump hsplit hS x N, coin,
    Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.dirac_prod,
    Measure.dirac_prod, Measure.map_add _ _ h,
    Measure.map_smul _ h.aemeasurable, Measure.map_smul _ h.aemeasurable,
    Measure.map_map h measurable_prodMk_left, Measure.map_map h measurable_prodMk_left]
  have e1 : ((fun p : Bool × Site d => (if p.1 then none else some p.2 : Step d)) ∘
      Prod.mk true) = fun _ => none := rfl
  have e2 : ((fun p : Bool × Site d => (if p.1 then none else some p.2 : Step d)) ∘
      Prod.mk false) = some := rfl
  rw [e1, e2, Measure.map_const, measure_univ, one_smul]
  rfl

/-- **EnvPiece.** -/
theorem EnvPiece_holds : EnvPiece := by
  intro hsplit d lam c₀ C₀ α hS N sc
  have hlam : 0 < lam := hS.2.1
  have hs1 : sOf lam < 1 := MarkLaws.sOf_lt_one hlam
  have hQ : MarkLaws.Probs d lam sc := MarkLaws.probs_of_split hsplit hS
  have := hQ.coinR
  have := hQ.coinS
  have hJ : ∀ x : Site d, IsProbabilityMeasure (jumpLaw d lam sc x) := hQ.jump
  have hA : IsProbabilityMeasure (Measure.infinitePi fun _ : Site d => coin (rOf lam)) :=
    inferInstance
  have hB : IsProbabilityMeasure
      (Measure.infinitePi fun x : Site d => Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x) :=
    inferInstance
  have hM : IsProbabilityMeasure (marksLaw d lam sc) := hQ.marks
  set F : Site d → (ℕ → JumpMark d) → (ℕ → Step d) :=
    fun x S j => env_ins sc N x (S j) with hF
  have hFm : ∀ x, Measurable (F x) := fun x =>
    Measurable.of_eval fun j => (env_ins_meas sc N x).comp (measurable_pi_apply j)
  set G : (Site d → ℕ → JumpMark d) → (Site d → ℕ → Step d) := fun S x => F x (S x) with hG
  have hGm : Measurable G :=
    Measurable.of_eval fun x => (hFm x).comp (measurable_pi_apply x)
  have henv : envOf d sc N = Prod.map id G := by
    funext ξ
    refine Prod.ext rfl ?_
    funext x j
    show (if sigma ξ x j then none else some (jumpVec d sc ξ N (x, j))) = env_ins sc N x (ξ.2 x j)
    rw [jumpVec, env_lower]
    rfl
  have henvm : Measurable (envOf d sc N) := by
    rw [henv]
    exact measurable_id.prodMap hGm
  refine ⟨hM, henvm, ?_, ?_⟩
  · have hGmap : (Measure.infinitePi fun x : Site d =>
          Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x).map G
        = Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLawP d lam α := by
      rw [hG, Measure.infinitePi_map_pi _ hFm]
      congr 1
      funext x
      rw [hF, Measure.infinitePi_map_pi _ fun _ => env_ins_meas sc N x]
      congr 1
      funext j
      exact env_law_ins hsplit hS x N
    rw [henv, marksLaw, law, ← Measure.map_prod_map _ _ measurable_id hGm, Measure.map_id, hGmap]
  -- the null sets
  have hat : ∀ (x : Site d) (j : ℕ),
      MeasurePreserving (fun ξ : Marks d => ξ.2 x j) (marksLaw d lam sc) (jumpLaw d lam sc x) := by
    intro x j
    have h1 : MeasurePreserving (fun ξ : Marks d => ξ.2) (marksLaw d lam sc)
        (Measure.infinitePi fun x : Site d => Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x) :=
      measurePreserving_snd
    have h2 := measurePreserving_eval_infinitePi
      (fun x : Site d => Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x) x
    have h3 := measurePreserving_eval_infinitePi (fun _ : ℕ => jumpLaw d lam sc x) j
    exact h3.comp (h2.comp h1)
  have hsleep : ∀ x : Site d, ∀ᵐ ξ ∂marksLaw d lam sc, ∃ j, sigma ξ x j = false := by
    intro x
    have h1 : MeasurePreserving (fun ξ : Marks d => ξ.2 x) (marksLaw d lam sc)
        (Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x) :=
      (measurePreserving_eval_infinitePi
        (fun x : Site d => Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x) x).comp
        measurePreserving_snd
    have hnull : (Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x)
        {S | ∀ j, (S j).1 = true} = 0 := by
      set t : Set (JumpMark d) := {m | m.1 = true} with ht
      have htm : MeasurableSet t := measurable_fst (measurableSet_singleton true)
      have htv : jumpLaw d lam sc x t = ENNReal.ofReal (sOf lam) := by
        have e : t = {true} ×ˢ Set.univ := by
          ext m
          simp [ht]
        have hν : ∀ i : ℕ, IsProbabilityMeasure (levelLaw d sc (i + 1) x) := fun i => hQ.level i x
        have hD : ∀ N, IsProbabilityMeasure (dLaw d sc N) := hQ.dP
        rw [e, jumpLaw, Measure.prod_prod, measure_univ, mul_one, coin, Measure.add_apply,
          Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ (.singleton _),
          Measure.dirac_apply' _ (.singleton _)]
        simp
      have hle : ∀ n : ℕ, (Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x)
          {S | ∀ j, (S j).1 = true} ≤ ENNReal.ofReal (sOf lam) ^ n := by
        intro n
        refine le_trans (measure_mono (t := Set.pi (Finset.range n) fun _ => t)
          fun S hS' i _ => hS' i) ?_
        rw [Measure.infinitePi_pi _ fun _ _ => htm, Finset.prod_const, Finset.card_range, htv]
      refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_) hle)
        zero_le
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hs1
    have h2 : ∀ᵐ S ∂Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x,
        ∃ j, (S j).1 = false := by
      rw [ae_iff]
      refine measure_mono_null (t := {S : ℕ → JumpMark d | ∀ j, (S j).1 = true})
        (fun S hS' j => ?_) hnull
      simpa using fun h => hS' ⟨j, h⟩
    rw [← h1.map_eq] at h2
    exact ae_of_ae_map h1.aemeasurable h2
  have hjump : ∀ (x : Site d) (N : ℕ), ∀ᵐ m ∂jumpLaw d lam sc x,
      env_low sc x m.2.1 N (m.2.2 N) ≠ 0 := by
    intro x N
    have hmeas : Measurable fun m : JumpMark d => env_low sc x m.2.1 N (m.2.2 N) :=
      measurable_snd.comp (env_low_top_meas sc x N)
    have hlaw : (jumpLaw d lam sc x).map (fun m => env_low sc x m.2.1 N (m.2.2 N))
        = stepLaw d α := by
      have e : (fun m : JumpMark d => env_low sc x m.2.1 N (m.2.2 N))
          = Prod.snd ∘ fun m => (m.1, env_low sc x m.2.1 N (m.2.2 N)) := rfl
      rw [e, ← Measure.map_map measurable_snd (env_low_top_meas sc x N),
        env_law_jump hsplit hS x N]
      obtain ⟨-, -, ⟨-, -, -, hW⟩, hSm⟩ := id hS
      obtain ⟨-, hhas, -, -, hP, -⟩ := hW α hSm.1
      have := StepLawFacts.prob α (fun y => (hP y).1) hhas
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [ae_iff]
    have e : {m : JumpMark d | ¬ env_low sc x m.2.1 N (m.2.2 N) ≠ 0}
        = (fun m => env_low sc x m.2.1 N (m.2.2 N)) ⁻¹' {0} := by
      ext m
      simp
    rw [e, ← Measure.map_apply hmeas (.singleton _), hlaw, StepLawFacts.zero α]
  have hlevel : ∀ (x : Site d) (i : ℕ), ∀ᵐ m ∂jumpLaw d lam sc x,
      (m.2.1 i).2.2.2 ∈ zBox d sc (i + 1) ∧ (m.2.1 i).2.1 ∈ locSet d sc (i + 1) := by
    intro x i
    obtain ⟨-, -, hv, hz, hc, hres, -⟩ := hsplit d lam c₀ C₀ α hS (i + 1) (by omega)
    change IsProbabilityMeasure (vLaw d sc (i + 1)) at hv
    change IsProbabilityMeasure (zLaw d sc (i + 1)) at hz
    change IsProbabilityMeasure (catLaw d sc (i + 1)) at hc
    change ∀ w, IsProbabilityMeasure (resLaw d sc (i + 1) w) at hres
    have := hres (offset d sc (i + 1) x)
    have hν : ∀ i : ℕ, IsProbabilityMeasure (levelLaw d sc (i + 1) x) := fun i => hQ.level i x
    have hD : ∀ N, IsProbabilityMeasure (dLaw d sc N) := hQ.dP
    have h1 : MeasurePreserving (fun m : JumpMark d => m.2.1 i) (jumpLaw d lam sc x)
        (levelLaw d sc (i + 1) x) := by
      have a : MeasurePreserving (fun m : JumpMark d => m.2.1) (jumpLaw d lam sc x)
          (Measure.infinitePi fun i : ℕ => levelLaw d sc (i + 1) x) :=
        measurePreserving_fst.comp measurePreserving_snd
      exact (measurePreserving_eval_infinitePi (fun i : ℕ => levelLaw d sc (i + 1) x) i).comp a
    have hzs : ∀ᵐ z ∂zLaw d sc (i + 1), z ∈ zBox d sc (i + 1) := by
      rw [ae_iff]
      show uniformOn (zBox d sc (i + 1)) (zBox d sc (i + 1))ᶜ = 0
      have hfin : (zBox d sc (i + 1)).Finite := by
        refine Set.Finite.subset (Set.Finite.pi' fun _ : Fin d =>
          Set.finite_Icc (-(side d sc (i + 1) : ℤ)) (side d sc (i + 1) : ℤ)) fun z hz k => ?_
        have h8 := hz k
        have h9 : |z k| ≤ (side d sc (i + 1) : ℤ) := by
          have := abs_nonneg (z k)
          omega
        exact abs_le.1 h9
      rw [uniformOn, cond_apply hfin.measurableSet, Set.inter_compl_self, measure_empty, mul_zero]
    have hvs : ∀ᵐ y ∂vLaw d sc (i + 1), y ∈ locSet d sc (i + 1) := by
      rw [ae_iff]
      show cond (dLaw d sc (i + 1 - 1)) (locSet d sc (i + 1)) (locSet d sc (i + 1))ᶜ = 0
      rw [cond_apply .of_discrete, Set.inter_compl_self, measure_empty, mul_zero]
    have h3 : MeasurePreserving (fun a : LevelMark d => a.2.2.2) (levelLaw d sc (i + 1) x)
        (zLaw d sc (i + 1)) :=
      measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
    have h4 : MeasurePreserving (fun a : LevelMark d => a.2.1) (levelLaw d sc (i + 1) x)
        (vLaw d sc (i + 1)) :=
      measurePreserving_fst.comp measurePreserving_snd
    have h5 : ∀ᵐ a ∂levelLaw d sc (i + 1) x,
        a.2.2.2 ∈ zBox d sc (i + 1) ∧ a.2.1 ∈ locSet d sc (i + 1) := by
      rw [← h3.map_eq] at hzs
      rw [← h4.map_eq] at hvs
      exact (ae_of_ae_map h3.aemeasurable hzs).and (ae_of_ae_map h4.aemeasurable hvs)
    rw [← h1.map_eq] at h5
    exact ae_of_ae_map h1.aemeasurable h5
  have hall : ∀ (x : Site d) (j : ℕ), ∀ᵐ ξ ∂marksLaw d lam sc,
      (∀ N, jumpVec d sc ξ N (x, j) ≠ 0) ∧
        ∀ n, 1 ≤ n → zz ξ n (x, j) ∈ zBox d sc n ∧ vv ξ n (x, j) ∈ locSet d sc n := by
    intro x j
    have h1 : ∀ᵐ m ∂jumpLaw d lam sc x,
        (∀ N, env_low sc x m.2.1 N (m.2.2 N) ≠ 0) ∧
          ∀ i, (m.2.1 i).2.2.2 ∈ zBox d sc (i + 1) ∧ (m.2.1 i).2.1 ∈ locSet d sc (i + 1) :=
      (ae_all_iff.2 (hjump x)).and (ae_all_iff.2 (hlevel x))
    rw [← (hat x j).map_eq] at h1
    filter_upwards [ae_of_ae_map (hat x j).aemeasurable h1] with ξ hξ
    refine ⟨fun N => ?_, fun n hn => ?_⟩
    · rw [jumpVec, env_lower]
      exact hξ.1 N
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hξ.2 m
  show ∀ᵐ ξ ∂marksLaw d lam sc, ∀ x : Site d, (∃ j, sigma ξ x j = false) ∧ ∀ j,
    (∀ N, jumpVec d sc ξ N (x, j) ≠ 0) ∧
      ∀ n, 1 ≤ n → zz ξ n (x, j) ∈ zBox d sc n ∧ vv ξ n (x, j) ∈ locSet d sc n
  exact ae_all_iff.2 fun x => (hsleep x).and (ae_all_iff.2 (hall x))

end Short
end ArwLongrange
