/-
The steps of the levels, from the top level down to level `0`: each has the law of its level
(Lemma 3).
-/
import LongRange.ShortPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace Env

variable {d : ℕ}

/-! ## One level -/

/-- The step of one level, obtained from the step `y` of the level above; `o` is the offset. -/
noncomputable def env_step (M : ℕ) (W : Set (Site d)) (o : Site d) (m : LevelMark d)
    (y : Site d) : Site d :=
  open Classical in
  if m.1 = 0 then m.2.1
  else if m.1 = 1 ∧ o ∈ W then (M : ℤ) • y + m.2.2.2 - o
  else m.2.2.1

/-- `lower`, as a function of the level marks of one instruction at `x`. -/
noncomputable def env_low (sc : Scale) (x : Site d) (L : ℕ → LevelMark d) :
    ℕ → Site d → Site d
  | 0, y => y
  | m + 1, y =>
    env_low sc x L m (env_step (side d sc (m + 1)) (wBox d sc (m + 1))
      (offset d sc (m + 1) x) (L m) y)

lemma env_lower (sc : Scale) (ξ : Marks d) (q : Site d × ℕ) (N : ℕ) (y : Site d) :
    lower d sc ξ q N y = env_low sc q.1 (ξ.2 q.1 q.2).2.1 N y := by
  induction N generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [lower, env_low, ih]
    rfl

lemma env_step_meas (M : ℕ) (W : Set (Site d)) (o : Site d) :
    Measurable fun p : LevelMark d × Site d => env_step M W o p.1 p.2 := .of_discrete

lemma env_low_meas (sc : Scale) (x : Site d) (m : ℕ) :
    Measurable fun p : (ℕ → LevelMark d) × Site d => env_low sc x p.1 m p.2 := by
  induction m with
  | zero => exact measurable_snd
  | succ m ih =>
    have hf : Measurable fun p : (ℕ → LevelMark d) × Site d => (p.1 m, p.2) :=
      ((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd
    have h : Measurable fun p : (ℕ → LevelMark d) × Site d =>
        env_step (side d sc (m + 1)) (wBox d sc (m + 1)) (offset d sc (m + 1) x) (p.1 m) p.2 :=
      (env_step_meas (side d sc (m + 1)) (wBox d sc (m + 1)) (offset d sc (m + 1) x)).comp hf
    exact ih.comp (measurable_fst.prodMk h)

lemma env_low_congr (sc : Scale) (x : Site d) (m : ℕ) (L L' : ℕ → LevelMark d)
    (h : ∀ i < m, L i = L' i) (y : Site d) : env_low sc x L m y = env_low sc x L' m y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [env_low, env_low, h m (by omega), ih fun i hi => h i (by omega)]

/-- Replacing one coordinate by an independent copy keeps a product law. -/
lemma env_resample (ν : ℕ → Measure (LevelMark d)) [∀ i, IsProbabilityMeasure (ν i)]
    (x : ℕ) :
    ((Measure.infinitePi ν).prod (ν x)).map (fun q => Function.update q.1 x q.2)
      = Measure.infinitePi ν := by
  have hm : Measurable fun q : (ℕ → LevelMark d) × LevelMark d => Function.update q.1 x q.2 :=
    measurable_update'
  refine Measure.eq_infinitePi (μ := ν) fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun q : (ℕ → LevelMark d) × LevelMark d => Function.update q.1 x q.2) ⁻¹' Set.pi s t
      = Set.pi (s.erase x) t ×ˢ (if x ∈ s then t x else Set.univ) := by
    ext ⟨L, k⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i hi.2
        rwa [Function.update_of_ne hi.1] at this
      · split_ifs with hx
        · have := h x hx
          rwa [Function.update_self] at this
        · trivial
    · rintro ⟨h1, h2⟩ i hi
      by_cases hix : i = x
      · subst hix
        rw [Function.update_self]
        rwa [ite_eq_left hi] at h2
      · rw [Function.update_of_ne hix]
        exact h1 i ⟨hix, hi⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i]
  split_ifs with hx
  · rw [Finset.prod_erase_mul s (fun i => ν i (t i)) hx]
  · rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hx]

/-- One level of the induction: the level mark `m` is independent of the levels below. -/
lemma env_peel (sc : Scale) (x : Site d) (ν : ℕ → Measure (LevelMark d))
    [∀ i, IsProbabilityMeasure (ν i)] (m : ℕ) (μ : Measure (Site d)) [IsProbabilityMeasure μ] :
    ((Measure.infinitePi ν).prod μ).map (fun p => env_low sc x p.1 (m + 1) p.2)
      = ((Measure.infinitePi ν).prod
          (((ν m).prod μ).map fun p => env_step (side d sc (m + 1)) (wBox d sc (m + 1))
            (offset d sc (m + 1) x) p.1 p.2)).map (fun p => env_low sc x p.1 m p.2) := by
  set P := Measure.infinitePi ν with hP
  set st : LevelMark d × Site d → Site d := fun p => env_step (side d sc (m + 1))
    (wBox d sc (m + 1)) (offset d sc (m + 1) x) p.1 p.2 with hst
  have hstm : Measurable st := env_step_meas _ _ _
  have hu : Measurable fun q : (ℕ → LevelMark d) × LevelMark d => Function.update q.1 m q.2 :=
    measurable_update'
  set U : ((ℕ → LevelMark d) × LevelMark d) × Site d → (ℕ → LevelMark d) × Site d :=
    Prod.map (fun q => Function.update q.1 m q.2) id with hU
  have hUm : Measurable U := hu.prodMap measurable_id
  have h1 : ((P.prod (ν m)).prod μ).map U = P.prod μ := by
    rw [hU, ← Measure.map_prod_map _ _ hu measurable_id, Measure.map_id, hP, env_resample ν m]
  set V : (ℕ → LevelMark d) × (LevelMark d × Site d) → (ℕ → LevelMark d) × Site d :=
    Prod.map id st with hV
  have hVm : Measurable V := measurable_id.prodMap hstm
  have h2 : P.prod (((ν m).prod μ).map st) = (P.prod ((ν m).prod μ)).map V := by
    rw [hV, ← Measure.map_prod_map _ _ measurable_id hstm, Measure.map_id]
  have h3 := (measurePreserving_prodAssoc P (ν m) μ).map_eq
  rw [h2, ← h3, Measure.map_map (env_low_meas sc x m) hVm,
    Measure.map_map ((env_low_meas sc x m).comp hVm) MeasurableEquiv.prodAssoc.measurable,
    ← h1, Measure.map_map (env_low_meas sc x (m + 1)) hUm]
  congr 1
  funext ⟨⟨L, k⟩, y⟩
  show env_low sc x (Function.update L m k) (m + 1) y = env_low sc x L m (st (k, y))
  rw [env_low, Function.update_self]
  exact env_low_congr sc x m _ _ (fun i hi => Function.update_of_ne hi.ne _ _) _

/-- The law of the step of one level, when the step above has the law of its level. -/
lemma env_mix (hsplit : SplitPiece) {lam c₀ C₀ α : ℝ} (hS : Setting d lam c₀ C₀ α)
    (m : ℕ) (x : Site d) :
    let sc := scaleOf d lam c₀ α
    ((levelLaw d sc (m + 1) x).prod (dLaw d sc (m + 1))).map
        (fun p => env_step (side d sc (m + 1)) (wBox d sc (m + 1)) (offset d sc (m + 1) x)
          p.1 p.2)
      = dLaw d sc m := by
  intro sc
  obtain ⟨-, hD, hv, hz, -, hres, hp15, -, hom, hstrict, hin, hout, -⟩ :=
    hsplit d lam c₀ C₀ α hS (m + 1) (by omega)
  change IsProbabilityMeasure (dLaw d sc (m + 1)) at hD
  change IsProbabilityMeasure (vLaw d sc (m + 1)) at hv
  change IsProbabilityMeasure (zLaw d sc (m + 1)) at hz
  change ∀ w, IsProbabilityMeasure (resLaw d sc (m + 1) w) at hres
  change 15 / 16 ≤ pN d sc (m + 1) at hp15
  change 0 ≤ omegaN d sc (m + 1) at hom
  change pN d sc (m + 1) + omegaN d sc (m + 1) < 1 at hstrict
  change ∀ w ∈ wBox d sc (m + 1), dLaw d sc m
      = ENNReal.ofReal (pN d sc (m + 1)) • vLaw d sc (m + 1)
        + ENNReal.ofReal (omegaN d sc (m + 1)) • compLaw d sc (m + 1) w
        + ENNReal.ofReal (1 - pN d sc (m + 1) - omegaN d sc (m + 1)) • resLaw d sc (m + 1) w at hin
  change ∀ w ∉ wBox d sc (m + 1), dLaw d sc m
      = ENNReal.ofReal (pN d sc (m + 1)) • vLaw d sc (m + 1)
        + ENNReal.ofReal (1 - pN d sc (m + 1)) • resLaw d sc (m + 1) w at hout
  set o := offset d sc (m + 1) x with ho
  set p := pN d sc (m + 1) with hp
  set om := omegaN d sc (m + 1) with hom'
  set st : LevelMark d × Site d → Site d := fun q => env_step (side d sc (m + 1))
    (wBox d sc (m + 1)) o q.1 q.2 with hst
  have hstm : Measurable st := env_step_meas _ _ _
  have := hres o
  set ρ : Measure (Site d × Site d × Site d) :=
    (vLaw d sc (m + 1)).prod ((resLaw d sc (m + 1) o).prod (zLaw d sc (m + 1))) with hρ
  set μ := dLaw d sc (m + 1) with hμ
  set g : Fin 3 → (Site d × Site d × Site d) × Site d → Site d :=
    fun c q => st ((c, q.1), q.2) with hg
  have hgm : ∀ c, Measurable (g c) := fun c => .of_discrete
  have hterm : ∀ c : Fin 3, (((Measure.dirac c).prod ρ).prod μ).map st = (ρ.prod μ).map (g c) := by
    intro c
    have e : (Measure.dirac c).prod ρ = ρ.map (Prod.mk c) := Measure.dirac_prod c
    have e2 : (ρ.map (Prod.mk c)).prod μ = (ρ.prod μ).map (Prod.map (Prod.mk c) id) := by
      rw [← Measure.map_prod_map _ _ measurable_prodMk_left measurable_id, Measure.map_id]
    rw [e, e2, Measure.map_map hstm (measurable_prodMk_left.prodMap measurable_id)]
    rfl
  have hlevel : ((levelLaw d sc (m + 1) x).prod μ).map st
      = ENNReal.ofReal p • (ρ.prod μ).map (g 0) + ENNReal.ofReal om • (ρ.prod μ).map (g 1)
        + ENNReal.ofReal (1 - p - om) • (ρ.prod μ).map (g 2) := by
    show (((catLaw d sc (m + 1)).prod ρ).prod μ).map st = _
    rw [catLaw, ← hp, ← hom']
    simp only [Measure.add_prod, Measure.prod_smul_left, Measure.map_add _ _ hstm,
      Measure.map_smul _ hstm.aemeasurable, hterm]
  -- the three marginals
  have hfst : (ρ.prod μ).map Prod.fst = ρ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hv0 : (ρ.prod μ).map (g 0) = vLaw d sc (m + 1) := by
    have e : g 0 = (fun r : Site d × Site d × Site d => r.1) ∘ Prod.fst := by
      funext q
      simp [hg, hst, env_step]
    rw [e, ← Measure.map_map measurable_fst measurable_fst, hfst, hρ, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hrz : ρ.map Prod.snd = (resLaw d sc (m + 1) o).prod (zLaw d sc (m + 1)) := by
    rw [hρ, Measure.map_snd_prod, measure_univ, one_smul]
  have hresm : (ρ.prod μ).map (fun q => q.1.2.1) = resLaw d sc (m + 1) o := by
    have e : (fun q : (Site d × Site d × Site d) × Site d => q.1.2.1)
        = Prod.fst ∘ Prod.snd ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map measurable_fst (measurable_snd.comp measurable_fst),
      ← Measure.map_map measurable_snd measurable_fst, hfst, hrz, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hzm : (ρ.prod μ).map (fun q => q.1.2.2) = zLaw d sc (m + 1) := by
    have e : (fun q : (Site d × Site d × Site d) × Site d => q.1.2.2)
        = Prod.snd ∘ Prod.snd ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map measurable_snd (measurable_snd.comp measurable_fst),
      ← Measure.map_map measurable_snd measurable_fst, hfst, hrz, Measure.map_snd_prod,
      measure_univ, one_smul]
  have h2 : (ρ.prod μ).map (g 2) = resLaw d sc (m + 1) o := by
    have e : g 2 = fun q => q.1.2.1 := by
      funext q
      simp [hg, hst, env_step]
    rw [e, hresm]
  rw [hlevel, hv0, h2]
  by_cases hw : o ∈ wBox d sc (m + 1)
  · have h1 : (ρ.prod μ).map (g 1) = compLaw d sc (m + 1) o := by
      have hpair : (ρ.prod μ).map (fun q => (q.2, q.1.2.2)) = μ.prod (zLaw d sc (m + 1)) := by
        have hz' : ρ.map (fun r => r.2.2) = zLaw d sc (m + 1) := by
          have e : (fun r : Site d × Site d × Site d => r.2.2) = Prod.snd ∘ Prod.snd := rfl
          rw [e, ← Measure.map_map measurable_snd measurable_snd, hrz, Measure.map_snd_prod,
            measure_univ, one_smul]
        have e : (fun q : (Site d × Site d × Site d) × Site d => (q.2, q.1.2.2))
            = Prod.swap ∘ Prod.map (fun r : Site d × Site d × Site d => r.2.2) id := rfl
        rw [e, ← Measure.map_map measurable_swap .of_discrete,
          ← Measure.map_prod_map _ _ .of_discrete measurable_id, hz', Measure.map_id,
          Measure.prod_swap]
      have e : g 1 = (fun q : Site d × Site d => (side d sc (m + 1) : ℤ) • q.1 + q.2 - o) ∘
          fun q => (q.2, q.1.2.2) := by
        funext q
        simp [hg, hst, env_step, hw]
      rw [e, ← Measure.map_map .of_discrete .of_discrete, hpair]
      rfl
    rw [h1, hin o hw]
  · have h1 : (ρ.prod μ).map (g 1) = resLaw d sc (m + 1) o := by
      have e : g 1 = fun q => q.1.2.1 := by
        funext q
        simp [hg, hst, env_step, hw]
      rw [e, hresm]
    have e : ENNReal.ofReal (1 - p)
        = ENNReal.ofReal om + ENNReal.ofReal (1 - p - om) := by
      rw [← ENNReal.ofReal_add hom (by linarith)]
      congr 1
      ring
    rw [h1, hout o hw, e, add_smul, add_assoc]

end Env
end Short
end ArwLongrange
