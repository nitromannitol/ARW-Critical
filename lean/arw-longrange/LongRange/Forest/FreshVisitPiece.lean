/-
`FreshVisitPiece`: the one visit of an unused site reads fresh variables. A function of the state
before the visit which vanishes once the site is used does not change when the instructions and the
retention marks of the site are replaced, so it is independent of the first of them.
-/
import LongRange.StageBFarCut
import LongRange.Forest.MeasurablePiece
import LongRange.Model.TorusDominatePiece

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

section Local

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ### A step which does not visit `y` does not see the moves of `y` -/

omit [AddCommGroup G] [Fintype G] in
lemma visit_agree {s s' : MStacks G} {y : G} (h : s' y = s y) (σ : PState G) :
    visitSite s' σ y = visitSite s σ y := by
  have hv : ∀ i a, visitAt s' y i a = visitAt s y i a := by
    intro i a
    have hn : ∀ i, nextJump s' y i = nextJump s y i := by
      intro i
      unfold nextJump
      rw [h]
    unfold visitAt oneLeft
    simp only [h, hn]
  unfold visitSite
  rw [hv]

lemma used_step (H : ℕ) (s : MStacks G) (σ : PState G) : σ.used ⊆ (step H s σ).used := by
  unfold step
  split
  · unfold treeStep
    split_ifs
    · exact subset_rfl
    · split
      · exact subset_rfl
      · dsimp only
        split_ifs
        · exact subset_rfl
        · exact Finset.subset_insert _ _
    · exact subset_rfl
  · split
    · exact Finset.subset_insert _ _
    · split
      · exact subset_rfl
      · split_ifs
        · exact subset_rfl
        · exact Finset.subset_insert _ _

lemma step_agree (H : ℕ) {s s' : MStacks G} {y : G} (hs : ∀ z, z ≠ y → s' z = s z)
    (σ : PState G) (hy : y ∉ (step H s σ).used) : step H s' σ = step H s σ := by
  have hz : ∀ z (τ : PState G), y ∉ insert z τ.used → visitSite s' τ z = visitSite s τ z := by
    intro z τ h
    refine visit_agree (hs z fun e => h ?_) τ
    exact e ▸ Finset.mem_insert_self _ _
  unfold step at hy ⊢
  cases hc : σ.cur with
  | some e =>
    simp only [hc] at hy ⊢
    unfold treeStep at hy ⊢
    split_ifs at hy ⊢ with h1 h2
    · rfl
    · cases ht : e.todo (e.next / 2) with
      | nil => rfl
      | cons z rest =>
        simp only [ht] at hy ⊢
        split_ifs at hy ⊢ with h3
        · rfl
        · rw [hz z σ hy]
    · rfl
  | none =>
    simp only [hc] at hy ⊢
    cases hq : σ.queue with
    | cons z q =>
      simp only [hq] at hy ⊢
      unfold queueStep at hy ⊢
      rw [hz z σ hy]
    | nil =>
      simp only [hq] at hy ⊢
      cases hw : σ.waiting with
      | nil => rfl
      | cons x w =>
        simp only [hw] at hy ⊢
        split_ifs at hy ⊢ with h1
        · rfl
        · unfold rootStep at hy ⊢
          rw [hz x σ hy]

lemma iterate_agree (H : ℕ) {s s' : MStacks G} {y : G} (hs : ∀ z, z ≠ y → s' z = s z)
    (σ : PState G) (n : ℕ) (hy : y ∉ ((step H s)^[n] σ).used) :
    (step H s')^[n] σ = (step H s)^[n] σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hy ⊢
    rw [Function.iterate_succ_apply', ih fun h => hy (used_step H s _ h)]
    exact step_agree H hs _ hy

/-- A function which vanishes once `y` is used does not see the moves of `y`. -/
lemma value_agree (H : ℕ) {s s' : MStacks G} {y : G} (hs : ∀ z, z ≠ y → s' z = s z)
    (σ : PState G) (n : ℕ) (F : PState G → ℝ≥0∞) (hF : ∀ τ, y ∈ τ.used → F τ = 0) :
    F ((step H s')^[n] σ) = F ((step H s)^[n] σ) := by
  by_cases h : y ∈ ((step H s)^[n] σ).used
  · by_cases h' : y ∈ ((step H s')^[n] σ).used
    · rw [hF _ h, hF _ h']
    · rw [iterate_agree H (fun z hz => (hs z hz).symm) σ n h']
  · rw [iterate_agree H hs σ n h]

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma firstKept_of (s : MStacks G) (a : G → Bool) (y w : G) (h : s y 0 = some (some w)) :
    FirstKept s a y w := by
  have h0 : nextJump s y 0 = 0 := by
    have he : ∃ j, s y (0 + j) ≠ none := ⟨0, by simp [h]⟩
    unfold nextJump
    rw [dite_eq_left he, Nat.find_eq_zero]
    simp [h]
  unfold FirstKept visitAt oneLeft
  cases a y <;> simp [h, h0]

end Local

/-! ### One coordinate of a product law -/

lemma update_infinitePi {ι X : Type*} [DecidableEq ι] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (y : ι) :
    ((Measure.infinitePi fun _ : ι => μ).prod μ).map (fun q => Function.update q.1 y q.2)
      = Measure.infinitePi fun _ : ι => μ := by
  have hm : Measurable fun q : (ι → X) × X => Function.update q.1 y q.2 := measurable_update'
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have h : (fun q : (ι → X) × X => Function.update q.1 y q.2) ⁻¹' Set.pi s t
      = Set.pi (s.erase y : Finset ι) t ×ˢ (if y ∈ s then t y else Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · simpa [Function.update_of_ne hi.1] using h i hi.2
      · split_ifs with hy
        · simpa using h y hy
        · trivial
    · rintro ⟨h1, h2⟩ i hi
      rcases eq_or_ne i y with rfl | hne
      · rw [ite_eq_left hi] at h2
        simpa using h2
      · rw [Function.update_of_ne hne]
        exact h1 i ⟨hne, hi⟩
  rw [h, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i]
  split_ifs with hy
  · exact Finset.prod_erase_mul s (fun i => μ (t i)) hy
  · rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hy]

/-- A function which does not see the coordinate `y` is independent of it. -/
lemma fresh_coord {ι X : Type*} [DecidableEq ι] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (y : ι) {S : Set X} (hS : MeasurableSet S) (g : (ι → X) → ℝ≥0∞)
    (hg : Measurable g) (hgy : ∀ b x, g (Function.update b y x) = g b) :
    ∫⁻ b, g b * S.indicator 1 (b y) ∂(Measure.infinitePi fun _ : ι => μ)
      = (∫⁻ b, g b ∂(Measure.infinitePi fun _ : ι => μ)) * μ S := by
  have hi : Measurable (S.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hS
  have hm : Measurable fun q : (ι → X) × X => Function.update q.1 y q.2 := measurable_update'
  have hf : Measurable fun b : ι → X => g b * S.indicator 1 (b y) :=
    hg.mul (hi.comp (measurable_pi_apply y))
  have hf' : Measurable fun q : (ι → X) × X =>
      g (Function.update q.1 y q.2) * S.indicator 1 (Function.update q.1 y q.2 y) := hf.comp hm
  conv_lhs => rw [← update_infinitePi μ y]
  rw [lintegral_map hf hm, lintegral_prod _ hf'.aemeasurable]
  simp only [Function.update_self, hgy]
  rw [← lintegral_mul_const _ hg]
  refine lintegral_congr fun b => ?_
  rw [lintegral_const_mul _ hi, lintegral_indicator_one hS]

/-! ### The piece -/

theorem FreshVisitPiece_holds : FreshVisitPiece := by
  intro torus d N _ lam α r p hM H _ β n y w F _ hF
  obtain ⟨hd, hN, hlam, hα, hr, hp⟩ := hM
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  obtain ⟨hstep, -⟩ := torus d N lam α r p hd hN hlam hα hr hp'
  have hs : Measurable (some : Torus d N → Option (Torus d N)) := .of_discrete
  have : IsProbabilityMeasure (sleepLaw (torusStepLaw d N α) lam) := TorusDominate.sleepLaw_prob _ hs hlam
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr.1 hr.2
  have : IsProbabilityMeasure (coin p) := Short.MarkLaws.coin_prob hp'.1 hp'.2
  set z : Torus d N := w - y with hz
  set g : TorusEnv d N → ℝ≥0∞ := fun ω => F (stateSeq H (torusMoves ω) ω.1 β n) with hg
  -- `g` is measurable
  have hgm : Measurable g := by
    have hins : ∀ (x : Torus d N) i, CountValued fun ω : TorusEnv d N => ω.2.1 x i := by
      intro x i
      have h : Measurable fun ω : TorusEnv d N => ω.2.1 x i :=
        (measurable_pi_apply i).comp ((measurable_pi_apply x).comp
          (measurable_fst.comp measurable_snd))
      exact .of_countable fun v => h (show MeasurableSet ({v} : Set (TorusInstr d N)) from trivial)
    have hmark : ∀ (x : Torus d N) i, CountValued fun ω : TorusEnv d N => ω.2.2 x i := by
      intro x i
      have h : Measurable fun ω : TorusEnv d N => ω.2.2 x i :=
        (measurable_pi_apply i).comp ((measurable_pi_apply x).comp
          (measurable_snd.comp measurable_snd))
      exact .of_countable fun v => h (MeasurableSet.singleton v)
    have hmv : ∀ (x : Torus d N) i, CountValued fun ω : TorusEnv d N => torusMoves ω x i := by
      intro x i
      refine ((hins x i).prod (hmark x i)).of_eq fun ω ω' h => ?_
      simp only [Prod.mk.injEq] at h
      simp only [torusMoves, thin, ofSteps, h.1, h.2]
    have ha : CountValued fun ω : TorusEnv d N => ω.1 :=
      .of_countable fun v => measurable_fst (MeasurableSet.singleton v)
    have h0 : CountValued fun ω : TorusEnv d N => start ω.1 β := ha.comp fun a => start a β
    have hc := countValued_iterate hmv H h0 n
    exact fun t _ => hc.measurableSet fun σ => F σ ∈ t
  -- `g` does not see the instructions and marks of `y`
  have hsee : ∀ ω ω' : TorusEnv d N, ω'.1 = ω.1 → (∀ x, x ≠ y → ω'.2.1 x = ω.2.1 x) →
      (∀ x, x ≠ y → ω'.2.2 x = ω.2.2 x) → g ω' = g ω := by
    intro ω ω' h1 h2 h3
    have h4 : ∀ x, x ≠ y → torusMoves ω' x = torusMoves ω x := by
      intro x hx
      funext i
      simp only [torusMoves, thin, ofSteps, h2 x hx, h3 x hx]
    simp only [hg, stateSeq, h1]
    exact value_agree H h4 _ n F hF
  set μI : Measure (ℕ → TorusInstr d N) :=
    Measure.infinitePi fun _ : ℕ => sleepLaw (torusStepLaw d N α) lam with hμI
  set μK : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => coin p with hμK
  set SI : Set (ℕ → TorusInstr d N) := (fun f => f 0) ⁻¹' {some z} with hSI
  set SK : Set (ℕ → Bool) := (fun k => k 0) ⁻¹' {true} with hSK
  have hSIm : MeasurableSet SI :=
    measurable_pi_apply 0 (show MeasurableSet ({some z} : Set (TorusInstr d N)) from trivial)
  have hSKm : MeasurableSet SK := measurable_pi_apply 0 (MeasurableSet.singleton true)
  -- the two probabilities
  have hPI : μI SI = ENNReal.ofReal (uOf lam) * ENNReal.ofReal (torusStep α z) := by
    have : MeasurableSingletonClass (Option (Torus d N)) := ⟨fun _ => trivial⟩
    rw [hμI, hSI, (measurePreserving_eval_infinitePi
      (fun _ : ℕ => sleepLaw (torusStepLaw d N α) lam) 0).measure_preimage
      (show MeasurableSet ({some z} : Set (TorusInstr d N)) from trivial).nullMeasurableSet,
      TorusDominate.sleepLaw_some _ hs]
    congr 1
    unfold torusStepLaw
    rw [Measure.finsetSum_apply, Finset.sum_eq_single z]
    · simp
    · intro x _ hx
      simp [hx]
    · exact fun h => absurd (Finset.mem_univ z) h
  have hPK : μK SK = ENNReal.ofReal p := by
    rw [hμK, hSK, (measurePreserving_eval_infinitePi (fun _ : ℕ => coin p) 0).measure_preimage
      (MeasurableSet.singleton true).nullMeasurableSet]
    simp [coin]
  -- the event lies in `FirstKept`
  set E : Set (TorusEnv d N) := {ω | ω.2.1 y ∈ SI ∧ ω.2.2 y ∈ SK} with hE
  have hsub : E ⊆ {ω | FirstKept (torusMoves ω) ω.1 y w} := by
    intro ω h
    have h1 : ω.2.1 y 0 = some z := h.1
    have h2 : ω.2.2 y 0 = true := h.2
    refine firstKept_of _ _ _ _ ?_
    simp [torusMoves, thin, ofSteps, h1, h2, hz]
  have hmI : Measurable fun ω : TorusEnv d N => ω.2.1 y :=
    (measurable_pi_apply y).comp (measurable_fst.comp measurable_snd)
  have hmK : Measurable fun ω : TorusEnv d N => ω.2.2 y :=
    (measurable_pi_apply y).comp (measurable_snd.comp measurable_snd)
  have hEm : MeasurableSet E := (hSIm.preimage hmI).inter (hSKm.preimage hmK)
  refine le_trans ?_ (lintegral_mono fun ω => Set.indicator_le_indicator_of_subset hsub
    (fun _ => zero_le) ω)
  -- independence
  have hsplit : ∀ ω, E.indicator g ω
      = g ω * SI.indicator 1 (ω.2.1 y) * SK.indicator 1 (ω.2.2 y) := by
    intro ω
    by_cases h1 : ω.2.1 y ∈ SI <;> by_cases h2 : ω.2.2 y ∈ SK <;> simp [hE, h1, h2]
  have hiI : Measurable (SI.indicator (1 : (ℕ → TorusInstr d N) → ℝ≥0∞)) :=
    measurable_one.indicator hSIm
  have hiK : Measurable (SK.indicator (1 : (ℕ → Bool) → ℝ≥0∞)) := measurable_one.indicator hSKm
  have hkey : ∫⁻ ω, E.indicator g ω ∂(torusLaw d N lam α r p)
      = (∫⁻ ω, g ω ∂(torusLaw d N lam α r p)) * μI SI * μK SK := by
    have hlaw : torusLaw d N lam α r p = (Measure.infinitePi fun _ : Torus d N => coin r).prod
        ((Measure.infinitePi fun _ : Torus d N => μI).prod
          (Measure.infinitePi fun _ : Torus d N => μK)) := rfl
    have hfm : Measurable (E.indicator g) := hgm.indicator hEm
    have hpair : ∀ a : Torus d N → Bool, Measurable fun q :
        (Torus d N → ℕ → TorusInstr d N) × (Torus d N → ℕ → Bool) => g (a, q) :=
      fun a => hgm.comp measurable_prodMk_left
    rw [hlaw, lintegral_prod _ hfm.aemeasurable, lintegral_prod _ hgm.aemeasurable,
      mul_assoc, ← lintegral_mul_const _ hgm.lintegral_prod_right']
    refine lintegral_congr fun a => ?_
    have hfa : Measurable fun q : (Torus d N → ℕ → TorusInstr d N) × (Torus d N → ℕ → Bool) =>
        E.indicator g (a, q) := hfm.comp measurable_prodMk_left
    rw [lintegral_prod _ hfa.aemeasurable, lintegral_prod _ (hpair a).aemeasurable]
    have hgb : ∀ b, Measurable fun c : Torus d N → ℕ → Bool => g (a, b, c) :=
      fun b => (hpair a).comp measurable_prodMk_left
    have hinner : ∀ b : Torus d N → ℕ → TorusInstr d N,
        ∫⁻ c, E.indicator g (a, b, c) ∂(Measure.infinitePi fun _ : Torus d N => μK)
          = (∫⁻ c, g (a, b, c) ∂(Measure.infinitePi fun _ : Torus d N => μK))
              * SI.indicator 1 (b y) * μK SK := by
      intro b
      simp only [hsplit]
      rw [fresh_coord μK y hSKm (fun c => g (a, b, c) * SI.indicator 1 (b y))
        ((hgb b).mul_const _) fun c x => ?_, lintegral_mul_const _ (hgb b)]
      refine congrArg (· * _) (hsee (a, b, c) (a, b, Function.update c y x) rfl
        (fun _ _ => rfl) fun x' hx' => ?_)
      exact Function.update_of_ne hx' _ _
    simp only [hinner]
    have hG : Measurable fun b : Torus d N → ℕ → TorusInstr d N =>
        ∫⁻ c, g (a, b, c) ∂(Measure.infinitePi fun _ : Torus d N => μK) :=
      (hpair a).lintegral_prod_right'
    have hinv : ∀ (b : Torus d N → ℕ → TorusInstr d N) (x : ℕ → TorusInstr d N),
        ∫⁻ c, g (a, Function.update b y x, c) ∂(Measure.infinitePi fun _ : Torus d N => μK)
          = ∫⁻ c, g (a, b, c) ∂(Measure.infinitePi fun _ : Torus d N => μK) := fun b x =>
      lintegral_congr fun c => hsee (a, b, c) (a, Function.update b y x, c) rfl
        (fun x' hx' => Function.update_of_ne hx' _ _) fun _ _ => rfl
    rw [lintegral_mul_const (f := fun b : Torus d N → ℕ → TorusInstr d N =>
        (∫⁻ c, g (a, b, c) ∂(Measure.infinitePi fun _ : Torus d N => μK))
          * SI.indicator 1 (b y)) _ (hG.mul (hiI.comp (measurable_pi_apply y))),
      fresh_coord μI y hSIm _ hG hinv]
    exact mul_assoc _ _ _
  have h1s : (1 : ℝ) - sOf lam = uOf lam := rfl
  have hu : 0 ≤ uOf lam := by
    rw [← h1s]
    have : sOf lam ≤ 1 := by
      unfold sOf
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  have hprob : ENNReal.ofReal ((1 - sOf lam) * p * torusStep α z)
      = ENNReal.ofReal (uOf lam) * ENNReal.ofReal (torusStep α z) * ENNReal.ofReal p := by
    rw [h1s, mul_right_comm, ENNReal.ofReal_mul' hp.1, ENNReal.ofReal_mul hu]
  rw [hkey, hPI, hPK, hprob]
  exact le_of_eq (by ring)

end Forest
end ArwLongrange
