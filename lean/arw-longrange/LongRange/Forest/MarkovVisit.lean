/-
For `MarkovPiece`: after any number of steps the unread instructions and the sleepers of the
unused sites are a new environment, and a visit with new instructions is the visit of the tree.
-/
import LongRange.Forest.MarkovSplice
import LongRange.Forest.MarkovTree

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB TreeVisits

variable {d N : ℕ} [NeZero N] {lam α r p : ℝ}

/-! ## The strong Markov property after `n` steps -/

/-- What has been read after `n` steps. -/
noncomputable def key (H : ℕ) (β : Torus d N → ℕ) (n : ℕ) (ω : TorusEnv d N) :
    PState (Torus d N) :=
  erase (run H β (torusMoves ω) ω.1 n)

lemma countValued_run (H : ℕ) (β : Torus d N → ℕ) (n : ℕ) :
    CountValued fun ω : TorusEnv d N => run H β (torusMoves ω) ω.1 n := by
  have ha : CountValued fun ω : TorusEnv d N => ω.1 :=
    .of_countable fun v => measurable_fst (MeasurableSet.singleton v)
  exact countValued_iterate countValued_torusMoves H (ha.comp fun a => start a β) n

/-- The splice at the place which the process has reached after `n` steps. -/
noncomputable def glue (H : ℕ) (β : Torus d N → ℕ) (n : ℕ) (q : TorusEnv d N × TorusEnv d N) :
    TorusEnv d N :=
  splice (key H β n q.1).used (fun y => (key H β n q.1).log.count y) q

lemma key_splice_iff (H : ℕ) (β : Torus d N → ℕ) (n : ℕ) (ω₀ : TorusEnv d N)
    (q : TorusEnv d N × TorusEnv d N) (h1 : Sinks (torusMoves q.1))
    (h2 : Sinks (torusMoves q.2)) :
    let k := key H β n ω₀
    key H β n (splice k.used (fun y => k.log.count y) q) = k ↔ key H β n q.1 = k := by
  intro k
  set Θ := splice k.used (fun y => k.log.count y) q with hΘ
  have hsinks : Sinks (torusMoves Θ) := by
    intro y i
    obtain ⟨j, hij, hj⟩ := h2 y i
    refine ⟨k.log.count y + j, by omega, ?_⟩
    rw [hΘ, splice_moves_add _ (fun y => k.log.count y)]
    exact hj
  have ha : ∀ z ∈ k.used, Θ.1 z = q.1.1 z := fun z hz => ite_eq_left hz
  have hm : ∀ y j, j < k.log.count y → torusMoves Θ y j = torusMoves q.1 y j := fun y j hj =>
    splice_moves_lt (c := fun y => k.log.count y) q hj
  have hfill : ∀ (σ : PState (Torus d N)) (a : Torus d N → Bool), erase (fill σ a) = erase σ := by
    intro σ a
    unfold erase fill
    refine congrArg (fun b => (⟨_, b, _, _, _, _, _⟩ : PState (Torus d N))) (funext fun z => ?_)
    by_cases hz : z ∈ σ.used <;> simp [hz]
  constructor
  · intro h
    have h' : erase (run H β (torusMoves Θ) Θ.1 n) = k := h
    have hu : (run H β (torusMoves Θ) Θ.1 n).used = k.used := (congrArg PState.used h' :)
    have hl : (run H β (torusMoves Θ) Θ.1 n).log = k.log := (congrArg PState.log h' :)
    have e := run_agree H β hsinks (s' := torusMoves q.1) Θ.1 q.1.1 n
      (fun z hz => (ha z (by rwa [hu] at hz)).symm)
      (fun y j hj => (hm y j (by rwa [hl] at hj)).symm)
    rw [key, e, hfill]
    exact h
  · intro h
    have h' : erase (run H β (torusMoves q.1) q.1.1 n) = k := h
    have hu : (run H β (torusMoves q.1) q.1.1 n).used = k.used := (congrArg PState.used h' :)
    have hl : (run H β (torusMoves q.1) q.1.1 n).log = k.log := (congrArg PState.log h' :)
    have e := run_agree H β h1 (s' := torusMoves Θ) q.1.1 Θ.1 n
      (fun z hz => ha z (by rwa [hu] at hz))
      (fun y j hj => hm y j (by rwa [hl] at hj))
    rw [key, e, hfill]
    exact h

lemma mp_glue (h : Laws d N lam α r p)
    (hS : ∀ᵐ ω ∂torusLaw d N lam α r p, Sinks (torusMoves ω)) (H : ℕ) (β : Torus d N → ℕ)
    (n : ℕ) :
    MeasurePreserving (glue H β n)
      ((torusLaw d N lam α r p).prod (torusLaw d N lam α r p)) (torusLaw d N lam α r p) := by
  have := h.law
  set μ := torusLaw d N lam α r p with hμ
  have hkey : CountValued (key (d := d) (N := N) H β n) := (countValued_run H β n).comp erase
  set K := Set.range (key (d := d) (N := N) H β n) with hK
  have : Countable K := hkey.1.to_subtype
  set S : K → Set (TorusEnv d N) := fun k => key H β n ⁻¹' {k.1} with hSdef
  set f : K → TorusEnv d N × TorusEnv d N → TorusEnv d N := fun k =>
    splice k.1.used fun y => k.1.log.count y with hf
  have hfm : ∀ k, MeasurePreserving (f k) (μ.prod μ) μ := fun k => mp_splice h _ _
  have hSm : ∀ k, MeasurableSet (S k) := fun k => hkey.2 _
  have hpre : ∀ A : Set (TorusEnv d N), glue H β n ⁻¹' A
      = ⋃ k : K, (S k ×ˢ Set.univ) ∩ f k ⁻¹' A := by
    intro A
    ext q
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      and_true]
    constructor
    · exact fun hq => ⟨⟨_, q.1, rfl⟩, rfl, hq⟩
    · rintro ⟨k, hk, hq⟩
      have e : key H β n q.1 = k.1 := hk
      unfold glue
      rw [e]
      exact hq
  have hm : Measurable (glue (d := d) (N := N) H β n) := fun A hA => by
    rw [hpre]
    exact MeasurableSet.iUnion fun k =>
      ((hSm k).prod MeasurableSet.univ).inter ((hfm k).measurable hA)
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun k l hkl =>
    Set.disjoint_left.2 fun ω h1 h2 => hkl (Subtype.ext (h1.symm.trans h2))
  have hcover : A = ⋃ k, S k ∩ A := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hω => ⟨⟨_, ω, rfl⟩, rfl, hω⟩, fun ⟨_, _, hω⟩ => hω⟩
  rw [Measure.map_apply hm hA, hpre]
  conv_rhs => rw [hcover]
  rw [measure_iUnion, measure_iUnion]
  · refine tsum_congr fun k => ?_
    rw [← (hfm k).measure_preimage ((hSm k).inter hA).nullMeasurableSet]
    refine measure_congr ?_
    have h1 : ∀ᵐ q ∂μ.prod μ, Sinks (torusMoves q.1) :=
      Measure.quasiMeasurePreserving_fst.ae hS
    have h2 : ∀ᵐ q ∂μ.prod μ, Sinks (torusMoves q.2) :=
      Measure.quasiMeasurePreserving_snd.ae hS
    filter_upwards [h1, h2] with q hq1 hq2
    obtain ⟨ω₀, hω₀⟩ := k.2
    have e := key_splice_iff H β n ω₀ q hq1 hq2
    simp only [hω₀] at e
    refine propext (show q ∈ (S k ×ˢ Set.univ) ∩ f k ⁻¹' A ↔ q ∈ f k ⁻¹' (S k ∩ A) from ?_)
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage]
    exact and_congr_left' e.symm
  · exact fun k l hkl => (hdisj hkl).mono Set.inter_subset_left Set.inter_subset_left
  · exact fun k => (hSm k).inter hA
  · exact fun k l hkl => (Set.disjoint_prod.2 (Or.inl (hdisj hkl))).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact fun k => ((hSm k).prod MeasurableSet.univ).inter ((hfm k).measurable hA)

/-- The moves from the place which the process has reached. -/
def later (s : MStacks (Torus d N)) (c : Torus d N → ℕ) : MStacks (Torus d N) :=
  fun y j => s y (j - c y)

/-- **One step after `n` steps** can be taken with a new environment. -/
lemma markov_step (h : Laws d N lam α r p)
    (hS : ∀ᵐ ω ∂torusLaw d N lam α r p, Sinks (torusMoves ω)) (H : ℕ) (β : Torus d N → ℕ)
    (n : ℕ) (F : PState (Torus d N) → ℝ) {M : ℝ}
    (hF : ∀ ω : TorusEnv d N, |F (run H β (torusMoves ω) ω.1 (n + 1))| ≤ M) :
    ∫ ω, F (run H β (torusMoves ω) ω.1 (n + 1)) ∂torusLaw d N lam α r p
      = ∫ ω, ∫ ω', F (step H
            (later (torusMoves ω') fun y => (run H β (torusMoves ω) ω.1 n).log.count y)
            (fill (run H β (torusMoves ω) ω.1 n) ω'.1))
          ∂torusLaw d N lam α r p ∂torusLaw d N lam α r p := by
  have := h.law
  set μ := torusLaw d N lam α r p with hμ
  have hcv := countValued_run (d := d) (N := N) H β (n + 1)
  have hint : Integrable (fun ω => F (run H β (torusMoves ω) ω.1 (n + 1))) μ :=
    integrable_cv hcv F hF
  have hg := mp_glue h hS H β n
  have hae : (fun q : TorusEnv d N × TorusEnv d N =>
        F (run H β (torusMoves (glue H β n q)) (glue H β n q).1 (n + 1)))
      =ᵐ[μ.prod μ] fun q => F (step H
          (later (torusMoves q.2) fun y => (run H β (torusMoves q.1) q.1.1 n).log.count y)
          (fill (run H β (torusMoves q.1) q.1.1 n) q.2.1)) := by
    have h1 : ∀ᵐ q ∂μ.prod μ, Sinks (torusMoves q.1) :=
      Measure.quasiMeasurePreserving_fst.ae hS
    filter_upwards [h1] with q hq1
    set σ := run H β (torusMoves q.1) q.1.1 n with hσ
    have e := run_agree H β hq1 (s' := torusMoves (glue H β n q)) q.1.1 (glue H β n q).1 n
      (fun z hz => ite_eq_left hz)
      (fun y j hj => splice_moves_lt (c := fun y => σ.log.count y) q hj)
    have e2 : fill σ (glue H β n q).1 = fill σ q.2.1 := by
      unfold fill
      refine congrArg (fun b => (⟨_, b, _, _, _, _, _⟩ : PState (Torus d N))) (funext fun z => ?_)
      split_ifs with hz
      · rfl
      · exact ite_eq_right (show z ∉ (key H β n q.1).used from hz)
    rw [run_succ, e, ← hσ, e2]
    refine congrArg F ?_
    have hstep : ∀ (s s' : MStacks (Torus d N)) (τ : PState (Torus d N)),
        (∀ y j, τ.log.count y ≤ j → s y j = s' y j) → step H s τ = step H s' τ := by
      intro s s' τ hss
      have hv : ∀ y, visitSite s τ y = visitSite s' τ y := by
        intro y
        have hj : nextJump s y (τ.log.count y) = nextJump s' y (τ.log.count y) := by
          classical
          have key : ∀ f g : ℕ → Option (Option (Torus d N)), f = g →
              (if h : ∃ j, f j ≠ none then Nat.find h else 0)
                = if h : ∃ j, g j ≠ none then Nat.find h else 0 := fun f g e => by
            subst e
            rfl
          unfold nextJump
          convert key _ _ (funext fun j => hss y (τ.log.count y + j) (Nat.le_add_right _ _))
        have hv' : visitAt s y (τ.log.count y) (τ.bit y)
            = visitAt s' y (τ.log.count y) (τ.bit y) := by
          unfold visitAt oneLeft
          rw [hj, hss y _ le_rfl, hss y (τ.log.count y + nextJump s' y (τ.log.count y))
            (Nat.le_add_right _ _), hss y (τ.log.count y + nextJump s' y (τ.log.count y) + 1)
            (by omega)]
        simp only [visitSite, hv']
      unfold step treeStep queueStep rootStep
      simp only [hv]
    refine hstep _ _ _ fun y j hj => ?_
    have hj' : σ.log.count y ≤ j := hj
    have e3 := splice_moves_add (key H β n q.1).used (fun y => σ.log.count y) q y
      (j - σ.log.count y)
    rw [Nat.add_sub_cancel' hj'] at e3
    exact e3
  have hint2 := (hg.integrable_comp_of_integrable hint).congr hae
  calc ∫ ω, F (run H β (torusMoves ω) ω.1 (n + 1)) ∂μ
      = ∫ q, F (run H β (torusMoves (glue H β n q)) (glue H β n q).1 (n + 1)) ∂μ.prod μ := by
        have hm : Measure.map (glue H β n) (μ.prod μ) = μ := hg.map_eq
        have := integral_map (μ := μ.prod μ) hg.measurable.aemeasurable
          (f := fun ω => F (run H β (torusMoves ω) ω.1 (n + 1)))
          (by rw [hm]; exact hint.aestronglyMeasurable)
        rwa [hm] at this
    _ = _ := by
        rw [integral_congr_ae hae, integral_prod _ hint2]

/-! ## The law of a visit with new instructions -/

/-- The first move at `z` is independent of the later ones. -/
lemma integral_first_later (h : Laws d N lam α r p) (z : Torus d N)
    (W : Option (Option (Torus d N)) → MStacks (Torus d N) → ℝ)
    (hW : Integrable (fun ω : TorusEnv d N => W (torusMoves ω z 0)
      (fun y k => torusMoves ω y ((if y = z then 1 else 0) + k))) (torusLaw d N lam α r p)) :
    ∫ ω, W (torusMoves ω z 0) (fun y k => torusMoves ω y ((if y = z then 1 else 0) + k))
        ∂torusLaw d N lam α r p
      = ∫ ω, ∫ ω', W (torusMoves ω z 0) (torusMoves ω') ∂torusLaw d N lam α r p
          ∂torusLaw d N lam α r p := by
  have := h.law
  set c : Torus d N → ℕ := fun y => if y = z then 1 else 0 with hc
  have hg := mp_splice h ∅ c
  have e : (fun q : TorusEnv d N × TorusEnv d N =>
        W (torusMoves (splice ∅ c q) z 0) fun y k => torusMoves (splice ∅ c q) y (c y + k))
      = fun q => W (torusMoves q.1 z 0) (torusMoves q.2) := by
    funext q
    have h0 : 0 < c z := by simp [hc]
    rw [splice_moves_lt q h0]
    exact congrArg _ (funext₂ fun y k => splice_moves_add _ _ _ _ _)
  have hint := hg.integrable_comp_of_integrable hW
  change Integrable (fun q : TorusEnv d N × TorusEnv d N => W (torusMoves (splice ∅ c q) z 0)
    fun y k => torusMoves (splice ∅ c q) y (c y + k)) _ at hint
  rw [e] at hint
  rw [← integral_prod _ hint, ← e]
  have hm := hg.map_eq
  have := integral_map (μ := (torusLaw d N lam α r p).prod (torusLaw d N lam α r p))
    hg.measurable.aemeasurable
    (f := fun ω => W (torusMoves ω z 0) fun y k => torusMoves ω y (c y + k))
    (by rw [hm]; exact hW.aestronglyMeasurable)
  rwa [hm] at this

/-- What a visit shows: the bit left and the targets of the kept jumps. -/
def shown (v : ℕ × Bool × List (Option (Torus d N))) : Bool × List (Torus d N) :=
  (v.2.1, v.2.2.filterMap id)

lemma integrable_visit (h : Laws d N lam α r p) (z : Torus d N) (i : ℕ) (a : Bool)
    (F : Bool × List (Torus d N) → ℝ) :
    Integrable (fun ω : TorusEnv d N => F (shown (visitAt (torusMoves ω) z i a)))
      (torusLaw d N lam α r p) := by
  have := h.law
  have hcv := (countValued_visitAt (s := fun ω : TorusEnv d N => torusMoves ω)
    countValued_torusMoves z i a).comp shown
  have hfin : (Set.range fun ω : TorusEnv d N => shown (visitAt (torusMoves ω) z i a)).Finite := by
    have hl : ∀ v : ℕ × Bool × List (Option (Torus d N)), v.2.2.length ≤ 2 →
        shown v ∈ (Set.univ : Set Bool) ×ˢ {l : List (Torus d N) | l.length ≤ 2} :=
      fun v hv => ⟨trivial, (List.length_filterMap_le _ _).trans hv⟩
    refine (Set.finite_univ.prod (List.finite_length_le (Torus d N) 2)).subset ?_
    rintro _ ⟨ω, rfl⟩
    refine hl _ ?_
    unfold visitAt oneLeft
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> simp
    · simp only [↓reduceIte]
      split
      · simp
      · dsimp only
        split <;> simp
  obtain ⟨M, hM⟩ := (hfin.image fun x => |F x|).bddAbove
  exact integrable_cv hcv F fun ω => hM ⟨_, ⟨ω, rfl⟩, rfl⟩

/-- With one active particle. -/
lemma integral_one (h : Laws d N lam α r p) (z : Torus d N) (F : Bool × List (Torus d N) → ℝ) :
    ∫ ω, F (shown (visitAt (torusMoves ω) z 0 false)) ∂torusLaw d N lam α r p
      = sOf lam * F (true, []) + (1 - sOf lam) * ∑ y : Torus d N,
          torusStep α y * (p * F (false, [z + y]) + (1 - p) * F (false, [])) := by
  have e : (fun ω : TorusEnv d N => F (shown (visitAt (torusMoves ω) z 0 false)))
      = fun ω => (fun m : Option (Option (Torus d N)) =>
          F (m.elim (true, []) fun t => (false, t.toList))) (torusMoves ω z 0) := by
    funext ω
    change F (shown (oneLeft (torusMoves ω) z 0)) = _
    unfold oneLeft shown
    dsimp only
    rcases torusMoves ω z 0 with _ | (_ | t) <;> rfl
  rw [e, integral_first h z fun m => F (m.elim (true, []) fun t => (false, t.toList))]
  rfl

/-- With a sleeper which is woken. -/
lemma integral_two (h : Laws d N lam α r p)
    (hS : ∀ᵐ ω ∂torusLaw d N lam α r p, Sinks (torusMoves ω)) (z : Torus d N)
    (F : Bool × List (Torus d N) → ℝ) :
    let L : (Bool × List (Torus d N) → ℝ) → ℝ := fun F =>
      sOf lam * F (true, []) + (1 - sOf lam) * ∑ y : Torus d N,
        torusStep α y * (p * F (false, [z + y]) + (1 - p) * F (false, []))
    ∫ ω, F (shown (visitAt (torusMoves ω) z 0 true)) ∂torusLaw d N lam α r p
      = ∑ y : Torus d N, torusStep α y *
          (p * L (fun v => F (v.1, (z + y) :: v.2)) + (1 - p) * L F) := by
  intro L
  have := h.law
  set μ := torusLaw d N lam α r p with hμ
  set V := ∫ ω, F (shown (visitAt (torusMoves ω) z 0 true)) ∂μ with hV
  set c : Torus d N → ℕ := fun y => if y = z then 1 else 0 with hc
  set W : Option (Option (Torus d N)) → MStacks (Torus d N) → ℝ := fun m s =>
    m.elim (F (shown (visitAt s z 0 true))) fun t =>
      F ((shown (visitAt s z 0 false)).1, t.toList ++ (shown (visitAt s z 0 false)).2) with hW
  have hae : (fun ω : TorusEnv d N => F (shown (visitAt (torusMoves ω) z 0 true)))
      =ᵐ[μ] fun ω => W (torusMoves ω z 0) (fun y k => torusMoves ω y (c y + k)) := by
    filter_upwards [hS] with ω hω
    set s := torusMoves ω with hs
    set s' : MStacks (Torus d N) := fun y k => s y (c y + k) with hs'
    have hcz : ∀ k, s' z k = s z (k + 1) := fun k => by
      simp only [hs', hc, ↓reduceIte, add_comm]
    have hex : ∃ j, s z (0 + j) ≠ none := by
      obtain ⟨j, _, hj⟩ := hω z 0
      exact ⟨j, by rw [Nat.zero_add, hj]; simp⟩
    have hex' : ∃ j, s' z (0 + j) ≠ none := by
      obtain ⟨j, hj1, hj⟩ := hω z 1
      refine ⟨j - 1, ?_⟩
      rw [Nat.zero_add, hcz, Nat.sub_add_cancel hj1, hj]
      simp
    rcases hm : s z 0 with _ | t
    · have hn : nextJump s z 0 = nextJump s' z 0 + 1 := by
        classical
        unfold nextJump
        rw [dite_eq_left hex, dite_eq_left hex']
        have h1 : ∃ n, s z (0 + (n + 1)) ≠ none := by
          obtain ⟨n, hn⟩ := hex'
          exact ⟨n, by rwa [Nat.zero_add, ← hcz, ← Nat.zero_add n]⟩
        rw [Nat.find_comp_succ hex h1 (by simp [hm])]
        refine congrArg (· + 1) (Nat.find_congr' fun {n} => ?_)
        rw [Nat.zero_add, Nat.zero_add, hcz]
      change F (shown (visitAt s z 0 true)) = F (shown (visitAt s' z 0 true))
      refine congrArg F ?_
      unfold shown visitAt oneLeft
      simp only [↓reduceIte, hn, hcz, Nat.zero_add]
      split <;> rfl
    · have hn : nextJump s z 0 = 0 := by
        classical
        unfold nextJump
        rw [dite_eq_left hex, Nat.find_eq_zero]
        rw [Nat.add_zero, hm]
        simp
      have e : visitAt s z 0 true = (1 + (oneLeft s' z 0).1, (oneLeft s' z 0).2.1,
          t :: (oneLeft s' z 0).2.2) := by
        have e1 : oneLeft s' z 0 = oneLeft s z 1 := by
          unfold oneLeft
          rw [hcz]
        rw [e1]
        simp only [visitAt, ↓reduceIte, hn, Nat.add_zero, Nat.zero_add, hm]
      change F (shown (visitAt s z 0 true)) = F ((shown (oneLeft s' z 0)).1,
        t.toList ++ (shown (oneLeft s' z 0)).2)
      rw [e]
      cases t <;> rfl
  have hint : Integrable (fun ω => W (torusMoves ω z 0) (fun y k => torusMoves ω y (c y + k))) μ :=
    (integrable_visit h z 0 true F).congr hae
  have h1 : V = ∫ ω, ∫ ω', W (torusMoves ω z 0) (torusMoves ω') ∂μ ∂μ := by
    rw [hV, integral_congr_ae hae]
    exact integral_first_later h z W hint
  have hsome : ∀ t : Option (Torus d N), ∫ ω', W (some t) (torusMoves ω') ∂μ
      = L fun v => F (v.1, t.toList ++ v.2) := fun t =>
    integral_one h z fun v => F (v.1, t.toList ++ v.2)
  have h2 : V = sOf lam * V + (1 - sOf lam) * ∑ y : Torus d N, torusStep α y *
      (p * L (fun v => F (v.1, (z + y) :: v.2)) + (1 - p) * L F) := by
    conv_lhs => rw [h1]
    rw [integral_first h z fun m => ∫ ω', W m (torusMoves ω') ∂μ]
    simp only [hsome]
    rfl
  have h3 : (1 - sOf lam) ≠ 0 := (sub_pos.2 (Short.MarkLaws.sOf_lt_one h.lam0)).ne'
  refine mul_left_cancel₀ h3 ?_
  linear_combination h2

/-- **A visit with new instructions** is the visit of the tree: `emitSum` and then the targets. -/
lemma integral_fresh (h : Laws d N lam α r p)
    (hS : ∀ᵐ ω ∂torusLaw d N lam α r p, Sinks (torusMoves ω)) (z : Torus d N) (a : Bool)
    (F : Bool → List (Torus d N) → ℝ) :
    ∫ ω, F (shown (visitAt (torusMoves ω) z 0 a)).1 (shown (visitAt (torusMoves ω) z 0 a)).2
        ∂torusLaw d N lam α r p
      = emitSum (sOf lam) p a fun b k => listAvg (torusStep α) z k (F b) := by
  have e : ∀ (f : Torus d N → ℝ) (c : ℝ),
      ∑ y, torusStep α y * (p * f y + (1 - p) * c)
        = p * ∑ y, torusStep α y * f y + (1 - p) * c := by
    intro f c
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, h.P1, one_mul, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun y _ => by ring)
  cases a with
  | false =>
    rw [integral_one h z fun v => F v.1 v.2]
    simp [emitSum, Fin.sum_univ_three, bern, binw, listAvg, e]
    ring
  | true =>
    have h2 := integral_two h hS z fun v => F v.1 v.2
    simp only at h2
    rw [h2]
    simp only [e]
    have hsum : ∑ y, torusStep α y * (sOf lam * F true [z + y] + (1 - sOf lam) *
          (p * ∑ y', torusStep α y' * F false [z + y, z + y'] + (1 - p) * F false [z + y]))
        = sOf lam * ∑ y, torusStep α y * F true [z + y] + (1 - sOf lam) *
          (p * ∑ y, torusStep α y * ∑ y', torusStep α y' * F false [z + y, z + y']
            + (1 - p) * ∑ y, torusStep α y * F false [z + y]) := by
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (torusStep α _), ← Finset.mul_sum]
    rw [hsum]
    have l0 : ∀ f : List (Torus d N) → ℝ, listAvg (torusStep α) z 0 f = f [] := fun _ => rfl
    have l1 : ∀ f : List (Torus d N) → ℝ, listAvg (torusStep α) z 1 f
        = ∑ y, torusStep α y * f [z + y] := fun _ => rfl
    have l2 : ∀ f : List (Torus d N) → ℝ, listAvg (torusStep α) z 2 f
        = ∑ y, torusStep α y * ∑ y', torusStep α y' * f [z + y, z + y'] := fun _ => rfl
    have hem : emitSum (sOf lam) p true (fun b k => listAvg (torusStep α) z k (F b))
        = sOf lam * ((1 - p) * F true [] + p * ∑ y, torusStep α y * F true [z + y])
          + (1 - sOf lam) * ((1 - p) ^ 2 * F false []
            + 2 * p * (1 - p) * ∑ y, torusStep α y * F false [z + y]
            + p ^ 2 * ∑ y, torusStep α y * ∑ y', torusStep α y' * F false [z + y, z + y']) := by
      unfold emitSum
      rw [Fintype.sum_bool]
      simp only [Fin.sum_univ_three, bern, binw, Fin.val_zero, Fin.val_one, Fin.val_two,
        Bool.toNat_true, Bool.toNat_false, l0, l1, l2, ↓reduceIte, Bool.false_eq_true,
        Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub,
        show Nat.choose 1 0 = 1 from rfl, show Nat.choose 1 1 = 1 from rfl,
        show Nat.choose 1 2 = 0 from rfl, show Nat.choose 2 0 = 1 from rfl,
        show Nat.choose 2 1 = 2 from rfl, show Nat.choose 2 2 = 1 from rfl,
        RCLike.ofReal_real_eq_id, id_eq]
      push_cast
      ring
    rw [hem]
    ring

end Forest
end ArwLongrange
