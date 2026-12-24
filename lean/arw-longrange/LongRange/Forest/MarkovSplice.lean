/-
For `MarkovPiece`: two independent environments spliced at places given in advance have the law
of one environment, and the state of the forest process depends only on what it has read.
-/
import LongRange.StageBLink
import LongRange.Forest.MeasurablePiece
import LongRange.MarkLaws
import LongRange.Model.TorusLawPiece
import LongRange.Model.TorusDominatePiece

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest


/-! ## Splicing two independent families -/

/-- A splice coordinate by coordinate. -/
lemma map_pairwise {ι A : Type*} [MeasurableSpace A] (μ : ι → Measure A)
    [∀ i, IsProbabilityMeasure (μ i)] (f : ι → A × A → A) (hf : ∀ i, Measurable (f i))
    (h : ∀ i, ((μ i).prod (μ i)).map (f i) = μ i) :
    MeasurePreserving (fun q : (ι → A) × (ι → A) => fun i => f i (q.1 i, q.2 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  have hz : Measurable fun (q : (ι → A) × (ι → A)) i => (q.1 i, q.2 i) := by fun_prop
  have hp : Measurable fun (x : ι → A × A) i => f i (x i) := by fun_prop
  refine ⟨hp.comp hz, ?_⟩
  change Measure.map ((fun (x : ι → A × A) i => f i (x i)) ∘ fun (q : (ι → A) × (ι → A)) i => (q.1 i, q.2 i)) _ = _
  rw [← Measure.map_map hp hz, Short.MarkLaws.infinitePi_zip, Measure.infinitePi_map_pi _ hf]
  simp only [h]

/-- The first `c` entries of one sequence, then the other sequence from its start. -/
lemma map_splice_nat {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (c : ℕ) :
    MeasurePreserving
      (fun q : (ℕ → A) × (ℕ → A) => fun j => if j < c then q.1 j else q.2 (j - c))
      ((Measure.infinitePi fun _ => ν).prod (Measure.infinitePi fun _ => ν))
      (Measure.infinitePi fun _ => ν) := by
  have hm : Measurable fun (q : (ℕ → A) × (ℕ → A)) j =>
      if j < c then q.1 j else q.2 (j - c) := by
    refine Measurable.of_eval fun j => ?_
    split_ifs
    · exact (measurable_pi_apply j).comp measurable_fst
    · exact (measurable_pi_apply (j - c)).comp measurable_snd
  refine ⟨hm, Measure.eq_infinitePi _ fun t B hB => ?_⟩
  rw [Measure.map_apply hm (.pi t.countable_toSet fun i _ => hB i)]
  set t₁ := t.filter (· < c) with ht₁
  set t₂ := (t.filter fun j => ¬ j < c).image (· - c) with ht₂
  have e : (fun (q : (ℕ → A) × (ℕ → A)) j => if j < c then q.1 j else q.2 (j - c)) ⁻¹'
        (Set.pi t B) = (Set.pi t₁ B) ×ˢ (Set.pi t₂ fun j => B (j + c)) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, SetLike.mem_coe, ht₁, ht₂,
      Finset.mem_filter, Finset.mem_image]
    constructor
    · intro h
      refine ⟨fun j hj => by simpa [hj.2] using h j hj.1, ?_⟩
      rintro i ⟨j, ⟨hj, hjc⟩, rfl⟩
      rw [Nat.sub_add_cancel (not_lt.1 hjc)]
      simpa [hjc] using h j hj
    · rintro ⟨h, h'⟩ j hj
      split_ifs with hjc
      · exact h j ⟨hj, hjc⟩
      · have := h' (j - c) ⟨j, ⟨hj, hjc⟩, rfl⟩
        rwa [Nat.sub_add_cancel (not_lt.1 hjc)] at this
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => hB i,
    Measure.infinitePi_pi _ fun i _ => hB (i + c), ht₂, Finset.prod_image]
  · rw [← Finset.prod_filter_mul_prod_filter_not t (· < c)]
    refine congrArg _ (Finset.prod_congr rfl fun x hx => ?_)
    rw [Nat.sub_add_cancel (not_lt.1 (Finset.mem_filter.1 hx).2)]
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    have := ha.2
    have := hb.2
    change a - c = b - c at hab
    omega

/-- The pairs of two independent pairs, rearranged. -/
lemma mp_rearrange {A B A' B' : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace A'] [MeasurableSpace B'] (μa : Measure A) (μb : Measure B) (μa' : Measure A')
    (μb' : Measure B') [SFinite μa] [SFinite μb] [SFinite μa'] [SFinite μb'] :
    MeasurePreserving (fun q : (A × B) × (A' × B') => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μa.prod μb).prod (μa'.prod μb')) ((μa.prod μa').prod (μb.prod μb')) := by
  have h1 := measurePreserving_prodAssoc μa μb (μa'.prod μb')
  have h2 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μa' μb').symm
  have h3 := (MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μa')).prod (MeasurePreserving.id μb'))
  have h4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μa' μb μb')
  have h5 := (measurePreserving_prodAssoc μa μa' (μb.prod μb')).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-! ## The environment on the torus -/

variable {d N : ℕ} [NeZero N]

/-- The sleepers of `U` and the first `c y` instructions and marks at `y` from the first
environment, everything else from the second one. -/
def splice (U : Finset (Torus d N)) (c : Torus d N → ℕ) (q : TorusEnv d N × TorusEnv d N) :
    TorusEnv d N :=
  (fun z => if z ∈ U then q.1.1 z else q.2.1 z,
    fun y j => if j < c y then q.1.2.1 y j else q.2.2.1 y (j - c y),
    fun y j => if j < c y then q.1.2.2 y j else q.2.2.2 y (j - c y))

omit [NeZero N] in
lemma splice_moves_lt {U : Finset (Torus d N)} {c : Torus d N → ℕ}
    (q : TorusEnv d N × TorusEnv d N) {y : Torus d N} {j : ℕ} (h : j < c y) :
    torusMoves (splice U c q) y j = torusMoves q.1 y j := by
  simp only [torusMoves, thin, ofSteps, splice, ite_eq_left h]

omit [NeZero N] in
lemma splice_moves_add (U : Finset (Torus d N)) (c : Torus d N → ℕ)
    (q : TorusEnv d N × TorusEnv d N) (y : Torus d N) (k : ℕ) :
    torusMoves (splice U c q) y (c y + k) = torusMoves q.2 y k := by
  have h : ¬ c y + k < c y := by omega
  simp only [torusMoves, thin, ofSteps, splice, ite_eq_right h, Nat.add_sub_cancel_left]

/-- The facts on the laws which are used. -/
structure Laws (d N : ℕ) [NeZero N] (lam α r p : ℝ) : Prop where
  lam0 : 0 < lam
  r01 : r ∈ Set.Icc (0 : ℝ) 1
  p01 : p ∈ Set.Icc (0 : ℝ) 1
  step : IsProbabilityMeasure (torusStepLaw d N α)
  law : IsProbabilityMeasure (torusLaw d N lam α r p)
  P0 : ∀ x : Torus d N, 0 ≤ torusStep α x
  P1 : ∑ x : Torus d N, torusStep α x = 1

lemma laws_of_ok {lam α r p : ℝ} (h : ModelOK d N lam α r p) : Laws d N lam α r p := by
  obtain ⟨hd, hN, hlam, hα, hr, hp⟩ := h
  have hP := TorusLawPiece_holds d N lam α r p hd hN hlam hα hr ⟨hp.1, hp.2.le⟩
  have hw : ∀ x : Torus d N, 0 ≤ torusWeight α x := by
    intro x
    unfold torusWeight weight
    split
    · exact le_rfl
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have h0 : ∀ x : Torus d N, 0 ≤ torusStep α x := fun x =>
    mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun x _ => hw x)) (hw x)
  refine ⟨hlam, hr, ⟨hp.1, hp.2.le⟩, hP.1, hP.2, h0, ?_⟩
  have := hP.1
  have h1 : torusStepLaw d N α Set.univ = 1 := measure_univ
  rw [torusStepLaw, Measure.finsetSum_apply] at h1
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => h0 x, ENNReal.ofReal_eq_one] at h1
  exact h1

variable {lam α r p : ℝ}

lemma mp_splice (h : Laws d N lam α r p) (U : Finset (Torus d N)) (c : Torus d N → ℕ) :
    MeasurePreserving (splice U c) ((torusLaw d N lam α r p).prod (torusLaw d N lam α r p))
      (torusLaw d N lam α r p) := by
  have := h.step
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob h.r01.1 h.r01.2
  have : IsProbabilityMeasure (coin p) := Short.MarkLaws.coin_prob h.p01.1 h.p01.2
  have : IsProbabilityMeasure (sleepLaw (torusStepLaw d N α) lam) :=
    TorusDominate.sleepLaw_prob _ (.of_discrete) h.lam0
  have hU : MeasurePreserving (fun q : (Torus d N → Bool) × (Torus d N → Bool) =>
      fun z => if z ∈ U then q.1 z else q.2 z)
      ((Measure.infinitePi fun _ => coin r).prod (Measure.infinitePi fun _ => coin r))
      (Measure.infinitePi fun _ : Torus d N => coin r) := by
    refine map_pairwise (fun _ => coin r) (fun z a => if z ∈ U then a.1 else a.2)
      (fun z => ?_) fun z => ?_
    · split_ifs
      exacts [measurable_fst, measurable_snd]
    · by_cases hz : z ∈ U
      · simp only [ite_eq_left hz]
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      · simp only [ite_eq_right hz]
        rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hstack : ∀ (A : Type) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν],
      MeasurePreserving (fun q : (Torus d N → ℕ → A) × (Torus d N → ℕ → A) =>
          fun y j => if j < c y then q.1 y j else q.2 y (j - c y))
        ((Measure.infinitePi fun _ => Measure.infinitePi fun _ => ν).prod
          (Measure.infinitePi fun _ => Measure.infinitePi fun _ => ν))
        (Measure.infinitePi fun _ : Torus d N => Measure.infinitePi fun _ : ℕ => ν) := by
    intro A _ ν _
    exact map_pairwise (fun _ => Measure.infinitePi fun _ => ν)
      (fun y a j => if j < c y then a.1 j else a.2 (j - c y))
      (fun y => (map_splice_nat ν (c y)).measurable) fun y => (map_splice_nat ν (c y)).map_eq
  have hJ := hstack (TorusInstr d N) (sleepLaw (torusStepLaw d N α) lam)
  have hK := hstack Bool (coin p)
  unfold torusLaw keepLaw
  exact (hU.prod ((hJ.prod hK).comp (mp_rearrange _ _ _ _))).comp (mp_rearrange _ _ _ _)

/-! ## Reading only what the process has read -/

section Process

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The state with the bits of the unused sites taken from `a`. -/
def fill (σ : PState G) (a : G → Bool) : PState G :=
  { σ with bit := fun z => if z ∈ σ.used then σ.bit z else a z }

/-- The part of the state which has been read. -/
def erase (σ : PState G) : PState G := fill σ fun _ => false

omit [AddCommGroup G] [Fintype G] in
lemma fill_bit (σ : PState G) (a : G → Bool) {y : G} (h : y ∉ σ.used → a y = σ.bit y) :
    (fill σ a).bit y = σ.bit y := by
  change (if y ∈ σ.used then σ.bit y else a y) = σ.bit y
  split_ifs with hy
  exacts [rfl, h hy]

omit [DecidableEq G] [Fintype G] [AddCommGroup G] in
lemma visit_congr {s s' : MStacks G} (hs : Sinks s) (y : G) (i : ℕ) (a : Bool)
    (h : ∀ j, i ≤ j → j < i + (visitAt s y i a).1 → s' y j = s y j) :
    visitAt s' y i a = visitAt s y i a := by
  classical
  cases a with
  | false =>
    have h1 : 1 ≤ (visitAt s y i false).1 := by
      change 1 ≤ (oneLeft s y i).1
      unfold oneLeft
      split <;> exact le_rfl
    change oneLeft s' y i = oneLeft s y i
    unfold oneLeft
    rw [h i le_rfl (by omega)]
  | true =>
    have hex : ∃ j, s y (i + j) ≠ none := by
      obtain ⟨j, hij, hj⟩ := hs y i
      exact ⟨j - i, by rw [Nat.add_sub_cancel' hij, hj]; simp⟩
    have hn : nextJump s y i = Nat.find hex := by
      unfold nextJump
      rw [dite_eq_left hex]
    have hsp := Nat.find_spec hex
    rw [← hn] at hsp
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hsp
    have h1 : ∀ k, 1 ≤ (oneLeft s y k).1 := fun k => by
      unfold oneLeft
      split <;> exact le_rfl
    have hlen : (visitAt s y i true).1
        = nextJump s y i + 1 + (oneLeft s y (i + nextJump s y i + 1)).1 := by
      simp only [visitAt, ↓reduceIte, ht]
    have hb := h1 (i + nextJump s y i + 1)
    have hag : ∀ j, j ≤ nextJump s y i + 1 → s' y (i + j) = s y (i + j) := fun j hj =>
      h _ (by omega) (by omega)
    have hex' : ∃ j, s' y (i + j) ≠ none :=
      ⟨nextJump s y i, by rw [hag _ (by omega), ht]; simp⟩
    have hn' : nextJump s' y i = nextJump s y i := by
      unfold nextJump
      rw [dite_eq_left hex', ← nextJump, hn, Nat.find_eq_iff]
      refine ⟨by rw [← hn, hag _ (by omega), ht]; simp, fun j hj => ?_⟩
      rw [hag j (by omega)]
      exact Nat.find_min hex hj
    have e1 : s' y (i + nextJump s y i) = s y (i + nextJump s y i) := hag _ (by omega)
    have e2 : s' y (i + nextJump s y i + 1) = s y (i + nextJump s y i + 1) := by
      rw [add_assoc]
      exact hag _ le_rfl
    simp only [visitAt, oneLeft, ↓reduceIte, hn', e1, e2]

omit [AddCommGroup G] [Fintype G] in
/-- A visit, as an equality of states. -/
lemma visitSite_fill {s s' : MStacks G} (hs : Sinks s) (σ : PState G) (a : G → Bool) (y : G)
    (hb : y ∉ σ.used → a y = σ.bit y)
    (h : ∀ j, σ.log.count y ≤ j → j < (visitSite s σ y).1.log.count y → s' y j = s y j) :
    visitSite s' (fill σ a) y
      = (fill (visitSite s σ y).1 a, (visitSite s σ y).2.1, (visitSite s σ y).2.2) := by
  have hbit := fill_bit σ a hb
  have e : visitAt s' y (σ.log.count y) (σ.bit y) = visitAt s y (σ.log.count y) (σ.bit y) := by
    refine visit_congr hs y _ _ fun j hj hj' => h j hj ?_
    change j < (σ.log ++ List.replicate _ y).count y
    rwa [List.count_append, List.count_replicate_self]
  have e' : visitAt s' y ((fill σ a).log.count y) ((fill σ a).bit y)
      = visitAt s y (σ.log.count y) (σ.bit y) := by
    rw [hbit]
    exact e
  simp only [visitSite, e', Prod.mk.injEq, and_true]
  unfold fill
  refine congrArg (fun b => (⟨_, b, _, _, _, _, _⟩ : PState G)) (funext fun z => ?_)
  rcases eq_or_ne z y with rfl | hzy
  · simp
  · simp [hzy]

/-- One step depends only on what it reads. -/
lemma step_fill (H : ℕ) {s s' : MStacks G} (hs : Sinks s) (σ : PState G) (a : G → Bool)
    (hb : ∀ z ∈ (step H s σ).used, z ∉ σ.used → a z = σ.bit z)
    (h : ∀ y j, σ.log.count y ≤ j → j < (step H s σ).log.count y → s' y j = s y j) :
    step H s' (fill σ a) = fill (step H s σ) a := by
  have hc' : (fill σ a).cur = σ.cur := rfl
  have hq' : (fill σ a).queue = σ.queue := rfl
  have hw' : (fill σ a).waiting = σ.waiting := rfl
  have hu' : (fill σ a).used = σ.used := rfl
  have hd' : (fill σ a).done = σ.done := rfl
  rcases hc : σ.cur with _ | e
  swap
  · simp only [step, hc, hc'] at hb h ⊢
    unfold treeStep at hb h ⊢
    by_cases h1 : numBound H (Fintype.card G) ≤ e.next
    · simp only [ite_eq_left h1, hd']
      rfl
    by_cases h2 : ¬ Present e.tree e.next
    · simp only [ite_eq_right h1, ite_eq_left h2]
      rfl
    simp only [ite_eq_right h1, ite_eq_right h2] at hb h ⊢
    rcases hz : e.todo (e.next / 2) with _ | ⟨z, rest⟩
    · rfl
    simp only [hz] at hb h ⊢
    split_ifs at hb h ⊢ with hB
    · rfl
    rw [visitSite_fill hs σ a z (hb z (Finset.mem_insert_self _ _)) (h z)]
    rfl
  rcases hq : σ.queue with _ | ⟨y, q⟩
  swap
  · simp only [step, hc, hc', hq, hq'] at hb h ⊢
    unfold queueStep at hb h ⊢
    rw [visitSite_fill hs σ a y (hb y (Finset.mem_insert_self _ _)) (h y)]
    rfl
  rcases hw : σ.waiting with _ | ⟨x, w⟩
  · simp only [step, hc, hc', hq, hq', hw, hw']
  simp only [step, hc, hc', hq, hq', hw, hw', hu'] at hb h ⊢
  split_ifs at hb h ⊢ with hx
  · rfl
  unfold rootStep at hb h ⊢
  rw [visitSite_fill hs σ a x (hb x (Finset.mem_insert_self _ _)) (h x)]
  rfl

/-- The sites used and the numbers of instructions read only increase. -/
lemma step_mono (H : ℕ) (s : MStacks G) (σ : PState G) :
    σ.used ⊆ (step H s σ).used ∧ (∀ y, σ.log.count y ≤ (step H s σ).log.count y) ∧
      ∀ z ∉ (step H s σ).used, (step H s σ).bit z = σ.bit z := by
  have key : ∀ x : G, σ.used ⊆ (visitSite s σ x).1.used ∧
      (∀ y, σ.log.count y ≤ (visitSite s σ x).1.log.count y) ∧
      ∀ z ∉ (visitSite s σ x).1.used, (visitSite s σ x).1.bit z = σ.bit z := by
    intro x
    refine ⟨Finset.subset_insert _ _, fun y => ?_, fun z hz => ?_⟩
    · change _ ≤ (σ.log ++ _).count y
      rw [List.count_append]
      exact Nat.le_add_right _ _
    · exact Function.update_of_ne (fun h => hz (by rw [h]; exact Finset.mem_insert_self _ _)) _ _
  have same : σ.used ⊆ σ.used ∧ (∀ y, σ.log.count y ≤ σ.log.count y) ∧
      ∀ z ∉ σ.used, σ.bit z = σ.bit z :=
    ⟨subset_rfl, fun _ => le_rfl, fun _ _ => rfl⟩
  unfold step
  split
  · rename_i e _
    unfold treeStep
    split_ifs
    · exact same
    · split
      · exact same
      split_ifs
      · exact same
      · exact key _
    · exact same
  split
  · exact key _
  split
  · exact same
  split_ifs
  · exact same
  · exact key _

/-- The state after `n` steps from the sleepers `a`. -/
noncomputable def run (H : ℕ) (β : G → ℕ) (s : MStacks G) (a : G → Bool) (n : ℕ) : PState G :=
  (step H s)^[n] (start a β)

lemma run_succ (H : ℕ) (β : G → ℕ) (s : MStacks G) (a : G → Bool) (n : ℕ) :
    run H β s a (n + 1) = step H s (run H β s a n) :=
  Function.iterate_succ_apply' _ _ _

lemma run_bit (H : ℕ) (β : G → ℕ) (s : MStacks G) (a : G → Bool) (n : ℕ) :
    ∀ z ∉ (run H β s a n).used, (run H β s a n).bit z = a z := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro z hz
    rw [run_succ] at hz ⊢
    have h := step_mono H s (run H β s a n)
    rw [h.2.2 z hz]
    exact ih z fun hc => hz (h.1 hc)

/-- Two environments which agree on what was read give the same state. -/
lemma run_agree (H : ℕ) (β : G → ℕ) {s s' : MStacks G} (hs : Sinks s) (a a' : G → Bool)
    (n : ℕ) (ha : ∀ z ∈ (run H β s a n).used, a' z = a z)
    (h : ∀ y j, j < (run H β s a n).log.count y → s' y j = s y j) :
    run H β s' a' n = fill (run H β s a n) a' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ] at ha h
    rw [run_succ, run_succ]
    have hm := step_mono H s (run H β s a n)
    rw [ih (fun z hz => ha z (hm.1 hz)) fun y j hj => h y j (hj.trans_le (hm.2.1 y))]
    refine step_fill H hs _ a' (fun z hz hz' => ?_) fun y j _ hj => h y j hj
    rw [ha z hz, run_bit H β s a n z hz']

end Process

lemma integrable_cv {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → X} (hf : CountValued f) (g : X → ℝ) {M : ℝ} (h : ∀ ω, |g (f ω)| ≤ M) :
    Integrable (fun ω => g (f ω)) μ := by
  have hm : Measurable fun ω => g (f ω) := fun t _ => hf.measurableSet fun x => g x ∈ t
  exact .of_bound hm.aestronglyMeasurable M (ae_of_all _ h)

/-! ## The first move at a site -/

/-- The mean over the first move at a site. -/
lemma integral_first (h : Laws d N lam α r p) (z : Torus d N) (f : Option (Option (Torus d N)) → ℝ) :
    ∫ ω, f (torusMoves ω z 0) ∂torusLaw d N lam α r p
      = sOf lam * f none + (1 - sOf lam) * ∑ y : Torus d N,
          torusStep α y * (p * f (some (some (z + y))) + (1 - p) * f (some none)) := by
  have := h.step
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob h.r01.1 h.r01.2
  have : IsProbabilityMeasure (coin p) := Short.MarkLaws.coin_prob h.p01.1 h.p01.2
  have : IsProbabilityMeasure (sleepLaw (torusStepLaw d N α) lam) :=
    TorusDominate.sleepLaw_prob _ (.of_discrete) h.lam0
  set g : TorusInstr d N × Bool → ℝ := fun q =>
    f (if q.2 then q.1.map fun y => some (z + y) else
      (q.1.map fun y => some (z + y)).map fun _ => none) with hg
  have hmp : MeasurePreserving (fun ω : TorusEnv d N => (ω.2.1 z 0, ω.2.2 z 0))
      (torusLaw d N lam α r p)
      ((sleepLaw (torusStepLaw d N α) lam).prod (coin p)) := by
    have h1 : ∀ (A : Type) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν],
        MeasurePreserving (fun x : Torus d N → ℕ → A => x z 0)
          (Measure.infinitePi fun _ => Measure.infinitePi fun _ => ν) ν := fun A _ ν _ =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0).comp
        (measurePreserving_eval_infinitePi (fun _ : Torus d N => Measure.infinitePi fun _ => ν) z)
    unfold torusLaw keepLaw
    exact ((h1 _ (sleepLaw (torusStepLaw d N α) lam)).prod (h1 _ (coin p))).comp
      measurePreserving_snd
  have e : (fun ω : TorusEnv d N => f (torusMoves ω z 0))
      = fun ω => g (ω.2.1 z 0, ω.2.2 z 0) := rfl
  rw [e, ← integral_map hmp.measurable.aemeasurable (f := g)
    (Measurable.of_discrete).aestronglyMeasurable, hmp.map_eq,
    integral_prod _ Integrable.of_finite]
  have hc : ∀ t : TorusInstr d N, ∫ b, g (t, b) ∂coin p = p * g (t, true) + (1 - p) * g (t, false) := by
    intro t
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hb : ∀ b, (coin p).real {b} = if b then p else 1 - p := by
      intro b
      have hp1 : 0 ≤ 1 - p := sub_nonneg.2 h.p01.2
      cases b <;> simp [coin, Measure.real, h.p01.1, hp1]
    simp only [hb, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
  simp only [hc]
  have hsm : Measurable (some : Torus d N → Option (Torus d N)) := .of_discrete
  rw [integral_fintype Integrable.of_finite, Fintype.sum_option]
  have h0 := Short.MarkLaws.sOf_nonneg h.lam0
  have h1 := Short.MarkLaws.sOf_lt_one h.lam0
  have hn : (sleepLaw (torusStepLaw d N α) lam).real {none} = sOf lam := by
    rw [Measure.real, TorusDominate.sleepLaw_none _ hsm, ENNReal.toReal_ofReal h0]
  have hs : ∀ y : Torus d N, (sleepLaw (torusStepLaw d N α) lam).real {some y}
      = (1 - sOf lam) * torusStep α y := by
    intro y
    have hy : torusStepLaw d N α {y} = ENNReal.ofReal (torusStep α y) := by
      rw [torusStepLaw, Measure.finsetSum_apply, Finset.sum_eq_single y]
      · simp
      · intro x _ hx
        simp [hx]
      · simp
    rw [Measure.real, TorusDominate.sleepLaw_some _ hsm, hy, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (h.P0 y), ENNReal.toReal_ofReal (by unfold uOf; linarith)]
    rfl
  simp only [hn, hs, smul_eq_mul]
  congr 1
  · have : g (none, true) = f none ∧ g (none, false) = f none := ⟨rfl, rfl⟩
    rw [this.1, this.2]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : g (some y, true) = f (some (some (z + y))) ∧ g (some y, false) = f (some none) :=
      ⟨rfl, rfl⟩
    rw [this.1, this.2]
    ring

end Forest
end ArwLongrange
