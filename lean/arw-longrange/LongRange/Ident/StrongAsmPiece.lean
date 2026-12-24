/-
**The torus model and the tree for one seed** (`StrongAsmPiece` of `StageBStrong`, line 294).

For a lookback `H` the first tree of the forest is the only one without obstacles, so by
`MarkovPiece` the mean number of its vertices of depth at most `H`, or of its new ones, is the sum
over these depths in the tree with the full history. Once `H` exceeds the number of kept jumps the
first tree is the whole process. Then `H` tends to infinity under the integral.
-/
import LongRange.Forest.MarkovSplice
import LongRange.Ident.VisitCountBound
import LongRange.Tree.Heap

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace Forest

open StageB TreeVisits

section Finite

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## The first tree -/

private lemma trees_ne_nil_step (H : ℕ) (s : MStacks G) (σ : PState G) (h : allTrees σ ≠ []) :
    allTrees (step H s σ) ≠ [] := by
  unfold step
  rcases hc : σ.cur with _ | e
  swap
  · change allTrees (treeStep H s σ e) ≠ []
    unfold treeStep
    repeat' split
    all_goals simp [allTrees]
  have hd : σ.done ≠ [] := by simpa [allTrees, hc] using h
  dsimp only
  rcases hq : σ.queue with _ | ⟨y, q⟩
  swap
  · change σ.done ++ σ.cur.toList ≠ []
    simp [hc, hd]
  rcases hw : σ.waiting with _ | ⟨x, w⟩
  · exact h
  dsimp only
  split_ifs
  · simp [allTrees, hd]
  · simp [allTrees, rootStep]

variable (H : ℕ) (s : MStacks G) (a : G → Bool) (n : ℕ)

private lemma start_or_trees :
    (step H s)^[n] (start a (Pi.single 0 1)) = start a (Pi.single 0 1) ∨
      allTrees ((step H s)^[n] (start a (Pi.single 0 1))) ≠ [] := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    swap
    · exact .inr (trees_ne_nil_step H s _ h)
    rw [h]
    refine .inr ?_
    have h0 : (0 : G) ∈ (start a (Pi.single 0 1)).waiting :=
      List.mem_flatMap.2 ⟨0, Finset.mem_toList.2 (Finset.mem_univ _), by simp⟩
    rcases hw : (start a (Pi.single 0 1)).waiting with _ | ⟨x, w⟩
    · rw [hw] at h0
      exact absurd h0 List.not_mem_nil
    have e1 : step H s (start a (Pi.single 0 1)) = rootStep s (start a (Pi.single 0 1)) x w := by
      have hc : (start a (Pi.single (0 : G) 1)).cur = none := rfl
      have hq : (start a (Pi.single (0 : G) 1)).queue = [] := rfl
      have hu : x ∉ (start a (Pi.single (0 : G) 1)).used := Finset.notMem_empty x
      simp only [step, hc, hq, hw, ite_eq_right hu]
    rw [e1]
    simp [allTrees, rootStep]

/-- At the end there is a first tree, and it is the only one without obstacles. -/
private lemma first_tree (hGood : LinkGoodPiece)
    (hd : Done ((step H s)^[n] (start a (Pi.single 0 1)))) :
    ∃ (e : Epoch G) (l : List (Epoch G)),
      ((step H s)^[n] (start a (Pi.single 0 1))).done = e :: l ∧
        allTrees ((step H s)^[n] (start a (Pi.single 0 1))) = e :: l ∧
        e.seen = ∅ ∧ ∀ e' ∈ l, e'.seen ≠ ∅ := by
  set σ := (step H s)^[n] (start a (Pi.single 0 1)) with hσ
  have hcur : σ.cur = none := Option.isNone_iff_eq_none.1 hd.1
  have hall : allTrees σ = σ.done := by simp [allTrees, hcur]
  have hne : allTrees σ ≠ [] := by
    rcases start_or_trees H s a n with h | h
    swap
    · exact h
    have h0 : (0 : G) ∈ σ.waiting := by
      rw [hσ, h]
      exact List.mem_flatMap.2 ⟨0, Finset.mem_toList.2 (Finset.mem_univ _), by simp⟩
    rw [hd.2.2] at h0
    exact absurd h0 List.not_mem_nil
  have hg : GoodState H σ := hGood G H s a _ n
  rcases hl : allTrees σ with _ | ⟨e, l⟩
  · exact absurd hl hne
  refine ⟨e, l, hall ▸ hl, rfl, ?_, fun e' he' => ?_⟩
  · have := (hg.2.1 [] l e hl).2
    simpa [sitesOf] using this
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he'
    have h1 := (hg.2.1 (e :: l₁) l₂ e' hl).2
    have h2 : 2 ≤ e.next := (hg.2.2.1 e (by rw [hl]; exact List.mem_cons_self)).1
    have h3 : e.root ∈ sitesOf (e :: l₁) := by
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨1, ?_, by rw [posOf_one, add_zero]⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, present_one _⟩
    rw [h1]
    exact Finset.Nonempty.ne_empty ⟨_, Finset.mem_image_of_mem _ h3⟩

end Finite

/-! ## The torus -/

variable {d N : ℕ} [NeZero N]

private lemma proc_eq_iterate (H : ℕ) (β : Torus d N → ℕ) (ω : TorusEnv d N) :
    ∃ n, proc H β ω = (step H (torusMoves ω))^[n] (start ω.1 β) := by
  classical
  unfold proc final
  split_ifs
  exacts [⟨_, rfl⟩, ⟨0, rfl⟩]

theorem StrongAsmPiece_holds : StrongAsmPiece := by
  intro _ hModel hLink hMarkov hMeas hGood hNew hDepth hFirst hKeep d hd lam hlam α hα N _ _ hN
    r hr p hp
  have hp1 : p < 1 := lt_of_le_of_lt hp.2 (by norm_num)
  have hok : ModelOK d N lam α r p := ⟨hd, hN, hlam, hα.1, hr, hp.1, hp1⟩
  have h := laws_of_ok hok
  have := h.law
  set μ := torusLaw d N lam α r p with hμ
  set β : Torus d N → ℕ := Pi.single 0 1 with hβ
  set P := torusStep (d := d) (N := N) α with hP
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Short.MarkLaws.sOf_nonneg h.lam0, (Short.MarkLaws.sOf_lt_one h.lam0).le⟩
  obtain ⟨hD0, hD1, hD2⟩ := hDepth (Torus d N) P (sOf lam) r p h.P1
  have hnn := hD2 h.P0 hs hr ⟨hp.1, hp1.le⟩
  -- the first tree, and the mean of a count of its vertices
  set C : ((ℕ → TCell (Torus d N)) → ℝ) → ℕ → TorusEnv d N → ℝ := fun f H ω =>
    ((proc H β ω).done.map fun e => if e.seen = ∅ then f e.tree else 0).sum with hC
  have hfirst : ∀ (H : ℕ) (ω : TorusEnv d N), Done (proc H β ω) →
      ∃ (e : Epoch (Torus d N)) (l : List (Epoch (Torus d N))),
        (proc H β ω).done = e :: l ∧ allTrees (proc H β ω) = e :: l ∧
          e.seen = ∅ ∧ ∀ e' ∈ l, e'.seen ≠ ∅ := by
    intro H ω hdone
    obtain ⟨n, hn⟩ := proc_eq_iterate H β ω
    rw [hn] at hdone ⊢
    exact first_tree H _ _ n hGood hdone
  have only : ∀ (l : List (Epoch (Torus d N))) (v : Epoch (Torus d N) → ℝ),
      (∀ e ∈ l, e.seen ≠ ∅) → (l.map fun e => if e.seen = ∅ then v e else 0).sum = 0 := by
    intro l v hl
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact ite_eq_right (hl e he)
  have hCfirst : ∀ f H ω e l, (proc H β ω).done = e :: l → e.seen = ∅ →
      (∀ e' ∈ l, e'.seen ≠ ∅) → C f H ω = f e.tree := by
    intro f H ω e l h1 h2 h3
    simp only [hC, h1, List.map_cons, List.sum_cons, ite_eq_left h2, only l (fun e => f e.tree) h3,
      add_zero]
  have hmean : ∀ H : ℕ, 1 ≤ H → ∀ (f : (ℕ → TCell (Torus d N)) → ℝ) (M : ℝ),
      treeMean P (sOf lam) r p H ∅ (fun _ _ _ => 0) f = M → ∫ ω, C f H ω ∂μ = M := by
    intro H hH f M hM
    set g : Finset (Torus d N) → (ℕ → TCell (Torus d N)) → ℝ :=
      fun E T => if E = ∅ then f T else 0 with hg
    have key := hMarkov d N lam α r p hok H hH β g (fun _ _ _ _ => 0)
    have hL : ∀ ω : TorusEnv d N, ((proc H β ω).done.map fun e => g e.seen e.tree
        + (e.blocked.map fun _ => (0 : ℝ)).sum).sum = C f H ω := by
      intro ω
      simp only [List.map_const', List.sum_replicate, smul_zero, add_zero, hg, hC]
    have hR : ∀ᵐ ω ∂μ, ((proc H β ω).done.map fun e =>
        treeMean P (sOf lam) r p H e.seen (fun _ _ _ => 0) (g e.seen)).sum = M := by
      filter_upwards [hLink d N lam α r p hok H hH β] with ω hω
      obtain ⟨e, l, h1, -, h2, h3⟩ := hfirst H ω hω.1
      have hv : ∀ e' : Epoch (Torus d N),
          treeMean P (sOf lam) r p H e'.seen (fun _ _ _ => 0) (g e'.seen)
            = if e'.seen = ∅ then M else 0 := by
        intro e'
        split_ifs with he
        · have : g e'.seen = f := funext fun T => ite_eq_left he
          rw [this, he, hM]
        · have : g e'.seen = fun _ => 0 := funext fun T => ite_eq_right he
          rw [this, hD0]
      simp only [hv, h1, List.map_cons, List.sum_cons, ite_eq_left h2, only l (fun _ => M) h3,
        add_zero]
    simp only [hL] at key
    rw [key, integral_congr_ae hR, integral_const, probReal_univ, one_smul]
  -- the sites reached
  set V : Torus d N → Set (TorusEnv d N) := fun v =>
    {ω | v ∈ visitedSites (fun _ => 1) (torusMoves ω) (initConf β ω.1)} with hV
  have hVm : ∀ v, MeasurableSet (V v) := by
    intro v
    refine ((hModel.1 (Torus d N) (TorusEnv d N) (fun ω => torusMoves ω)
      (fun ω => initConf β ω.1) (fun x j m => ?_) (fun x o => ?_) (fun _ => 1)).1 v).2
    · exact (countValued_torusMoves x j).measurableSet (· = m)
    · exact measurable_fst (MeasurableSet.of_discrete (s := {a | initConf β a x = o}))
  set U : TorusEnv d N → ℝ := fun ω => ∑ v, (V v).indicator (fun _ => (1 : ℝ)) ω with hU
  have hUint : ∫ ω, U ω ∂μ = reachMean d N lam α r p β := by
    simp only [hU]
    rw [integral_finsetSum _ fun v _ => (integrable_const (1 : ℝ)).indicator (hVm v)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_indicator_const (1 : ℝ) (hVm v), smul_eq_mul, mul_one]
    unfold StageB.reachProb
    simp only [Finset.mem_singleton, forall_eq]
    rfl
  -- what holds almost surely
  set fV : ℕ → (ℕ → TCell (Torus d N)) → ℝ := fun H T =>
    (((Finset.range (2 ^ (H + 1))).filter (Present T)).card : ℝ) with hfV
  set fW : ℕ → (ℕ → TCell (Torus d N)) → ℝ := fun H T =>
    (((Finset.range (2 ^ (H + 1))).filter
      fun i => Present T i ∧ (T i).new = true).card : ℝ) with hfW
  have hae : ∀ᵐ ω ∂μ, ∀ H, 1 ≤ H →
      (0 ≤ C (fV H) H ω ∧ C (fV H) H ω ≤ 1 + (torusKept β ω : ℝ)) ∧
      (0 ≤ C (fW H) H ω ∧ C (fW H) H ω ≤ Fintype.card (Torus d N)) ∧
      (torusKept β ω ≤ H → C (fV H) H ω = 1 + (torusKept β ω : ℝ) ∧ C (fW H) H ω = U ω) := by
    refine ae_all_iff.2 fun H => ?_
    by_cases hH : 1 ≤ H
    swap
    · exact ae_of_all _ fun _ h => absurd h hH
    filter_upwards [hLink d N lam α r p hok H hH β] with ω hω _
    obtain ⟨hdone, hodo, hvis⟩ := hω
    obtain ⟨e, l, h1, hall, h2, h3⟩ := hfirst H ω hdone
    obtain ⟨n, hn⟩ := proc_eq_iterate H β ω
    set σ := proc H β ω with hσ
    have hg : GoodState H σ := hn ▸ hGood _ H _ _ _ n
    have hk : keptOf (torusMoves ω) σ.log = torusKept β ω := by
      rw [keptOf_eq_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hodo x, ENat.toNat_natCast]
    have hF := hFirst (Torus d N) H (torusMoves ω) ω.1 hH n e l
    dsimp only at hF
    rw [← hβ, ← hn, hk] at hF
    obtain ⟨hF1, hF2⟩ := hF hall
    have hnext : 2 ^ (H + 1) ≤ e.next := by
      rw [hg.2.2.2.1 e (by rw [h1]; exact List.mem_cons_self)]
      exact Nat.pow_le_pow_right two_pos
        ((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (Nat.le_add_right _ _))
    have hsubV : (Finset.range (2 ^ (H + 1))).filter (Present e.tree) ⊆ presentNow e :=
      Finset.filter_subset_filter _ (Finset.range_mono hnext)
    have hsubW : (Finset.range (2 ^ (H + 1))).filter
        (fun i => Present e.tree i ∧ (e.tree i).new = true) ⊆ newV e.next e.tree :=
      Finset.filter_subset_filter _ (Finset.range_mono hnext)
    have hused : (σ.used.card : ℝ)
        = ((e :: l).map fun e => ((newV e.next e.tree).card : ℝ)).sum := by
      have := (hNew (Torus d N) H σ hg).2.1 fun _ => 1
      simpa [hall] using this
    have hUu : U ω = (σ.used.card : ℝ) := by
      classical
      have : ∀ v, (V v).indicator (fun _ => (1 : ℝ)) ω = if v ∈ σ.used then 1 else 0 := by
        intro v
        have hm : ω ∈ V v ↔ v ∈ σ.used := by
          change v ∈ visitedSites _ _ _ ↔ _
          rw [hvis, Finset.mem_coe]
        rw [Set.indicator_apply]
        simp only [hm]
      simp only [hU, this, Finset.sum_boole, Finset.filter_univ_mem]
    rw [hCfirst _ H ω e l h1 h2 h3, hCfirst _ H ω e l h1 h2 h3]
    refine ⟨⟨Nat.cast_nonneg _, ?_⟩, ⟨Nat.cast_nonneg _, ?_⟩, fun hle => ?_⟩
    · simp only [hfV]
      exact_mod_cast (Finset.card_le_card hsubV).trans hF1
    · have hle : ((newV e.next e.tree).card : ℝ) ≤ (σ.used.card : ℝ) := by
        rw [hused, List.map_cons, List.sum_cons]
        refine le_add_of_nonneg_right (List.sum_nonneg fun x hx => ?_)
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
        exact Nat.cast_nonneg _
      refine le_trans ?_ (hle.trans (by exact_mod_cast Finset.card_le_univ σ.used))
      simp only [hfW]
      exact_mod_cast Finset.card_le_card hsubW
    obtain ⟨hl, -, -, htodo, hlow⟩ := hF2 hle
    have htodo0 : curTodo σ = [] := by
      simp [curTodo, Option.isNone_iff_eq_none.1 hdone.1]
    rw [htodo0, List.length_nil, add_zero] at htodo
    have hlt : ∀ i ∈ presentNow e, i < 2 ^ (H + 1) := fun i hi =>
      (hlow i hi).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    constructor
    · have : (Finset.range (2 ^ (H + 1))).filter (Present e.tree) = presentNow e :=
        hsubV.antisymm fun i hi => Finset.mem_filter.2
          ⟨Finset.mem_range.2 (hlt i hi), (Finset.mem_filter.1 hi).2⟩
      simp only [hfV, this, htodo]
      push_cast
      rfl
    · have : (Finset.range (2 ^ (H + 1))).filter
          (fun i => Present e.tree i ∧ (e.tree i).new = true) = newV e.next e.tree := by
        refine hsubW.antisymm fun i hi => ?_
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2
          (hlt i (Finset.mem_filter.2 ⟨hi1, hi2.1⟩)), hi2⟩
      rw [hUu, hused, hl]
      simp only [hfW, this, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  -- the limit in `H`
  have hkeep := hKeep d N lam α r p hok β
  have hmeas : ∀ (f : (ℕ → TCell (Torus d N)) → ℝ) H, 1 ≤ H →
      AEStronglyMeasurable (C f H) μ := fun f H hH =>
    hMeas d N lam α r p hok H hH β fun σ =>
      (σ.done.map fun e => if e.seen = ∅ then f e.tree else 0).sum
  have lim : ∀ (f : ℕ → (ℕ → TCell (Torus d N)) → ℝ) (S : ℕ → ℝ) (lim bound : TorusEnv d N → ℝ),
      Integrable bound μ → (∀ n, ∫ ω, C (f (n + 1)) (n + 1) ω ∂μ = S (n + 2)) →
      (∀ᵐ ω ∂μ, ∀ n, ‖C (f (n + 1)) (n + 1) ω‖ ≤ bound ω) →
      (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, C (f (n + 1)) (n + 1) ω = lim ω) →
      Tendsto S atTop (𝓝 (∫ ω, lim ω ∂μ)) := by
    intro f S F bound hb hS hle hev
    refine (tendsto_add_atTop_iff_nat 2).1 (Tendsto.congr hS ?_)
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => hmeas _ _ (Nat.le_add_left 1 n)) hb (fun n => hle.mono fun ω hω => hω n) ?_
    filter_upwards [hev] with ω hω
    exact tendsto_nhds_of_eventually_eq hω
  have big : ∀ ω : TorusEnv d N, ∀ᶠ n in atTop, torusKept β ω ≤ n + 1 := fun ω =>
    (eventually_ge_atTop (torusKept β ω)).mono fun n hn => hn.trans n.le_succ
  have hV1 : Tendsto (fun k => ∑ m ∈ Finset.range k, depthMean P (sOf lam) r p m m) atTop
      (𝓝 (∫ ω, (1 + (torusKept β ω : ℝ)) ∂μ)) := by
    refine lim fV _ _ _ ((integrable_const 1).add hkeep.2.1) (fun n => ?_) ?_ ?_
    · exact hmean (n + 1) (Nat.le_add_left 1 n) _ _ (hD1 _ (Nat.le_add_left 1 n)).1
    · filter_upwards [hae] with ω hω n
      have := (hω (n + 1) (Nat.le_add_left 1 n)).1
      rw [Real.norm_of_nonneg this.1]
      exact this.2
    · filter_upwards [hae] with ω hω
      exact (big ω).mono fun n hn => ((hω (n + 1) (Nat.le_add_left 1 n)).2.2 hn).1
  have hW1 : Tendsto (fun k => ∑ m ∈ Finset.range k, newDepthMean P (sOf lam) r p m m) atTop
      (𝓝 (∫ ω, U ω ∂μ)) := by
    refine lim fW _ _ _ (integrable_const (Fintype.card (Torus d N) : ℝ)) (fun n => ?_) ?_ ?_
    · exact hmean (n + 1) (Nat.le_add_left 1 n) _ _ (hD1 _ (Nat.le_add_left 1 n)).2
    · filter_upwards [hae] with ω hω n
      have := (hω (n + 1) (Nat.le_add_left 1 n)).2.1
      rw [Real.norm_of_nonneg this.1]
      exact this.2
    · filter_upwards [hae] with ω hω
      exact (big ω).mono fun n hn => ((hω (n + 1) (Nat.le_add_left 1 n)).2.2 hn).2
  rw [hUint] at hW1
  rw [integral_add (integrable_const 1) hkeep.2.1, integral_const, probReal_univ, one_smul,
    hkeep.2.2] at hV1
  exact ⟨(hasSum_iff_tendsto_nat_of_nonneg (fun m => (hnn m).2) _).2 hW1,
    (hasSum_iff_tendsto_nat_of_nonneg (fun m => (hnn m).1) _).2 hV1⟩

end Forest
end ArwLongrange
