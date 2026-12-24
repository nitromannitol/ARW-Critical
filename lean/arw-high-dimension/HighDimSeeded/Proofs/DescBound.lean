/-
The conditional descendant bound: whatever happened up to the generation of a vertex `c`, the mean
number of live descendants of `c` at a later generation grows at most like the Perron eigenvalue.

The sum of the eigenvector over the states of the descendants of `c` at one generation is multiplied
in mean by the eigenvalue at the next one, also on an event of the past.
-/
import HighDimSeeded.UpperTrials
import HighDimSeeded.Proofs.StateTreeAsm
import HighDimSeeded.Proofs.Count

set_option autoImplicit false

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace DescBound

open VStep StateTree
open scoped Classical

variable {d h : ℕ}

/-! ## The width of a state counts the descendants -/

section Width

variable (seed : Bool) (ω : Marks d)

/-- `1` if the vertex `u` exists, else `0`. -/
noncomputable def ind (h : ℕ) (u : ℕ) : ℝ := if Alive seed h ω u then 1 else 0

lemma ind_of_not {u : ℕ} (hu : ¬ Alive seed h ω u) : ind seed ω h u = 0 := ite_eq_right hu

lemma alive_of_sub (v i : ℕ) (ha : Alive seed h ω (sub v i)) : Alive seed h ω v :=
  Index.alive_of_sub v i ha

/-- The kid flags of the pattern at `j` count the children of the vertex `j` of the subtree. -/
lemma kids_vraw (v j : ℕ) (hj : j < 2 ^ h - 1) :
    (vraw h seed h ω v j).elim (0 : ℝ) (fun n => ((n.kid 0).toNat : ℝ) + (n.kid 1).toNat)
      = ind seed ω h (2 * sub v j + 1) + ind seed ω h (2 * sub v j + 2) := by
  by_cases ha : Alive seed h ω (sub v j)
  · have : ∃ st, vraw h seed h ω v j = some (st, bits seed h ω (sub v j)) := by
      by_cases hj0 : j = 0
      · subst hj0
        rw [VStep.sub_zero] at ha ⊢
        exact ⟨_, vraw_root seed h ω h v hj ha⟩
      · exact ⟨_, vraw_of_pos seed h ω h v j hj0 hj ha⟩
    obtain ⟨st, hst⟩ := this
    have hb : ∀ P : Prop, [Decidable P] → ((decide P).toNat : ℝ) = if P then 1 else 0 := by
      intro P _
      by_cases hP : P <;> simp [hP]
    rw [hst]
    simp only [Option.elim_some, Node.kid, bits, ind]
    simp [hb]
  · have h0 : ∀ c < 2, ¬ Alive seed h ω (2 * sub v j + 1 + c) := by
      intro c _ hac
      have := alive_parent seed h ω (2 * sub v j + 1 + c) (by omega) hac
      have e : parent (2 * sub v j + 1 + c) = sub v j := by unfold parent; omega
      exact ha (e ▸ this)
    rw [vraw_of_not seed h ω h v j (fun hh => ha hh.2), ind_of_not seed ω (h0 0 two_pos),
      ind_of_not seed ω (h0 1 one_lt_two)]
    simp

/-- The width of the state of `v` counts its descendants `h` generations below. -/
lemma width_vstate (hh : 1 ≤ h) (v : ℕ) :
    (vstate seed h ω v).elim 0 stateWidth = ∑ i ∈ genSet h, ind seed ω h (sub v i) := by
  by_cases ha : Alive seed h ω v
  swap
  · have h0 : vstate seed h ω v = none := by
      unfold vstate
      exact ite_eq_right ha
    rw [h0, Finset.sum_eq_zero fun i _ => ind_of_not seed ω fun hi =>
      ha (alive_of_sub seed ω v i hi)]
    rfl
  have hs : vstate seed h ω v
      = some ⟨fun j => vraw h seed h ω v j.val, isState_of_alive seed h ω v ha⟩ := by
    unfold vstate
    dsimp only
    rw [ite_eq_left ha, dite_eq_left (isState_of_alive seed h ω v ha)]
  have hsub : (Finset.range (2 ^ h - 1)).filter (fun k => gen k = h - 1) = genSet (h - 1) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, gen_lt_iff]
    constructor
    · rintro ⟨-, hk⟩
      rw [CountPiece.mem_genSet, ← hk]
      exact gen_bounds k
    · intro hk
      rw [CountPiece.gen_of_mem hk]
      omega
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  rw [hs, Option.elim_some, CountPiece.sum_genSet_succ]
  unfold stateWidth
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun k => if gen k = m + 1 - 1 then
      (vraw (m + 1) seed (m + 1) ω v k).elim (0 : ℝ)
        (fun n => ((n.kid 0).toNat : ℝ) + (n.kid 1).toNat) else 0), ← Finset.sum_filter, hsub,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < 2 ^ (m + 1) - 1 := by
    rw [gen_lt_iff, CountPiece.gen_of_mem hk]
    omega
  rw [kids_vraw (h := m + 1) seed ω v k hk']
  have e1 : sub v (2 * k + 1) = 2 * sub v k + 1 := sub_child v k 0 two_pos
  have e2 : sub v (2 * k + 2) = 2 * sub v k + 2 := sub_child v k 1 one_lt_two
  rw [e1, e2]

end Width

/-! ## The descendants of a vertex, split at a generation -/

lemma card_genSet (n : ℕ) : (genSet n).card = 2 ^ n := by
  have : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [genSet, Nat.card_Ico, pow_succ]
  omega

lemma below_same_gen {c v : ℕ} (hv : gen v = gen c) : Below c v ↔ v = c := by
  unfold Below
  rw [hv, Nat.sub_self]
  simp

lemma below_sub (c v i : ℕ) (hv : gen c ≤ gen v) : Below c (sub v i) ↔ Below c v := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i = 0
    · rw [hi, VStep.sub_zero]
    obtain ⟨p, b, hb, rfl, -, -⟩ := eq_child i hi
    rw [sub_child v p b hb, ← ih p (by omega)]
    have hg : gen v ≤ gen (sub v p) := by
      rw [Index.gen_sub rfl]; omega
    have hc : gen c ≤ gen (sub v p) := hv.trans hg
    have hpar : parent (2 * sub v p + 1 + b) = sub v p := by unfold parent; omega
    unfold Below
    rw [gen_child _ b hb, Nat.sub_add_comm hc, Function.iterate_succ_apply, hpar]
    exact ⟨fun H => ⟨hc, H.2⟩, fun H => ⟨hc.trans (Nat.le_succ _), H.2⟩⟩

lemma sum_below (c j m : ℕ) (hj : gen c ≤ j) (f : ℕ → ℝ) :
    ∑ u ∈ (genSet (j + m)).filter (Below c), f u
      = ∑ v ∈ (genSet j).filter (Below c), ∑ i ∈ genSet m, f (sub v i) := by
  rw [Finset.sum_filter, CountPiece.sum_genSet_add, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' : gen c ≤ gen v := by rwa [CountPiece.gen_of_mem hv]
  simp only [below_sub c v _ hv']
  split_ifs <;> simp

lemma card_below_alive (ω : Marks d) (c n : ℕ) :
    ((((genSet n).filter fun k => Below c k ∧ Alive false h ω k).card : ℕ) : ℝ)
      = ∑ u ∈ (genSet n).filter (Below c), ind false ω h u := by
  unfold ind
  rw [Finset.sum_boole, Finset.filter_filter]

/-! ## The weights of the patterns of depth `h + 1` -/

/-- All patterns with vertices in the first `h + 1` generations only. -/
noncomputable def pats (h : ℕ) : Finset (Forest h) := Finset.univ.image StateTree.ext

lemma empty_mem_pats : (fun _ => none : Forest h) ∈ pats h := by
  refine Finset.mem_image.2 ⟨fun _ => none, Finset.mem_univ _, funext fun j => ?_⟩
  unfold StateTree.ext
  split_ifs <;> rfl

/-- The probability of the pattern `G` above a vertex with the state `o`; above a vertex which
does not exist the pattern is empty. -/
noncomputable def K (lam r τ : ℝ) (o : Option (State h)) (G : Forest h) : ℝ :=
  o.elim (if G = fun _ => none then 1 else 0) fun t => newWeight lam h r 1 τ (ofState t.1) G

/-- The states of the two children have the offspring weights. -/
lemma sum_K (lam r τ : ℝ) (o : Option (State h))
    (Ψ : Option (State h) × Option (State h) → ℝ) :
    ∑ G ∈ pats h, K lam r τ o G * Ψ (childSt G 0, childSt G 1) = ∑ c, q lam r 1 τ o c * Ψ c := by
  cases o with
  | none =>
    simp only [K, q, Option.elim_none, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      empty_mem_pats, Finset.mem_univ, ite_true, childSt_empty]
  | some t =>
    have hsub : exts (some t) ⊆ pats h := Finset.filter_subset _ _
    have h1 : ∑ c, q lam r 1 τ (some t) c * Ψ c
        = ∑ G ∈ exts (some t), wt lam r 1 τ (some t) G * Ψ (childSt G 0, childSt G 1) := by
      simp only [q_eq, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rw [h1]
    refine (Finset.sum_subset hsub fun G hG hGn => ?_).symm
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hG
    have htr : trunc (StateTree.ext s) ≠ ofState t.1 := fun hc =>
      hGn (Finset.mem_filter.2 ⟨hG, hc⟩)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 htr
    have hjlt : j < 2 ^ h - 1 := by
      by_contra hc
      apply hj
      unfold trunc ofState
      rw [ite_eq_right hc, dite_eq_right hc]
    have h0 : newWeight lam h r 1 τ (ofState t.1) (StateTree.ext s) = 0 := by
      refine newWeight_zero lam r 1 τ _ _ j (fun H => ?_) fun H => hj ?_
      · have := (mem_newIx j).1 H
        omega
      · unfold trunc
        rw [ite_eq_left hjlt, H]
    simp [K, h0]

/-! ## One vertex: the eigenvector is multiplied by the eigenvalue -/

/-- The sum of `V` over the two states. -/
noncomputable def two (V : State h → ℝ) (c : Option (State h) × Option (State h)) : ℝ :=
  c.1.elim 0 V + c.2.elim 0 V

lemma elim_eq_sum (V : State h → ℝ) (o : Option (State h)) :
    o.elim 0 V = ∑ t, (if o = some t then 1 else 0) * V t := by
  cases o with
  | none => simp
  | some s => simp [ite_mul]

variable {lam r γ : ℝ} {V : State h → ℝ}

lemma sum_q_two (hmat : ∀ t t', matAt lam h r 1 (tauOf d) t t'
      = ∑ c, offAt lam h r 1 (tauOf d) t c *
        ((if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0)))
    (hev : (matAt lam h r 1 (tauOf d)).mulVec V = γ • V) (o : Option (State h)) :
    ∑ c, q lam r 1 (tauOf d) o c * two V c = γ * o.elim 0 V := by
  cases o with
  | none => simp [q, two, ite_mul]
  | some t =>
    have h1 : γ * V t = ∑ t', matAt lam h r 1 (tauOf d) t t' * V t' :=
      (congrFun hev t).symm
    rw [Option.elim_some, h1]
    simp only [q, Option.elim_some, two, elim_eq_sum V, hmat, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := State h))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t' _ => by ring

/-! ## The patterns above one generation, on an event of the past -/

/-- The patterns of depth `h + 1` above the vertices of the generation `m`. -/
noncomputable def X (h m : ℕ) (ω : Marks d) : genSet m → Forest h := fun v =>
  if Alive false h ω v.val then vraw (h + 1) false h ω v.val else fun _ => none

lemma integrable_states (μ : Measure (Marks d)) [IsFiniteMeasure μ] (m : ℕ)
    (g : (genSet m → Option (State h)) → ℝ) :
    Integrable (fun ω => g fun v => vstate false h ω v.val) μ := by
  have hZ : Measurable fun (ω : Marks d) (v : genSet m) => vstate false h ω v.val :=
    Measurable.of_eval fun v => BranchLaplace.measurable_vstate false h d v.val
  refine Integrable.of_bound ((measurable_of_finite g).comp hZ).aestronglyMeasurable
    (∑ z, ‖g z‖) (ae_of_all _ fun ω => ?_)
  exact Finset.single_le_sum (f := fun z => ‖g z‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _)

lemma integrable_sum (μ : Measure (Marks d)) [IsFiniteMeasure μ] (s : Finset ℕ)
    (f : Option (State h) → ℝ) :
    Integrable (fun ω => ∑ u ∈ s, f (vstate false h ω u)) μ := by
  refine integrable_finsetSum s fun u _ => ?_
  refine Integrable.of_bound ((measurable_of_finite f).comp
    (BranchLaplace.measurable_vstate false h d u)).aestronglyMeasurable
    (∑ z, ‖f z‖) (ae_of_all _ fun ω => ?_)
  exact Finset.single_le_sum (f := fun z => ‖f z‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _)

lemma alive_iff (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d) (ω : Marks d) (v : ℕ) :
    Alive false h ω v ↔ vstate false h ω v ≠ none := by
  rw [← isSome_iff false hh hd ω v, Option.isSome_iff_ne_none]

lemma ind_eq (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d) (ω : Marks d) (u : ℕ) :
    ind false ω h u = (vstate false h ω u).elim 0 fun _ => 1 := by
  unfold ind
  split_ifs with ha
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 ((alive_iff hh hd ω u).1 ha)
    rw [ht]
    rfl
  · rw [vstate_dead false hh hd ω u ha]
    rfl

lemma measurableSet_alive (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d) (v : ℕ) :
    MeasurableSet {ω : Marks d | Alive false h ω v} := by
  rw [show {ω : Marks d | Alive false h ω v} = (fun ω => vstate false h ω v) ⁻¹' {none}ᶜ by
    ext ω
    exact alive_iff hh hd ω v]
  exact BranchLaplace.measurable_vstate false h d v (MeasurableSet.of_discrete)

/-- The patterns are `φ` when no vertex which does not exist has a nonempty one, and the vertices
which exist have the prescribed ones. -/
lemma X_eq (m : ℕ) (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d) (φ : genSet m → Forest h) :
    {ω : Marks d | X h m ω = φ}
      = {ω | ∀ v : genSet m, vstate false h ω v.val = none → φ v = fun _ => none} ∩
        {ω | ∀ v ∈ genSet m, Alive false h ω v → vraw (h + 1) false h ω v
          = if hv : v ∈ genSet m then φ ⟨v, hv⟩ else fun _ => none} := by
  ext ω
  constructor
  · rintro rfl
    refine ⟨fun v hv => ?_, fun v hv ha => ?_⟩
    · exact ite_eq_right fun ha => (alive_iff hh hd ω v.val).1 ha hv
    · rw [dite_eq_left hv]
      exact (ite_eq_left ha).symm
  · rintro ⟨h1, h2⟩
    funext v
    unfold X
    split_ifs with ha
    · have := h2 v.val v.2 ha
      rwa [dite_eq_left v.2] at this
    · refine (h1 v ?_).symm
      by_contra hc
      exact ha ((alive_iff hh hd ω v.val).2 hc)

lemma measurableSet_dead (m : ℕ) (φ : genSet m → Forest h) :
    MeasurableSet
      {ω : Marks d | ∀ v : genSet m, vstate false h ω v.val = none → φ v = fun _ => none} := by
  rw [show {ω : Marks d | ∀ v : genSet m, vstate false h ω v.val = none → φ v = fun _ => none}
      = ⋂ v : genSet m, (fun ω => vstate false h ω v.val) ⁻¹'
          {o | o = none → φ v = fun _ => none} by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]]
  exact MeasurableSet.iInter fun v =>
    BranchLaplace.measurable_vstate false h d v.val (MeasurableSet.of_discrete)

lemma measurableSet_X (m : ℕ) (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d) (φ : genSet m → Forest h) :
    MeasurableSet {ω : Marks d | X h m ω = φ} := by
  rw [X_eq m hh hd φ]
  exact (measurableSet_dead m φ).inter (measurableSet_pattern false m _)

lemma law_X (hV : VLawStmt) (hlam : 0 < lam) (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (m g : ℕ) (hgm : g ≤ m) (A : Set (Marks d))
    (hA : MeasurableSet A)
    (hdep : ∀ ω ω' : Marks d, (∀ k, gen k ≤ g → ω k = ω' k) → (ω ∈ A ↔ ω' ∈ A))
    (φ : genSet m → Forest h) :
    (marksLaw d lam r 1).real (A ∩ {ω | X h m ω = φ})
      = ∫ ω in A, ∏ v : genSet m, K lam r (tauOf d) (vstate false h ω v.val) (φ v)
          ∂marksLaw d lam r 1 := by
  set C : Set (Marks d) :=
    {ω | ∀ v : genSet m, vstate false h ω v.val = none → φ v = fun _ => none} with hC
  have hCm : MeasurableSet C := measurableSet_dead m φ
  have hpow : 2 ^ (m + 1) ≤ 2 ^ (m + h) := Nat.pow_le_pow_right two_pos (by omega)
  have hdepB : ∀ ω ω' : Marks d, (∀ k < 2 ^ (m + h) - 1, ω k = ω' k) →
      (ω ∈ A ∩ C ↔ ω' ∈ A ∩ C) := by
    intro ω ω' hω
    refine and_congr (hdep ω ω' fun k hk => hω k ?_) (forall_congr' fun v => ?_)
    · rw [gen_lt_iff]
      omega
    · have hv := (mem_genSet m v.val).1 v.2
      have hal : Alive false h ω v.val = Alive false h ω' v.val := by
        unfold Alive
        rw [(BranchLaplace.agree_pos_data false h ω ω' v.val fun i hi => hω i (by omega)).2]
      have h1 : (vstate false h ω v.val = none) ↔ (vstate false h ω' v.val = none) := by
        have e1 := alive_iff hh hd ω v.val
        have e2 := alive_iff hh hd ω' v.val
        rw [hal] at e1
        exact not_iff_not.1 (e1.symm.trans e2)
      rw [h1]
  have hlaw := hV lam hlam h hh d hd r hr 1 ⟨zero_le_one, le_rfl⟩ false m (A ∩ C)
    (hA.inter hCm) hdepB (fun v => if hv : v ∈ genSet m then φ ⟨v, hv⟩ else fun _ => none)
  rw [X_eq m hh hd φ, ← hC, ← Set.inter_assoc, hlaw, ← setIntegral_indicator hCm]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  by_cases hω : ω ∈ C
  · rw [Set.indicator_of_mem hω, ← Finset.prod_coe_sort (genSet m)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [dite_eq_left v.2]
    split_ifs with ha
    · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 ((alive_iff hh hd ω v.val).1 ha)
      rw [ht, (vstate_eq_iff false hh hd ω v.val ha t).1 ht]
      rfl
    · have h0 : vstate false h ω v.val = none := vstate_dead false hh hd ω v.val ha
      rw [h0]
      exact (ite_eq_left (hω v h0)).symm
  · rw [Set.indicator_of_notMem hω]
    obtain ⟨v, hv⟩ := not_forall.1 hω
    obtain ⟨h0, hne⟩ := Classical.not_imp.1 hv
    refine (Finset.prod_eq_zero (Finset.mem_univ v) ?_).symm
    rw [h0]
    exact ite_eq_right hne

/-! ## One generation -/

/-- The sum of `V` over the states of the descendants of `c` at the generation `m`. -/
noncomputable def F (V : State h → ℝ) (ω : Marks d) (c m : ℕ) : ℝ :=
  ∑ v : genSet m, if Below c v.val then (vstate false h ω v.val).elim 0 V else 0

lemma F_eq (V : State h → ℝ) (ω : Marks d) (c m : ℕ) :
    F V ω c m = ∑ u ∈ (genSet m).filter (Below c), (vstate false h ω u).elim 0 V := by
  rw [Finset.sum_filter]
  exact Finset.sum_coe_sort (genSet m)
    fun v => if Below c v then (vstate false h ω v).elim 0 V else 0

lemma child_state (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d) (ω : Marks d) (m : ℕ) (v : genSet m)
    (w : ℕ) (hw : w < 2) :
    vstate false h ω (2 * v.val + 1 + w) = childSt (X h m ω v) w := by
  unfold X
  split_ifs with ha
  · exact ((VStepStmt_holds d false h ω v.val hh hd).2 ha ⟨w, hw⟩).symm
  · rw [childSt_empty]
    refine vstate_dead false hh hd ω _ fun hc => ha ?_
    have := alive_parent false h ω (2 * v.val + 1 + w) (by omega) hc
    have e : parent (2 * v.val + 1 + w) = v.val := by unfold parent; omega
    rwa [e] at this

lemma F_succ (V : State h → ℝ) (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d) (ω : Marks d) (c m : ℕ)
    (hm : gen c ≤ m) :
    F V ω c (m + 1) = ∑ v : genSet m, if Below c v.val then
      two V (childSt (X h m ω v) 0, childSt (X h m ω v) 1) else 0 := by
  rw [F_eq, sum_below c m 1 hm, Finset.sum_filter, ← Finset.sum_coe_sort (genSet m)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : genSet 1 = {1, 2} := by decide
  have e1 : sub v.val 1 = 2 * v.val + 1 + 0 := by
    have := sub_child v.val 0 0 two_pos
    rwa [VStep.sub_zero] at this
  have e2 : sub v.val 2 = 2 * v.val + 1 + 1 := by
    have := sub_child v.val 0 1 one_lt_two
    rwa [VStep.sub_zero] at this
  rw [h1, Finset.sum_pair (by omega), e1, e2, child_state hh hd ω m v 0 two_pos,
    child_state hh hd ω m v 1 one_lt_two]
  rfl

lemma X_mem (m : ℕ) (ω : Marks d) : X h m ω ∈ Fintype.piFinset fun _ : genSet m => pats h := by
  refine Fintype.mem_piFinset.2 fun v => ?_
  unfold X
  split_ifs with ha
  · refine Finset.mem_image.2 ⟨fun j => vraw (h + 1) false h ω v.val j.val,
      Finset.mem_univ _, funext fun j => ?_⟩
    unfold StateTree.ext
    split_ifs with hj
    · rfl
    · exact (vraw_of_not false h ω (h + 1) v.val j fun H => hj H.1).symm
  · exact empty_mem_pats

/-- The patterns above different vertices are independent: only the one above `v` matters. -/
lemma sum_prod (m : ℕ) (v : genSet m) (k : genSet m → Forest h → ℝ)
    (hk : ∀ u, ∑ G ∈ pats h, k u G = 1) (f : Forest h → ℝ) :
    ∑ φ ∈ Fintype.piFinset fun _ : genSet m => pats h, (∏ u, k u (φ u)) * f (φ v)
      = ∑ G ∈ pats h, k v G * f G := by
  have h1 : ∀ φ : genSet m → Forest h, (∏ u, k u (φ u)) * f (φ v)
      = ∏ u, k u (φ u) * (if u = v then f (φ u) else 1) := by
    intro φ
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ v,
      ite_eq_left (Finset.mem_univ _)]
  simp only [h1]
  rw [← Finset.prod_univ_sum (fun _ : genSet m => pats h)
      (fun u G => k u G * (if u = v then f G else 1)),
    Finset.prod_eq_single v (fun u _ hu => ?_) (fun hv => absurd (Finset.mem_univ v) hv)]
  · simp
  · simp only [ite_eq_right hu, mul_one]
    exact hk u

lemma integral_F_succ (hV : VLawStmt) (hlam : 0 < lam) (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hoff : IsOff (offAt lam h r 1 (tauOf d)))
    (hmat : ∀ t t', matAt lam h r 1 (tauOf d) t t' = ∑ c, offAt lam h r 1 (tauOf d) t c *
      ((if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0)))
    (hev : (matAt lam h r 1 (tauOf d)).mulVec V = γ • V)
    (c m g : ℕ) (hc : gen c ≤ m) (hgm : g ≤ m) (A : Set (Marks d)) (hA : MeasurableSet A)
    (hdep : ∀ ω ω' : Marks d, (∀ k, gen k ≤ g → ω k = ω' k) → (ω ∈ A ↔ ω' ∈ A)) :
    ∫ ω in A, F V ω c (m + 1) ∂marksLaw d lam r 1
      = γ * ∫ ω in A, F V ω c m ∂marksLaw d lam r 1 := by
  set μ := marksLaw d lam r 1 with hμ
  have : IsProbabilityMeasure μ := by
    have : 0 < d := lt_of_lt_of_le (Nat.two_pow_pos _) hd
    rw [hμ]; unfold marksLaw; infer_instance
  set T := Fintype.piFinset fun _ : genSet m => pats h with hT
  set G : (genSet m → Forest h) → ℝ := fun φ => ∑ v : genSet m,
    if Below c v.val then two V (childSt (φ v) 0, childSt (φ v) 1) else 0 with hG
  set P : (genSet m → Forest h) → Marks d → ℝ := fun φ ω =>
    ∏ v : genSet m, K lam r (tauOf d) (vstate false h ω v.val) (φ v) with hP
  have hPi : ∀ φ, Integrable (P φ) (μ.restrict A) := fun φ =>
    integrable_states (μ.restrict A) m fun z => ∏ v, K lam r (tauOf d) (z v) (φ v)
  have hsplit : ∀ ω : Marks d, F V ω c (m + 1)
      = ∑ φ ∈ T, {ω | X h m ω = φ}.indicator (fun _ => G φ) ω := by
    intro ω
    rw [F_succ V hh hd ω c m hc, Finset.sum_eq_single_of_mem (X h m ω) (X_mem m ω)]
    · exact (Set.indicator_of_mem (s := {ω' | X h m ω' = X h m ω}) rfl
        fun _ => G (X h m ω)).symm
    · exact fun φ _ hφ => Set.indicator_of_notMem (Ne.symm hφ) _
  have hone : ∀ o : Option (State h), ∑ G ∈ pats h, K lam r (tauOf d) o G = 1 := by
    intro o
    have := sum_K lam r (tauOf d) o fun _ => 1
    simp only [mul_one] at this
    rw [this]
    cases o with
    | none => simp [q]
    | some t => exact hoff.2 t
  have hsum : ∀ ω : Marks d, ∑ φ ∈ T, P φ ω * G φ = γ * F V ω c m := by
    intro ω
    simp only [hG, hP, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    unfold F
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    swap
    · simp
    rw [hT, sum_prod m v (fun u G => K lam r (tauOf d) (vstate false h ω u.val) G)
      (fun u => hone _) fun G => two V (childSt G 0, childSt G 1),
      sum_K lam r (tauOf d) _ (two V), sum_q_two hmat hev]
  calc ∫ ω in A, F V ω c (m + 1) ∂μ
      = ∑ φ ∈ T, ∫ ω in A, {ω | X h m ω = φ}.indicator (fun _ => G φ) ω ∂μ := by
        simp only [hsplit]
        exact integral_finsetSum _ fun φ _ =>
          (integrable_const _).indicator (measurableSet_X m hh hd φ)
    _ = ∑ φ ∈ T, ∫ ω in A, P φ ω * G φ ∂μ := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [setIntegral_indicator (measurableSet_X m hh hd φ), setIntegral_const, smul_eq_mul,
          integral_mul_const, hμ, law_X hV hlam hh hd hr m g hgm A hA hdep φ]
    _ = ∫ ω in A, ∑ φ ∈ T, P φ ω * G φ ∂μ :=
        (integral_finsetSum _ fun φ _ => (hPi φ).mul_const _).symm
    _ = γ * ∫ ω in A, F V ω c m ∂μ := by
        simp only [hsum]
        exact integral_const_mul _ _

end DescBound

/-! ## The bound -/

open DescBound VStep in
open scoped Classical in
theorem DescBoundStmt_holds : DescBoundStmt := by
  intro _ hV hS lam hlam h hh d hd r hr γ V hPD hγ c n hcn A hA hdep
  obtain ⟨hγ0, hev, hVb, -⟩ := hPD
  obtain ⟨hoff, hmat, -⟩ := hS lam hlam h hh d hd r hr 1 ⟨zero_le_one, le_rfl⟩ false
  set μ := marksLaw d lam r 1 with hμ
  have : IsProbabilityMeasure μ := by
    have : 0 < d := lt_of_lt_of_le (Nat.two_pow_pos _) hd
    rw [hμ]; unfold marksLaw; infer_instance
  set g := gen c with hg
  set S : Set (Marks d) := {ω | Alive false h ω c} with hSdef
  have hSm : MeasurableSet S := measurableSet_alive hh hd c
  set N : Marks d → ℝ := fun ω => ∑ u ∈ (genSet n).filter (Below c), ind false ω h u with hN
  have hNi : Integrable N (μ.restrict A) := by
    have e : N = fun ω => ∑ u ∈ (genSet n).filter (Below c),
        (vstate false h ω u).elim 0 fun _ => 1 := by
      funext ω
      simp only [hN, ind_eq hh hd]
    rw [e]
    exact integrable_sum (μ.restrict A) _ fun o => o.elim 0 fun _ => 1
  have hind : ∫ ω in A, S.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (A ∩ S) := by
    rw [setIntegral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one]
  have hconst : ∀ a : ℝ, Integrable (fun ω => a * S.indicator (fun _ => (1 : ℝ)) ω)
      (μ.restrict A) := fun a => ((integrable_const _).indicator hSm).const_mul a
  -- the descendants of `c` at distance `j` are at most `2 ^ j`, and none if `c` does not exist
  have hdesc : ∀ (ω : Marks d) (j : ℕ), ∑ i ∈ genSet j, ind false ω h (sub c i)
      ≤ 2 ^ j * S.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω j
    by_cases ha : ω ∈ S
    · rw [Set.indicator_of_mem ha, mul_one]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
      · unfold ind
        split_ifs <;> norm_num
      · simp [card_genSet]
    · rw [Set.indicator_of_notMem ha, mul_zero]
      exact le_of_eq (Finset.sum_eq_zero fun i _ => ind_of_not false ω fun hc =>
        ha (alive_of_sub false ω c i hc))
  have hcg : (genSet g).filter (Below c) = {c} := by
    ext v
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hb⟩
      exact (below_same_gen (CountPiece.gen_of_mem hv)).1 hb
    · rintro rfl
      refine ⟨(CountPiece.mem_genSet g v).2 ?_, (below_same_gen rfl).2 rfl⟩
      rw [hg]
      exact gen_bounds v
  have hmain : ∫ ω in A, N ω ∂μ ≤ 2 ^ (h + 2) * γ ^ (n - g) * μ.real (A ∩ S) := by
    by_cases hnear : n ≤ g + h
    · have hpt : ∀ ω, N ω ≤ 2 ^ (n - g) * S.indicator (fun _ => (1 : ℝ)) ω := by
        intro ω
        have e : N ω = ∑ i ∈ genSet (n - g), ind false ω h (sub c i) := by
          have := sum_below c g (n - g) le_rfl (ind false ω h)
          rwa [Nat.add_sub_cancel' hcn, hcg, Finset.sum_singleton] at this
        rw [e]
        exact hdesc ω _
      refine (integral_mono hNi (hconst _) hpt).trans ?_
      rw [integral_const_mul, hind]
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hγ))
      exact pow_le_pow_right₀ one_le_two (by omega)
    · have hFi : ∀ m, Integrable (fun ω => F V ω c m) (μ.restrict A) := fun m => by
        simp only [F_eq]
        exact integrable_sum (μ.restrict A) _ fun o => o.elim 0 V
      have hiter : ∀ k, ∫ ω in A, F V ω c (g + k) ∂μ = γ ^ k * ∫ ω in A, F V ω c g ∂μ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← add_assoc, hμ, integral_F_succ hV hlam hh hd hr hoff hmat hev c (g + k) g
            (by omega) (by omega) A hA hdep, ← hμ, ih]
          ring
      have hg_le : ∀ ω, F V ω c g ≤ 2 ^ (h + 1) * S.indicator (fun _ => (1 : ℝ)) ω := by
        intro ω
        rw [F_eq, hcg, Finset.sum_singleton]
        have hw : (vstate false h ω c).elim 0 V
            ≤ 2 * (vstate false h ω c).elim 0 stateWidth := by
          cases vstate false h ω c with
          | none => simp
          | some t => exact (hVb t).2
        rw [width_vstate false ω hh] at hw
        refine hw.trans ((mul_le_mul_of_nonneg_left (hdesc ω h) zero_le_two).trans_eq ?_)
        ring
      have hpt : ∀ ω, N ω ≤ 2 * F V ω c (n - h) := by
        intro ω
        have e : N ω = ∑ v ∈ (genSet (n - h)).filter (Below c),
            (vstate false h ω v).elim 0 stateWidth := by
          have := sum_below c (n - h) h (by omega) (ind false ω h)
          rw [Nat.sub_add_cancel (by omega : h ≤ n)] at this
          simp only [hN, this, width_vstate false ω hh]
        rw [e, F_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        cases vstate false h ω v with
        | none => simp
        | some t =>
          have := (hVb t).1
          simp only [Option.elim_some]
          linarith
      refine (integral_mono hNi ((hFi _).const_mul 2) hpt).trans ?_
      have e : n - h = g + (n - h - g) := by omega
      rw [integral_const_mul, e, hiter]
      have h0 : ∫ ω in A, F V ω c g ∂μ ≤ 2 ^ (h + 1) * μ.real (A ∩ S) := by
        refine (integral_mono (hFi g) (hconst _) hg_le).trans_eq ?_
        rw [integral_const_mul, hind]
      have hpow : γ ^ (n - h - g) ≤ γ ^ (n - g) := pow_le_pow_right₀ hγ (by omega)
      calc 2 * (γ ^ (n - h - g) * ∫ ω in A, F V ω c g ∂μ)
          ≤ 2 * (γ ^ (n - g) * (2 ^ (h + 1) * μ.real (A ∩ S))) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le_two
            refine (mul_le_mul_of_nonneg_left h0 (by positivity)).trans ?_
            exact mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = 2 ^ (h + 2) * γ ^ (n - g) * μ.real (A ∩ S) := by ring
  have hN0 : ∀ ω, 0 ≤ N ω := fun ω => Finset.sum_nonneg fun u _ => by
    unfold ind
    split_ifs <;> norm_num
  have hcast : ∀ ω : Marks d,
      ((((genSet n).filter fun k => Below c k ∧ Alive false h ω k).card : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal (N ω) := by
    intro ω
    simp only [hN, ← card_below_alive, ENNReal.ofReal_natCast]
  simp only [hcast]
  rw [← ofReal_integral_eq_lintegral_ofReal hNi (ae_of_all _ hN0),
    show μ (A ∩ S) = ENNReal.ofReal (μ.real (A ∩ S)) from
      (ofReal_measureReal (measure_ne_top _ _)).symm,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hmain

end ArwHighDim.Seeded
