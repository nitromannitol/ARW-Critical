/-
`LinkPiece`: the forest process on the torus is a legal stabilization of the model. It ends, its
topplings are the odometer and its used sites are the visited sites.
-/
import LongRange.Forest.LinkLegal
import LongRange.Model.ComparisonPiece
import LongRange.Model.LeastActionPiece
import LongRange.Model.TorusDominatePiece
import LongRange.Model.TorusLawPiece

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G]

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {s : MStacks G} {η : Conf G} {l : List G}

/-! ## The process ends -/

/-- What is left to do before the next visit. -/
def left (H : ℕ) (σ : PState G) : ℕ :=
  σ.cur.elim 0 (fun e => numBound H (Fintype.card G) - e.next
      + ((List.range e.next).flatMap e.todo).length + 1)
    + if σ.queue = [] then 1 else 0

omit [AddCommGroup G] [Fintype G] in
lemma visit_grows (hs : Sinks s) (σ : PState G) (y : G) :
    σ.log.length < (visitSite s σ y).1.log.length := by
  have := visitAt_pos hs y (σ.log.count y) (σ.bit y)
  show _ < (σ.log ++ List.replicate _ y).length
  rw [List.length_append, List.length_replicate]
  omega

lemma progress (hs : Sinks s) {H : ℕ} {σ : PState G} (hI : Inv H σ) (hd : ¬ Done σ) :
    σ.log.length < (step H s σ).log.length ∨
      (step H s σ).log.length = σ.log.length ∧ left H (step H s σ) < left H σ := by
  unfold step
  split
  · rename_i e hc
    have hC := hI.2 e hc
    have h2 := (hI.1.2.2.1 e (by simp [allTrees, hc])).1
    have hskip : ¬ numBound H (Fintype.card G) ≤ e.next →
        left H { σ with cur := some { e with next := e.next + 1 } } < left H σ := by
      intro hnb
      have : (List.range (e.next + 1)).flatMap e.todo = (List.range e.next).flatMap e.todo := by
        simp [List.range_succ, hC.1 _ le_rfl]
      simp only [left, hc, Option.elim_some, this]
      omega
    unfold treeStep
    split_ifs with hnb hpr
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [left, hc, Option.elim_some, Option.elim_none]
      omega
    swap
    · exact Or.inr ⟨rfl, hskip hnb⟩
    cases htd : e.todo (e.next / 2) with
    | nil => exact Or.inr ⟨rfl, hskip hnb⟩
    | cons z rest =>
      dsimp only
      split_ifs
      · refine Or.inr ⟨rfl, ?_⟩
        have h1 := sum_upd List.length e.todo (n := e.next) (v := e.next / 2) (by omega) rest
        rw [htd, List.length_cons, ← length_todo, ← length_todo] at h1
        have h3 : (σ.queue ++ [z] = []) = False := by simp
        simp only [left, hc, Option.elim_some, h3, ite_false]
        omega
      · exact Or.inl (visit_grows hs σ z)
  rename_i hc
  split
  · exact Or.inl (visit_grows hs σ _)
  rename_i hq
  split
  · rename_i hw
    exact absurd ⟨by simp [hc], hq, hw⟩ hd
  rename_i x w hw
  split_ifs
  · exact Or.inr ⟨rfl, by simp [left, hc, hq]⟩
  · exact Or.inl (visit_grows hs σ x)

omit [AddCommGroup G] [Fintype G] in
lemma exists_sinks (hs : Sinks s) (y : G) (M : ℕ) :
    ∃ K, M ≤ ((Finset.range K).filter fun j => s y j = some none).card := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨j, hj, h⟩ := hs y K
    refine ⟨j + 1, ?_⟩
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left h,
      Finset.card_insert_of_notMem (by simp)]
    exact Nat.succ_le_succ (hK.trans (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.range_mono hj))))

omit [AddCommGroup G] in
/-- Every particle jumps to the sink at most once, so legal lists are bounded. -/
lemma legal_bounded (hs : Sinks s) (η : Conf G) :
    ∃ B, ∀ l, TLegal (fun _ => 1) s η l → l.length ≤ B := by
  set M := ∑ x, ArwMonotonicity.count (η x) with hM
  choose K hK using fun y => exists_sinks hs y (M + 1)
  refine ⟨∑ y, K y, fun l hl => ?_⟩
  let sink (y : G) := (Finset.range (l.count y)).filter fun j => s y j = some none
  let away (y : G) := (Finset.range (l.count y)).filter fun j => ∃ x, s y j = some (some x)
  have hdep : ∀ y, departures s y (l.count y) = (sink y).card + (away y).card := by
    intro y
    rw [departures, ← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [sink, away, Finset.mem_union, Finset.mem_filter, ← and_or_left]
      refine and_congr_right fun _ => ?_
      rcases s y j with _ | _ | x <;> simp
    · refine Finset.disjoint_filter.2 fun j _ h ⟨x, h'⟩ => ?_
      rw [h] at h'
      simp at h'
  have harr : ∑ x, arrivals s l x = ∑ y ∈ l.toFinset, (away y).card := by
    unfold arrivals
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp [away]
    · intro x _ x' _ hxx
      refine Finset.disjoint_filter.2 fun j _ h h' => hxx ?_
      simpa using h.symm.trans h'
  have hbal := Finset.sum_congr (s₁ := (Finset.univ : Finset G)) rfl fun x _ =>
    (RunPiece_holds G s η).2.2.2.1 (fun _ => 1) l (fun _ => le_rfl) hl x
  simp only [Finset.sum_add_distrib, hdep, ← hM, harr] at hbal
  have hle : ∑ y ∈ l.toFinset, (away y).card ≤ ∑ y, (away y).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcount : ∀ y, l.count y ≤ K y := by
    intro y
    have h1 : (sink y).card ≤ M :=
      (Finset.single_le_sum (f := fun y => (sink y).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ y)).trans (by omega)
    by_contra h
    have h2 : M + 1 ≤ (sink y).card := (hK y).trans (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
    omega
  have hlen : ∑ y, l.count y = l.length := by
    simpa using Multiset.sum_count_eq_card (s := Finset.univ) (m := (l : Multiset G)) (by simp)
  exact hlen ▸ Finset.sum_le_sum fun y _ => hcount y

theorem LinkStopPiece_holds : LinkStopPiece := by
  intro _ _ hL G _ _ _ H s a β hH hs
  obtain ⟨B, hB⟩ := legal_bounded hs (initConf β a)
  set σ := fun n => (step H s)^[n] (start a β) with hσ
  have hlen : ∀ n, (σ n).log.length ≤ B := fun n => hB _ (hL G H s a β n hH hs).1
  by_contra hcon
  have hp : ∀ n, (σ n).log.length < (σ (n + 1)).log.length ∨
      (σ (n + 1)).log.length = (σ n).log.length ∧ left H (σ (n + 1)) < left H (σ n) := by
    intro n
    simp only [hσ, Function.iterate_succ_apply']
    exact progress hs (inv_iterate H s a β n) fun h => hcon ⟨n, h⟩
  have hmono : Monotone fun n => (σ n).log.length :=
    monotone_nat_of_le_succ fun n => by
      rcases hp n with h | h
      · exact h.le
      · exact h.1.ge
  -- the log stops growing
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, (σ n).log.length ≤ (σ n₀).log.length := by
    by_contra h
    push Not at h
    have : ∀ k, ∃ n, k ≤ (σ n).log.length := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm⟩ := h n
        exact ⟨m, by omega⟩
    obtain ⟨n, hn⟩ := this (B + 1)
    have := hlen n
    omega
  have hdec : ∀ k, left H (σ (n₀ + k)) + k ≤ left H (σ n₀) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rcases hp (n₀ + k) with h | h
      · have h1 := hn₀ (n₀ + k + 1)
        have h2 := hmono (Nat.le_add_right n₀ k)
        dsimp only at h2
        omega
      · rw [show n₀ + (k + 1) = n₀ + k + 1 from rfl]; omega
  have := hdec (left H (σ n₀) + 1)
  omega

/-! ## Jumps to the sink come again and again -/

/-- In an i.i.d. sequence a set of positive probability is hit at some time of any infinite set. -/
lemma hit_often {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {S : Set A} (hS : MeasurableSet S) (h : μ S ≠ 0) {J : Set ℕ} (hJ : J.Infinite) :
    ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ => μ, ∃ j ∈ J, w j ∈ S := by
  have hc : μ Sᶜ < 1 := by
    rw [prob_compl_eq_one_sub hS]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
    fun m => ?_) bot_le
  obtain ⟨t, ht, htc⟩ := hJ.exists_subset_card_eq m
  have hbox : (Measure.infinitePi fun _ : ℕ => μ) (Set.pi (t : Set ℕ) fun _ => Sᶜ)
      = μ Sᶜ ^ m := by
    rw [Measure.infinitePi_pi _ (fun _ _ => hS.compl), Finset.prod_const, htc]
  rw [← hbox]
  exact measure_mono fun w hw j hj e => hw ⟨j, ht hj, e⟩

theorem LinkSinksPiece_holds : LinkSinksPiece := by
  intro d N _ lam α r p ⟨hd, hN, hlam, hα, hr, hp⟩
  have := (TorusLawPiece_holds d N lam α r p hd hN hlam hα hr ⟨hp.1, hp.2.le⟩).1
  have hsome : Measurable (some : Torus d N → Option (Torus d N)) := .of_discrete
  have := TorusDominate.sleepLaw_prob (torusStepLaw d N α) hsome hlam
  have := Short.MarkLaws.coin_prob hp.1 hp.2.le
  have : IsProbabilityMeasure (keepLaw (Torus d N) p) := by
    unfold keepLaw
    infer_instance
  set μ := sleepLaw (torusStepLaw d N α) lam with hμ
  set B := Measure.infinitePi fun _ : Torus d N => Measure.infinitePi fun _ : ℕ => μ with hB
  have hjump : μ {none}ᶜ ≠ 0 := by
    have h1 : (some : Torus d N → Option (Torus d N)) ⁻¹' {none}ᶜ = Set.univ := by
      ext
      simp
    have h2 : ENNReal.ofReal (uOf lam) ≤ μ {none}ᶜ := by
      rw [hμ, sleepLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.map_apply hsome (MeasurableSet.of_discrete), h1, measure_univ, smul_eq_mul,
        smul_eq_mul, mul_one]
      exact le_add_self
    have h3 := Short.MarkLaws.sOf_lt_one hlam
    exact ((ENNReal.ofReal_pos.2 (by unfold uOf; linarith)).trans_le h2).ne'
  have hfalse : coin p {false} ≠ 0 := by
    have : ENNReal.ofReal (1 - p) ≤ coin p {false} := by
      simp [coin]
    exact ((ENNReal.ofReal_pos.2 (by linarith [hp.2])).trans_le this).ne'
  have key : ∀ (y : Torus d N) (i : ℕ), ∀ᵐ z ∂B.prod (keepLaw (Torus d N) p),
      ∃ j, i ≤ j ∧ z.1 y j ≠ none ∧ z.2 y j = false := by
    intro y i
    have hm : MeasurableSet {z : (Torus d N → ℕ → TorusInstr d N) × (Torus d N → ℕ → Bool) |
        ∃ j, i ≤ j ∧ z.1 y j ≠ none ∧ z.2 y j = false} := by
      have h1 : ∀ j, Measurable fun z : (Torus d N → ℕ → TorusInstr d N)
          × (Torus d N → ℕ → Bool) => (z.1 y j, z.2 y j) := fun j => by fun_prop
      have h2 : {z : (Torus d N → ℕ → TorusInstr d N) × (Torus d N → ℕ → Bool) |
            ∃ j, i ≤ j ∧ z.1 y j ≠ none ∧ z.2 y j = false}
          = ⋃ j, ⋃ (_ : i ≤ j),
              (fun z : (Torus d N → ℕ → TorusInstr d N) × (Torus d N → ℕ → Bool) =>
                (z.1 y j, z.2 y j)) ⁻¹' {c | c.1 ≠ none ∧ c.2 = false} := by
        ext z
        simp [and_left_comm]
      rw [h2]
      exact .iUnion fun j => .iUnion fun _ => h1 j (MeasurableSet.of_discrete)
    refine (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 ?_)
    have hk : ∀ᵐ k ∂keepLaw (Torus d N) p, ∀ n, ∃ j, n ≤ j ∧ k y j = false := by
      rw [ae_all_iff]
      intro n
      have h1 := hit_often (coin p) (measurableSet_singleton false) hfalse (Set.Ici_infinite n)
      exact (measurePreserving_eval_infinitePi
        (fun _ : Torus d N => Measure.infinitePi fun _ => coin p) y).quasiMeasurePreserving.ae h1
    filter_upwards [hk] with k hk
    have hJ : {j | i ≤ j ∧ k y j = false}.Infinite := by
      refine Set.infinite_of_forall_exists_gt fun n => ?_
      obtain ⟨j, hj, h⟩ := hk (max i (n + 1))
      exact ⟨j, ⟨le_trans (le_max_left _ _) hj, h⟩, le_trans (le_max_right _ _) hj⟩
    have h1 := hit_often μ (MeasurableSet.of_discrete (s := {none}ᶜ)) hjump hJ
    have h2 := (measurePreserving_eval_infinitePi
      (fun _ : Torus d N => Measure.infinitePi fun _ : ℕ => μ) y).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with w ⟨j, hj, h⟩
    exact ⟨j, hj.1, h, hj.2⟩
  have hall : ∀ᵐ z ∂B.prod (keepLaw (Torus d N) p), ∀ (y : Torus d N) (i : ℕ),
      ∃ j, i ≤ j ∧ z.1 y j ≠ none ∧ z.2 y j = false :=
    ae_all_iff.2 fun y => ae_all_iff.2 fun i => key y i
  have := Short.MarkLaws.coin_prob hr.1 hr.2
  have hfull : ∀ᵐ ω ∂torusLaw d N lam α r p, ∀ (y : Torus d N) (i : ℕ),
      ∃ j, i ≤ j ∧ ω.2.1 y j ≠ none ∧ ω.2.2 y j = false :=
    Measure.quasiMeasurePreserving_snd.ae hall
  filter_upwards [hfull] with ω hω y i
  obtain ⟨j, hj, h1, h2⟩ := hω y i
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 h1
  exact ⟨j, hj, by simp [torusMoves, thin, ofSteps, h2, hg]⟩

/-! ## The end of the run -/

theorem LinkAsmPiece_holds : LinkAsmPiece := by
  classical
  intro hR hC hLA hL hStop hSinks d N _ lam α r p hOK H hH β
  filter_upwards [hSinks d N lam α r p hOK] with ω hs
  set s := torusMoves ω
  have hstop := hStop (Torus d N) H s ω.1 β hH hs
  have hf : proc H β ω = (step H s)^[Nat.find hstop] (start ω.1 β) := by
    unfold proc final
    exact dite_eq_left hstop
  have hdone : Done (proc H β ω) := hf ▸ Nat.find_spec hstop
  obtain ⟨hleg, hconf, hused⟩ := hL (Torus d N) H s ω.1 β (Nat.find hstop) hH hs
  rw [← hf] at hleg hconf hused
  set τ := proc H β ω
  have hpend : pending τ = 0 := by
    funext x
    have h1 : τ.cur = none := Option.isNone_iff_eq_none.1 hdone.1
    simp [pending, curTodo, h1, hdone.2.1, hdone.2.2]
  have hstable : ∀ S, TStable (fun _ => 1) s (initConf β ω.1) τ.log S := by
    intro S x _
    have h0 : actives ((mrun s (initConf β ω.1) τ.log).1 x) = 0 := by
      rw [hconf, hpend]
      cases h : τ.bit x <;> simp [initConf, h, actives]
    rw [h0, Nat.cast_zero]
    exact zero_lt_one
  have hmax : ∀ l, TLegal (fun _ => 1) s (initConf β ω.1) l → ∀ x, l.count x ≤ τ.log.count x :=
    fun l hl => hLA hR hC (Torus d N) (fun _ => 1) (fun _ => 1) s s (initConf β ω.1)
      (initConf β ω.1) l τ.log (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => Or.inl rfl)
      (fun _ => le_rfl) hl (hstable _)
  refine ⟨hdone, fun x => le_antisymm (iSup₂_le fun l hl => by exact_mod_cast hmax l hl x)
    (le_iSup₂_of_le τ.log hleg le_rfl), ?_⟩
  ext x
  rw [Finset.mem_coe, hused, List.mem_toFinset]
  have hrun := (hR (Torus d N) s (initConf β ω.1)).2.2.1
  constructor
  · rintro ⟨l, hl, ha⟩
    have h1 : TLegal (fun _ => 1) s (initConf β ω.1) (l ++ [x]) :=
      (hrun _ l x).2 ⟨hl, by exact_mod_cast ha⟩
    have h2 := hmax _ h1 x
    rw [List.count_append, List.count_singleton_self] at h2
    exact List.count_pos_iff.1 (by omega)
  · intro hx
    obtain ⟨l₁, l₂, h⟩ := List.append_of_mem hx
    have h1 : TLegal (fun _ => 1) s (initConf β ω.1) (l₁ ++ [x]) := by
      intro k hk
      have h2 : τ.log = l₁ ++ [x] ++ l₂ := by rw [h]; simp
      have := hleg k (by rw [h2, List.length_append]; omega)
      simpa only [h2, List.take_append_of_le_length hk.le, List.getElem_append_left hk] using this
    obtain ⟨h3, h4⟩ := (hrun _ l₁ x).1 h1
    exact ⟨l₁, h3, by exact_mod_cast h4⟩

/-- **The linking step**: the forest process is a legal stabilization of the model. -/
theorem LinkPiece_holds : LinkPiece :=
  linkPiece_of_parts RunPiece_holds ComparisonPiece_holds LeastActionPiece_holds
    LinkGoodPiece_holds LinkTodoPiece_holds LinkLegalPiece_holds LinkStopPiece_holds
    LinkSinksPiece_holds LinkAsmPiece_holds

end Forest
end ArwLongrange
