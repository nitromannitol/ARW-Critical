/-
The stabilization of a finite set is a reading of the instructions (l.1109). The next instruction
is read at the first unstable site of `V`; once `V` is stable, unused instructions are read at a
site outside `V`.
-/
import ArwPoint.PiecesB
import ArwPoint.Toppling

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-- A function into any space which depends on finitely many instructions is measurable. -/
private lemma measurable_of_finite_dep {β : Type*} [MeasurableSpace β] (S : Finset (Site d × ℕ))
    (f : (Site d → ℕ → Instr d) → β)
    (hf : ∀ ω ω' : Site d → ℕ → Instr d, (∀ a ∈ S, ω a.1 a.2 = ω' a.1 a.2) → f ω = f ω') :
    Measurable f := by
  set ext : (S → Instr d) → Site d → ℕ → Instr d :=
    fun v y j => if h : (y, j) ∈ S then v ⟨(y, j), h⟩ else none with hext
  set π : (Site d → ℕ → Instr d) → S → Instr d := fun ω a => ω a.1.1 a.1.2 with hπ
  have hm : Measurable π :=
    measurable_pi_iff.2 fun a => (measurable_pi_apply a.1.2).comp (measurable_pi_apply a.1.1)
  have e : f = (fun v => f (ext v)) ∘ π := by
    funext ω
    refine hf _ _ fun a ha => ?_
    simp only [hext, hπ, dite_eq_left ha]
  rw [e]
  exact (measurable_of_countable _).comp hm

private lemma runList_prefix_congr (h : Site d → ℕ) (ω ω' : Site d → ℕ → Instr d)
    (l : List (Site d)) (hω : ∀ y j, j < l.count y → ω y j = ω' y j) :
    runList d (h, ω) l = runList d (h, ω') l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have e : runList d (h, ω) l = runList d (h, ω') l :=
      ih fun y j hj => hω y j (hj.trans_le (by rw [List.count_append]; omega))
    have ex : ω x (l.count x) = ω' x (l.count x) :=
      hω _ _ (by rw [List.count_append, List.count_singleton_self]; omega)
    rw [runList_snoc, runList_snoc, ← e]
    unfold toppleAt
    rw [runList_snd]
    dsimp only
    rw [ex]

/-- The first unstable site of `V` after the list `l`. -/
private noncomputable def pick (V : Finset (Site d)) (h : Site d → ℕ)
    (l : List (Site d)) (ω : Site d → ℕ → Instr d) : Option (Site d) :=
  V.toList.find? fun x => decide (0 < actives ((runList d (h, ω) l).1 x))

private noncomputable def extend (V : Finset (Site d)) (h : Site d → ℕ)
    (ω : Site d → ℕ → Instr d) (l : List (Site d)) : List (Site d) :=
  (pick V h l ω).elim l fun x => l ++ [x]

private noncomputable def readList (V : Finset (Site d)) (h : Site d → ℕ)
    (ω : Site d → ℕ → Instr d) : ℕ → List (Site d)
  | 0 => []
  | n + 1 => extend V h ω (readList V h ω n)

private noncomputable def address (V : Finset (Site d)) (h : Site d → ℕ) (z0 : Site d) (n : ℕ)
    (l : List (Site d)) (ω : Site d → ℕ → Instr d) : Site d × ℕ :=
  (pick V h l ω).elim (z0, n) fun x => (x, l.count x)

private lemma pick_some {V : Finset (Site d)} {h : Site d → ℕ} {l : List (Site d)}
    {ω : Site d → ℕ → Instr d} {x : Site d} (e : pick V h l ω = some x) :
    x ∈ V ∧ 0 < actives ((runList d (h, ω) l).1 x) := by
  unfold pick at e
  have h1 := List.find?_some e
  exact ⟨Finset.mem_toList.1 (List.mem_of_find?_eq_some e), of_decide_eq_true h1⟩

private lemma pick_none {V : Finset (Site d)} {h : Site d → ℕ} {l : List (Site d)}
    {ω : Site d → ℕ → Instr d} (e : pick V h l ω = none) :
    ∀ x ∈ V, actives ((runList d (h, ω) l).1 x) = 0 := by
  intro x hx
  have := List.find?_eq_none.1 e x (Finset.mem_toList.2 hx)
  simpa using this

private lemma pick_congr (V : Finset (Site d)) (h : Site d → ℕ) (l : List (Site d))
    (ω ω' : Site d → ℕ → Instr d) (hω : ∀ y j, j < l.count y → ω y j = ω' y j) :
    pick V h l ω = pick V h l ω' := by
  unfold pick
  rw [runList_prefix_congr h ω ω' l hω]

private lemma measurable_pick {β : Type*} [MeasurableSpace β] (V : Finset (Site d))
    (h : Site d → ℕ) (l : List (Site d)) (g : Option (Site d) → β) :
    Measurable fun ω => g (pick V h l ω) := by
  refine measurable_of_finite_dep (l.toFinset ×ˢ Finset.range l.length) _ fun ω ω' hω => ?_
  rw [pick_congr V h l ω ω' fun y j hj => hω (y, j) (Finset.mem_product.2
    ⟨List.mem_toFinset.2 (List.count_pos_iff.1 ((Nat.zero_le j).trans_lt hj)),
      Finset.mem_range.2 (hj.trans_le List.count_le_length)⟩)]

theorem ReadStab_holds : ReadStab := by
  intro d _ V h
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  have : Infinite (Site d) := inferInstanceAs (Infinite (Fin d → ℤ))
  obtain ⟨z0, hz0⟩ := Infinite.exists_notMem_finset V
  set L := readList V h with hL
  set next : (Site d → ℕ → Instr d) → ℕ → Site d × ℕ :=
    fun ω n => address V h z0 n (L ω n) ω with hnext
  have hsucc : ∀ ω n, L ω (n + 1) = extend V h ω (L ω n) := fun ω n => rfl
  have hmono : ∀ ω n m, n ≤ m → L ω n <+: L ω m := by
    intro ω n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ m _ ih =>
      refine ih.trans ?_
      rw [hsucc]
      unfold extend
      cases pick V h (L ω m) ω with
      | none => exact List.prefix_rfl
      | some x => exact List.prefix_append _ _
  have hlegal : ∀ ω n, Legal d V (h, ω) (L ω n) := by
    intro ω n
    induction n with
    | zero => exact legal_nil _ _
    | succ n ih =>
      rw [hsucc]
      unfold extend
      cases e : pick V h (L ω n) ω with
      | none => exact ih
      | some x => exact (legal_snoc _ _ _ _).2 ⟨ih, pick_some e⟩
  refine ⟨next, ⟨fun n => ?_, fun ω n m hnm => ?_, fun ω ω' n hag => ?_⟩, fun ω hfin => ?_⟩
  · -- measurability
    let : MeasurableSpace (List (Site d)) := ⊤
    have hLm : ∀ n, Measurable fun ω => L ω n := by
      intro n
      induction n with
      | zero => exact measurable_const
      | succ n ih =>
        have h2 : Measurable fun p : List (Site d) × (Site d → ℕ → Instr d) =>
            extend V h p.2 p.1 :=
          measurable_from_prod_countable_right fun l =>
            measurable_pick V h l fun o => o.elim l fun x => l ++ [x]
        exact h2.comp (ih.prodMk measurable_id)
    have h2 : Measurable fun p : List (Site d) × (Site d → ℕ → Instr d) =>
        address V h z0 n p.1 p.2 :=
      measurable_from_prod_countable_right fun l =>
        measurable_pick V h l fun o => o.elim (z0, n) fun x => (x, l.count x)
    exact h2.comp ((hLm n).prodMk measurable_id)
  · -- injective
    have key : ∀ n m, n < m → next ω n ≠ next ω m := by
      intro n m hlt heq
      simp only [hnext, address] at heq
      cases e : pick V h (L ω n) ω with
      | none =>
        cases e' : pick V h (L ω m) ω with
        | none =>
          simp only [e, e', Option.elim_none] at heq
          exact hlt.ne (Prod.ext_iff.1 heq).2
        | some y =>
          simp only [e, e', Option.elim_none, Option.elim_some] at heq
          have h1 : z0 = y := (Prod.ext_iff.1 heq).1
          exact hz0 (h1 ▸ (pick_some e').1)
      | some x =>
        cases e' : pick V h (L ω m) ω with
        | none =>
          simp only [e, e', Option.elim_none, Option.elim_some] at heq
          have h1 : x = z0 := (Prod.ext_iff.1 heq).1
          exact hz0 (h1 ▸ (pick_some e).1)
        | some y =>
          simp only [e, e', Option.elim_some] at heq
          have hxy : x = y := (Prod.ext_iff.1 heq).1
          have hc : (L ω n).count x = (L ω m).count y := (Prod.ext_iff.1 heq).2
          subst hxy
          have h1 : L ω (n + 1) = L ω n ++ [x] := by
            rw [hsucc]
            unfold extend
            rw [e]
            rfl
          have h2 := ((hmono ω (n + 1) m hlt).sublist).count_le x
          rw [h1, List.count_append, List.count_singleton_self] at h2
          omega
    rcases lt_trichotomy n m with hlt | heq | hlt
    exacts [absurd hnm (key n m hlt), heq, absurd hnm.symm (key m n hlt)]
  · -- adapted
    have key : ∀ k ≤ n, L ω k = L ω' k ∧
        ∀ y j, j < (L ω k).count y → ω y j = ω' y j := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨rfl, fun y j hj => by simp [hL, readList] at hj⟩
      | succ k ih =>
        intro hk
        obtain ⟨e1, e2⟩ := ih (by omega)
        have ep : pick V h (L ω k) ω = pick V h (L ω' k) ω' := by
          rw [← e1]
          exact pick_congr V h _ ω ω' e2
        have e3 : L ω (k + 1) = L ω' (k + 1) := by
          rw [hsucc, hsucc]
          unfold extend
          rw [← ep, ← e1]
        refine ⟨e3, fun y j hj => ?_⟩
        rw [hsucc] at hj
        unfold extend at hj
        cases e : pick V h (L ω k) ω with
        | none =>
          rw [e] at hj
          exact e2 y j hj
        | some x =>
          rw [e] at hj
          replace hj : j < (L ω k ++ [x]).count y := hj
          rw [List.count_append] at hj
          by_cases hj' : j < (L ω k).count y
          · exact e2 y j hj'
          have hxy : x = y := by
            by_contra hne
            rw [List.count_singleton, ite_eq_right (by simpa using hne)] at hj
            omega
          subst hxy
          rw [List.count_singleton_self] at hj
          have hjc : j = (L ω k).count x := by omega
          have ha := hag k (by omega)
          simp only [hnext, address, e] at ha
          rw [hjc]
          exact ha
    obtain ⟨e1, e2⟩ := key n le_rfl
    simp only [hnext, address]
    rw [← e1, pick_congr V h _ ω ω' e2]
  · -- the sum
    have hstable : ∃ n0, pick V h (L ω n0) ω = none := by
      by_contra hcon
      push Not at hcon
      have hlen : ∀ n, n ≤ (L ω n).length := by
        intro n
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (hcon n)
          rw [hsucc]
          unfold extend
          rw [e]
          change n + 1 ≤ (L ω n ++ [x]).length
          rw [List.length_append, List.length_singleton]
          omega
      set N := ∑ x ∈ V, (odoV d V (h, ω) x).toNat with hN
      have hle : (L ω (N + 1)).length ≤ N := by
        have hl := hlegal ω (N + 1)
        rw [← List.sum_toFinset_count_eq_length]
        refine le_trans (Finset.sum_le_sum_of_subset fun x hx =>
          legal_mem hl x (List.mem_toFinset.1 hx)) (Finset.sum_le_sum fun x _ => ?_)
        have h1 : ((L ω (N + 1)).count x : ℕ∞) ≤ odoV d V (h, ω) x :=
          le_iSup₂_of_le _ hl le_rfl
        rw [← ENat.natCast_toNat (hfin x)] at h1
        exact_mod_cast h1
      have := hlen (N + 1)
      omega
    obtain ⟨n0, hn0⟩ := hstable
    have hconst : ∀ n, n0 ≤ n → L ω n = L ω n0 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n _ ih =>
        rw [hsucc, ih]
        unfold extend
        rw [hn0]
        rfl
    refine eventually_atTop.2 ⟨n0, fun n hn g _ hg => ?_⟩
    have hsum : ∀ k, ∑ i ∈ Finset.range k, g (next ω i).1 (ω (next ω i).1 (next ω i).2)
        = ∑ x ∈ V, ∑ j ∈ Finset.range ((L ω k).count x), g x (ω x j) := by
      intro k
      induction k with
      | zero => simp [hL, readList]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, hsucc]
        unfold extend
        cases e : pick V h (L ω k) ω with
        | none =>
          have hz : next ω k = (z0, k) := by simp only [hnext, address, e, Option.elim_none]
          rw [hz, hg z0 hz0, add_zero]
          rfl
        | some x =>
          have hz : next ω k = (x, (L ω k).count x) := by
            simp only [hnext, address, e, Option.elim_some]
          have hx := (pick_some e).1
          rw [hz]
          change _ = ∑ y ∈ V, ∑ j ∈ Finset.range ((L ω k ++ [x]).count y), g y (ω y j)
          have : ∀ y, ∑ j ∈ Finset.range ((L ω k ++ [x]).count y), g y (ω y j)
              = (∑ j ∈ Finset.range ((L ω k).count y), g y (ω y j))
                + if x = y then g x (ω x ((L ω k).count x)) else 0 := by
            intro y
            by_cases hxy : x = y
            · subst hxy
              rw [List.count_append, List.count_singleton_self, Finset.sum_range_succ,
                ite_eq_left rfl]
            · rw [List.count_append, List.count_singleton, ite_eq_right (by simpa using hxy),
                add_zero, ite_eq_right hxy, add_zero]
          simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hx]
    rw [hsum n]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hst : ∀ y ∈ V, actives ((runList d (h, ω) (L ω n)).1 y) = 0 := by
      rw [hconst n hn]
      exact pick_none hn0
    rw [odoV_eq_count V (h, ω) (L ω n) (hlegal ω n) hst x, ENat.toNat_natCast]

end ArwPoint
