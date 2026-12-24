/-
The walk on the torus of side `2 n + 2` is the walk on `ℤ^d` as long as it does not wrap (o.488).
The environment read off `ℤ^d` has the torus law, and a legal sequence of topplings on one side
is the image of a legal sequence on the other side while no jump leaves the box.
-/
import ArwDensity.StackProb
import HighDimSeeded.Lower.Cuts.Limit
import HighDimSeeded.Proofs.Shared.Counts

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold ArwHighDim.Seeded.Counts
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The site of the torus below a site of `ℤ^d`. -/
private def projT (n : ℕ) (y : Site d) : Torus d n := fun i => (y i : ZMod (2 * n + 2))

private lemma projT_liftT (x : Torus d n) : projT n (liftT x) = x :=
  funext fun _ => ZMod.coe_valMinAbs _

private lemma liftT_injective : Function.Injective (liftT : Torus d n → Site d) :=
  Function.LeftInverse.injective projT_liftT

private lemma liftT_projT (y : Site d) (h : ∀ i, (y i).natAbs ≤ n) : liftT (projT n y) = y := by
  funext i
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  have := h i
  constructor <;> push_cast <;> omega

private lemma projT_nbr (y : Site d) (e : Fin d × Bool) :
    projT n (nbr y e) = tstep (projT n y) e := by
  funext i
  unfold projT nbr tstep
  by_cases h : i = e.1
  · subst h
    rw [Function.update_self, Function.update_self]
    split_ifs <;> push_cast <;> ring
  · rw [Function.update_of_ne h, Function.update_of_ne h]

/-- Reading a product measure along an injective map of the indices. -/
private lemma mp_comp {ι κ X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : κ → ι) (hf : Function.Injective f) :
    MeasurePreserving (fun (g : ι → X) k => g (f k)) (Measure.infinitePi fun _ => μ)
      (Measure.infinitePi fun _ => μ) := by
  classical
  have hm : Measurable fun (g : ι → X) k => g (f k) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hpre : (fun (g : ι → X) k => g (f k)) ⁻¹' Set.pi s t
      = Set.pi (s.image f) (Function.extend f t fun _ => Set.univ) := by
    ext g
    simp [hf.extend_apply]
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i), hpre,
    Measure.infinitePi_pi, Finset.prod_image hf.injOn]
  · simp [hf.extend_apply]
  · intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
    rw [hf.extend_apply]
    exact ht k

private lemma mp_torusEnv {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (torusEnv d n) (lawK d lam r p) (lawT d n lam r p) := by
  have hI : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hA : IsProbabilityMeasure (coin r) := by
    have : coin01 r = coin r := by rw [coin01, min_eq_left hr.2, max_eq_right hr.1]
    rw [← this]
    infer_instance
  exact ((mp_comp (coin r) liftT liftT_injective).prod
      (mp_comp (Measure.infinitePi fun _ : ℕ => instrLaw d lam) liftT liftT_injective)).prod
    (mp_comp (Measure.infinitePi fun _ : ℕ => coin01 p) liftT liftT_injective)

/-- The state on the torus is the state on `ℤ^d` read on the box. -/
private def Corr (s : (Site d → Option ℕ) × (Site d → ℕ))
    (t : (Torus d n → Option ℕ) × (Torus d n → ℕ)) : Prop :=
  (∀ z, t.1 z = s.1 (liftT z)) ∧ ∀ z, t.2 z = s.2 (liftT z)

private lemma corr_update {β : Type} {f : Site d → β} {g : Torus d n → β}
    (h : ∀ z, g z = f (liftT z)) {x : Site d} (hx : liftT (projT n x) = x) (v : β)
    (z : Torus d n) :
    Function.update g (projT n x) v z = Function.update f x v (liftT z) := by
  by_cases hz : z = projT n x
  · subst hz
    rw [hx, Function.update_self, Function.update_self]
  · have : liftT z ≠ x := fun e => hz (by rw [← e, projT_liftT])
    rw [Function.update_of_ne hz, Function.update_of_ne this, h]

private lemma corr_topple (κ : KEnv d) {s : (Site d → Option ℕ) × (Site d → ℕ)}
    {t : (Torus d n → Option ℕ) × (Torus d n → ℕ)} (h : Corr s t) (y : Site d)
    (hy : liftT (projT n y) = y)
    (hj : ∀ e, κ.1.2 y (s.2 y) = some e → liftT (projT n (nbr y e)) = nbr y e) :
    Corr (toppleK nbr κ s y) (toppleK tstep (torusEnv d n κ) t (projT n y)) := by
  have hc : t.2 (projT n y) = s.2 y := by rw [h.2, hy]
  have h1 : t.1 (projT n y) = s.1 y := by rw [h.1, hy]
  refine ⟨fun z => ?_, fun z => ?_⟩
  · change useK tstep (projT n y) ((torusEnv d n κ).1.2 (projT n y) (t.2 (projT n y)))
        ((torusEnv d n κ).2 (projT n y) (t.2 (projT n y))) t.1 z
      = useK nbr y (κ.1.2 y (s.2 y)) (κ.2 y (s.2 y)) s.1 (liftT z)
    have e1 : (torusEnv d n κ).1.2 (projT n y) (t.2 (projT n y)) = κ.1.2 y (s.2 y) := by
      change κ.1.2 (liftT (projT n y)) _ = _
      rw [hy, hc]
    have e2 : (torusEnv d n κ).2 (projT n y) (t.2 (projT n y)) = κ.2 y (s.2 y) := by
      change κ.2 (liftT (projT n y)) _ = _
      rw [hy, hc]
    rw [e1, e2]
    cases hi : κ.1.2 y (s.2 y) with
    | none =>
      simp only [useK]
      rw [h1]
      exact corr_update h.1 hy _ z
    | some e =>
      have hw := hj e hi
      simp only [useK]
      rw [h1, ← projT_nbr]
      have h2 := corr_update h.1 hy (some (actives (s.1 y) - 1))
      split_ifs
      · rw [h2 (projT n (nbr y e)), hw]
        exact corr_update h2 hw _ z
      · exact h2 z
  · change Function.update t.2 (projT n y) (t.2 (projT n y) + 1) z
      = Function.update s.2 y (s.2 y + 1) (liftT z)
    rw [hc]
    exact corr_update h.2 hy _ z

private lemma liftT_zero : liftT (0 : Torus d n) = 0 := funext fun _ => ZMod.valMinAbs_zero _

private lemma corr_init (a : Site d → Bool) :
    Corr (initK (Finsupp.single (0 : Site d) 1) a, fun _ => 0)
      (initK (Finsupp.single (0 : Torus d n) 1) (fun x => a (liftT x)), fun _ => 0) := by
  classical
  refine ⟨fun z => ?_, fun _ => rfl⟩
  have h : Finsupp.single (0 : Torus d n) 1 z = Finsupp.single (0 : Site d) 1 (liftT z) := by
    have : (0 : Torus d n) = z ↔ (0 : Site d) = liftT z := by
      rw [← liftT_zero (n := n)]
      exact liftT_injective.eq_iff.symm
    simp only [Finsupp.single_apply, this]
  simp only [initK, h]

private lemma actives_arrive_pos (o : Option ℕ) : 0 < actives (arrive o) := by
  cases o <;> simp [arrive, actives]

private lemma legalK_snoc {V : Type} [DecidableEq V] {nxt : V → Fin d × Bool → V} {α : V →₀ ℕ}
    {κ : KEnvV V d} {l : List V} {y : V} :
    LegalK nxt α κ (l ++ [y]) ↔
      LegalK nxt α κ l ∧ 0 < actives ((runListK nxt α κ l).1 y) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by simp; omega)
      rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h1, h2⟩ k hk
    rcases lt_or_ge k l.length with h | h
    · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]
      exact h1 k h
    · have : k = l.length := by
        simp at hk
        omega
      subst this
      simpa using h2

/-- A legal sequence on `ℤ^d` which has not wrapped, with the set `A` of the sites which have held
an active particle along it. -/
private structure Good (κ : KEnv d) (n : ℕ) (l : List (Site d)) (A : Finset (Site d)) : Prop where
  legZ : LegalK nbr (Finsupp.single 0 1) κ l
  legT : LegalK tstep (Finsupp.single 0 1) (torusEnv d n κ) (l.map (projT n))
  corr : Corr (runListK nbr (Finsupp.single 0 1) κ l)
    (runListK tstep (Finsupp.single 0 1) (torusEnv d n κ) (l.map (projT n)))
  jumps : jumpCountK (torusEnv d n κ) (l.map (projT n)) = jumpCountK κ l
  lift : ∀ x ∈ A, liftT (projT n x) = x
  visZ : ∀ x ∈ A, x ∈ VisitedK nbr (Finsupp.single 0 1) κ
  visT : ∀ x ∈ A, projT n x ∈ VisitedK tstep (Finsupp.single 0 1) (torusEnv d n κ)
  act : ∀ x, 0 < actives ((runListK nbr (Finsupp.single 0 1) κ l).1 x) → x ∈ A
  conn : ∀ x ∈ A, ∀ i, ∀ k ≤ (x i).natAbs, ∃ z ∈ A, (z i).natAbs = k
  card : A.card ≤ jumpCountK κ l + 1

private lemma good_nil (κ : KEnv d) : Good κ n [] {0} := by
  have hc : Corr (runListK nbr (Finsupp.single 0 1) κ [])
      (runListK tstep (Finsupp.single 0 1) (torusEnv d n κ) []) := corr_init κ.1.1
  have hZ : LegalK nbr (Finsupp.single (0 : Site d) 1) κ [] := fun k h => by simp at h
  have hT : LegalK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ) [] :=
    fun k h => by simp at h
  have h0 : liftT (projT n (0 : Site d)) = 0 := liftT_projT _ (by simp)
  have ha : 0 < actives ((runListK nbr (Finsupp.single 0 1) κ []).1 (0 : Site d)) := by
    change 0 < actives (arrive^[Finsupp.single (0 : Site d) 1 0] _)
    rw [Finsupp.single_eq_same]
    exact actives_arrive_pos _
  refine ⟨hZ, hT, hc, by simp [jumpCountK], by simpa, ?_, ?_, ?_, ?_, by simp [jumpCountK]⟩
  · simpa using ⟨[], hZ, ha⟩
  · simp only [Finset.mem_singleton, forall_eq]
    refine ⟨[], hT, ?_⟩
    rw [hc.1, h0]
    exact ha
  · intro x hx
    by_contra h
    rw [Finset.mem_singleton] at h
    change 0 < actives (arrive^[Finsupp.single (0 : Site d) 1 x] _) at hx
    rw [Finsupp.single_eq_of_ne h] at hx
    revert hx
    simp only [Function.iterate_zero, id_eq]
    split_ifs <;> simp [actives]
  · simp

private lemma good_size {κ : KEnv d} {l : List (Site d)} {A : Finset (Site d)}
    (g : Good κ n l A) {y : Site d} (hy : y ∈ A) (i : Fin d) : (y i).natAbs < A.card := by
  have h : Finset.range ((y i).natAbs + 1) ⊆ A.image fun z => (z i).natAbs := fun k hk => by
    rw [Finset.mem_image]
    exact g.conn y hy i k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  simpa using (Finset.card_le_card h).trans Finset.card_image_le

/-- One more toppling. Both sequences stay legal with the same number of jumps, and `Good` goes on
if a jump from `y` stays in the box. -/
private lemma good_step {κ : KEnv d} {l : List (Site d)} {A : Finset (Site d)}
    (g : Good κ n l A) {y : Site d}
    (hy : 0 < actives ((runListK nbr (Finsupp.single 0 1) κ l).1 y)) :
    LegalK nbr (Finsupp.single 0 1) κ (l ++ [y]) ∧
    LegalK tstep (Finsupp.single 0 1) (torusEnv d n κ) ((l ++ [y]).map (projT n)) ∧
    jumpCountK (torusEnv d n κ) ((l ++ [y]).map (projT n)) = jumpCountK κ (l ++ [y]) ∧
    ((∀ e, κ.1.2 y (l.count y) = some e → liftT (projT n (nbr y e)) = nbr y e) →
      ∃ A', Good κ n (l ++ [y]) A') := by
  have hyA := g.act y hy
  have hyl := g.lift y hyA
  have hcnt : (l.map (projT n)).count (projT n y) = l.count y := by
    rw [← run_count (nxt := tstep) (α := Finsupp.single 0 1) (torusEnv d n κ),
      ← run_count (nxt := nbr) (α := Finsupp.single 0 1) κ, g.corr.2, hyl]
  have hins : (torusEnv d n κ).1.2 (projT n y) ((l.map (projT n)).count (projT n y))
      = κ.1.2 y (l.count y) := by
    change κ.1.2 (liftT (projT n y)) _ = _
    rw [hyl, hcnt]
  have hZ : LegalK nbr (Finsupp.single 0 1) κ (l ++ [y]) := legalK_snoc.2 ⟨g.legZ, hy⟩
  have hT : LegalK tstep (Finsupp.single 0 1) (torusEnv d n κ) ((l ++ [y]).map (projT n)) := by
    rw [List.map_append, List.map_singleton]
    exact legalK_snoc.2 ⟨g.legT, by rw [g.corr.1, hyl]; exact hy⟩
  have hJ : jumpCountK (torusEnv d n κ) ((l ++ [y]).map (projT n))
      = jumpCountK κ (l ++ [y]) := by
    rw [List.map_append, List.map_singleton, jumpCount_append, jumpCount_append, g.jumps, hins]
  refine ⟨hZ, hT, hJ, fun hj => ?_⟩
  have hc : Corr (runListK nbr (Finsupp.single 0 1) κ (l ++ [y]))
      (runListK tstep (Finsupp.single 0 1) (torusEnv d n κ) ((l ++ [y]).map (projT n))) := by
    rw [List.map_append, List.map_singleton, run_append, run_append]
    exact corr_topple κ g.corr y hyl fun e he => hj e (by rwa [run_count] at he)
  have hrun := run_fst_append (nxt := nbr) (α := Finsupp.single 0 1) κ l y
  have hcard := g.card
  have hkeep : (∀ x, 0 < actives ((runListK nbr (Finsupp.single 0 1) κ (l ++ [y])).1 x) →
      x ∈ A) → ∃ A', Good κ n (l ++ [y]) A' := fun h =>
    ⟨A, hZ, hT, hc, hJ, g.lift, g.visZ, g.visT, h, g.conn, by
      rw [jumpCount_append]
      omega⟩
  cases hi : κ.1.2 y (l.count y) with
  | none =>
    refine hkeep fun x hx => ?_
    by_cases hxy : x = y
    · exact hxy ▸ hyA
    rw [hrun, hi] at hx
    simp only [useK, Function.update_of_ne hxy] at hx
    exact g.act x hx
  | some e =>
    have hw := hj e hi
    cases hk : κ.2 y (l.count y) with
    | false =>
      refine hkeep fun x hx => ?_
      by_cases hxy : x = y
      · exact hxy ▸ hyA
      rw [hrun, hi, hk] at hx
      simp only [useK, Bool.false_eq_true, ite_false, Function.update_of_ne hxy] at hx
      exact g.act x hx
    | true =>
      have hwa : 0 < actives
          ((runListK nbr (Finsupp.single 0 1) κ (l ++ [y])).1 (nbr y e)) := by
        rw [hrun, hi, hk]
        simp only [useK, ite_true, Function.update_self]
        exact actives_arrive_pos _
      refine ⟨insert (nbr y e) A, hZ, hT, hc, hJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (Finset.forall_mem_insert _ _ _).2 ⟨hw, g.lift⟩
      · exact (Finset.forall_mem_insert _ _ _).2 ⟨⟨_, hZ, hwa⟩, g.visZ⟩
      · refine (Finset.forall_mem_insert _ _ _).2 ⟨⟨_, hT, ?_⟩, g.visT⟩
        rw [hc.1, hw]
        exact hwa
      · intro x hx
        rw [Finset.mem_insert]
        by_cases hxw : x = nbr y e
        · exact Or.inl hxw
        refine Or.inr ?_
        by_cases hxy : x = y
        · exact hxy ▸ hyA
        rw [hrun, hi, hk] at hx
        simp only [useK, ite_true, Function.update_of_ne hxw,
          Function.update_of_ne hxy] at hx
        exact g.act x hx
      · refine (Finset.forall_mem_insert _ _ _).2 ⟨fun i k hk' => ?_, fun x hx i k hk' => ?_⟩
        · have hstep : (nbr y e i).natAbs ≤ (y i).natAbs + 1 := by
            unfold nbr
            rw [Function.update_apply]
            split_ifs with h1 <;> (try subst h1) <;> omega
          by_cases hky : k ≤ (y i).natAbs
          · obtain ⟨z, hz, hzk⟩ := g.conn y hyA i k hky
            exact ⟨z, Finset.mem_insert_of_mem hz, hzk⟩
          · exact ⟨_, Finset.mem_insert_self _ _, by omega⟩
        · obtain ⟨z, hz, hzk⟩ := g.conn x hx i k hk'
          exact ⟨z, Finset.mem_insert_of_mem hz, hzk⟩
      · have := Finset.card_insert_le (nbr y e) A
        rw [jumpCount_append, ite_eq_left (by rw [hi]; simp)]
        omega

/-- A jump from a site whose coordinates are smaller than `n` stays in the box. -/
private lemma lift_nbr (y : Site d) (h : ∀ i, (y i).natAbs < n) (e : Fin d × Bool) :
    liftT (projT n (nbr y e)) = nbr y e := by
  refine liftT_projT _ fun i => ?_
  have := h i
  unfold nbr
  rw [Function.update_apply]
  split_ifs with h1 <;> (try subst h1) <;> omega

private lemma card_le_of_subset {X : Type*} {A : Finset X} {S : Set X} {m : ℕ}
    (h : ∀ x ∈ A, x ∈ S) (hS : S.encard ≤ (m : ℕ∞)) : A.card ≤ m := by
  have := (Set.encard_le_encard (s := (A : Set X)) h).trans hS
  rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at this

private lemma card_le_of_torus {κ : KEnv d} {l : List (Site d)} {A : Finset (Site d)}
    (g : Good κ n l A) {m : ℕ}
    (h : RK tstep (Finsupp.single 0 1) (torusEnv d n κ) ≤ (m : ℕ∞)) : A.card ≤ m := by
  classical
  have hinj : Set.InjOn (projT n) (A : Set (Site d)) := fun a ha b hb hab => by
    rw [← g.lift a ha, ← g.lift b hb, hab]
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_of_subset (fun z hz => ?_) h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  exact g.visT x hx

private lemma range_torus_le {κ : KEnv d} {m : ℕ} (hm : m ≤ n)
    (h : RK tstep (Finsupp.single 0 1) (torusEnv d n κ) ≤ (m : ℕ∞)) :
    RK nbr (Finsupp.single (0 : Site d) 1) κ
      ≤ RK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ) := by
  have key : ∀ l, LegalK nbr (Finsupp.single 0 1) κ l → ∃ A, Good κ n l A := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact fun _ => ⟨_, good_nil κ⟩
    | append_singleton l y ih =>
      intro hl
      obtain ⟨hl1, hy⟩ := legalK_snoc.1 hl
      obtain ⟨A, g⟩ := ih hl1
      refine (good_step g hy).2.2.2 fun e _ => lift_nbr y (fun i => ?_) e
      exact (good_size g (g.act y hy) i).trans_le ((card_le_of_torus g h).trans hm)
  refine (Set.encard_le_encard (t := liftT '' VisitedK tstep (Finsupp.single 0 1)
    (torusEnv d n κ)) fun x hx => ?_).trans (Set.encard_image_le _ _)
  obtain ⟨l, hl, ha⟩ := hx
  obtain ⟨A, g⟩ := key l hl
  have hxA := g.act x ha
  exact ⟨projT n x, g.visT x hxA, g.lift x hxA⟩

private lemma range_site_le {κ : KEnv d} {m : ℕ} (hm : m ≤ n)
    (h : RK nbr (Finsupp.single (0 : Site d) 1) κ ≤ (m : ℕ∞)) :
    RK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ)
      ≤ RK nbr (Finsupp.single (0 : Site d) 1) κ := by
  have key : ∀ l', LegalK tstep (Finsupp.single 0 1) (torusEnv d n κ) l' →
      ∃ l A, Good κ n l A ∧ l.map (projT n) = l' := by
    intro l'
    induction l' using List.reverseRecOn with
    | nil => exact fun _ => ⟨[], _, good_nil κ, rfl⟩
    | append_singleton l' z ih =>
      intro hl
      obtain ⟨hl1, hz⟩ := legalK_snoc.1 hl
      obtain ⟨l, A, g, rfl⟩ := ih hl1
      rw [g.corr.1] at hz
      obtain ⟨A', g'⟩ := (good_step g hz).2.2.2 fun e _ => lift_nbr _ (fun i =>
        (good_size g (g.act _ hz) i).trans_le ((card_le_of_subset g.visZ h).trans hm)) e
      exact ⟨_, A', g', by rw [List.map_append, List.map_singleton, projT_liftT]⟩
  refine (Set.encard_le_encard (t := projT n '' VisitedK nbr (Finsupp.single 0 1) κ)
    fun z hz => ?_).trans (Set.encard_image_le _ _)
  obtain ⟨l', hl, ha⟩ := hz
  obtain ⟨l, A, g, rfl⟩ := key l' hl
  rw [g.corr.1] at ha
  exact ⟨liftT z, ⟨l, g.legZ, ha⟩, projT_liftT z⟩

/-- While at most `m` jumps were made, a jump from the next toppled site stays in the box. -/
private lemma step_of_jumps {κ : KEnv d} {l : List (Site d)} {A : Finset (Site d)}
    (g : Good κ n l A) {y : Site d}
    (hy : 0 < actives ((runListK nbr (Finsupp.single 0 1) κ l).1 y)) {m : ℕ} (hm : m ≤ n)
    (h : jumpCountK κ (l ++ [y]) ≤ m) : ∃ A', Good κ n (l ++ [y]) A' := by
  refine (good_step g hy).2.2.2 fun e he => lift_nbr y (fun i => ?_) e
  rw [jumpCount_append, ite_eq_left (by rw [he]; simp)] at h
  have h1 := good_size g (g.act y hy) i
  have h2 := g.card
  omega

private lemma jumps_torus {κ : KEnv d} {m : ℕ} (hm : m ≤ n)
    (h : (m : ℕ∞) < JK nbr (Finsupp.single (0 : Site d) 1) κ) :
    (m : ℕ∞) < JK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ) := by
  have key : ∀ l, LegalK nbr (Finsupp.single 0 1) κ l →
      (∃ A, Good κ n l A ∧ jumpCountK κ l ≤ m) ∨
        (m : ℕ∞) < JK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact fun _ => Or.inl ⟨_, good_nil κ, by simp [jumpCountK]⟩
    | append_singleton l y ih =>
      intro hl
      obtain ⟨hl1, hy⟩ := legalK_snoc.1 hl
      rcases ih hl1 with ⟨A, g, -⟩ | hbig
      swap
      · exact Or.inr hbig
      by_cases hj : jumpCountK κ (l ++ [y]) ≤ m
      · obtain ⟨A', g'⟩ := step_of_jumps g hy hm hj
        exact Or.inl ⟨A', g', hj⟩
      obtain ⟨-, hT, hJ, -⟩ := good_step g hy
      refine Or.inr (lt_iSup_iff.2 ⟨_, lt_iSup_iff.2 ⟨hT, ?_⟩⟩)
      rw [hJ, Nat.cast_lt]
      omega
  obtain ⟨l, hl⟩ := lt_iSup_iff.1 h
  obtain ⟨hl, hj⟩ := lt_iSup_iff.1 hl
  rcases key l hl with ⟨A, -, hle⟩ | hbig
  · rw [Nat.cast_lt] at hj
    omega
  · exact hbig

private lemma jumps_site {κ : KEnv d} {m : ℕ} (hm : m ≤ n)
    (h : (m : ℕ∞) < JK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ)) :
    (m : ℕ∞) < JK nbr (Finsupp.single (0 : Site d) 1) κ := by
  have key : ∀ l', LegalK tstep (Finsupp.single 0 1) (torusEnv d n κ) l' →
      (∃ l A, Good κ n l A ∧ l.map (projT n) = l' ∧ jumpCountK κ l ≤ m) ∨
        (m : ℕ∞) < JK nbr (Finsupp.single (0 : Site d) 1) κ := by
    intro l'
    induction l' using List.reverseRecOn with
    | nil => exact fun _ => Or.inl ⟨[], _, good_nil κ, rfl, by simp [jumpCountK]⟩
    | append_singleton l' z ih =>
      intro hl
      obtain ⟨hl1, hz⟩ := legalK_snoc.1 hl
      rcases ih hl1 with ⟨l, A, g, rfl, -⟩ | hbig
      swap
      · exact Or.inr hbig
      rw [g.corr.1] at hz
      have hmap : (l ++ [liftT z]).map (projT n) = l.map (projT n) ++ [z] := by
        rw [List.map_append, List.map_singleton, projT_liftT]
      by_cases hj : jumpCountK κ (l ++ [liftT z]) ≤ m
      · obtain ⟨A', g'⟩ := step_of_jumps g hz hm hj
        exact Or.inl ⟨_, A', g', hmap, hj⟩
      obtain ⟨hZ, -⟩ := good_step g hz
      refine Or.inr (lt_iSup_iff.2 ⟨_, lt_iSup_iff.2 ⟨hZ, ?_⟩⟩)
      rw [Nat.cast_lt]
      omega
  obtain ⟨l', hl⟩ := lt_iSup_iff.1 h
  obtain ⟨hl, hj⟩ := lt_iSup_iff.1 hl
  rcases key l' hl with ⟨l, A, g, rfl, hle⟩ | hbig
  · rw [g.jumps, Nat.cast_lt] at hj
    omega
  · exact hbig

theorem TorusSame_holds : TorusSameStmt := by
  intro d n lam r p hd hlam hr _
  refine ⟨mp_torusEnv hd hlam hr, fun κ m hm => ⟨?_, ?_⟩⟩
  · rw [← not_le, ← not_le]
    exact not_congr ⟨fun h => (range_torus_le hm h).trans h,
      fun h => (range_site_le hm h).trans h⟩
  · exact ⟨jumps_site hm, jumps_torus hm⟩

end ArwHighDim.Seeded.Lower.LowerCut
