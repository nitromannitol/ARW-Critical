/-
The bits at sites which the weak run never reaches are untouched: changing them changes neither
the event nor anything the run does, so under the event they are still independent Bernoulli.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.Shared.RunK
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace Unvisited

section Walk

variable {V : Type} [DecidableEq V] {d : ℕ} {nxt : V → Fin d × Bool → V} {D H : Set V}
  {α : V →₀ ℕ} {κ κ' : KEnvV V d} {W : Finset V}

/-- The two environments differ at most in the initial sleepers on `W`. -/
private def Agree (W : Finset V) (κ κ' : KEnvV V d) : Prop :=
  κ'.1.2 = κ.1.2 ∧ κ'.2 = κ.2 ∧ ∀ y, y ∉ W → κ'.1.1 y = κ.1.1 y

omit [DecidableEq V] in
private lemma Agree.symm (h : Agree W κ κ') : Agree W κ' κ :=
  ⟨h.1.symm, h.2.1.symm, fun y hy => (h.2.2 y hy).symm⟩

lemma runListK_snoc (l : List V) (x : V) :
    runListK nxt α κ (l ++ [x]) = toppleK nxt κ (runListK nxt α κ l) x := by
  apply RunK.run_snoc

lemma legalW_snoc {l : List V} {x : V} :
    LegalW nxt D H α κ (l ++ [x]) ↔
      LegalW nxt D H α κ l ∧ x ∈ D ∧ keepsW H x < actives ((runListK nxt α κ l).1 x) :=
  RunK.legalW_snoc

/-- A site of `W` which is never reached has no particle of `α`. -/
private lemma alpha_zero {w : V} (h : actives ((runListK nxt α κ []).1 w) = 0) : α w = 0 := by
  by_contra h0
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have : (runListK nxt α κ []).1 w
      = arrive (arrive^[m] (if κ.1.1 w then none else some 0)) := by
    simp [runListK, initK, hm, Function.iterate_succ_apply']
  rw [this] at h
  generalize arrive^[m] (if κ.1.1 w then none else some 0) = o at h
  cases o <;> simp [arrive, actives] at h

/-- The initial state at a site without particle of `α`. -/
private lemma init_of_zero {w : V} (h : α w = 0) :
    (runListK nxt α κ []).1 w = if κ.1.1 w then none else some 0 := by
  simp [runListK, initK, h]

private lemma actives_init {w : V} (h : α w = 0) : actives ((runListK nxt α κ []).1 w) = 0 := by
  rw [init_of_zero h]
  split_ifs <;> rfl

/-- No legal list brings a particle to `W`. -/
private def Unreached (nxt : V → Fin d × Bool → V) (D H : Set V) (α : V →₀ ℕ) (κ : KEnvV V d)
    (W : Finset V) : Prop :=
  ∀ w ∈ W, w ∈ D ∧ α w = 0 ∧
    ∀ l, LegalW nxt D H α κ l → actives ((runListK nxt α κ l).1 w) = 0

private lemma unreached_of (hD : ∀ w ∈ W, w ∈ D)
    (h : ∀ w ∈ W, w ∉ VisitedW nxt D H α κ) : Unreached nxt D H α κ W := by
  intro w hw
  have hl : ∀ l, LegalW nxt D H α κ l → actives ((runListK nxt α κ l).1 w) = 0 := by
    intro l hl
    by_contra h0
    exact h w hw ⟨hD w hw, l, hl, Nat.pos_of_ne_zero h0⟩
  exact ⟨hD w hw, alpha_zero (hl [] fun k hk => by simp at hk), hl⟩

/-- A site of `W` keeps its initial state along every legal list. -/
private lemma state_init (hW : Unreached nxt D H α κ W) {w : V} (hw : w ∈ W) (l : List V) :
    LegalW nxt D H α κ l → (runListK nxt α κ l).1 w = (runListK nxt α κ []).1 w := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ => rfl
  | append_singleton l x ih =>
    intro hl
    have hz := (hW w hw).2.2 _ hl
    obtain ⟨hl0, -, hx⟩ := RunK.legalW_snoc.1 hl
    have hxw : w ≠ x := by
      rintro rfl
      have := (hW w hw).2.2 l hl0
      omega
    rw [← ih hl0]
    rw [RunK.run_snoc] at hz ⊢
    rcases hi : κ.1.2 x ((runListK nxt α κ l).2 x) with _ | e
    · simp only [toppleK, useK, hi]
      rw [Function.update_of_ne hxw]
    · simp only [toppleK, useK, hi] at hz ⊢
      split_ifs at hz ⊢ with hkeep
      · have hne : w ≠ nxt x e := by
          intro h
          rw [h, Function.update_self] at hz
          revert hz
          generalize Function.update (runListK nxt α κ l).1 x
            (some (actives ((runListK nxt α κ l).1 x) - 1)) (nxt x e) = o
          cases o <;> simp [arrive, actives]
        rw [Function.update_of_ne hne, Function.update_of_ne hxw]
      · rw [Function.update_of_ne hxw]

/-- A legal list of `κ` is legal for `κ'`, with the same state off `W` and the same counts. -/
private lemma transfer (hA : Agree W κ κ') (hW : Unreached nxt D H α κ W) (l : List V) :
    LegalW nxt D H α κ l →
      LegalW nxt D H α κ' l ∧
      (runListK nxt α κ' l).2 = (runListK nxt α κ l).2 ∧
      (∀ y, y ∉ W → (runListK nxt α κ' l).1 y = (runListK nxt α κ l).1 y) ∧
      ∀ w ∈ W, (runListK nxt α κ' l).1 w = (runListK nxt α κ' []).1 w := by
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨fun k hk => by simp at hk, rfl, fun y hy => ?_, fun w _ => rfl⟩
    simp [runListK, initK, hA.2.2 y hy]
  | append_singleton l x ih =>
    intro hl
    obtain ⟨hl0, hxD, hx⟩ := RunK.legalW_snoc.1 hl
    obtain ⟨hl0', hc, hoff, hon⟩ := ih hl0
    have hxW : x ∉ W := by
      intro h
      have := (hW x h).2.2 l hl0
      omega
    have hx' : keepsW H x < actives ((runListK nxt α κ' l).1 x) := by rwa [hoff x hxW]
    have hins : κ'.1.2 x ((runListK nxt α κ' l).2 x) = κ.1.2 x ((runListK nxt α κ l).2 x) := by
      rw [hA.1, hc]
    have hkeep : κ'.2 x ((runListK nxt α κ' l).2 x) = κ.2 x ((runListK nxt α κ l).2 x) := by
      rw [hA.2.1, hc]
    -- a retained jump does not end in `W`
    have htarget : ∀ e, κ.1.2 x ((runListK nxt α κ l).2 x) = some e →
        κ.2 x ((runListK nxt α κ l).2 x) = true → nxt x e ∉ W := by
      intro e he hk hmem
      have hz := (hW _ hmem).2.2 _ hl
      rw [RunK.run_snoc] at hz
      simp only [toppleK, useK, he, hk, ite_true, Function.update_self] at hz
      revert hz
      generalize Function.update (runListK nxt α κ l).1 x
        (some (actives ((runListK nxt α κ l).1 x) - 1)) (nxt x e) = o
      cases o <;> simp [arrive, actives]
    have hstep : ∀ y, y ∉ W → (runListK nxt α κ' (l ++ [x])).1 y
        = (runListK nxt α κ (l ++ [x])).1 y := by
      intro y hy
      rw [RunK.run_snoc, RunK.run_snoc]
      rcases hi : κ.1.2 x ((runListK nxt α κ l).2 x) with _ | e
      · simp only [toppleK, useK, hins, hi, Function.update_apply, hoff x hxW]
        split_ifs
        · rfl
        · exact hoff y hy
      · simp only [toppleK, useK, hins, hkeep, hi]
        have hu : ∀ z, z ∉ W →
            Function.update (runListK nxt α κ' l).1 x
                (some (actives ((runListK nxt α κ' l).1 x) - 1)) z
              = Function.update (runListK nxt α κ l).1 x
                (some (actives ((runListK nxt α κ l).1 x) - 1)) z := by
          intro z hz
          simp only [Function.update_apply, hoff x hxW]
          split_ifs
          · rfl
          · exact hoff z hz
        split_ifs with hk
        · have ht := htarget e hi hk
          rw [Function.update_apply, Function.update_apply _ (nxt x e)]
          split_ifs
          · rw [hu _ ht]
          · exact hu y hy
        · exact hu y hy
    have hcount : (runListK nxt α κ' (l ++ [x])).2 = (runListK nxt α κ (l ++ [x])).2 := by
      rw [RunK.run_snoc, RunK.run_snoc]
      simp only [toppleK, hc]
    have hl' : LegalW nxt D H α κ' (l ++ [x]) := RunK.legalW_snoc.2 ⟨hl0', hxD, hx'⟩
    refine ⟨hl', hcount, hstep, fun w hw => ?_⟩
    -- the state of a site of `W` in `κ'`
    have hwx : w ≠ x := fun h => hxW (h ▸ hw)
    rw [← hon w hw, RunK.run_snoc]
    rcases hi : κ.1.2 x ((runListK nxt α κ l).2 x) with _ | e
    · simp only [toppleK, useK, hins, hi]
      rw [Function.update_of_ne hwx]
    · simp only [toppleK, useK, hins, hkeep, hi]
      split_ifs with hk
      · have hne : w ≠ nxt x e := fun h => htarget e hi hk (h ▸ hw)
        rw [Function.update_of_ne hne, Function.update_of_ne hwx]
      · rw [Function.update_of_ne hwx]

/-- Legal lists of `κ'` are legal lists of `κ`. -/
private lemma legal_back (hA : Agree W κ κ') (hW : Unreached nxt D H α κ W) (l : List V) :
    LegalW nxt D H α κ' l → LegalW nxt D H α κ l := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ k hk => by simp at hk
  | append_singleton l x ih =>
    intro hl
    obtain ⟨hl0', hxD, hx⟩ := RunK.legalW_snoc.1 hl
    have hl0 := ih hl0'
    obtain ⟨-, -, hoff, hon⟩ := transfer hA hW l hl0
    have hxW : x ∉ W := by
      intro h
      rw [hon x h, actives_init (hW x h).2.1] at hx
      omega
    exact RunK.legalW_snoc.2 ⟨hl0, hxD, by rwa [← hoff x hxW]⟩

private lemma unreached_agree (hA : Agree W κ κ') (hW : Unreached nxt D H α κ W) :
    Unreached nxt D H α κ' W := by
  intro w hw
  refine ⟨(hW w hw).1, (hW w hw).2.1, fun l hl => ?_⟩
  obtain ⟨-, -, -, hon⟩ := transfer hA hW l (legal_back hA hW l hl)
  rw [hon w hw, actives_init (hW w hw).2.1]

private lemma visited_mono (hA : Agree W κ κ') (hW : Unreached nxt D H α κ W) {v : V}
    (h : v ∈ VisitedW nxt D H α κ) : v ∈ VisitedW nxt D H α κ' := by
  obtain ⟨hvD, l, hl, hv⟩ := h
  have hvW : v ∉ W := by
    intro hm
    have := (hW v hm).2.2 l hl
    omega
  obtain ⟨hl', -, hoff, -⟩ := transfer hA hW l hl
  exact ⟨hvD, l, hl', by rwa [hoff v hvW]⟩

private lemma event_mono (hA : Agree W κ κ') (hD : ∀ w ∈ W, w ∈ D) {v : V}
    (h : v ∈ VisitedW nxt D H α κ ∧ ∀ w ∈ W, w ∉ VisitedW nxt D H α κ) :
    v ∈ VisitedW nxt D H α κ' ∧ ∀ w ∈ W, w ∉ VisitedW nxt D H α κ' := by
  have hW := unreached_of hD h.2
  refine ⟨visited_mono hA hW h.1, fun w hw hv => ?_⟩
  obtain ⟨-, l, hl, hpos⟩ := hv
  have := (unreached_agree hA hW w hw).2.2 l hl
  omega

/-- At a site of `W` the weak run leaves the initial sleeper as it was. -/
private lemma occ_hold (hW : Unreached nxt D H α κ W) {w : V} (hw : w ∈ W) :
    occW (holdK nxt D H α κ).1 w = κ.1.1 w := by
  have hrun : ∀ l, LegalW nxt D H α κ l → occW (runListK nxt α κ l).1 w = κ.1.1 w := by
    intro l hl
    unfold occW
    rw [state_init hW hw l hl, init_of_zero (hW w hw).2.1]
    cases κ.1.1 w <;> simp
  unfold holdK
  split_ifs with h
  · exact hrun _ h.choose_spec.1
  · exact hrun [] fun k hk => by simp at hk

/-- Holding `v` does not change whether `v` is ever reached. -/
private lemma visitedK_iff (v : V) :
    v ∈ VisitedK nxt α κ ↔ v ∈ VisitedW nxt Set.univ {v} α κ := by
  classical
  constructor
  · rintro ⟨l, hl, hv⟩
    have hex : ∃ n, 0 < actives ((runListK nxt α κ (l.take n)).1 v) :=
      ⟨l.length, by rwa [List.take_length]⟩
    have hle : Nat.find hex ≤ l.length := Nat.find_min' hex (by rwa [List.take_length])
    refine ⟨Set.mem_univ v, l.take (Nat.find hex), fun k hk => ?_, Nat.find_spec hex⟩
    have hk' : k < Nat.find hex := by
      rw [List.length_take] at hk
      omega
    have hkl : k < l.length := hk'.trans_le hle
    have htake : (l.take (Nat.find hex)).take k = l.take k := by
      rw [List.take_take, min_eq_left hk'.le]
    rw [List.getElem_take, htake]
    have hpos := hl k hkl
    have hne : l[k] ≠ v := by
      intro h
      rw [h] at hpos
      exact Nat.find_min hex hk' hpos
    refine ⟨Set.mem_univ _, ?_⟩
    unfold keepsW
    rw [ite_eq_right (by simpa using hne)]
    exact hpos
  · rintro ⟨-, l, hl, hv⟩
    exact ⟨l, fun k hk => lt_of_le_of_lt (Nat.zero_le _) (hl k hk).2, hv⟩

end Walk

/-- Fresh bits on `W` in place of the old ones keep the law. -/
private lemma preserving {ι : Type} [DecidableEq ι] (m : Measure Bool) [IsProbabilityMeasure m]
    (W : Finset ι) :
    MeasurePreserving
      (fun p : (W → Bool) × (ι → Bool) => fun x => if h : x ∈ W then p.1 ⟨x, h⟩ else p.2 x)
      ((Measure.pi fun _ : W => m).prod (Measure.infinitePi fun _ : ι => m))
      (Measure.infinitePi fun _ : ι => m) := by
  have hmeas : Measurable
      (fun p : (W → Bool) × (ι → Bool) => fun x => if h : x ∈ W then p.1 ⟨x, h⟩ else p.2 x) := by
    refine measurable_pi_iff.2 fun x => ?_
    by_cases h : x ∈ W
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply (⟨x, h⟩ : W)).comp measurable_fst
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply x).comp measurable_snd
  refine ⟨hmeas, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : (fun p : (W → Bool) × (ι → Bool) =>
        fun x => if h : x ∈ W then p.1 ⟨x, h⟩ else p.2 x) ⁻¹' Set.pi s t
      = (Set.pi Set.univ fun w : W => if (w : ι) ∈ s then t w else Set.univ) ×ˢ
          Set.pi ↑(s \ W) t := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
      true_implies, Finset.mem_sdiff, and_imp]
    constructor
    · intro h
      refine ⟨fun w => ?_, fun i hi hiW => ?_⟩
      · split_ifs with hs
        · simpa [w.2] using h w hs
        · exact Set.mem_univ _
      · simpa [hiW] using h i hi
    · rintro ⟨h1, h2⟩ i hi
      by_cases hiW : i ∈ W
      · simpa [hiW, hi] using h1 ⟨i, hiW⟩
      · simpa [hiW] using h2 i hi hiW
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.infinitePi_pi _ fun i _ => ht i]
  have h1 : ∏ w : W, m (if (w : ι) ∈ s then t w else Set.univ) = ∏ i ∈ s ∩ W, m (t i) := by
    rw [Finset.prod_coe_sort W fun i => m (if i ∈ s then t i else Set.univ),
      Finset.inter_comm, ← Finset.prod_ite_mem]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · exact measure_univ
  rw [h1, Finset.prod_inter_mul_prod_sdiff]

end Unvisited

open Unvisited in
theorem UnvisitedStmt_holds : UnvisitedStmt := by
  classical
  intro _ hmeas d lam r p hd hlam hr _ _ v W g
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hc : coin r = coin01 r := by
    unfold coin01
    rw [min_eq_left hr.2, max_eq_right hr.1]
  set ν : Measure (Site d → ℕ → Instr d) :=
    Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam with hν
  set ρ : Measure (Site d → ℕ → Bool) :=
    Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p with hρ
  set μ : Measure (Site d → Bool) := Measure.infinitePi fun _ : Site d => coin01 r with hμ
  set π : Measure (W → Bool) := Measure.pi fun _ : W => coin01 r with hπ
  have hlaw : lawK d lam r p = (μ.prod ν).prod ρ := by
    unfold lawK lawKV
    rw [hc]
  set E : Set (KEnv d) := {κ | v ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ ∧
    ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ} with hE
  have hEm : MeasurableSet E := by
    have h := fun x => ((hmeas (Site d) d nbr Set.univ {v} (δ₀ d)).2 x).1
    have : E = {κ | v ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ} ∩
        ⋂ w ∈ W, {κ | w ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ}ᶜ := by
      ext κ
      simp [hE]
    rw [this]
    exact (h v).inter (Finset.measurableSet_biInter W fun w _ => (h w).compl)
  have hev : ∀ κ : KEnv d, (v ∈ VisitedK nbr (δ₀ d) κ ∧
      ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ) ↔ κ ∈ E := by
    intro κ
    rw [visitedK_iff]
    rfl
  set f : KEnv d → ℝ := E.indicator fun κ => g fun w => κ.1.1 w with hf
  have hfm : Measurable f := by
    refine Measurable.indicator ?_ hEm
    refine (measurable_of_finite g).comp (measurable_pi_iff.2 fun w => ?_)
    exact (measurable_pi_apply (w : Site d)).comp (measurable_fst.comp measurable_fst)
  have hint : ∀ κ : KEnv d, (if v ∈ VisitedK nbr (δ₀ d) κ ∧
        (∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ)
        then g (fun w => occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 w) else 0) = f κ := by
    intro κ
    by_cases hκ : κ ∈ E
    · rw [ite_eq_left ((hev κ).2 hκ), hf, Set.indicator_of_mem hκ]
      have hW := unreached_of (nxt := nbr) (D := Set.univ) (H := {v}) (α := δ₀ d)
        (fun w _ => Set.mem_univ w) hκ.2
      congr 1
      funext w
      exact occ_hold hW w.2
    · rw [ite_eq_right fun h => hκ ((hev κ).1 h), hf, Set.indicator_of_notMem hκ]
  -- replacing the bits on `W` by fresh ones keeps the law
  set Φ : (W → Bool) × KEnv d → KEnv d := fun q =>
    ((fun x => if h : x ∈ W then q.1 ⟨x, h⟩ else q.2.1.1 x, q.2.1.2), q.2.2) with hΦ
  have hΦp : MeasurePreserving Φ (π.prod (lawK d lam r p)) (lawK d lam r p) := by
    rw [hlaw]
    have h1 := ((measurePreserving_prodAssoc π (μ.prod ν) ρ).symm _)
    have h2 := ((measurePreserving_prodAssoc π μ ν).symm _).prod (MeasurePreserving.id ρ)
    have h3 := ((preserving (coin01 r) W).prod (MeasurePreserving.id ν)).prod
      (MeasurePreserving.id ρ)
    exact h3.comp (h2.comp h1)
  have hfΦ : ∀ q : (W → Bool) × KEnv d, f (Φ q) = g q.1 * E.indicator (fun _ => (1 : ℝ)) q.2 := by
    intro q
    have hA : Agree W q.2 (Φ q) := by
      refine ⟨rfl, rfl, fun y hy => ?_⟩
      simp [hΦ, hy]
    have hiff : Φ q ∈ E ↔ q.2 ∈ E :=
      ⟨fun h => event_mono hA.symm (fun w _ => Set.mem_univ w) h,
        fun h => event_mono hA (fun w _ => Set.mem_univ w) h⟩
    by_cases hq : q.2 ∈ E
    · rw [hf, Set.indicator_of_mem (hiff.2 hq), Set.indicator_of_mem hq, mul_one]
      congr 1
      funext w
      simp [hΦ, w.2]
    · rw [hf, Set.indicator_of_notMem (mt hiff.1 hq), Set.indicator_of_notMem hq, mul_zero]
  have hprob : SFinite (lawK d lam r p) := by
    rw [hlaw]
    infer_instance
  have hreal : (lawK d lam r p).real {κ | v ∈ VisitedK nbr (δ₀ d) κ ∧
        ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ}
      = ∫ κ, E.indicator (fun _ => (1 : ℝ)) κ ∂lawK d lam r p := by
    rw [show {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ ∧
        ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ} = E from Set.ext hev,
      integral_indicator_const _ hEm, smul_eq_mul, mul_one]
  rw [integral_congr_ae (ae_of_all _ hint), hreal, mul_comm, ← integral_prod_mul, ← hΦp.map_eq,
    integral_map hΦp.aemeasurable hfm.aestronglyMeasurable, hΦp.map_eq]
  exact integral_congr_ae (ae_of_all _ hfΦ)

end ArwHighDim.Seeded
