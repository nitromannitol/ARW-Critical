/-
The weak stabilization does not read the sleeper bits at the sites which it does not visit, so
there they may be drawn again (o.325, o.330). Split over the set of visited sites; on each part the
fresh bits change neither the set nor the state on it (`HighDimSeeded.Proofs.Unvisited`).
-/
import HighDimSeeded.Lower.Pieces3
import HighDimSeeded.Proofs.MeasW
import HighDimSeeded.Proofs.Unvisited

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

open ArwHighDim.Seeded.Unvisited

section
variable {V : Type} [DecidableEq V] {d : ℕ} {nxt : V → Fin d × Bool → V} {H : Set V}
  {α : V →₀ ℕ} {κ κ' : KEnvV V d} {U : Finset V}

private lemma Unread_choose {β : Type} {P Q : β → Prop} (hP : ∃ l, P l) (hQ : ∃ l, Q l)
    (e : P = Q) : hP.choose = hQ.choose := by
  subst e
  rfl

/-- Both environments stabilize by the same list. -/
private lemma Unread_hold (hA : Agree U κ κ') (hU : Unreached nxt Set.univ H α κ U) :
    ∃ l, LegalW nxt Set.univ H α κ l ∧ holdK nxt Set.univ H α κ = runListK nxt α κ l ∧
      holdK nxt Set.univ H α κ' = runListK nxt α κ' l := by
  have hleg : ∀ l, LegalW nxt Set.univ H α κ' l ↔ LegalW nxt Set.univ H α κ l :=
    fun l => ⟨legal_back hA hU l, fun h => (transfer hA hU l h).1⟩
  have hstab : ∀ l, LegalW nxt Set.univ H α κ l →
      (StableW nxt Set.univ H α κ' l ↔ StableW nxt Set.univ H α κ l) := by
    intro l hl
    obtain ⟨-, -, hoff, -⟩ := transfer hA hU l hl
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    by_cases hx : x ∈ U
    · have h0 := (hU x hx).2.2 l hl
      have h1 := (unreached_agree hA hU x hx).2.2 l ((hleg l).2 hl)
      omega
    · rw [hoff x hx]
  have hP : (fun l => LegalW nxt Set.univ H α κ' l ∧ StableW nxt Set.univ H α κ' l)
      = fun l => LegalW nxt Set.univ H α κ l ∧ StableW nxt Set.univ H α κ l := by
    funext l
    exact propext ⟨fun h => ⟨(hleg l).1 h.1, (hstab l ((hleg l).1 h.1)).1 h.2⟩,
      fun h => ⟨(hleg l).2 h.1, (hstab l h.1).2 h.2⟩⟩
  unfold holdK
  by_cases h : ∃ l, LegalW nxt Set.univ H α κ l ∧ StableW nxt Set.univ H α κ l
  · have h' : ∃ l, LegalW nxt Set.univ H α κ' l ∧ StableW nxt Set.univ H α κ' l := by
      obtain ⟨l, hl⟩ := h
      exact ⟨l, (congrFun hP l).symm ▸ hl⟩
    refine ⟨h.choose, h.choose_spec.1, dite_eq_left h, ?_⟩
    rw [dite_eq_left h', Unread_choose h' h hP]
  · have h' : ¬∃ l, LegalW nxt Set.univ H α κ' l ∧ StableW nxt Set.univ H α κ' l :=
      fun ⟨l, hl⟩ => h ⟨l, (congrFun hP l) ▸ hl⟩
    exact ⟨[], fun k hk => by simp at hk, dite_eq_right h, dite_eq_right h'⟩

/-- The state after the change of bits: as before off `U`, the new bits on `U`. -/
private lemma Unread_state (hA : Agree U κ κ') (hU : Unreached nxt Set.univ H α κ U) (x : V) :
    (holdK nxt Set.univ H α κ').1 x
      = if x ∈ U then (if κ'.1.1 x then none else some 0)
        else (holdK nxt Set.univ H α κ).1 x := by
  obtain ⟨l, hl, e, e'⟩ := Unread_hold hA hU
  obtain ⟨-, -, hoff, hon⟩ := transfer hA hU l hl
  rw [e, e']
  split_ifs with hx hk
  · rw [hon x hx, init_of_zero (hU x hx).2.1, ite_eq_left hk]
  · rw [hon x hx, init_of_zero (hU x hx).2.1, ite_eq_right hk]
  · exact hoff x hx

/-- The change of bits does not change the visited set. -/
private lemma Unread_visited (hA : Agree U κ κ') (hU : Unreached nxt Set.univ H α κ U) (x : V) :
    x ∈ VisitedW nxt Set.univ H α κ' ↔ x ∈ VisitedW nxt Set.univ H α κ :=
  ⟨visited_mono hA.symm (unreached_agree hA hU), visited_mono hA hU⟩

end

theorem UnreadStmt_holds : UnreadStmt := by
  classical
  let _ : MeasurableSpace (Option ℕ) := ⊤
  intro d n lam r p hd hlam hr _ α S vis hvis g
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hc : coin r = coin01 r := by
    unfold coin01
    rw [min_eq_left hr.2, max_eq_right hr.1]
  set ν : Measure (Torus d n → ℕ → Instr d) :=
    Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => instrLaw d lam with hν
  set ρ : Measure (Torus d n → ℕ → Bool) :=
    Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => coin01 p with hρ
  set m : Measure (Torus d n → Bool) := Measure.infinitePi fun _ : Torus d n => coin01 r with hm
  have hlaw : lawT d n lam r p = (m.prod ν).prod ρ := by
    unfold lawT lawKV
    rw [hc]
  have hprob : IsProbabilityMeasure (lawT d n lam r p) := by
    rw [hlaw]
    infer_instance
  -- the part of the space on which the visited set is `W`
  set ind : Finset (Torus d n) → Torus d n → Bool := fun W x => decide (x ∈ W) with hind
  set E : Finset (Torus d n) → Set (KEnvV (Torus d n) d) := fun W => {κ | vis κ = ind W} with hE
  have hvis' : ∀ κ x, vis κ x = true ↔ x ∈ VisitedW tstep Set.univ ↑S α κ := hvis
  have hW := MeasWStmt_holds (Torus d n) d tstep Set.univ ↑S α
  have hVm : Measurable vis := by
    refine measurable_pi_iff.2 fun x => measurable_to_bool ?_
    have : (fun κ => vis κ x) ⁻¹' {true} = {κ | x ∈ VisitedW tstep Set.univ ↑S α κ} := by
      ext κ
      exact hvis' κ x
    rw [this]
    exact (hW.2 x).1
  have hHm : Measurable fun κ => (holdT α S κ).1 := by
    refine measurable_pi_iff.2 fun x => measurable_to_countable' fun o => ?_
    exact (hW.2 x).2.1 o
  have hEm : ∀ W, MeasurableSet (E W) := fun W => hVm (measurableSet_singleton (ind W))
  have hsplit : ∀ F : KEnvV (Torus d n) d → ℝ≥0∞,
      ∫⁻ κ, F κ ∂lawT d n lam r p = ∑ W, ∫⁻ κ in E W, F κ ∂lawT d n lam r p := by
    intro F
    have hU : (⋃ W, E W) = Set.univ := by
      refine Set.eq_univ_of_forall fun κ => Set.mem_iUnion.2
        ⟨Finset.univ.filter fun x => vis κ x = true, ?_⟩
      funext x
      simp [hind]
    have hdis : Pairwise (Function.onFun Disjoint E) := by
      intro W W' h
      refine Set.disjoint_left.2 fun κ h1 h2 => h (Finset.ext fun x => ?_)
      have := congrFun (h1.symm.trans h2) x
      simpa [hind] using this
    rw [← setLIntegral_univ, ← hU, lintegral_iUnion hEm hdis, tsum_fintype]
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl fun W _ => ?_
  set U : Finset (Torus d n) := Wᶜ with hUdef
  set π : Measure (U → Bool) := Measure.pi fun _ : U => coin01 r with hπ
  -- replacing the bits on `U` by fresh ones keeps the law
  set Φ : (U → Bool) × KEnvV (Torus d n) d → KEnvV (Torus d n) d := fun q =>
    ((fun x => if h : x ∈ U then q.1 ⟨x, h⟩ else q.2.1.1 x, q.2.1.2), q.2.2) with hΦ
  have hΦp : MeasurePreserving Φ (π.prod (lawT d n lam r p)) (lawT d n lam r p) := by
    rw [hlaw]
    have h1 := ((measurePreserving_prodAssoc π (m.prod ν) ρ).symm _)
    have h2 := ((measurePreserving_prodAssoc π m ν).symm _).prod (MeasurePreserving.id ρ)
    have h3 := ((preserving (coin01 r) U).prod (MeasurePreserving.id ν)).prod
      (MeasurePreserving.id ρ)
    exact h3.comp (h2.comp h1)
  have hA : ∀ q, Agree U q.2 (Φ q) := fun q =>
    ⟨rfl, rfl, fun y hy => by simp [hΦ, hy]⟩
  have hunr : ∀ κ ∈ E W, Unreached tstep Set.univ ↑S α κ U := by
    intro κ hκ
    refine unreached_of (fun w _ => Set.mem_univ w) fun w hw h => ?_
    rw [← hvis' κ w, show vis κ = ind W from hκ] at h
    exact (Finset.mem_compl.1 hw) (of_decide_eq_true h)
  have hvisΦ : ∀ q, q.2 ∈ E W → vis (Φ q) = vis q.2 := by
    intro q hq
    funext x
    rw [Bool.eq_iff_iff, hvis', hvis']
    exact Unread_visited (hA q) (hunr _ hq) x
  have hiff : ∀ q, Φ q ∈ E W ↔ q.2 ∈ E W := by
    intro q
    refine ⟨fun h => ?_, fun h => (hvisΦ q h).trans h⟩
    have hU' : Unreached tstep Set.univ ↑S α (Φ q) U := hunr _ h
    have hA' := (hA q).symm
    refine Eq.trans ?_ h
    funext x
    rw [Bool.eq_iff_iff, hvis', hvis']
    exact Unread_visited hA' hU' x
  -- the integrand with the new bits `b` in place of the state off `W`
  set G : (U → Bool) × KEnvV (Torus d n) d → ℝ≥0∞ := fun q =>
    g (fun x => if h : x ∈ U then (if q.1 ⟨x, h⟩ then none else some 0)
      else (holdT α S q.2).1 x) (ind W) with hG
  -- its integral over `E W` with the bits read from an independent environment
  set res : KEnvV (Torus d n) d → U → Bool := fun κ' x => κ'.1.1 x with hres
  have hresp : MeasurePreserving res (lawT d n lam r p) π := by
    have hrm : Measurable res := by
      refine measurable_pi_iff.2 fun x => ?_
      exact (measurable_pi_apply (x : Torus d n)).comp (measurable_fst.comp measurable_fst)
    refine ⟨hrm, ?_⟩
    have h0 : MeasurePreserving (fun b : Torus d n → Bool => fun x : U => b x) m π := by
      have hmr : Measurable fun b : Torus d n → Bool => fun x : U => b x :=
        measurable_pi_iff.2 fun x => measurable_pi_apply (x : Torus d n)
      refine ⟨hmr, ?_⟩
      rw [hm, hπ, Measure.infinitePi_eq_pi]
      refine (Measure.pi_eq fun t ht => ?_).symm
      rw [Measure.map_apply hmr (MeasurableSet.univ_pi ht)]
      have : (fun b : Torus d n → Bool => fun x : U => b x) ⁻¹' Set.pi Set.univ t
          = Set.pi Set.univ fun x => if h : x ∈ U then t ⟨x, h⟩ else Set.univ := by
        ext b
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro h x
          split_ifs with hx
          · exact h ⟨x, hx⟩
          · exact Set.mem_univ _
        · intro h x
          simpa [x.2] using h x
      rw [this, Measure.pi_pi]
      have e : ∏ x : Torus d n, coin01 r (if h : x ∈ U then t ⟨x, h⟩ else Set.univ)
          = ∏ x ∈ U, coin01 r (if h : x ∈ U then t ⟨x, h⟩ else Set.univ) := by
        refine (Finset.prod_subset (Finset.subset_univ U) fun x _ hx => ?_).symm
        rw [dite_eq_right hx, measure_univ]
      rw [e, ← Finset.prod_coe_sort U]
      exact Finset.prod_congr rfl fun x _ => by rw [dite_eq_left x.2]
    have h1 : MeasurePreserving (fun κ' : KEnvV (Torus d n) d => κ'.1.1) (lawT d n lam r p) m := by
      rw [hlaw]
      exact measurePreserving_fst.comp measurePreserving_fst
    exact (h0.comp h1).map_eq
  have hGm : Measurable G := by
    have hc : Measurable fun q : (U → Bool) × KEnvV (Torus d n) d => fun x =>
        if h : x ∈ U then (if q.1 ⟨x, h⟩ then none else some 0) else (holdT α S q.2).1 x := by
      refine measurable_pi_iff.2 fun x => ?_
      by_cases h : x ∈ U
      · simp only [dite_eq_left h]
        exact (measurable_of_finite fun b : Bool => if b then (none : Option ℕ) else some 0).comp
          ((measurable_pi_apply (⟨x, h⟩ : U)).comp measurable_fst)
      · simp only [dite_eq_right h]
        exact ((measurable_pi_apply x).comp hHm).comp measurable_snd
    exact (measurable_of_countable fun c : Conf (Torus d n) => g c (ind W)).comp hc
  set F : KEnvV (Torus d n) d → ℝ≥0∞ := fun κ => g (holdT α S κ).1 (vis κ) with hF
  have hFm : Measurable F :=
    (measurable_of_countable fun c : Conf (Torus d n) × (Torus d n → Bool) => g c.1 c.2).comp
      (hHm.prodMk hVm)
  have hFΦ : ∀ q, (E W).indicator F (Φ q) = (E W).indicator (fun κ => G (q.1, κ)) q.2 := by
    intro q
    by_cases hq : q.2 ∈ E W
    · rw [Set.indicator_of_mem ((hiff q).2 hq), Set.indicator_of_mem hq]
      simp only [hF, hG]
      rw [show vis (Φ q) = ind W from (hvisΦ q hq).trans hq]
      refine congrArg (fun c => g c (ind W)) (funext fun x => ?_)
      rw [show (holdT α S (Φ q)).1 x = _ from Unread_state (hA q) (hunr _ hq) x]
      by_cases hx : x ∈ U
      · rw [ite_eq_left hx, dite_eq_left hx]
        simp [hΦ, hx]
      · rw [ite_eq_right hx, dite_eq_right hx]
        rfl
    · rw [Set.indicator_of_notMem (mt (hiff q).1 hq), Set.indicator_of_notMem hq]
  have hR : ∀ κ ∈ E W, (∫⁻ κ', g (fun x => if vis κ x = true then (holdT α S κ).1 x
        else if κ'.1.1 x = true then none else some 0) (vis κ) ∂lawT d n lam r p)
      = ∫⁻ b, G (b, κ) ∂π := by
    intro κ hκ
    rw [← hresp.lintegral_comp (f := fun b => G (b, κ)) (hGm.comp measurable_prodMk_right)]
    refine lintegral_congr fun κ' => ?_
    rw [show vis κ = ind W from hκ]
    refine congrArg (fun c => g c (ind W)) (funext fun x => ?_)
    by_cases hx : x ∈ W
    · have hxU : x ∉ U := fun h => Finset.mem_compl.1 h hx
      rw [dite_eq_right hxU]
      exact ite_eq_left (decide_eq_true hx)
    · have hxU : x ∈ U := Finset.mem_compl.2 hx
      rw [dite_eq_left hxU, ite_eq_right (by simpa [hind] using hx)]
  have hIm : Measurable ((E W).indicator F) := hFm.indicator (hEm W)
  have hJm : Measurable fun q : (U → Bool) × KEnvV (Torus d n) d =>
      (E W).indicator (fun κ => G (q.1, κ)) q.2 := by
    have : (fun q : (U → Bool) × KEnvV (Torus d n) d => (E W).indicator (fun κ => G (q.1, κ)) q.2)
        = (Prod.snd ⁻¹' E W).indicator G := by
      funext q
      rfl
    rw [this]
    exact hGm.indicator (measurable_snd (hEm W))
  rw [setLIntegral_congr_fun (hEm W) hR, ← lintegral_indicator (hEm W),
    ← lintegral_indicator (hEm W), ← hΦp.lintegral_comp hIm, lintegral_congr hFΦ,
    lintegral_prod_symm' _ hJm]
  refine lintegral_congr fun κ => ?_
  by_cases hκ : κ ∈ E W
  · simp only [Set.indicator_of_mem hκ]
  · simp only [Set.indicator_of_notMem hκ, lintegral_zero]

end ArwHighDim.Seeded.Lower.LowerCut
