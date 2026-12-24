/-
A finite box with killing is below a large torus: the walk in the box reads the environment of the
box only, and the box embeds into the torus with the same law of that environment.
-/
import HighDimSeeded.Lower.Proofs.Shared.BoxCount
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

variable {d : ℕ}

/-! ## Moving legal lists between two graphs -/

section Transfer

variable {V W : Type} [DecidableEq V] [DecidableEq W]
  (nxt : V → Fin d × Bool → V) (nxt' : W → Fin d × Bool → W) (g : V → W) (Λ : Set V)

private lemma useK_transfer {z : V} (hz : z ∈ Λ)
    (hnbr : ∀ y ∈ Λ, ∀ e, g (nxt y e) = nxt' (g y) e)
    (hinj : ∀ y ∈ Λ, ∀ u ∈ Λ, g u = g y → u = y)
    (hinj' : ∀ y ∈ Λ, ∀ u ∈ Λ, ∀ e, g (nxt u e) = g y → nxt u e = y)
    (ins : Instr d) (keep : Bool) (η : V → Option ℕ) (η' : W → Option ℕ)
    (h : ∀ y ∈ Λ, η' (g y) = η y) :
    ∀ y ∈ Λ, useK nxt' (g z) ins keep η' (g y) = useK nxt z ins keep η y := by
  have hupd : ∀ f : Option ℕ → Option ℕ, ∀ y ∈ Λ,
      Function.update η' (g z) (f (η' (g z))) (g y) = Function.update η z (f (η z)) y := by
    intro f y hy
    rcases eq_or_ne y z with rfl | hyz
    · simp [h y hy]
    · have : g y ≠ g z := fun e => hyz (hinj z hz y hy e)
      rw [Function.update_of_ne this, Function.update_of_ne hyz, h y hy]
  intro y hy
  cases ins with
  | none => exact hupd sleepTry y hy
  | some e =>
    have h1 := hupd (fun o => some (actives o - 1))
    cases keep
    · exact h1 y hy
    · simp only [useK, ite_true]
      rw [← hnbr z hz]
      rcases eq_or_ne y (nxt z e) with rfl | hyz
      · rw [Function.update_self, Function.update_self, h1 _ hy]
      · have : g y ≠ g (nxt z e) := fun c => hyz (hinj' y hy z hz e c.symm).symm
        rw [Function.update_of_ne this, Function.update_of_ne hyz, h1 y hy]

private lemma run_transfer (α : V →₀ ℕ) (α' : W →₀ ℕ) (κ : KEnvV V d) (κ' : KEnvV W d)
    (hnbr : ∀ y ∈ Λ, ∀ e, g (nxt y e) = nxt' (g y) e)
    (hinj : ∀ y ∈ Λ, ∀ u ∈ Λ, g u = g y → u = y)
    (hinj' : ∀ y ∈ Λ, ∀ u ∈ Λ, ∀ e, g (nxt u e) = g y → nxt u e = y)
    (hα : ∀ y ∈ Λ, α' (g y) = α y)
    (hκ : ∀ y ∈ Λ, κ'.1.1 (g y) = κ.1.1 y ∧ κ'.1.2 (g y) = κ.1.2 y ∧ κ'.2 (g y) = κ.2 y)
    (l : List V) (hl : ∀ z ∈ l, z ∈ Λ) :
    (∀ y ∈ Λ, (runListK nxt' α' κ' (l.map g)).1 (g y) = (runListK nxt α κ l).1 y) ∧
      ∀ y ∈ Λ, (runListK nxt' α' κ' (l.map g)).2 (g y) = (runListK nxt α κ l).2 y := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun y hy => ?_, fun _ _ => rfl⟩
    show arrive^[α' (g y)] (if κ'.1.1 (g y) then none else some 0)
      = arrive^[α y] (if κ.1.1 y then none else some 0)
    rw [hα y hy, (hκ y hy).1]
  | append_singleton l z ih =>
    obtain ⟨h1, h2⟩ := ih fun u hu => hl u (List.mem_append_left _ hu)
    have hz : z ∈ Λ := hl z (by simp)
    have hK : runListK nxt α κ (l ++ [z]) = toppleK nxt κ (runListK nxt α κ l) z := by
      simp [runListK, List.foldl_append]
    have hK' : runListK nxt' α' κ' ((l ++ [z]).map g)
        = toppleK nxt' κ' (runListK nxt' α' κ' (l.map g)) (g z) := by
      simp [runListK, List.foldl_append]
    rw [hK, hK']
    constructor
    · intro y hy
      simp only [toppleK, h2 z hz, (hκ z hz).2.1, (hκ z hz).2.2]
      exact useK_transfer nxt nxt' g Λ hz hnbr hinj hinj' _ _ _ _ h1 y hy
    · intro y hy
      simp only [toppleK]
      rcases eq_or_ne y z with rfl | hyz
      · simp [h2 y hy]
      · have : g y ≠ g z := fun e => hyz (hinj z hz y hy e)
        rw [Function.update_of_ne this, Function.update_of_ne hyz, h2 y hy]

/-- A site visited in `Λ` is visited in every larger domain of a graph into which `Λ` and its
boundary map without collisions. -/
private lemma visited_transfer (α : V →₀ ℕ) (α' : W →₀ ℕ) (κ : KEnvV V d) (κ' : KEnvV W d)
    (D' : Set W) (hD : ∀ y ∈ Λ, g y ∈ D')
    (hnbr : ∀ y ∈ Λ, ∀ e, g (nxt y e) = nxt' (g y) e)
    (hinj : ∀ y ∈ Λ, ∀ u ∈ Λ, g u = g y → u = y)
    (hinj' : ∀ y ∈ Λ, ∀ u ∈ Λ, ∀ e, g (nxt u e) = g y → nxt u e = y)
    (hα : ∀ y ∈ Λ, α' (g y) = α y)
    (hκ : ∀ y ∈ Λ, κ'.1.1 (g y) = κ.1.1 y ∧ κ'.1.2 (g y) = κ.1.2 y ∧ κ'.2 (g y) = κ.2 y)
    {x : V} (hx : x ∈ VisitedW nxt Λ ∅ α κ) : g x ∈ VisitedW nxt' D' ∅ α' κ' := by
  obtain ⟨hxΛ, l, hleg, hact⟩ := hx
  have hmem : ∀ z ∈ l, z ∈ Λ := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hz
    exact (hleg k hk).1
  have hrun := fun (t : List V) (ht : ∀ z ∈ t, z ∈ Λ) =>
    (run_transfer nxt nxt' g Λ α α' κ κ' hnbr hinj hinj' hα hκ t ht).1
  refine ⟨hD x hxΛ, l.map g, fun k hk => ?_, ?_⟩
  · have hk' : k < l.length := by simpa using hk
    rw [List.getElem_map]
    refine ⟨hD _ (hleg k hk').1, ?_⟩
    rw [← List.map_take, hrun _ (fun z hz => hmem z (List.mem_of_mem_take hz)) _ (hleg k hk').1]
    have h0 : ∀ v : W, keepsW (∅ : Set W) v = 0 := fun v => by simp [keepsW]
    have h0' : keepsW (∅ : Set V) l[k] = 0 := by simp [keepsW]
    rw [h0, ← h0']
    exact (hleg k hk').2
  · rw [hrun l hmem x hxΛ]
    exact hact

end Transfer

/-! ## The environment of a sub-family of sites -/

private lemma map_reindex {V W X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : W → V} (hf : Function.Injective f) :
    (Measure.infinitePi fun _ : V => μ).map (fun x : V → X => x ∘ f)
      = Measure.infinitePi fun _ : W => μ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (by fun_prop) (.pi s.countable_toSet fun w _ => ht w)]
  set T : V → Set X := Function.extend f t (fun _ => Set.univ) with hT
  have hTf : ∀ w, T (f w) = t w := fun w => hf.extend_apply _ _ w
  have e : (fun x : V → X => x ∘ f) ⁻¹' Set.pi ↑s t = Set.pi ↑(s.image f) T := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_image, Set.forall_mem_image,
      Function.comp_apply, hTf]
  rw [e, Measure.infinitePi_pi, Finset.prod_image hf.injOn]
  · simp only [hTf]
  · intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hv
    rw [hTf]
    exact ht w

/-- The environment read along `f`. -/
private def restr {V W : Type} (f : W → V) (κ : KEnvV V d) : KEnvV W d :=
  ((κ.1.1 ∘ f, κ.1.2 ∘ f), κ.2 ∘ f)

private lemma measurable_restr {V W : Type} (f : W → V) :
    Measurable (restr f : KEnvV V d → KEnvV W d) := by
  unfold restr
  fun_prop

private lemma map_restr {V W : Type} {f : W → V} (hf : Function.Injective f) {lam r p : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (lawKV V d lam r p).map (restr f) = lawKV W d lam r p := by
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin r) := by
    have e : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    rw [e]
    infer_instance
  have h1 := map_reindex (coin r) hf
  have h2 := map_reindex (Measure.infinitePi fun _ : ℕ => instrLaw d lam) hf
  have h3 := map_reindex (Measure.infinitePi fun _ : ℕ => coin01 p) hf
  unfold lawKV
  rw [← h1, ← h2, ← h3, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rfl

/-- An environment of `Λ`, filled up outside. -/
private def extend (Λ : Finset (Site d)) (η : KEnvV ↥Λ d) : KEnv d :=
  ((fun y => if h : y ∈ Λ then η.1.1 ⟨y, h⟩ else false,
    fun y => if h : y ∈ Λ then η.1.2 ⟨y, h⟩ else fun _ => none),
    fun y => if h : y ∈ Λ then η.2 ⟨y, h⟩ else fun _ => false)

private lemma measurable_extend (Λ : Finset (Site d)) : Measurable (extend Λ) := by
  refine ((Measurable.of_eval fun y => ?_).prodMk (Measurable.of_eval fun y => ?_)).prodMk
    (Measurable.of_eval fun y => ?_) <;>
  · by_cases h : y ∈ Λ <;> simp only [h, dite_true, dite_false] <;> fun_prop

private lemma extend_apply (Λ : Finset (Site d)) (η : KEnvV ↥Λ d) (y : Site d) (h : y ∈ Λ) :
    (extend Λ η).1.1 y = η.1.1 ⟨y, h⟩ ∧ (extend Λ η).1.2 y = η.1.2 ⟨y, h⟩ ∧
      (extend Λ η).2 y = η.2 ⟨y, h⟩ := by
  simp [extend, h]

/-! ## The box on the torus -/

private lemma toT_inj {n N : ℕ} (hn : N < n) {y z : Site d} (hy : ∀ i, (y i).natAbs ≤ N)
    (hz : ∀ i, (z i).natAbs ≤ N + 1) (h : toT n z = toT n y) : z = y := by
  funext i
  have h1 : ((z i : ℤ) : ZMod (2 * n + 2)) = ((y i : ℤ) : ZMod (2 * n + 2)) := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by
    have := hy i
    have := hz i
    rw [abs_lt]
    omega)
  omega

private lemma toT_nbr (n : ℕ) (y : Site d) (e : Fin d × Bool) :
    toT n (nbr y e) = tstep (toT n y) e := by
  funext i
  rcases eq_or_ne i e.1 with rfl | hi
  · cases hb : e.2 <;> simp [toT, tstep, nbr, hb]
  · cases hb : e.2 <;> simp [toT, tstep, nbr, hb, Function.update_of_ne hi]

private lemma natAbs_nbr {N : ℕ} {y : Site d} (hy : ∀ i, (y i).natAbs ≤ N) (e : Fin d × Bool)
    (i : Fin d) : (nbr y e i).natAbs ≤ N + 1 := by
  have := hy i
  rcases eq_or_ne i e.1 with rfl | hi
  · cases hb : e.2 <;> simp [nbr, hb] <;> omega
  · cases hb : e.2 <;> simp [nbr, hb, Function.update_of_ne hi] <;> omega

theorem BoxStmt_holds : BoxStmt := by
  intro d lam r p hd hlam hr hp α Λ hα
  set N : ℕ := Λ.sup fun y => Finset.univ.sup fun i => (y i).natAbs with hN
  have hbound : ∀ y ∈ Λ, ∀ i, (y i).natAbs ≤ N := fun y hy i =>
    (Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun y : Site d => Finset.univ.sup fun i => (y i).natAbs) hy)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hNn : N < n := hn
  have hinjT : Set.InjOn (toT n : Site d → Torus d n) ↑Λ := fun a ha b hb h =>
    toT_inj hNn (hbound b hb) (fun i => (hbound a ha i).trans (Nat.le_succ N)) h
  set α' : Torus d n →₀ ℕ := α.mapDomain (toT n) with hα'
  -- one site of the box
  have hsite : ∀ x ∈ Λ, lawK d lam r p {κ : KEnv d | x ∈ VisitedW nbr ↑Λ ∅ α κ} ≤
      lawT d n lam r p {κ | toT n x ∈ VisitedW tstep Set.univ ∅ α' κ} := by
    intro x _
    set A : Set (KEnvV ↥Λ d) := {η | x ∈ VisitedW nbr ↑Λ ∅ α (extend Λ η)} with hA
    have hAm : MeasurableSet A :=
      measurable_extend Λ (((MeasWStmt_holds (Site d) d nbr ↑Λ ∅ α).2 x).1)
    have hfZ : Function.Injective (Subtype.val : ↥Λ → Site d) := Subtype.val_injective
    have hfT : Function.Injective (fun y : ↥Λ => toT n y.1) := fun a b h =>
      Subtype.ext (hinjT a.2 b.2 h)
    have h1 : {κ : KEnv d | x ∈ VisitedW nbr ↑Λ ∅ α κ} ⊆
        restr (Subtype.val : ↥Λ → Site d) ⁻¹' A := by
      intro κ hκ
      refine visited_transfer nbr nbr id (↑Λ) α α κ _ ↑Λ (fun _ h => h) (fun _ _ _ => rfl)
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ => rfl) (fun y hy => ?_)
        (show x ∈ VisitedW nbr ↑Λ ∅ α κ from hκ)
      exact extend_apply Λ _ y hy
    have h2 : restr (fun y : ↥Λ => toT n y.1) ⁻¹' A ⊆
        {κ : KEnvV (Torus d n) d | toT n x ∈ VisitedW tstep Set.univ ∅ α' κ} := by
      intro κ hκ
      refine visited_transfer nbr tstep (toT n) (↑Λ) α α' _ κ Set.univ (fun _ _ => Set.mem_univ _)
        (fun y _ e => toT_nbr n y e) (fun y hy u hu h => hinjT hu hy h) (fun y hy u hu e h => ?_)
        (fun y hy => ?_) (fun y hy => ?_)
        (show x ∈ VisitedW nbr ↑Λ ∅ α (extend Λ (restr (fun y : ↥Λ => toT n y.1) κ)) from hκ)
      · exact toT_inj hNn (hbound y hy) (natAbs_nbr (hbound u hu) e) h
      · exact Finsupp.mapDomain_apply' (↑Λ) α hα hinjT hy
      · obtain ⟨e1, e2, e3⟩ := extend_apply Λ (restr (fun y : ↥Λ => toT n y.1) κ) y hy
        exact ⟨e1.symm, e2.symm, e3.symm⟩
    calc lawK d lam r p {κ : KEnv d | x ∈ VisitedW nbr ↑Λ ∅ α κ}
        ≤ lawK d lam r p (restr (Subtype.val : ↥Λ → Site d) ⁻¹' A) := measure_mono h1
      _ = lawKV ↥Λ d lam r p A := by
          rw [← map_restr hfZ (p := p) hd hlam hr, Measure.map_apply (measurable_restr _) hAm]
      _ = lawT d n lam r p (restr (fun y : ↥Λ => toT n y.1) ⁻¹' A) := by
          rw [← map_restr hfT (p := p) hd hlam hr, Measure.map_apply (measurable_restr _) hAm]
      _ ≤ _ := measure_mono h2
  -- the sum over the torus
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin r) := by
    have e : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    rw [e]
    infer_instance
  have : IsProbabilityMeasure (lawT d n lam r p) := by
    unfold lawT lawKV
    infer_instance
  have hvis : ∀ v : Torus d n, visT α' ∅ v = {κ | v ∈ VisitedW tstep Set.univ ∅ α' κ} := by
    intro v
    simp [visT]
  have hQ : ∀ v : Torus d n, Qf lam r p α' {v}
      = (lawT d n lam r p).real {κ | v ∈ VisitedW tstep Set.univ ∅ α' κ} := by
    intro v
    have hm : MeasurableSet {κ : KEnvV (Torus d n) d | v ∈ VisitedW tstep Set.univ ∅ α' κ} :=
      ((MeasWStmt_holds (Torus d n) d tstep Set.univ ∅ α').2 v).1
    rw [← integral_indicator_one hm]
    unfold Qf Lf
    refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, ind, hvis]
    rfl
  have hT : ENNReal.ofReal (Tsum lam r p α')
      = ∑ v : Torus d n, lawT d n lam r p {κ | v ∈ VisitedW tstep Set.univ ∅ α' κ} := by
    unfold Tsum
    simp only [hQ]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
    exact Finset.sum_congr rfl fun v _ => ofReal_measureReal
  rw [boxVis_eq_sum, hT]
  refine (Finset.sum_le_sum hsite).trans ?_
  rw [← Finset.sum_image (f := fun v : Torus d n =>
    lawT d n lam r p {κ | v ∈ VisitedW tstep Set.univ ∅ α' κ}) hinjT]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

#print axioms BoxStmt_holds

end ArwHighDim.Seeded.Lower
