/-
The events "held after `j` releases" and "and the next release is a sleep" are measurable, and a
release is a sleep with probability `s`.

For a fixed list `q`, whether it is a chain and whether `v` is then held depend only on the
instructions of index below the number of topplings of `q` at each site. So the next instruction
at `v` is independent of this event. When the walk is bounded, all chains with the same number of
releases make the same numbers of topplings, so the events of the different lists can be made
disjoint without looking at any later instruction.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.Shared.RunK
import ArwPoint.CapStab

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace ReleaseLaw

variable {d : ℕ}

/-- The state after the list `l`, from one particle at the origin. -/
noncomputable abbrev run (κ : KEnv d) (l : List (Site d)) : (Site d → Option ℕ) × (Site d → ℕ) :=
  runListK nbr (δ₀ d) κ l

lemma run_snoc (κ : KEnv d) (l : List (Site d)) (y : Site d) :
    run κ (l ++ [y]) = toppleK nbr κ (run κ l) y := by
  simp [run, runListK, List.foldl_append]

/-! ## Measurability -/

/-- The value at `x` after one instruction used at `y`, from the values at `y` and at `x`. -/
def newVal (y x : Site d) (ins : Instr d) (keep : Bool) (a b : Option ℕ) : Option ℕ :=
  match ins with
  | none => if x = y then sleepTry a else b
  | some e =>
    let c := if x = y then some (actives a - 1) else b
    if keep = true ∧ x = nbr y e then arrive c else c

lemma useK_apply (y x : Site d) (ins : Instr d) (keep : Bool) (η : Site d → Option ℕ) :
    useK nbr y ins keep η x = newVal y x ins keep (η y) (η x) := by
  cases ins with
  | none => simp [useK, newVal, Function.update_apply]
  | some e =>
    cases keep with
    | false => simp [useK, newVal, Function.update_apply]
    | true =>
      by_cases h : x = nbr y e
      · subst h
        simp [useK, newVal, Function.update_apply]
      · simp [useK, newVal, Function.update_apply, h]

lemma measurableSet_ins (y : Site d) (n : ℕ) (a : Instr d) :
    MeasurableSet {κ : KEnv d | κ.1.2 y n = a} := by
  have h : Measurable fun κ : KEnv d => κ.1.2 y n := by fun_prop
  exact h (show MeasurableSet ({a} : Set (Instr d)) from .of_discrete)

lemma measurableSet_keep (y : Site d) (n : ℕ) (a : Bool) :
    MeasurableSet {κ : KEnv d | κ.2 y n = a} := by
  have h : Measurable fun κ : KEnv d => κ.2 y n := by fun_prop
  exact h (measurableSet_singleton a)

lemma measurable_run (l : List (Site d)) :
    (∀ x c, MeasurableSet {κ : KEnv d | (run κ l).1 x = c}) ∧
      ∀ x n, MeasurableSet {κ : KEnv d | (run κ l).2 x = n} := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun x c => ?_, fun x n => ?_⟩
    · have h : Measurable fun κ : KEnv d => κ.1.1 x := by fun_prop
      exact h (show MeasurableSet
        {b : Bool | arrive^[δ₀ d x] (if b then none else some 0) = c} from .of_discrete)
    · exact MeasurableSet.const (0 = n)
  | append_singleton l y ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun x c => ?_, fun x n => ?_⟩
    · have : {κ : KEnv d | (run κ (l ++ [y])).1 x = c}
          = ⋃ i : ℕ × Instr d × Bool × Option ℕ × Option ℕ,
            {κ : KEnv d | (run κ l).2 y = i.1} ∩ {κ | κ.1.2 y i.1 = i.2.1}
              ∩ {κ | κ.2 y i.1 = i.2.2.1} ∩ {κ | (run κ l).1 y = i.2.2.2.1}
              ∩ {κ | (run κ l).1 x = i.2.2.2.2}
              ∩ {_κ | newVal y x i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 = c} := by
        ext κ
        have hv : (run κ (l ++ [y])).1 x
            = newVal y x (κ.1.2 y ((run κ l).2 y)) (κ.2 y ((run κ l).2 y))
              ((run κ l).1 y) ((run κ l).1 x) := by
          rw [run_snoc]
          exact useK_apply y x _ _ _
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, hv]
        constructor
        · intro h
          exact ⟨(_, _, _, _, _), ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h⟩
        · rintro ⟨⟨n, ins, k, a, b⟩, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h⟩
          dsimp only at h1 h2 h3 h4 h5 h
          rw [h1, h2, h3, h4, h5]
          exact h
      rw [this]
      exact MeasurableSet.iUnion fun i => (((((h2 y _).inter (measurableSet_ins y _ _)).inter
        (measurableSet_keep y _ _)).inter (h1 y _)).inter (h1 x _)).inter (MeasurableSet.const _)
    · have hv : ∀ κ : KEnv d, (run κ (l ++ [y])).2 x
          = if x = y then (run κ l).2 y + 1 else (run κ l).2 x := by
        intro κ
        rw [run_snoc]
        exact Function.update_apply _ _ _ _
      simp only [hv]
      by_cases hxy : x = y
      · simp only [ite_eq_left hxy]
        have : {κ : KEnv d | (run κ l).2 y + 1 = n}
            = ⋃ m : ℕ, {κ : KEnv d | (run κ l).2 y = m} ∩ {_κ | m + 1 = n} := by
          ext κ
          simp
        rw [this]
        exact MeasurableSet.iUnion fun m => (h2 y m).inter (MeasurableSet.const _)
      · simp only [ite_eq_right hxy]
        exact h2 x n

lemma measurableSet_run (l : List (Site d)) (x : Site d) (Q : Option ℕ → Prop) :
    MeasurableSet {κ : KEnv d | Q ((run κ l).1 x)} := by
  have : {κ : KEnv d | Q ((run κ l).1 x)}
      = ⋃ c : Option ℕ, {κ : KEnv d | (run κ l).1 x = c} ∩ {_κ | Q c} := by
    ext κ
    simp
  rw [this]
  exact MeasurableSet.iUnion fun c => ((measurable_run l).1 x c).inter (MeasurableSet.const _)

lemma measurableSet_stable (v : Site d) (q : List (Site d)) :
    MeasurableSet {κ : KEnv d | StableW nbr Set.univ {v} (δ₀ d) κ q} := by
  unfold StableW
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
    measurableSet_run q x fun c => actives c ≤ keepsW {v} x

lemma measurableSet_chain (v : Site d) (j : ℕ) :
    ∀ q, MeasurableSet {κ : KEnv d | RelChain v κ j q} := by
  induction j with
  | zero =>
    intro q
    refine MeasurableSet.inter ?_ (measurableSet_stable v q)
    show MeasurableSet {κ : KEnv d | LegalW nbr Set.univ {v} (δ₀ d) κ q}
    unfold LegalW
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
      (MeasurableSet.const (q[k] ∈ Set.univ)).inter
        (measurableSet_run (q.take k) q[k] fun c => keepsW {v} q[k] < actives c)
  | succ j ih =>
    intro q
    simp only [RelChain, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun q₀ => MeasurableSet.iUnion fun l => ?_
    refine (ih q₀).inter ((measurableSet_run q₀ v fun c => 0 < actives c).inter
      ((MeasurableSet.const (q = q₀ ++ v :: l)).inter (MeasurableSet.inter ?_
        (measurableSet_stable v q))))
    show MeasurableSet {κ : KEnv d | ∀ (k : ℕ) (hk : k < l.length),
      keepsW {v} l[k] < actives (relSt κ (q₀ ++ v :: l.take k) l[k])}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
      measurableSet_run (q₀ ++ v :: l.take k) l[k] fun c => keepsW {v} l[k] < actives c

/-! ## Only the instructions used matter -/

lemma run_snd (κ : KEnv d) (l : List (Site d)) (x : Site d) : (run κ l).2 x = l.count x :=
  RunK.run_count l x

/-- Two environments which agree where `q` reads give the same states along `q`. -/
lemma run_agree {κ κ' : KEnv d} {q : List (Site d)} (h1 : κ.1.1 = κ'.1.1) (h3 : κ.2 = κ'.2)
    (h2 : ∀ x i, i < q.count x → κ.1.2 x i = κ'.1.2 x i) (p : List (Site d)) (hp : p <+: q) :
    run κ p = run κ' p :=
  RunK.run_congr h1 p fun y j hj => ⟨h2 y j (hj.trans_le (hp.sublist.count_le y)), by rw [h3]⟩

lemma chain_of_agree {κ κ' : KEnv d} {v : Site d} {j : ℕ} :
    ∀ {q : List (Site d)}, (∀ p, p <+: q → run κ p = run κ' p) → RelChain v κ j q →
      RelChain v κ' j q := by
  induction j with
  | zero =>
    rintro q h ⟨hl, hs⟩
    refine ⟨fun k hk => ?_, fun x hx => ?_⟩
    · have := hl k hk
      unfold run at h
      rwa [h _ (List.take_prefix k q)] at this
    · have := hs x hx
      unfold run at h
      rwa [h q (List.prefix_refl q)] at this
  | succ j ih =>
    rintro q h ⟨q₀, l, hc, hv, rfl, hl, hs⟩
    have h0 : ∀ p, p <+: q₀ → run κ p = run κ' p := fun p hp =>
      h p (hp.trans (List.prefix_append _ _))
    refine ⟨q₀, l, ih h0 hc, ?_, rfl, fun k hk => ?_, fun x hx => ?_⟩
    · unfold relSt
      unfold relSt run at *
      rwa [h0 q₀ (List.prefix_refl q₀)] at hv
    · have := hl k hk
      have hpre : q₀ ++ v :: l.take k <+: q₀ ++ v :: l := by
        rw [List.prefix_append_right_inj, List.cons_prefix_cons]
        exact ⟨rfl, List.take_prefix k l⟩
      unfold relSt at this ⊢
      unfold run at h
      rwa [h _ hpre] at this
    · have := hs x hx
      unfold run at h
      rwa [h _ (List.prefix_refl _)] at this

/-- `q` is a chain of `j` releases and `v` is then held. -/
def E (v : Site d) (j : ℕ) (q : List (Site d)) : Set (KEnv d) :=
  {κ | RelChain v κ j q ∧ 0 < actives (relSt κ q v)}

lemma measurableSet_E (v : Site d) (j : ℕ) (q : List (Site d)) : MeasurableSet (E v j q) :=
  (measurableSet_chain v j q).inter (measurableSet_run q v fun c => 0 < actives c)

lemma E_agree {κ κ' : KEnv d} {v : Site d} {j : ℕ} {q : List (Site d)} (h1 : κ.1.1 = κ'.1.1)
    (h3 : κ.2 = κ'.2) (h2 : ∀ x i, i < q.count x → κ.1.2 x i = κ'.1.2 x i) :
    κ ∈ E v j q ↔ κ' ∈ E v j q := by
  have h := run_agree h1 h3 h2
  have hq : relSt κ q = relSt κ' q := congrArg Prod.fst (h q (List.prefix_refl q))
  refine and_congr ⟨chain_of_agree h, chain_of_agree fun p hp => (h p hp).symm⟩ ?_
  rw [hq]

/-! ## A fresh instruction -/

lemma measurePreserving_update_infinitePi {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun q : (ι → X) × X => Function.update q.1 i q.2)
      ((Measure.infinitePi μ).prod (μ i)) (Measure.infinitePi μ) := by
  have hm : Measurable fun q : (ι → X) × X => Function.update q.1 i q.2 := measurable_update'
  refine ⟨hm, Measure.eq_infinitePi μ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun j _ => ht j)]
  have : (fun q : (ι → X) × X => Function.update q.1 i q.2) ⁻¹' Set.pi s t
      = Set.pi (s.erase i : Set ι) t ×ˢ (if i ∈ s then t i else Set.univ) := by
    ext ⟨x, a⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have := h j hj.2
        rwa [Function.update_of_ne hj.1] at this
      · split
        · rename_i hi
          simpa using h i hi
        · trivial
    · rintro ⟨h, ha⟩ j hj
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left hj] at ha
        simpa using ha
      · rw [Function.update_of_ne hji]
        exact h j ⟨hji, hj⟩
  rw [this, Measure.prod_prod, Measure.infinitePi_pi μ fun j _ => ht j]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, Finset.prod_erase_mul s (fun j => μ j (t j)) hi]
  · rw [ite_eq_right hi, Finset.erase_eq_of_notMem hi, measure_univ, mul_one]

variable {lam r p : ℝ}

/-- An event which does not look at the instruction `m` at `v` is independent of it. -/
lemma fresh_stacks [IsProbabilityMeasure (instrLaw d lam)] (v : Site d) (m : ℕ)
    (T : Set (Site d → ℕ → Instr d)) (hT : MeasurableSet T)
    (hinv : ∀ s a, Function.update s v (Function.update (s v) m a) ∈ T ↔ s ∈ T) :
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
        (T ∩ {s | s v m = none})
      = instrLaw d lam {none}
        * (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
            T := by
  set μ := instrLaw d lam with hμ
  set ν : Measure (ℕ → Instr d) := Measure.infinitePi fun _ : ℕ => μ with hν
  set S : Measure (Site d → ℕ → Instr d) := Measure.infinitePi fun _ : Site d => ν with hS
  have h1 : MeasurePreserving (fun q : (ℕ → Instr d) × Instr d => Function.update q.1 m q.2)
      (ν.prod μ) ν := measurePreserving_update_infinitePi (fun _ : ℕ => μ) m
  have h2 : MeasurePreserving
      (fun q : (Site d → ℕ → Instr d) × (ℕ → Instr d) => Function.update q.1 v q.2)
      (S.prod ν) S := measurePreserving_update_infinitePi (fun _ : Site d => ν) v
  have hΨ := h2.comp ((MeasurePreserving.id S).prod h1)
  have hZ : MeasurableSet {s : Site d → ℕ → Instr d | s v m = none} := by
    have h : Measurable fun s : Site d → ℕ → Instr d => s v m := by fun_prop
    exact h (show MeasurableSet ({none} : Set (Instr d)) from .of_discrete)
  have hA := measurePreserving_prodAssoc S ν μ
  have hmeas := hΨ.measure_preimage (hT.inter hZ).nullMeasurableSet
  rw [← hmeas, ← hA.measure_preimage (hΨ.measurable (hT.inter hZ)).nullMeasurableSet]
  have hset : MeasurableEquiv.prodAssoc ⁻¹'
        (((fun q : (Site d → ℕ → Instr d) × (ℕ → Instr d) => Function.update q.1 v q.2)
          ∘ Prod.map id fun q : (ℕ → Instr d) × Instr d => Function.update q.1 m q.2)
            ⁻¹' (T ∩ {s | s v m = none}))
      = ((fun q : (Site d → ℕ → Instr d) × (ℕ → Instr d) => Function.update q.1 v q.2) ⁻¹' T)
          ×ˢ {none} := by
    ext ⟨⟨s, x⟩, a⟩
    have h : Function.update s v (Function.update x m a) ∈ T ↔ Function.update s v x ∈ T := by
      have := hinv (Function.update s v x) a
      rwa [Function.update_self, Function.update_idem] at this
    show (Function.update s v (Function.update x m a) ∈ T
        ∧ Function.update s v (Function.update x m a) v m = none)
      ↔ Function.update s v x ∈ T ∧ a = none
    rw [h, Function.update_self, Function.update_self]
  rw [hset, Measure.prod_prod, h2.measure_preimage hT.nullMeasurableSet, mul_comm]

lemma fresh [IsProbabilityMeasure (instrLaw d lam)] [IsProbabilityMeasure (coin r)]
    (v : Site d) (m : ℕ) (D : Set (KEnv d)) (hD : MeasurableSet D)
    (hinv : ∀ (κ : KEnv d) (a : Instr d),
      (((κ.1.1, Function.update κ.1.2 v (Function.update (κ.1.2 v) m a)), κ.2) : KEnv d) ∈ D
        ↔ κ ∈ D) :
    lawK d lam r p (D ∩ {κ | κ.1.2 v m = none}) = instrLaw d lam {none} * lawK d lam r p D := by
  set B : Measure (Site d → Bool) := Measure.infinitePi fun _ : Site d => coin r with hB
  set S : Measure (Site d → ℕ → Instr d) :=
    Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam with hS
  set Q : Measure (Site d → ℕ → Bool) :=
    Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p with hQ
  have hlaw : lawK d lam r p = (B.prod S).prod Q := rfl
  have key : ∀ (b : Site d → Bool) (q : Site d → ℕ → Bool),
      S (Prod.mk b ⁻¹' ((fun a => (a, q)) ⁻¹' (D ∩ {κ | κ.1.2 v m = none})))
        = instrLaw d lam {none} * S (Prod.mk b ⁻¹' ((fun a => (a, q)) ⁻¹' D)) := by
    intro b q
    have hm : Measurable fun s : Site d → ℕ → Instr d => (((b, s), q) : KEnv d) := by fun_prop
    exact fresh_stacks v m _ (hm hD) fun s a => hinv ((b, s), q) a
  have hZ : MeasurableSet (D ∩ {κ : KEnv d | κ.1.2 v m = none}) :=
    hD.inter (measurableSet_ins v m none)
  have hfin : instrLaw d lam {none} ≠ ⊤ := measure_ne_top _ _
  rw [hlaw, Measure.prod_apply_symm hZ, Measure.prod_apply_symm hD,
    ← lintegral_const_mul' _ _ hfin]
  refine lintegral_congr fun q => ?_
  have hm : Measurable fun a : (Site d → Bool) × (Site d → ℕ → Instr d) =>
      ((a, q) : KEnv d) := by fun_prop
  rw [Measure.prod_apply (hm hZ), Measure.prod_apply (hm hD), ← lintegral_const_mul' _ _ hfin]
  exact lintegral_congr fun b => key b q

end ReleaseLaw

open ReleaseLaw in
theorem ReleaseLawStmt_holds : ReleaseLawStmt := by
  intro det d lam r p hd hlam v j
  have hHeq : {κ : KEnv d | RelHeld v j κ} = ⋃ q, E v j q := by
    ext κ
    rw [Set.mem_iUnion]
    rfl
  have hSeq : {κ : KEnv d | RelSleep v j κ}
      = ⋃ q, E v j q ∩ {κ | κ.1.2 v (q.count v) = none} := by
    ext κ
    rw [Set.mem_iUnion]
    exact exists_congr fun q => and_assoc.symm
  have hH : MeasurableSet {κ : KEnv d | RelHeld v j κ} := by
    rw [hHeq]
    exact MeasurableSet.iUnion fun q => measurableSet_E v j q
  have hS : MeasurableSet {κ : KEnv d | RelSleep v j κ} := by
    rw [hSeq]
    exact MeasurableSet.iUnion fun q => (measurableSet_E v j q).inter (measurableSet_ins v _ none)
  refine ⟨hH, hS, fun hb => ?_⟩
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  by_cases hr : IsProbabilityMeasure (coin r)
  swap
  · have h0 : lawK d lam r p = 0 := by
      have : Measure.infinitePi (fun _ : Site d => coin r) = 0 := by
        rw [Measure.infinitePi, dite_eq_right]
        exact fun h => hr (h 0)
      unfold lawK lawKV
      rw [this, Measure.zero_prod, Measure.zero_prod]
    simp [Measure.real, h0]
  obtain ⟨e, he⟩ := exists_surjective_nat (List (Site d))
  set D : ℕ → Set (KEnv d) := fun n => E v j (e n) ∩
    ⋂ m < n, ⋂ _ : (∀ x, (e m).count x = (e n).count x), (E v j (e m))ᶜ with hD
  set Z : ℕ → Set (KEnv d) := fun n => {κ | κ.1.2 v ((e n).count v) = none} with hZ
  have hDm : ∀ n, MeasurableSet (D n) := fun n =>
    (measurableSet_E v j _).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => (measurableSet_E v j _).compl)
  -- in a bounded environment all chains use the same instructions
  have hcount : ∀ κ : KEnv d, WalkBounded κ → ∀ q q', κ ∈ E v j q → κ ∈ E v j q' →
      ∀ x, q.count x = q'.count x := fun κ hκ q q' h h' =>
    ((det d κ hκ v).2.1 j q q' h.1 h'.1).1
  have hfirst : ∀ κ : KEnv d, ∀ q, κ ∈ E v j q → ∃ n, κ ∈ D n := by
    intro κ q hq
    classical
    have hex : ∃ n, κ ∈ E v j (e n) := by
      obtain ⟨n, hn⟩ := he q
      exact ⟨n, hn ▸ hq⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iInter]
    exact fun m hm _ => Nat.find_min hex hm
  have hdisj : ∀ (F : ℕ → Set (KEnv d)), (∀ n, F n ⊆ D n) →
      Pairwise (Function.onFun (AEDisjoint (lawK d lam r p)) F) := by
    intro F hF
    have key : ∀ m n, m < n → AEDisjoint (lawK d lam r p) (F m) (F n) := by
      intro m n hmn
      refine measure_mono_null ?_ (ae_iff.1 hb)
      rintro κ ⟨h1, h2⟩ hκ
      have hm := hF m h1
      have hn := hF n h2
      have := hn.2
      simp only [Set.mem_iInter] at this
      exact this m hmn (hcount κ hκ _ _ hm.1 hn.1) hm.1
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact key m n h
    · exact (key n m h).symm
  have hHae : lawK d lam r p {κ | RelHeld v j κ} = ∑' n, lawK d lam r p (D n) := by
    have : {κ : KEnv d | RelHeld v j κ} = ⋃ n, D n := by
      rw [hHeq]
      ext κ
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨q, hq⟩ => hfirst κ q hq, fun ⟨n, hn⟩ => ⟨e n, hn.1⟩⟩
    rw [this, measure_iUnion₀ (hdisj D fun _ => subset_rfl) fun n => (hDm n).nullMeasurableSet]
  have hSae : lawK d lam r p {κ | RelSleep v j κ} = ∑' n, lawK d lam r p (D n ∩ Z n) := by
    have : {κ : KEnv d | RelSleep v j κ} =ᵐ[lawK d lam r p] (⋃ n, D n ∩ Z n : Set (KEnv d)) := by
      rw [hSeq]
      refine Filter.eventuallyEqSet_iff.2 (hb.mono fun κ hκ => ?_)
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨q, hq, hz⟩
        obtain ⟨n, hn⟩ := hfirst κ q hq
        refine ⟨n, hn, ?_⟩
        show κ.1.2 v ((e n).count v) = none
        rw [hcount κ hκ _ _ hn.1 hq v]
        exact hz
      · rintro ⟨n, hn, hz⟩
        exact ⟨e n, hn.1, hz⟩
    rw [measure_congr this, measure_iUnion₀ (hdisj _ fun _ => Set.inter_subset_left) fun n =>
      ((hDm n).inter (measurableSet_ins v _ none)).nullMeasurableSet]
  have hstep : ∀ n, lawK d lam r p (D n ∩ Z n) = instrLaw d lam {none} * lawK d lam r p (D n) := by
    intro n
    refine fresh v _ (D n) (hDm n) fun κ a => ?_
    set κ' : KEnv d := ((κ.1.1,
      Function.update κ.1.2 v (Function.update (κ.1.2 v) ((e n).count v) a)), κ.2) with hκ'
    have hE : ∀ q : List (Site d), (∀ x, q.count x = (e n).count x) →
        (κ' ∈ E v j q ↔ κ ∈ E v j q) := by
      intro q hq
      refine E_agree rfl rfl fun x i hi => ?_
      show Function.update κ.1.2 v (Function.update (κ.1.2 v) ((e n).count v) a) x i = κ.1.2 x i
      by_cases hx : x = v
      · subst hx
        rw [hq] at hi
        rw [Function.update_self, Function.update_of_ne hi.ne]
      · rw [Function.update_of_ne hx]
    simp only [hD, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    refine and_congr (hE _ fun _ => rfl) (forall₂_congr fun m _ => forall_congr' fun hm => ?_)
    exact not_congr (hE _ hm)
  have hnone : instrLaw d lam {none} = ENNReal.ofReal (sOf lam) := ArwPoint.instrLaw_none lam
  have hs0 : 0 ≤ sOf lam := by
    unfold sOf
    positivity
  unfold Measure.real
  rw [hHae, hSae, tsum_congr hstep, ENNReal.tsum_mul_left, ENNReal.toReal_mul, hnone,
    ENNReal.toReal_ofReal hs0]

end ArwHighDim.Seeded
