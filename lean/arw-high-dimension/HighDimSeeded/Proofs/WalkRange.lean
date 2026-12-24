/-
Almost surely the ranges of the tree read from the walk and of the walk with retention agree, and
so do the numbers of jumps.
-/
import HighDimSeeded.Proofs.OdoTree
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ}

/-! ## The stacks -/

/-- Infinitely many of an independent family lie in a set of positive mass. -/
lemma ae_infinite_mem {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {A : Set α} (hA : MeasurableSet A) (h0 : μ A ≠ 0) {T : Set ℕ} (hT : T.Infinite) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ), {i | i ∈ T ∧ ω i ∈ A}.Infinite := by
  have h : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ n, ∃ i ∈ T, n < i ∧ ω i ∈ A := by
    rw [ae_all_iff]
    intro n
    have hlt : μ Aᶜ < 1 := by
      rw [prob_compl_eq_one_sub hA]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
      fun k => ?_) (zero_le)
    have hT' : (T \ Set.Iic n).Infinite := hT.sdiff (Set.finite_Iic n)
    obtain ⟨s, hs, hk⟩ := hT'.exists_subset_card_eq k
    calc _ ≤ Measure.infinitePi (fun _ : ℕ => μ) (Set.pi s fun _ => Aᶜ) := by
          refine measure_mono fun ω hω i hi hiA => ?_
          exact hω ⟨i, (hs hi).1, by simpa using (hs hi).2, hiA⟩
      _ = μ Aᶜ ^ k := by
          rw [Measure.infinitePi_pi _ fun _ _ => hA.compl, Finset.prod_const, hk]
  filter_upwards [h] with ω hω
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨i, hi, hn, hiA⟩ := hω n
  exact ⟨i, ⟨hi, hiA⟩, hn⟩

/-- Every stack has infinitely many jumps in every direction; infinitely many of them are
retained if `p > 0`, and none is if `p = 0`. -/
lemma ae_stacks (lam r p : ℝ) (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ κ ∂lawK d lam r p, (∀ x e, {i | κ.1.2 x i = some e}.Infinite) ∧
      (0 < p → ∀ x e, {i | κ.1.2 x i = some e ∧ κ.2 x i = true}.Infinite) ∧
      (p = 0 → ∀ x i, κ.2 x i = false) := by
  have hI := isProbabilityMeasure_instrLaw d lam hd hlam
  have hco : ∀ q ∈ Set.Icc (0 : ℝ) 1, coin01 q = coin q := fun q hq => by
    unfold coin01
    rw [min_eq_left hq.2, max_eq_right hq.1]
  have : IsProbabilityMeasure (coin r) := by
    rw [← hco r hr]
    infer_instance
  have hne : ∀ e : Fin d × Bool, instrLaw d lam {some e} ≠ 0 := by
    intro e
    have hc : ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    refine fun h => hc (le_antisymm ?_ (zero_le))
    rw [← h]
    unfold instrLaw
    rw [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply]
    refine le_trans ?_ (le_add_left (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ e)))
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul,
      mul_one]
  set Q : Measure (Site d → ℕ → Bool) :=
    Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p with hQ
  set S : Measure (Site d → ℕ → Instr d) :=
    Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam with hS
  set B : Measure (Site d → Bool) := Measure.infinitePi fun _ : Site d => coin r with hB
  have hlaw : lawK d lam r p = (B.prod S).prod Q := rfl
  -- the instructions
  have hstack : ∀ᵐ s ∂S, ∀ x e, {i | s x i = some e}.Infinite := by
    rw [ae_all_iff]
    intro x
    rw [ae_all_iff]
    intro e
    have h := ae_infinite_mem (instrLaw d lam) (A := {some e}) trivial (hne e) Set.infinite_univ
    have hm := measurePreserving_eval_infinitePi
      (fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam) x
    exact (hm.quasiMeasurePreserving.ae h).mono fun s hs => by simpa using hs
  have h1 : ∀ᵐ a ∂B.prod S, ∀ x e, {i | a.2 x i = some e}.Infinite :=
    Measure.quasiMeasurePreserving_snd.ae hstack
  have hA : ∀ᵐ κ ∂lawK d lam r p, ∀ x e, {i | κ.1.2 x i = some e}.Infinite := by
    rw [hlaw]
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have hret : ∀ᵐ κ ∂lawK d lam r p, 0 < p →
      ∀ x e, {i | κ.1.2 x i = some e ∧ κ.2 x i = true}.Infinite := by
    by_cases hp0 : 0 < p
    swap
    · exact Filter.Eventually.of_forall fun _ h => absurd h hp0
    have htrue : coin01 p {true} ≠ 0 := by
      rw [hco p hp]
      unfold coin
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_singleton true), smul_eq_mul, mul_one]
      exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hp0) le_self_add).ne'
    have h : ∀ᵐ κ ∂lawK d lam r p,
        ∀ x e, {i | κ.1.2 x i = some e ∧ κ.2 x i = true}.Infinite := by
      rw [ae_all_iff]
      intro x
      rw [ae_all_iff]
      intro e
      have hmeas : MeasurableSet
          {κ : KEnv d | {i | κ.1.2 x i = some e ∧ κ.2 x i = true}.Infinite} := by
        have : {κ : KEnv d | {i | κ.1.2 x i = some e ∧ κ.2 x i = true}.Infinite}
            = ⋂ n : ℕ, ⋃ i : ℕ, ⋃ _ : n < i,
              {κ : KEnv d | κ.1.2 x i = some e} ∩ {κ : KEnv d | κ.2 x i = true} := by
          ext κ
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
            exists_prop]
          constructor
          · intro h n
            obtain ⟨i, hi, hn⟩ := h.exists_gt n
            exact ⟨i, hn, hi⟩
          · intro h
            refine Set.infinite_of_forall_exists_gt fun n => ?_
            obtain ⟨i, hn, hi⟩ := h n
            exact ⟨i, hi, hn⟩
        rw [this]
        refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
          MeasurableSet.iUnion fun _ => MeasurableSet.inter ?_ ?_
        · exact (show Measurable fun κ : KEnv d => κ.1.2 x i by fun_prop)
            (show MeasurableSet ({some e} : Set (Instr d)) from trivial)
        · exact (show Measurable fun κ : KEnv d => κ.2 x i by fun_prop)
            (measurableSet_singleton true)
      rw [hlaw, Measure.ae_prod_iff_ae_ae hmeas]
      filter_upwards [h1] with a ha
      have h := ae_infinite_mem (coin01 p) (A := {true}) (measurableSet_singleton true) htrue
        (ha x e)
      have hm := measurePreserving_eval_infinitePi
        (fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p) x
      exact (hm.quasiMeasurePreserving.ae h).mono fun k hk => by simpa using hk
    exact h.mono fun _ h _ => h
  have hnone : ∀ᵐ κ ∂lawK d lam r p, p = 0 → ∀ x i, κ.2 x i = false := by
    by_cases hp0 : p = 0
    swap
    · exact Filter.Eventually.of_forall fun _ h => absurd h hp0
    have h : ∀ᵐ κ ∂lawK d lam r p, ∀ x i, κ.2 x i = false := by
      rw [ae_all_iff]
      intro x
      rw [ae_all_iff]
      intro i
      have h0 : ∀ᵐ b ∂coin01 p, b = false := by
        have : coin01 p = Measure.dirac false := by
          subst hp0
          rw [hco 0 ⟨le_rfl, zero_le_one⟩]
          simp [coin]
        rw [this, ae_dirac_eq]
        rfl
      have h2 : ∀ᵐ k ∂Q, k x i = false :=
        ((measurePreserving_eval_infinitePi (fun _ : ℕ => coin01 p) i).comp
          (measurePreserving_eval_infinitePi
            (fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p) x)).quasiMeasurePreserving.ae
          h0
      rw [hlaw]
      exact Measure.quasiMeasurePreserving_snd.ae h2
    exact h.mono fun _ h _ => h
  filter_upwards [hA, hret, hnone] with κ h2 h3 h4
  exact ⟨h2, h3, h4⟩

/-! ## The deterministic part -/

variable (seed : Bool) (κ : KEnv d) (ω' : Marks d)

/-- The positions of the vertices of the tree. -/
def posSet (ω : Marks d) : Set (Site d) := {x | ∃ k, Alive seed ⊤ ω k ∧ pos ω k = x}

lemma newCount_eq (ω : Marks d) : newCount seed ⊤ ω = ((posSet seed ω).encard : ℝ≥0∞) := by
  classical
  set F : Set ℕ := {k | Alive seed ⊤ ω k ∧ IsNew seed ⊤ ω k} with hF
  have h1 : newCount seed ⊤ ω = (F.encard : ℝ≥0∞) := by
    rw [← ENNReal.tsum_set_one, tsum_subtype F fun _ => (1 : ℝ≥0∞)]
    unfold newCount
    refine tsum_congr fun k => ?_
    rw [Set.indicator_apply]
    exact if_congr Iff.rfl rfl rfl
  have hinj : Set.InjOn (pos ω) F := by
    intro j hj k hk h
    rcases lt_trichotomy j k with hlt | he | hlt
    · exact absurd h (hk.2 j hlt hj.1 (below_top k j))
    · exact he
    · exact absurd h.symm (hj.2 k hlt hk.1 (below_top j k))
  have himg : pos ω '' F = posSet seed ω := by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk.1, rfl⟩
    · intro hx
      have hx' : ∃ k, Alive seed ⊤ ω k ∧ pos ω k = x := hx
      obtain ⟨h1, h2⟩ := Nat.find_spec hx'
      refine ⟨Nat.find hx', ⟨h1, fun j hj ha _ h => ?_⟩, h2⟩
      exact Nat.find_min hx' hj ⟨ha, h.trans h2⟩
  rw [h1, ← himg, hinj.encard_image]

/-- Every jump which a site has used was emitted by a processed vertex. -/
lemma used_source (z : Site d) (i K : ℕ) (hi : i < usedW seed κ ω' K z) :
    ∃ p c l, nodeW seed κ ω' p = some (z, l) ∧ c < l.length ∧ c < 2 ∧
      usedW seed κ ω' p z + c = i := by
  induction K with
  | zero => simp [usedW, walkAfter] at hi
  | succ K ih =>
    by_cases hlt' : i < usedW seed κ ω' K z
    · exact ih hlt'
    rcases step_cases seed κ ω' K with ⟨-, hu', -⟩ | ⟨y, e, keep, -, -, hS, hn⟩
    · unfold usedW at hi hlt'
      rw [hu'] at hi
      exact absurd hi hlt'
    have hyz : y = z := by
      by_contra h
      unfold usedW at hi hlt'
      rw [hS] at hi
      simp only [procW, Function.update_of_ne (Ne.symm h)] at hi
      exact hlt' hi
    subst hyz
    have h2 := (node_list seed κ ω' hn).1
    have h3 : (listW seed κ (walkAfter seed κ ω' K) y K).length ≤ 2 := by
      unfold listW
      split_ifs <;> simp
    exact ⟨K, i - usedW seed κ ω' K y, _, hn, by omega, by omega, by omega⟩

/-- The sites which use unboundedly many jumps. -/
def heavyW : Set (Site d) := {y | ∀ N, ∃ K, N < usedW seed κ ω' K y}

lemma heavyW_nbr (hW : WalkMatchStmt) (y : Site d) (e : Fin d × Bool)
    (hret : {i | κ.1.2 y i = some e ∧ κ.2 y i = true}.Infinite)
    (hy : y ∈ heavyW seed κ ω') :
    nbr y e ∈ heavyW seed κ ω' ∧ nbr y e ∈ posSet seed (walkMarks seed κ ω') := by
  classical
  -- `N` retained jumps in the direction `e` give `N` distinct children
  have key : ∀ N, ∃ K, N ≤ (atW seed κ ω' K (nbr y e)).card := by
    intro N
    obtain ⟨s, hs, hsc⟩ := hret.exists_subset_card_eq N
    obtain ⟨K, hK⟩ := hy ((s.sup fun i => jc (κ.1.2 y) i) + 1)
    have hch : ∀ i ∈ s, ∃ p c l, nodeW seed κ ω' p = some (y, l) ∧ c < 2 ∧
        usedW seed κ ω' p y + c = jc (κ.1.2 y) i ∧
        ∃ l', nodeW seed κ ω' (2 * p + 1 + c) = some (nbr y e, l') := by
      intro i hi
      have h1 : κ.1.2 y i = some e := (hs hi).1
      have h2 : κ.2 y i = true := (hs hi).2
      have hj : jumpAt (κ.1.2 y) (jc (κ.1.2 y) i) = i :=
        jumpAt_jc (by rw [h1]; exact Option.some_ne_none e)
      have hlt : jc (κ.1.2 y) i < usedW seed κ ω' K y :=
        lt_of_le_of_lt (Finset.le_sup (f := fun i => jc (κ.1.2 y) i) hi) (by omega)
      obtain ⟨p, c, l, hn, hc, hc2, hpc⟩ := used_source seed κ ω' y _ K hlt
      obtain ⟨l', hl'⟩ := node_child seed κ ω' hn hc hc2 (by rw [hpc, hj]; exact h2)
      have hdir : y + jumpDir (κ.1.2 y) (usedW seed κ ω' p y + c) = nbr y e := by
        unfold jumpDir
        rw [hpc, hj, h1]
        exact add_nbr_zero y e
      rw [hdir] at hl'
      exact ⟨p, c, l, hn, hc2, hpc, l', hl'⟩
    choose! P C L hn hc2 hpc hl' using hch
    refine ⟨s.sup (fun i => 2 * P i + 1 + C i) + 1, ?_⟩
    rw [← hsc]
    refine Finset.card_le_card_of_injOn (fun i => 2 * P i + 1 + C i) (fun i hi => ?_) ?_
    · rw [Finset.mem_coe, mem_atW]
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := fun i => 2 * P i + 1 + C i) hi), hl' i hi⟩
    · intro i hi j hj h
      have h1 := hc2 i hi
      have h2 := hc2 j hj
      dsimp only at h
      have hP : P i = P j := by omega
      have hC : C i = C j := by omega
      have h3 := hpc i hi
      rw [hP, hC, hpc j hj] at h3
      have h4 := jumpAt_jc (I := κ.1.2 y) (c := i)
        (by rw [show κ.1.2 y i = some e from (hs hi).1]; exact Option.some_ne_none e)
      have h5 := jumpAt_jc (I := κ.1.2 y) (c := j)
        (by rw [show κ.1.2 y j = some e from (hs hj).1]; exact Option.some_ne_none e)
      rw [← h4, ← h5, h3]
  constructor
  · intro N
    obtain ⟨K, hK⟩ := key (N + 2)
    refine ⟨K, ?_⟩
    rw [(used_bit seed κ ω' K (nbr y e)).1]
    have := le_siteJumps seed κ (nbr y e)
      (show 0 < (atW seed κ ω' K (nbr y e)).card by omega)
    omega
  · obtain ⟨K, hK⟩ := key 1
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
    obtain ⟨-, l, hl⟩ := (mem_atW seed κ ω').1 hj
    obtain ⟨h1, h2⟩ := hW d seed κ ω' j
    change _ ↔ (nodeW seed κ ω' j).isSome = true at h1
    change ∀ y l, nodeW seed κ ω' j = some (y, l) → _ at h2
    exact ⟨j, h1.2 (by rw [hl]; rfl), (h2 _ l hl).1⟩

/-- A set which is not empty and closed under one step up is infinite. -/
lemma infinite_of_step (hd : 0 < d) (H : Set (Site d)) (hne : H.Nonempty)
    (hstep : ∀ y ∈ H, nbr y (⟨0, hd⟩, true) ∈ H) : H.Infinite := by
  intro hfin
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image H (fun y => y ⟨0, hd⟩) hfin hne
  have h := hmax _ (hstep y hy)
  simp [nbr] at h

/-- The tree with infinitely many jumps visits infinitely many sites. -/
lemma posSet_infinite (hW : WalkMatchStmt) (hd : 0 < d)
    (hret : ∀ x e, {i | κ.1.2 x i = some e ∧ κ.2 x i = true}.Infinite)
    (htop : jumpTotal seed ⊤ (walkMarks seed κ ω') = ⊤) :
    (posSet seed (walkMarks seed κ ω')).Infinite := by
  classical
  intro hfin
  -- a position with unboundedly many processed vertices
  have hheavy : (heavyW seed κ ω').Nonempty := by
    by_contra hne
    have hb : ∀ y, ∃ N, ∀ K, usedW seed κ ω' K y ≤ N := by
      intro y
      by_contra h
      refine hne ⟨y, fun N => ?_⟩
      by_contra h'
      exact h ⟨N, fun K => not_lt.1 fun hK => h' ⟨K, hK⟩⟩
    choose B hB using hb
    have hsum : ∀ K, ((odoW seed κ ω' K).sum fun _ n => n) ≤ ∑ y ∈ hfin.toFinset, B y := by
      intro K
      have hsub : (odoW seed κ ω' K).support ⊆ hfin.toFinset := by
        intro y hy
        rw [Set.Finite.mem_toFinset]
        rw [Finsupp.mem_support_iff, odoW_apply] at hy
        obtain ⟨p, c, l, hn, -⟩ := used_source seed κ ω' y 0 K (Nat.pos_of_ne_zero hy)
        obtain ⟨h1, h2⟩ := hW d seed κ ω' p
        change _ ↔ (nodeW seed κ ω' p).isSome = true at h1
        change ∀ y l, nodeW seed κ ω' p = some (y, l) → _ at h2
        exact ⟨p, h1.2 (by rw [hn]; rfl), (h2 y l hn).1⟩
      rw [Finsupp.sum_of_support_subset _ hsub (fun _ n => n) (fun _ _ => rfl)]
      exact Finset.sum_le_sum fun y _ => hB y K
    have h : jumpTotal seed ⊤ (walkMarks seed κ ω')
        ≤ ((∑ y ∈ hfin.toFinset, B y : ℕ) : ℝ≥0∞) := by
      rw [jumpTotal_eq seed κ ω' hW, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun K => ?_
      rw [← Nat.cast_sum, ← sum_odoW]
      exact_mod_cast hsum K
    rw [htop, top_le_iff] at h
    exact ENNReal.natCast_ne_top _ h
  refine infinite_of_step hd _ hheavy (fun y hy => (heavyW_nbr seed κ ω' hW y _ (hret y _) hy).1)
    (hfin.subset fun y hy => ?_)
  obtain ⟨K, hK⟩ := hy 0
  obtain ⟨p, c, l, hn, -⟩ := used_source seed κ ω' y 0 K hK
  obtain ⟨h1, h2⟩ := hW d seed κ ω' p
  change _ ↔ (nodeW seed κ ω' p).isSome = true at h1
  change ∀ y l, nodeW seed κ ω' p = some (y, l) → _ at h2
  exact ⟨p, h1.2 (by rw [hn]; rfl), (h2 y l hn).1⟩

/-- With infinitely many jumps the walk with retention visits infinitely many sites. -/
lemma visitedK_infinite (hd : 0 < d)
    (hret : ∀ x e, {i | κ.1.2 x i = some e ∧ κ.2 x i = true}.Infinite)
    (htop : JK nbr (α0 d) κ = ⊤) : (VisitedK nbr (α0 d) κ).Infinite := by
  classical
  intro hfin
  -- toppled sites are visited
  have htop_vis : ∀ l, LegalK nbr (α0 d) κ l → ∀ x ∈ l, x ∈ VisitedK nbr (α0 d) κ := by
    intro l hl x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    refine ⟨l.take k, fun j hj => ?_, hl k hk⟩
    have hj' : j < k := by
      rw [List.length_take] at hj
      omega
    have := hl j (by omega)
    rwa [List.getElem_take, List.take_take, min_eq_left hj'.le]
  set U : Set (Site d) := {x | ∀ N, ∃ l, LegalK nbr (α0 d) κ l ∧ N < jc (κ.1.2 x) (l.count x)}
    with hU
  have hUv : U ⊆ VisitedK nbr (α0 d) κ := by
    intro x hx
    obtain ⟨l, hl, h⟩ := hx 0
    refine htop_vis l hl x ?_
    by_contra hmem
    rw [List.count_eq_zero_of_not_mem hmem] at h
    simp [jc] at h
  have hne : U.Nonempty := by
    by_contra hne
    have hb : ∀ x, ∃ N, ∀ l, LegalK nbr (α0 d) κ l → jc (κ.1.2 x) (l.count x) ≤ N := by
      intro x
      by_contra h
      refine hne ⟨x, fun N => ?_⟩
      by_contra h'
      exact h ⟨N, fun l hl => not_lt.1 fun hlt => h' ⟨l, hl, hlt⟩⟩
    choose B hB using hb
    have h : JK nbr (α0 d) κ ≤ ((∑ x ∈ hfin.toFinset, B x : ℕ) : ℕ∞) := by
      refine iSup₂_le fun l hl => ?_
      rw [← sum_odoL]
      have hsub : (odoL κ l).support ⊆ hfin.toFinset := by
        intro x hx
        rw [Set.Finite.mem_toFinset]
        exact htop_vis l hl x (List.mem_toFinset.1 (Finsupp.support_onFinset_subset hx))
      rw [Finsupp.sum_of_support_subset _ hsub (fun _ n => n) (fun _ _ => rfl)]
      exact_mod_cast Finset.sum_le_sum fun x _ => hB x l hl
    rw [htop, top_le_iff] at h
    exact ENat.natCast_ne_top _ h
  refine infinite_of_step hd U hne (fun x hx => ?_) (hfin.subset hUv)
  set e : Fin d × Bool := (⟨0, hd⟩, true) with he
  set y := nbr x e with hy
  intro N
  -- enough retained jumps from `x` to `y`
  obtain ⟨s, hs, hsc⟩ := (hret x e).exists_subset_card_eq (2 * N + 4)
  set M := (s.sup fun i => jc (κ.1.2 x) i) + 1 with hM
  obtain ⟨l, hl, hlM⟩ := hx M
  have hcount : ∀ i ∈ s, i < l.count x := by
    intro i hi
    by_contra h
    have h1 : jc (κ.1.2 x) (l.count x) ≤ jc (κ.1.2 x) i :=
      Nat.count_monotone _ (not_lt.1 h)
    have h2 : jc (κ.1.2 x) i ≤ s.sup fun i => jc (κ.1.2 x) i :=
      Finset.le_sup (f := fun i => jc (κ.1.2 x) i) hi
    omega
  have hin : 2 * N + 4 ≤ inflow κ (odoL κ l) y := by
    have hsub : x ∈ (odoL κ l).support := by
      rw [Finsupp.mem_support_iff, odoL_apply]
      omega
    refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hsub)
    rw [← hsc]
    refine Finset.card_le_card_of_injOn (fun i => jc (κ.1.2 x) i) (fun i hi => ?_) ?_
    · have h1 : κ.1.2 x i = some e := (hs hi).1
      have h2 : κ.2 x i = true := (hs hi).2
      have hj : jumpAt (κ.1.2 x) (jc (κ.1.2 x) i) = i :=
        jumpAt_jc (by rw [h1]; exact Option.some_ne_none e)
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_, by rw [hj]; exact h2⟩
      · have h3 := Nat.count_strict_mono (p := fun i => κ.1.2 x i ≠ none)
          (show κ.1.2 x i ≠ none by rw [h1]; exact Option.some_ne_none e) (hcount i hi)
        simpa [odoL_apply, jc] using h3
      · unfold jumpDir
        rw [hj, h1]
        exact add_nbr_zero x e
    · intro i hi j hj h
      have h4 := jumpAt_jc (I := κ.1.2 x) (c := i)
        (by rw [show κ.1.2 x i = some e from (hs hi).1]; exact Option.some_ne_none e)
      have h5 := jumpAt_jc (I := κ.1.2 x) (c := j)
        (by rw [show κ.1.2 x j = some e from (hs hj).1]; exact Option.some_ne_none e)
      dsimp only at h
      rw [← h4, ← h5, h]
  -- topple `y` until it has used more than `N` jumps
  have hmore : ∀ n, ∃ l', LegalK nbr (α0 d) κ l' ∧ (∀ z, l.count z ≤ l'.count z) ∧
      (N < jc (κ.1.2 y) (l'.count y) ∨
        (l'.count y = l.count y + n ∧
          count (confL (α0 d) κ l y) + jc (κ.1.2 y) (l.count y)
            ≤ count (confL (α0 d) κ l' y) + jc (κ.1.2 y) (l'.count y))) := by
    have hbig : 2 * N + 4 ≤ count (confL (α0 d) κ l y) + jc (κ.1.2 y) (l.count y) := by
      have h := particlesK κ l hl y
      rw [odoL_apply] at h
      omega
    intro n
    induction n with
    | zero => exact ⟨l, hl, fun _ => le_rfl, Or.inr ⟨rfl, le_rfl⟩⟩
    | succ n ih =>
      obtain ⟨l', hl', hle, h⟩ := ih
      rcases h with h | ⟨hc, hsum⟩
      · exact ⟨l', hl', hle, Or.inl h⟩
      by_cases hN : N < jc (κ.1.2 y) (l'.count y)
      · exact ⟨l', hl', hle, Or.inl hN⟩
      have hact : 2 ≤ count (confL (α0 d) κ l' y) := by omega
      obtain ⟨m, hm, hm2⟩ : ∃ m, confL (α0 d) κ l' y = some m ∧ 2 ≤ m := by
        cases hcy : confL (α0 d) κ l' y with
        | none => rw [hcy] at hact; simp [count] at hact
        | some m => exact ⟨m, rfl, by rw [hcy] at hact; simpa [count] using hact⟩
      have hleg : LegalK nbr (α0 d) κ (l' ++ [y]) :=
        (legalK_snoc _ _ _ _).2 ⟨hl', by rw [hm]; simp [actives]; omega⟩
      refine ⟨l' ++ [y], hleg, fun z => (hle z).trans (by rw [List.count_append]; omega),
        Or.inr ⟨?_, ?_⟩⟩
      · rw [List.count_append, List.count_singleton_self]
        omega
      have h1 := particlesK κ _ hleg y
      have h2 := particlesK κ _ hl' y
      have h3 : inflow κ (odoL κ l') y ≤ inflow κ (odoL κ (l' ++ [y])) y :=
        inflow_mono κ (fun z => by
          rw [odoL_apply, odoL_apply]
          exact Nat.count_monotone _ (by rw [List.count_append]; omega)) y
      rw [odoL_apply] at h1 h2
      omega
  obtain ⟨l', hl', -, h⟩ := hmore ((jumpAt (κ.1.2 y) N) + 1)
  refine ⟨l', hl', ?_⟩
  rcases h with h | ⟨hc, -⟩
  · exact h
  have hinf : {i | κ.1.2 y i ≠ none}.Infinite :=
    (hret y e).mono fun i hi => by
      change κ.1.2 y i ≠ none
      rw [show κ.1.2 y i = some e from hi.1]
      exact Option.some_ne_none e
  have h1 := Nat.count_monotone (fun i => κ.1.2 y i ≠ none)
    (show jumpAt (κ.1.2 y) N + 1 ≤ l'.count y by omega)
  unfold jumpAt at h1
  rw [Nat.count_nth_succ_of_infinite hinf] at h1
  unfold jc
  omega

/-- Without retention the tree has finitely many jumps. -/
lemma jumpTotal_ne_top_of_none (hW : WalkMatchStmt) (h : ∀ x i, κ.2 x i = false) :
    jumpTotal seed ⊤ (walkMarks seed κ ω') ≠ ⊤ := by
  have h1 : ∀ k, k ≠ 0 → lenW seed κ ω' k = 0 := by
    intro k hk
    rcases hn : nodeW seed κ ω' k with _ | ⟨y, l⟩
    · simp [lenW, hn]
    obtain ⟨z, lz, -, -, -, hkeep⟩ := node_source seed κ ω' hk hn
    rw [h] at hkeep
    exact absurd hkeep (by simp)
  rw [jumpTotal_eq seed κ ω' hW, tsum_eq_single 0 fun k hk => by rw [h1 k hk, Nat.cast_zero]]
  exact ENNReal.natCast_ne_top _

theorem WalkRangeStmt_holds : WalkRangeStmt := by
  intro hT hS d lam r p seed hd hlam hr hp
  have hW : WalkMatchStmt := WalkMatchStmt_holds
  have hae := ae_stacks (d := d) lam r p hd hlam hr hp
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (marksLaw d lam r p) := by unfold marksLaw; infer_instance
  have h2 : ∀ᵐ z ∂(lawK d lam r p).prod (marksLaw d lam r p),
      (∀ x e, {i | z.1.1.2 x i = some e}.Infinite) ∧
      (0 < p → ∀ x e, {i | z.1.1.2 x i = some e ∧ z.1.2 x i = true}.Infinite) ∧
      (p = 0 → ∀ x i, z.1.2 x i = false) :=
    Measure.quasiMeasurePreserving_fst.ae hae
  filter_upwards [h2] with z hz
  obtain ⟨κ, ω'⟩ := z
  obtain ⟨hall, hret, hnone⟩ := hz
  dsimp only at hall hret hnone ⊢
  have hinf : ∀ x : Site d, {i | κ.1.2 x i ≠ none}.Infinite := fun x =>
    (hall x (⟨0, hd⟩, true)).mono fun i (hi : κ.1.2 x i = some _) => by
      change κ.1.2 x i ≠ none
      rw [hi]
      exact Option.some_ne_none _
  obtain ⟨hTeq, hTodo⟩ := hT d seed κ ω'
  obtain ⟨hSeq, hSvis⟩ := hS d seed κ hinf
  have hJ : jumpTotal seed ⊤ (walkMarks seed κ ω')
      = (JK nbr (Finsupp.single 0 1) (seedEnv seed κ) : ℝ≥0∞) := hTeq.trans hSeq.symm
  refine ⟨?_, hJ⟩
  rw [newCount_eq]
  congr 1
  unfold RK
  by_cases htop : minJumps seed κ = ⊤
  swap
  · obtain ⟨u, hu, hsum, hpos⟩ := hTodo htop
    have h : posSet seed (walkMarks seed κ ω')
        = VisitedK nbr (Finsupp.single 0 1) (seedEnv seed κ) := by
      ext x
      exact (hpos x).symm.trans (hSvis u hu hsum x).symm
    rw [h]
  have htop' : jumpTotal seed ⊤ (walkMarks seed κ ω') = ⊤ := hTeq.trans htop
  have hp0 : 0 < p := by
    refine lt_of_le_of_ne hp.1 fun h => ?_
    exact jumpTotal_ne_top_of_none seed κ ω' hW (hnone h.symm) htop'
  have hJtop : JK nbr (α0 d) (seedEnv seed κ) = ⊤ := by
    have h : (JK nbr (α0 d) (seedEnv seed κ) : ℝ≥0∞) = ⊤ := hSeq.trans htop
    exact ENat.toENNReal_eq_top.1 h
  have h1 := posSet_infinite seed κ ω' hW hd (hret hp0) htop'
  have h2 := visitedK_infinite (seedEnv seed κ) hd
    (by rw [seedEnv_stack, seedEnv_keep]; exact hret hp0) hJtop
  rw [h1.encard_eq]
  exact h2.encard_eq.symm

end ArwHighDim.Seeded
