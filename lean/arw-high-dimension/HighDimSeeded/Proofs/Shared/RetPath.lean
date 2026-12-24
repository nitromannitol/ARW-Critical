import HighDimSeeded.UpperReturns
import ArwDensity.StackProb

/-!
The return to `v` by a two-step path (`d4:lem:expansion`, l.259-266), from a state in which `v` is
held and the stacks are unused.

* `Sq_retFrom_iff`: the return through a given neighbour, in terms of single instructions.
* `Sq_cyl2`, `Sq_instr_*`: probabilities of events of finitely many instructions and bits.
* `Sq_twoStep`: the probability of a return through some neighbour is `Sq_phi`.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ}

/-! ### The neighbours -/

/-- The direction of the step back. -/
def Sq_back (e : Fin d × Bool) : Fin d × Bool := (e.1, !e.2)

lemma Sq_nbr_ne (v : Site d) (e : Fin d × Bool) : nbr v e ≠ v := by
  intro h
  have := congrFun h e.1
  simp only [nbr, Function.update_self] at this
  split_ifs at this <;> omega

lemma Sq_nbr_inj {v : Site d} {e e' : Fin d × Bool} (h : nbr v e = nbr v e') : e = e' := by
  obtain ⟨i, b⟩ := e
  obtain ⟨j, c⟩ := e'
  have hi := congrFun h i
  simp only [nbr, Function.update_self, Function.update_apply] at hi
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl] at hi
    cases b <;> cases c <;> simp_all
  · rw [ite_eq_right hij] at hi
    cases b <;> simp at hi

lemma Sq_nbr_back (v : Site d) (e f : Fin d × Bool) : nbr (nbr v e) f = v ↔ f = Sq_back e := by
  have h0 : nbr (nbr v e) (Sq_back e) = v := by
    funext k
    obtain ⟨i, b⟩ := e
    by_cases hk : k = i
    · subst hk
      cases b <;> simp [nbr, Sq_back]
    · simp [nbr, Sq_back, Function.update_of_ne hk]
  exact ⟨fun h => Sq_nbr_inj (h.trans h0.symm), fun h => h ▸ h0⟩

/-! ### The run at the neighbour -/

/-- The unused stacks. -/
abbrev Sq_Xi (d : ℕ) := (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)

/-- The `i`-th instruction at `x` is a retained jump in the direction `f`. -/
def Sq_hit (ξ : Sq_Xi d) (x : Site d) (f : Fin d × Bool) (i : ℕ) : Prop :=
  ξ.1 x i = some f ∧ ξ.2 x i = true

instance Sq_hit_decidable (ξ : Sq_Xi d) (x : Site d) (f : Fin d × Bool) (i : ℕ) :
    Decidable (Sq_hit ξ x f i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The instructions before `i` are sleep attempts. -/
def Sq_slept (ξ : Sq_Xi d) (x : Site d) (i : ℕ) : Prop := ∀ j < i, ξ.1 x j = none

/-- The particle which arrives at `x` brings one back to `v`: with a sleeper at `x` the first or
the second jump does, without one only the first instruction can. -/
def Sq_ret (ξ : Sq_Xi d) (x : Site d) (f : Fin d × Bool) (sleeper : Bool) : Prop :=
  if sleeper then
    (∃ m, Sq_slept ξ x m ∧ Sq_hit ξ x f m) ∨
      (∃ m, Sq_slept ξ x m ∧ ξ.1 x m ≠ none ∧ ¬ Sq_hit ξ x f m ∧ Sq_hit ξ x f (m + 1))
  else Sq_hit ξ x f 0

lemma Sq_runFrom_snoc (η : Site d → Option ℕ) (ξ : Sq_Xi d) (l : List (Site d)) (a : Site d) :
    runFrom η ξ (l ++ [a])
      = toppleK nbr ((fun _ => false, ξ.1), ξ.2) (runFrom η ξ l) a := by
  simp [runFrom]

/-! ### The probability -/

/-- A cylinder over finitely many sites and finitely many instructions of each. -/
lemma Sq_cyl {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (F : Finset (Site d)) (J : Site d → Finset ℕ) (a : Site d → ℕ → Set α)
    (ha : ∀ z i, MeasurableSet (a z i)) :
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => μ)
        {f | ∀ z ∈ F, ∀ i ∈ J z, f z i ∈ a z i} = ∏ z ∈ F, ∏ i ∈ J z, μ (a z i) := by
  have h : {f : Site d → ℕ → α | ∀ z ∈ F, ∀ i ∈ J z, f z i ∈ a z i}
      = Set.pi F fun z => Set.pi (J z) (a z) := by
    ext f
    simp [Set.mem_pi]
  rw [h, Measure.infinitePi_pi _ (fun z _ => MeasurableSet.pi (J z).countable_toSet
    fun i _ => ha z i)]
  exact Finset.prod_congr rfl fun z _ => Measure.infinitePi_pi _ fun i _ => ha z i

/-- The same for the instructions and the retention bits together. -/
lemma Sq_cyl2 (d : ℕ) (lam p : ℝ) [IsProbabilityMeasure (instrLaw d lam)]
    (F : Finset (Site d)) (J : Site d → Finset ℕ) (a : Site d → ℕ → Set (Instr d))
    (b : Site d → ℕ → Set Bool) :
    stackLaw d lam p {ξ | ∀ z ∈ F, ∀ i ∈ J z, ξ.1 z i ∈ a z i ∧ ξ.2 z i ∈ b z i}
      = ∏ z ∈ F, ∏ i ∈ J z, instrLaw d lam (a z i) * coin01 p (b z i) := by
  have h : {ξ : Sq_Xi d | ∀ z ∈ F, ∀ i ∈ J z, ξ.1 z i ∈ a z i ∧ ξ.2 z i ∈ b z i}
      = {f | ∀ z ∈ F, ∀ i ∈ J z, f z i ∈ a z i} ×ˢ {f | ∀ z ∈ F, ∀ i ∈ J z, f z i ∈ b z i} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_prod]
    exact ⟨fun h => ⟨fun z hz i hi => (h z hz i hi).1, fun z hz i hi => (h z hz i hi).2⟩,
      fun h z hz i hi => ⟨h.1 z hz i hi, h.2 z hz i hi⟩⟩
  rw [h, stackLaw, Measure.prod_prod, Sq_cyl _ F J a (fun _ _ => trivial),
    Sq_cyl _ F J b (fun _ _ => MeasurableSet.of_discrete)]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun z _ => Finset.prod_mul_distrib.symm

/-! ### The law of one instruction and one bit -/

lemma Sq_instr_none (d : ℕ) (lam : ℝ) :
    instrLaw d lam {none} = ENNReal.ofReal (sOf lam) := by
  simp [instrLaw, sOf]

lemma Sq_instr_some (d : ℕ) (lam : ℝ) (hlam : 0 < lam) (f : Fin d × Bool) :
    instrLaw d lam {some f} = ENNReal.ofReal (uOf lam * tauOf d) := by
  have h : uOf lam * tauOf d = 1 / ((1 + lam) * (2 * d)) := by
    have : (1 + lam) ≠ 0 := by positivity
    have hu : uOf lam = 1 / (1 + lam) := by
      rw [uOf, sOf]
      field_simp
      ring
    rw [hu, tauOf, div_mul_div_comm, one_mul]
  rw [h]
  classical
  simp only [instrLaw, Measure.add_apply, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g _ hg
    simp [hg]
  · simp

lemma Sq_uOf_pos (lam : ℝ) (hlam : 0 < lam) : 0 < uOf lam := by
  have : uOf lam = 1 / (1 + lam) := by
    rw [uOf, sOf]
    field_simp
    ring
  rw [this]
  positivity

lemma Sq_sOf_nonneg (lam : ℝ) (hlam : 0 < lam) : 0 ≤ sOf lam := by
  unfold sOf
  positivity

lemma Sq_instr_jump (d : ℕ) (lam : ℝ) (hlam : 0 < lam)
    [IsProbabilityMeasure (instrLaw d lam)] :
    instrLaw d lam {none}ᶜ = ENNReal.ofReal (uOf lam) := by
  rw [prob_compl_eq_one_sub (show MeasurableSet ({none} : Set (Instr d)) from trivial),
    Sq_instr_none, uOf, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (Sq_sOf_nonneg lam hlam)]

lemma Sq_coin_true (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    coin01 p {true} = ENNReal.ofReal p := by
  rw [coin01, min_eq_left hp.2, max_eq_right hp.1]
  simp [coin]

lemma Sq_coin_univ (p : ℝ) : coin01 p Set.univ = 1 := measure_univ

lemma Sq_tau_pos (d : ℕ) (hd : 0 < d) : 0 < tauOf d := by
  unfold tauOf
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

lemma Sq_tau_le (d : ℕ) (hd : 0 < d) : tauOf d ≤ 1 / 2 := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold tauOf
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-! ### The events -/

lemma Sq_meas_instr (x : Site d) (i : ℕ) (a : Set (Instr d)) :
    MeasurableSet {ξ : Sq_Xi d | ξ.1 x i ∈ a} :=
  measurableSet_preimage (f := fun ξ : Sq_Xi d => ξ.1 x i) (by fun_prop)
    (show MeasurableSet a from trivial)

lemma Sq_meas_hit (x : Site d) (f : Fin d × Bool) (i : ℕ) :
    MeasurableSet {ξ : Sq_Xi d | Sq_hit ξ x f i} :=
  (Sq_meas_instr x i {some f}).inter <|
    measurableSet_preimage (f := fun ξ : Sq_Xi d => ξ.2 x i) (by fun_prop)
      (measurableSet_singleton true)

lemma Sq_meas_slept (x : Site d) (m : ℕ) : MeasurableSet {ξ : Sq_Xi d | Sq_slept ξ x m} := by
  have : {ξ : Sq_Xi d | Sq_slept ξ x m} = ⋂ j ∈ Set.Iio m, {ξ | ξ.1 x j ∈ ({none} : Set _)} := by
    ext ξ
    simp [Sq_slept]
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable _) fun j _ => Sq_meas_instr x j _

/-- `v` sends a retained particle in the direction `e`, and the first `n` instructions and bits
of `x` lie in given sets. -/
lemma Sq_pair (lam p : ℝ) [IsProbabilityMeasure (instrLaw d lam)] (v x : Site d)
    (hxv : x ≠ v) (e : Fin d × Bool) (n : ℕ) (a : ℕ → Set (Instr d)) (b : ℕ → Set Bool) :
    stackLaw d lam p {ξ | Sq_hit ξ v e 0 ∧ ∀ i < n, ξ.1 x i ∈ a i ∧ ξ.2 x i ∈ b i}
      = instrLaw d lam {some e} * coin01 p {true}
          * ∏ i ∈ Finset.range n, instrLaw d lam (a i) * coin01 p (b i) := by
  classical
  have h : {ξ : Sq_Xi d | Sq_hit ξ v e 0 ∧ ∀ i < n, ξ.1 x i ∈ a i ∧ ξ.2 x i ∈ b i}
      = {ξ | ∀ z ∈ ({v, x} : Finset (Site d)), ∀ i ∈ (if z = v then {0} else Finset.range n),
          ξ.1 z i ∈ (if z = v then ({some e} : Set (Instr d)) else a i)
            ∧ ξ.2 z i ∈ (if z = v then ({true} : Set Bool) else b i)} := by
    ext ξ
    simp [Sq_hit, hxv]
  rw [h, Sq_cyl2 d lam p {v, x} (fun z => if z = v then {0} else Finset.range n)
      (fun z i => if z = v then {some e} else a i) (fun z i => if z = v then {true} else b i),
    Finset.prod_pair hxv.symm]
  simp [hxv]

lemma Sq_meas_ret (x : Site d) (f : Fin d × Bool) (b : Bool) :
    MeasurableSet {ξ : Sq_Xi d | Sq_ret ξ x f b} := by
  cases b
  · simpa [Sq_ret] using Sq_meas_hit x f 0
  · simp only [Sq_ret, ite_true, Set.ofPred_or, Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.union (MeasurableSet.iUnion fun m => ?_)
      (MeasurableSet.iUnion fun m => ?_)
    · exact (Sq_meas_slept x m).inter (Sq_meas_hit x f m)
    · exact (Sq_meas_slept x m).inter ((Sq_meas_instr x m {none}).compl.inter
        ((Sq_meas_hit x f m).compl.inter (Sq_meas_hit x f (m + 1))))

/-- The probability of the return through one neighbour. -/
lemma Sq_one (lam p : ℝ) (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (v x : Site d) (hxv : x ≠ v) (e f : Fin d × Bool) (b : Bool) :
    stackLaw d lam p {ξ | Sq_hit ξ v e 0 ∧ Sq_ret ξ x f b}
      = ENNReal.ofReal (uOf lam * p * tauOf d * (p * tauOf d *
          (uOf lam + (1 - uOf lam * p * tauOf d) * (b.toNat : ℝ)))) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set u := uOf lam with hu
  set τ := tauOf d with hτ
  set s := sOf lam with hs
  have hu0 : 0 < u := Sq_uOf_pos lam hlam
  have hτ0 : 0 < τ := Sq_tau_pos d hd
  have hs0 : 0 ≤ s := Sq_sOf_nonneg lam hlam
  have hsu : 1 - s = u := rfl
  have hs1 : s < 1 := by linarith
  have hp0 := hp.1
  set c := u * τ * p with hc
  have hc0 : 0 ≤ c := by positivity
  have hcu : c ≤ u := by
    have h1 : τ * p ≤ 1 := by
      have := Sq_tau_le d hd
      calc τ * p ≤ 1 * 1 := mul_le_mul (by linarith) hp.2 hp0 zero_le_one
        _ = 1 := one_mul 1
    calc c = u * (τ * p) := by ring
      _ ≤ u * 1 := mul_le_mul_of_nonneg_left h1 hu0.le
      _ = u := mul_one u
  have hq : instrLaw d lam {some f} * coin01 p {true} = ENNReal.ofReal c := by
    rw [Sq_instr_some d lam hlam, Sq_coin_true p hp, ← ENNReal.ofReal_mul (by positivity)]
  have hqe : instrLaw d lam {some e} * coin01 p {true} = ENNReal.ofReal c := by
    rw [Sq_instr_some d lam hlam, Sq_coin_true p hp, ← ENNReal.ofReal_mul (by positivity)]
  have hsleep : instrLaw d lam {none} * coin01 p Set.univ = ENNReal.ofReal s := by
    rw [Sq_instr_none, Sq_coin_univ, mul_one]
  -- the sleeps before the index `m`
  have hpre : ∀ (m : ℕ) (a : ℕ → Set (Instr d)) (b' : ℕ → Set Bool),
      (∀ i < m, a i = {none} ∧ b' i = Set.univ) →
      ∏ i ∈ Finset.range m, instrLaw d lam (a i) * coin01 p (b' i) = ENNReal.ofReal (s ^ m) := by
    intro m a b' h
    rw [ENNReal.ofReal_pow hs0]
    conv_rhs => rw [← Finset.card_range m]
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(h i (Finset.mem_range.1 hi)).1, (h i (Finset.mem_range.1 hi)).2, hsleep]
  cases b
  · have h : {ξ : Sq_Xi d | Sq_hit ξ v e 0 ∧ Sq_ret ξ x f false}
        = {ξ | Sq_hit ξ v e 0 ∧ ∀ i < 1, ξ.1 x i ∈ ({some f} : Set _)
            ∧ ξ.2 x i ∈ ({true} : Set Bool)} := by
      ext ξ
      simp [Sq_ret, Sq_hit]
    rw [h, Sq_pair lam p v x hxv e 1 (fun _ => {some f}) (fun _ => {true}),
      Finset.prod_range_one, hq, hqe, ← ENNReal.ofReal_mul hc0]
    congr 1
    simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, add_zero, hc]
    ring
  · set E1 : ℕ → Set (Sq_Xi d) := fun m =>
      {ξ | Sq_hit ξ v e 0 ∧ Sq_slept ξ x m ∧ Sq_hit ξ x f m} with hE1
    set E2 : ℕ → Set (Sq_Xi d) := fun m =>
      {ξ | Sq_hit ξ v e 0 ∧ Sq_slept ξ x m ∧ ξ.1 x m ≠ none ∧ ¬ Sq_hit ξ x f m
        ∧ Sq_hit ξ x f (m + 1)} with hE2
    have h : {ξ : Sq_Xi d | Sq_hit ξ v e 0 ∧ Sq_ret ξ x f true} = (⋃ m, E1 m) ∪ ⋃ m, E2 m := by
      ext ξ
      simp only [Sq_ret, ite_true, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, hE1, hE2,
        and_or_left, exists_and_left]
    have m1 : ∀ m, MeasurableSet (E1 m) := fun m =>
      (Sq_meas_hit v e 0).inter ((Sq_meas_slept x m).inter (Sq_meas_hit x f m))
    have m2 : ∀ m, MeasurableSet (E2 m) := fun m =>
      (Sq_meas_hit v e 0).inter ((Sq_meas_slept x m).inter
        ((Sq_meas_instr x m {none}).compl.inter
          ((Sq_meas_hit x f m).compl.inter (Sq_meas_hit x f (m + 1)))))
    -- the first jump determines the index
    have first : ∀ (ξ : Sq_Xi d) m m', Sq_slept ξ x m → ξ.1 x m ≠ none → Sq_slept ξ x m' →
        ξ.1 x m' ≠ none → m = m' := by
      intro ξ m m' h1 h2 h3 h4
      rcases lt_trichotomy m m' with h | h | h
      · exact absurd (h3 m h) h2
      · exact h
      · exact absurd (h1 m' h) h4
    have hj : ∀ (ξ : Sq_Xi d) m, Sq_hit ξ x f m → ξ.1 x m ≠ none := fun ξ m h => by
      rw [h.1]
      simp
    have d1 : Pairwise (Function.onFun Disjoint E1) := by
      intro m m' hmm
      refine Set.disjoint_left.2 fun ξ h1 h2 => hmm ?_
      exact first ξ m m' h1.2.1 (hj ξ m h1.2.2) h2.2.1 (hj ξ m' h2.2.2)
    have d2 : Pairwise (Function.onFun Disjoint E2) := by
      intro m m' hmm
      refine Set.disjoint_left.2 fun ξ h1 h2 => hmm ?_
      exact first ξ m m' h1.2.1 h1.2.2.1 h2.2.1 h2.2.2.1
    have d12 : Disjoint (⋃ m, E1 m) (⋃ m, E2 m) := by
      refine Set.disjoint_left.2 fun ξ h1 h2 => ?_
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h1
      obtain ⟨m', hm'⟩ := Set.mem_iUnion.1 h2
      have := first ξ m m' hm.2.1 (hj ξ m hm.2.2) hm'.2.1 hm'.2.2.1
      exact hm'.2.2.2.1 (this ▸ hm.2.2)
    have v1 : ∀ m, stackLaw d lam p (E1 m) = ENNReal.ofReal (c * c * s ^ m) := by
      intro m
      set a : ℕ → Set (Instr d) := fun i => if i < m then {none} else {some f} with ha
      set b' : ℕ → Set Bool := fun i => if i < m then Set.univ else {true} with hb
      have h1 : E1 m = {ξ | Sq_hit ξ v e 0 ∧ ∀ i < m + 1, ξ.1 x i ∈ a i ∧ ξ.2 x i ∈ b' i} := by
        ext ξ
        simp only [hE1, Set.mem_ofPred_eq, ha, hb]
        refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h => ⟨fun j hj => ?_, ?_⟩⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
          · simp [h', h.1 i h']
          · simpa [Sq_hit] using h.2
        · simpa [hj] using (h j (by omega)).1
        · simpa [Sq_hit] using h m (by omega)
      rw [h1, Sq_pair lam p v x hxv e (m + 1) a b', Finset.prod_range_succ,
        hpre m a b' (fun i hi => by simp [ha, hb, hi])]
      simp only [ha, hb, lt_irrefl, ite_false]
      rw [hq, hqe, ← ENNReal.ofReal_mul (pow_nonneg hs0 m), ← ENNReal.ofReal_mul hc0]
      congr 1
      ring
    have v2 : ∀ m, stackLaw d lam p (E2 m) = ENNReal.ofReal (c * ((u - c) * c) * s ^ m) := by
      intro m
      set a : ℕ → Set (Instr d) := fun i =>
        if i < m then {none} else if i = m then {none}ᶜ else {some f} with ha
      set b' : ℕ → Set Bool := fun i => if i = m + 1 then {true} else Set.univ with hb
      set a₂ : ℕ → Set (Instr d) := fun i => if i < m then {none} else {some f} with ha2
      set b₂ : ℕ → Set Bool := fun i => if i < m then Set.univ else {true} with hb2
      set G : Set (Sq_Xi d) :=
        {ξ | Sq_hit ξ v e 0 ∧ ∀ i < m + 2, ξ.1 x i ∈ a i ∧ ξ.2 x i ∈ b' i} with hG
      set H : Set (Sq_Xi d) :=
        {ξ | Sq_hit ξ v e 0 ∧ ∀ i < m + 2, ξ.1 x i ∈ a₂ i ∧ ξ.2 x i ∈ b₂ i} with hH
      have memG : ∀ ξ, ξ ∈ G ↔ Sq_hit ξ v e 0 ∧ Sq_slept ξ x m ∧ ξ.1 x m ≠ none
          ∧ Sq_hit ξ x f (m + 1) := by
        intro ξ
        simp only [hG, Set.mem_ofPred_eq, ha, hb]
        refine and_congr_right fun _ => ⟨fun h => ⟨fun j hj => ?_, ?_, ?_⟩, fun h i hi => ?_⟩
        · simpa [hj] using (h j (by omega)).1
        · simpa using (h m (by omega)).1
        · simpa [Sq_hit, show ¬ m + 1 < m by omega] using h (m + 1) (by omega)
        · rcases lt_trichotomy i m with h' | rfl | h'
          · simp [h', show i ≠ m + 1 by omega, h.1 i h']
          · simpa using h.2.1
          · obtain rfl : i = m + 1 := by omega
            simpa [Sq_hit, show ¬ m + 1 < m by omega] using h.2.2
      have memH : ∀ ξ, ξ ∈ H ↔ Sq_hit ξ v e 0 ∧ Sq_slept ξ x m ∧ Sq_hit ξ x f m
          ∧ Sq_hit ξ x f (m + 1) := by
        intro ξ
        simp only [hH, Set.mem_ofPred_eq, ha2, hb2]
        refine and_congr_right fun _ => ⟨fun h => ⟨fun j hj => ?_, ?_, ?_⟩, fun h i hi => ?_⟩
        · simpa [hj] using (h j (by omega)).1
        · simpa [Sq_hit] using h m (by omega)
        · simpa [Sq_hit, show ¬ m + 1 < m by omega] using h (m + 1) (by omega)
        · rcases lt_trichotomy i m with h' | rfl | h'
          · simp [h', h.1 i h']
          · simpa [Sq_hit] using h.2.1
          · obtain rfl : i = m + 1 := by omega
            simpa [Sq_hit, show ¬ m + 1 < m by omega] using h.2.2
      have h1 : E2 m = G \ H := by
        ext ξ
        simp only [hE2, Set.mem_ofPred_eq, Set.mem_sdiff, memG, memH]
        tauto
      have hHG : H ⊆ G := fun ξ h => by
        rw [memH] at h
        rw [memG]
        exact ⟨h.1, h.2.1, hj ξ m h.2.2.1, h.2.2.2⟩
      have hHm : MeasurableSet H := by
        have : H = {ξ | Sq_hit ξ v e 0} ∩ ({ξ | Sq_slept ξ x m} ∩ ({ξ | Sq_hit ξ x f m}
            ∩ {ξ | Sq_hit ξ x f (m + 1)})) := by
          ext ξ
          rw [memH]
          rfl
        rw [this]
        exact (Sq_meas_hit v e 0).inter ((Sq_meas_slept x m).inter
          ((Sq_meas_hit x f m).inter (Sq_meas_hit x f (m + 1))))
      have hGv : stackLaw d lam p G = ENNReal.ofReal (c * (u * c) * s ^ m) := by
        rw [hG, Sq_pair lam p v x hxv e (m + 2) a b', Finset.prod_range_succ,
          Finset.prod_range_succ, hpre m a b' (fun i hi => by
            simp [ha, hb, hi, show i ≠ m + 1 by omega])]
        have e1 : a m = {none}ᶜ := by simp [ha]
        have e2 : b' m = Set.univ := by simp [hb]
        have e3 : a (m + 1) = {some f} := by simp [ha]
        have e4 : b' (m + 1) = {true} := by simp [hb]
        rw [e1, e2, e3, e4, hq, hqe, Sq_instr_jump d lam hlam, Sq_coin_univ, mul_one, ← hu,
          ← ENNReal.ofReal_mul (pow_nonneg hs0 m),
          ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs0 m) hu0.le),
          ← ENNReal.ofReal_mul hc0]
        congr 1
        ring
      have hHv : stackLaw d lam p H = ENNReal.ofReal (c * (c * c) * s ^ m) := by
        rw [hH, Sq_pair lam p v x hxv e (m + 2) a₂ b₂, Finset.prod_range_succ,
          Finset.prod_range_succ, hpre m a₂ b₂ (fun i hi => by simp [ha2, hb2, hi])]
        have e1 : a₂ m = {some f} := by simp [ha2]
        have e2 : b₂ m = {true} := by simp [hb2]
        have e3 : a₂ (m + 1) = {some f} := by simp [ha2, show ¬ m + 1 < m by omega]
        have e4 : b₂ (m + 1) = {true} := by simp [hb2, show ¬ m + 1 < m by omega]
        rw [e1, e2, e3, e4, hq, hqe, ← ENNReal.ofReal_mul (pow_nonneg hs0 m),
          ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs0 m) hc0),
          ← ENNReal.ofReal_mul hc0]
        congr 1
        ring
      have : stackLaw d lam p (G \ H) = stackLaw d lam p G - stackLaw d lam p H :=
        measure_sdiff hHG hHm.nullMeasurableSet (by rw [hHv]; exact ENNReal.ofReal_ne_top)
      rw [h1, this, hGv, hHv, ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      ring
    have hsum : ∀ k : ℝ, 0 ≤ k → ∑' m : ℕ, ENNReal.ofReal (k * s ^ m)
        = ENNReal.ofReal (k / u) := by
      intro k hk
      have hg := summable_geometric_of_lt_one hs0 hs1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg hk (pow_nonneg hs0 m))
        (hg.mul_left k), tsum_mul_left, tsum_geometric_of_lt_one hs0 hs1, hsu, div_eq_mul_inv]
    have huc : 0 ≤ (u - c) * c := mul_nonneg (by linarith) hc0
    rw [h, measure_union d12 (MeasurableSet.iUnion m2), measure_iUnion d1 m1,
      measure_iUnion d2 m2]
    simp only [v1, v2]
    rw [hsum _ (mul_nonneg hc0 hc0), hsum _ (mul_nonneg hc0 huc),
      ← ENNReal.ofReal_add (div_nonneg (mul_nonneg hc0 hc0) hu0.le)
        (div_nonneg (mul_nonneg hc0 huc) hu0.le)]
    congr 1
    simp only [Bool.toNat_true, Nat.cast_one, mul_one, hc]
    field_simp
    ring


/-- The state at `v` and `x` after `v` and then `n` times `x` are toppled, when the first
instruction of `v` is a retained jump to `x`. -/
lemma Sq_run (η : Site d → Option ℕ) (ξ : Sq_Xi d) (v : Site d) (e : Fin d × Bool)
    (hv : η v = some 1) (h0 : Sq_hit ξ v e 0) (n : ℕ) :
    let x := nbr v e
    let s := runFrom η ξ (v :: List.replicate n x)
    s.2 x = n ∧
      (0 < actives (s.1 v) ↔ ∃ i < n, Sq_hit ξ x (Sq_back e) i) ∧
      s.1 x = (List.range n).foldl
        (fun o i => match ξ.1 x i with
          | none => sleepTry o
          | some _ => some (actives o - 1)) (arrive (η x)) ∧
      (∀ i < n, Sq_hit ξ x (Sq_back e) i → 0 < actives (s.1 v)) ∧
      ((¬ ∃ i < n, Sq_hit ξ x (Sq_back e) i) → s.1 v = some 0) := by
  intro x
  have hxv : x ≠ v := Sq_nbr_ne v e
  induction n with
  | zero =>
    have h1 : runFrom η ξ [v]
        = (Function.update (Function.update η v (some 0)) x (arrive (η x)),
            Function.update (fun _ => 0) v 1) := by
      have : (Function.update η v (some (actives (η v) - 1))) (nbr v e) = η x :=
        Function.update_of_ne hxv _ _
      simp only [runFrom, List.foldl_cons, List.foldl_nil, toppleK, useK, h0.1, h0.2,
        ite_true, this]
      simp [hv, actives, x]
    simp only [List.replicate_zero, h1]
    have hsv : Function.update (Function.update η v (some 0)) x (arrive (η x)) v = some 0 := by
      rw [Function.update_of_ne hxv.symm, Function.update_self]
    refine ⟨by rw [Function.update_of_ne hxv], ?_, by simp, by simp, fun _ => hsv⟩
    rw [hsv]
    simp [actives]
  | succ n ih =>
    have hl : v :: List.replicate (n + 1) x = (v :: List.replicate n x) ++ [x] := by
      rw [List.replicate_succ']
      rfl
    simp only [hl, Sq_runFrom_snoc]
    set s := runFrom η ξ (v :: List.replicate n x) with hs
    obtain ⟨hc, hA, hx, _, h00⟩ := ih
    have key : (toppleK nbr ((fun _ => false, ξ.1), ξ.2) s x).2 x = n + 1 := by
      simp [toppleK, hc]
    have hstate : (toppleK nbr ((fun _ => false, ξ.1), ξ.2) s x).1
        = useK nbr x (ξ.1 x n) (ξ.2 x n) s.1 := by
      simp [toppleK, hc]
    have hex : (∃ i < n + 1, Sq_hit ξ x (Sq_back e) i) ↔
        (∃ i < n, Sq_hit ξ x (Sq_back e) i) ∨ Sq_hit ξ x (Sq_back e) n := by
      constructor
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
        · exact Or.inl ⟨i, h', h⟩
        · exact Or.inr h
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨n, by omega, h⟩
    have hxx : useK nbr x (ξ.1 x n) (ξ.2 x n) s.1 x
        = (match ξ.1 x n with
            | none => sleepTry (s.1 x)
            | some _ => some (actives (s.1 x) - 1)) := by
      cases hI : ξ.1 x n with
      | none => simp [useK]
      | some f =>
        have : x ≠ nbr x f := (Sq_nbr_ne x f).symm
        simp only [useK]
        split_ifs
        · rw [Function.update_of_ne this, Function.update_self]
        · rw [Function.update_self]
    have hxv' : useK nbr x (ξ.1 x n) (ξ.2 x n) s.1 v
        = if Sq_hit ξ x (Sq_back e) n then arrive (s.1 v) else s.1 v := by
      cases hI : ξ.1 x n with
      | none =>
        rw [ite_eq_right (by simp [Sq_hit, hI])]
        simp [useK, Function.update_of_ne hxv.symm]
      | some f =>
        have hiff : Sq_hit ξ x (Sq_back e) n ↔ nbr x f = v ∧ ξ.2 x n = true := by
          rw [Sq_nbr_back v e f]
          simp [Sq_hit, hI]
        simp only [useK]
        by_cases hk : ξ.2 x n = true
        · rw [ite_eq_left hk]
          by_cases hf : nbr x f = v
          · rw [ite_eq_left (hiff.2 ⟨hf, hk⟩), hf, Function.update_self,
              Function.update_of_ne hxv.symm]
          · rw [ite_eq_right (fun h => hf (hiff.1 h).1), Function.update_of_ne (Ne.symm hf),
              Function.update_of_ne hxv.symm]
        · rw [ite_eq_right hk, ite_eq_right (fun h => hk (hiff.1 h).2),
            Function.update_of_ne hxv.symm]
    have hav : ∀ o : Option ℕ, 0 < actives (arrive o) := by
      intro o
      cases o <;> simp [arrive, actives]
    have hvA : 0 < actives (useK nbr x (ξ.1 x n) (ξ.2 x n) s.1 v) ↔
        ∃ i < n + 1, Sq_hit ξ x (Sq_back e) i := by
      rw [hxv', hex]
      by_cases h : Sq_hit ξ x (Sq_back e) n
      · rw [ite_eq_left h]
        exact ⟨fun _ => Or.inr h, fun _ => hav _⟩
      · rw [ite_eq_right h, hA]
        simp [h]
    refine ⟨key, by rw [hstate]; exact hvA, ?_, ?_, ?_⟩
    · rw [hstate, hxx, hx, List.range_succ, List.foldl_append]
      rfl
    · intro i hi h
      rw [hstate]
      exact hvA.2 ⟨i, hi, h⟩
    · intro h
      rw [hstate, hxv', ite_eq_right (fun h' => h (hex.2 (Or.inr h'))), h00]
      exact fun h' => h (hex.2 (Or.inl h'))

/-- The number of active particles at `x` after `n` of its instructions, from `a` of them. -/
def Sq_count (ξ : Sq_Xi d) (x : Site d) (o : Option ℕ) (n : ℕ) : Option ℕ :=
  (List.range n).foldl
    (fun o i => match ξ.1 x i with
      | none => sleepTry o
      | some _ => some (actives o - 1)) o

lemma Sq_count_succ (ξ : Sq_Xi d) (x : Site d) (o : Option ℕ) (n : ℕ) :
    Sq_count ξ x o (n + 1) = (match ξ.1 x n with
      | none => sleepTry (Sq_count ξ x o n)
      | some _ => some (actives (Sq_count ξ x o n) - 1)) := by
  simp only [Sq_count, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- One active particle: only the first instruction is used. -/
lemma Sq_count_one (ξ : Sq_Xi d) (x : Site d) (n : ℕ) (hn : 0 < n) :
    actives (Sq_count ξ x (some 1) n) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [Sq_count_succ]
      cases ξ.1 x 0 <;> simp [Sq_count, sleepTry, actives]
    · have h0 := ih h
      rw [Sq_count_succ]
      cases ξ.1 x n with
      | none =>
        dsimp only
        generalize Sq_count ξ x (some 1) n = o at h0 ⊢
        rcases o with _ | (_ | k) <;> simp_all [sleepTry, actives]
      | some f => simp [actives] at h0 ⊢; omega

/-- Two particles stay two as long as the instructions are sleep attempts. -/
lemma Sq_count_slept (ξ : Sq_Xi d) (x : Site d) (n : ℕ) (h : Sq_slept ξ x n) :
    Sq_count ξ x (some 2) n = some 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Sq_count_succ, h n (by omega), ih (fun j hj => h j (by omega))]
    rfl

/-- After the first jump one particle is left, which has one more instruction. -/
lemma Sq_count_after (ξ : Sq_Xi d) (x : Site d) (m : ℕ) (h : Sq_slept ξ x m)
    (hm : ξ.1 x m ≠ none) :
    Sq_count ξ x (some 2) (m + 1) = some 1 ∧
      ∀ n, m + 1 < n → actives (Sq_count ξ x (some 2) n) = 0 := by
  have h1 : Sq_count ξ x (some 2) (m + 1) = some 1 := by
    rw [Sq_count_succ, Sq_count_slept ξ x m h]
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hm
    rw [hf]
    rfl
  refine ⟨h1, fun n hn => ?_⟩
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Sq_count_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h' | h'
    · have h0 := ih h'
      cases ξ.1 x n with
      | none =>
        dsimp only
        generalize Sq_count ξ x (some 2) n = o at h0 ⊢
        rcases o with _ | (_ | k) <;> simp_all [sleepTry, actives]
      | some f => simp [actives] at h0 ⊢; omega
    · rw [← h', h1]
      cases ξ.1 x (m + 1) <;> simp [sleepTry, actives]

/-- From a held state, a return through the neighbour `nbr v e` alone. -/
theorem Sq_retFrom_iff (η : Site d → Option ℕ) (ξ : Sq_Xi d) (v : Site d) (e : Fin d × Bool)
    (hη : HeldState v η) :
    RetFrom η ξ v {nbr v e} ↔
      Sq_hit ξ v e 0 ∧
        Sq_ret ξ (nbr v e) (Sq_back e) (decide (η (nbr v e) = none)) := by
  set x := nbr v e with hxdef
  have hxv : x ≠ v := Sq_nbr_ne v e
  have hax : actives (η x) = 0 := hη.2 x hxv
  have hv : η v = some 1 := hη.1
  have hav : 0 < actives (η v) := by simp [hv, actives]
  -- the first instruction of `v` must send a retained particle to `x`
  have hfirst : RetFrom η ξ v {x} → Sq_hit ξ v e 0 := by
    rintro ⟨l, hl, hleg, hend⟩
    by_contra hno
    -- otherwise `x` gets nothing, so the list is empty
    have h1 : actives ((runFrom η ξ [v]).1 x) = 0 ∧ actives ((runFrom η ξ [v]).1 v) = 0 := by
      cases hI : ξ.1 v 0 with
      | none =>
        simp only [runFrom, List.foldl_cons, List.foldl_nil, toppleK, useK, hI]
        rw [Function.update_of_ne hxv, Function.update_self, hv]
        exact ⟨hax, rfl⟩
      | some e' =>
        simp only [runFrom, List.foldl_cons, List.foldl_nil, toppleK, useK, hI]
        have hv' : nbr v e' ≠ v := Sq_nbr_ne v e'
        have hav0 : actives (η v) - 1 = 0 := by simp [hv, actives]
        rw [hav0]
        by_cases hk : ξ.2 v 0 = true
        · have he : e' ≠ e := by
            rintro rfl
            exact hno ⟨hI, hk⟩
          have hx' : x ≠ nbr v e' := fun h => he (Sq_nbr_inj h.symm)
          rw [ite_eq_left hk, Function.update_of_ne hx', Function.update_of_ne hxv,
            Function.update_of_ne hv'.symm, Function.update_self]
          exact ⟨hax, rfl⟩
        · rw [ite_eq_right hk, Function.update_of_ne hxv, Function.update_self]
          exact ⟨hax, rfl⟩
    cases l with
    | nil => omega
    | cons y t =>
      have hy : y = x := hl y (by simp)
      have := hleg 1 (by simp)
      simp [hy] at this
      omega
  -- with that, a legal list is a repetition of `x`
  refine ⟨fun h => ⟨hfirst h, ?_⟩, fun h => ?_⟩
  · have h0 := hfirst h
    obtain ⟨l, hl, hleg, hend⟩ := h
    have hrep : l = List.replicate l.length x :=
      List.eq_replicate_iff.2 ⟨rfl, hl⟩
    set n := l.length with hn
    rw [hrep] at hleg hend
    have hrun := fun m => Sq_run η ξ v e hv h0 m
    obtain ⟨i, hi, hhit⟩ := ((hrun n).2.1).1 hend
    have hact : 0 < actives (Sq_count ξ x (arrive (η x)) i) := by
      have h2 := hleg (i + 1) (by simp; omega)
      have htake : (v :: List.replicate n x).take (i + 1) = v :: List.replicate i x := by
        rw [List.take_succ_cons, List.take_replicate, Nat.min_eq_left hi.le]
      have hget : (v :: List.replicate n x)[i + 1]'(by simp; omega) = x := by simp
      rw [htake, hget] at h2
      rw [(hrun i).2.2.1] at h2
      exact h2
    unfold Sq_ret
    by_cases hs : η x = none
    · rw [ite_eq_left (by simpa using hs)]
      rw [hs] at hact
      change 0 < actives (Sq_count ξ x (some 2) i) at hact
      have hj : ∃ m, ξ.1 x m ≠ none ∧ Sq_slept ξ x m := by
        have hex : ∃ m, ξ.1 x m ≠ none := ⟨i, by rw [hhit.1]; simp⟩
        classical
        exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => by
          simpa using Nat.find_min hex hj⟩
      obtain ⟨m, hm, hsl⟩ := hj
      have hmi : m ≤ i := by
        by_contra hc
        have := hsl i (by omega)
        rw [hhit.1] at this
        simp at this
      have him : i ≤ m + 1 := by
        by_contra hc
        have := (Sq_count_after ξ x m hsl hm).2 i (by omega)
        omega
      by_cases hmh : Sq_hit ξ x (Sq_back e) m
      · exact Or.inl ⟨m, hsl, hmh⟩
      · refine Or.inr ⟨m, hsl, hm, hmh, ?_⟩
        have : i = m + 1 := by
          rcases Nat.lt_or_ge m i with h | h
          · omega
          · exact absurd ((show i = m by omega) ▸ hhit) hmh
        exact this ▸ hhit
    · rw [ite_eq_right (by simpa using hs)]
      have h1 : arrive (η x) = some 1 := by
        rcases hx0 : η x with _ | k
        · exact absurd hx0 hs
        · rw [hx0] at hax
          simp [actives] at hax
          simp [hax, arrive]
      rw [h1] at hact
      have hi0 : i = 0 := by
        by_contra hc
        have := Sq_count_one ξ x i (Nat.pos_of_ne_zero hc)
        omega
      exact hi0 ▸ hhit
  · obtain ⟨h0, hret⟩ := h
    have hrun := fun m => Sq_run η ξ v e hv h0 m
    -- it is enough that `x` is active until the returning instruction
    have suff : ∀ i, Sq_hit ξ x (Sq_back e) i →
        (∀ j ≤ i, 0 < actives (Sq_count ξ x (arrive (η x)) j)) → RetFrom η ξ v {x} := by
      intro i hhit hact
      refine ⟨List.replicate (i + 1) x, fun y hy => (List.mem_replicate.1 hy).2, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => exact hav
        | succ k =>
          have hk' : k < i + 1 := by simpa using hk
          have htake : (v :: List.replicate (i + 1) x).take (k + 1)
              = v :: List.replicate k x := by
            rw [List.take_succ_cons, List.take_replicate, Nat.min_eq_left hk'.le]
          have hget : (v :: List.replicate (i + 1) x)[k + 1]'hk = x := by simp
          rw [htake, hget, (hrun k).2.2.1]
          exact hact k (by omega)
      · exact (hrun (i + 1)).2.2.2.1 i (by omega) hhit
    unfold Sq_ret at hret
    by_cases hs : η x = none
    · rw [ite_eq_left (by simpa using hs)] at hret
      have h2 : arrive (η x) = some 2 := by rw [hs]; rfl
      rcases hret with ⟨m, hsl, hhit⟩ | ⟨m, hsl, hm, _, hhit⟩
      · refine suff m hhit fun j hj => ?_
        rw [h2, Sq_count_slept ξ x j (fun k hk => hsl k (by omega))]
        simp [actives]
      · refine suff (m + 1) hhit fun j hj => ?_
        rw [h2]
        rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
        · rw [Sq_count_slept ξ x j (fun k hk => hsl k (by omega))]
          simp [actives]
        · rw [show j = m + 1 by omega, (Sq_count_after ξ x m hsl hm).1]
          simp [actives]
    · rw [ite_eq_right (by simpa using hs)] at hret
      refine suff 0 hret fun j hj => ?_
      have h1 : arrive (η x) = some 1 := by
        rcases hx0 : η x with _ | k
        · exact absurd hx0 hs
        · rw [hx0] at hax
          simp [actives] at hax
          simp [hax, arrive]
      rw [show j = 0 by omega, h1]
      simp [Sq_count, actives]

/-- The probability of a two-step return from a held state whose sleepers are `η`. -/
noncomputable def Sq_phi (d : ℕ) (lam p : ℝ) (η : Site d → Option ℕ) (v : Site d) : ℝ :=
  ∑ e : Fin d × Bool, uOf lam * p * tauOf d * (p * tauOf d *
    (uOf lam + (1 - uOf lam * p * tauOf d) * ((occW η (nbr v e)).toNat : ℝ)))

/-- The probability of a two-step return from a held state with unused stacks (l.259-260). -/
theorem Sq_twoStep (lam p : ℝ) (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (η : Site d → Option ℕ) (v : Site d) (hη : HeldState v η) :
    stackLaw d lam p {ξ | ∃ e, RetFrom η ξ v {nbr v e}}
      = ENNReal.ofReal (Sq_phi d lam p η v) := by
  have h : {ξ : Sq_Xi d | ∃ e, RetFrom η ξ v {nbr v e}}
      = ⋃ e : Fin d × Bool,
          {ξ | Sq_hit ξ v e 0 ∧ Sq_ret ξ (nbr v e) (Sq_back e) (decide (η (nbr v e) = none))} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Sq_retFrom_iff η ξ v _ hη]
  have hdis : Pairwise (Function.onFun Disjoint fun e : Fin d × Bool =>
      {ξ : Sq_Xi d | Sq_hit ξ v e 0
        ∧ Sq_ret ξ (nbr v e) (Sq_back e) (decide (η (nbr v e) = none))}) := by
    intro e e' hne
    refine Set.disjoint_left.2 fun ξ h1 h2 => hne ?_
    have := h1.1.1.symm.trans h2.1.1
    exact Option.some_injective _ this
  rw [h, measure_iUnion hdis (fun e => ?_), tsum_fintype, Sq_phi, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Sq_one lam p hd hlam hp v _ (Sq_nbr_ne v e)]
    have hb : (occW η (nbr v e)).toNat = (decide (η (nbr v e) = none)).toNat := by
      have h0 := hη.2 (nbr v e) (Sq_nbr_ne v e)
      unfold occW
      rcases hx : η (nbr v e) with _ | k
      · simp
      · rw [hx] at h0
        simp [actives] at h0
        simp [h0]
    rw [hb]
  · intro e _
    have hu0 := (Sq_uOf_pos lam hlam).le
    have hτ0 := (Sq_tau_pos d hd).le
    have h1 : uOf lam * p * tauOf d ≤ 1 := by
      have hu1 : uOf lam ≤ 1 := by
        unfold uOf
        linarith [Sq_sOf_nonneg lam hlam]
      have hτ1 : tauOf d ≤ 1 := by linarith [Sq_tau_le d hd]
      exact le_trans (mul_le_of_le_one_left hτ0
        (le_trans (mul_le_of_le_one_left hp.1 hu1) hp.2)) hτ1
    have hp0 := hp.1
    have h2 : 0 ≤ 1 - uOf lam * p * tauOf d := by linarith
    positivity
  · exact (Sq_meas_hit v e 0).inter (Sq_meas_ret _ _ _)


end ArwHighDim.Seeded
