/-
The first state and the final state of the driven system both have the stationary law.

For the first state this is the definition of the sample law. For the final state: from a state
of the run, the probability that the final pattern is `y` is the probability for the chain of the
network when the particles which are still to be added are added one after the other. One step of
the run does not change the mean of this number, because the instruction which the step reads is
independent of everything which the run reads afterwards. The stationary law is not changed by an
addition.
-/
import ArwInterface.ConsPieces
import ArwInterface.InsCoins
import ArwMonotonicity.Sampling
import ArwMonotonicity.Grid

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwInterface

namespace LawSt

/-! ### The chain of a finite network with a list of additions -/

section Chain

variable {V : Type} [Fintype V] [DecidableEq V] (N : Data V) (y : V → Bool)

/-- The probability that the final pattern is `y` when particles are added at the vertices of the
list, one after the other, to the state `η`. -/
noncomputable def W : List V → Conf V → ℝ
  | [], η => lawFrom N η y
  | i :: L, η => stab N Finset.univ (fun ζ => W L (addParticle ζ i)) η

omit [DecidableEq V] in
lemma stableOn_ofPattern (x : V → Bool) : StableOn Finset.univ (ofPattern x) := by
  intro i _
  unfold ofPattern
  cases x i <;> simp [actives]

omit [Fintype V] [DecidableEq V] in
lemma pattern_ofPattern (x : V → Bool) : pattern (ofPattern x) = x := by
  funext i
  unfold pattern ofPattern
  cases x i <;> simp

variable {N} (hN : Admissible N)

include hN

lemma lawFrom_stable {η : Conf V} (h : StableOn Finset.univ η) :
    lawFrom N η y = if pattern η = y then 1 else 0 := by
  rw [lawFrom_eq_stab' hN, stab_of_stable h]
  rfl

lemma W_nil : W N y [] = stab N Finset.univ (atPat y) := by
  funext η
  exact lawFrom_eq_stab' hN _ _

lemma harmonic_W (L : List V) : HarmonicOn N Finset.univ (W N y L) := by
  cases L with
  | nil =>
    rw [W_nil y hN]
    exact harmonic_stab hN _
  | cons i L => exact harmonic_stab hN _

omit hN in
lemma W_cons_stable (i : V) (L : List V) {η : Conf V} (h : StableOn Finset.univ η) :
    W N y (i :: L) η = W N y L (addParticle η i) :=
  stab_of_stable h _

lemma W_mix (L : List V) (η : Conf V) :
    W N y L η = ∑ z, lawFrom N η z * W N y L (ofPattern z) := by
  cases L with
  | nil =>
    change lawFrom N η y = ∑ z, lawFrom N η z * lawFrom N (ofPattern z) y
    simp [lawFrom_stable _ hN (stableOn_ofPattern _), pattern_ofPattern]
  | cons i L =>
    change stab N Finset.univ (fun ζ => W N y L (addParticle ζ i)) η = _
    rw [← sum_lawFrom_mul hN]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [W_cons_stable y i L (stableOn_ofPattern z)]

lemma W_nonneg (L : List V) (η : Conf V) : 0 ≤ W N y L η := by
  induction L generalizing η with
  | nil => exact lawFrom_nonneg hN η y
  | cons i L ih => exact stab_nonneg hN (fun ζ _ => ih _) η

lemma W_le_one (L : List V) (η : Conf V) : W N y L η ≤ 1 := by
  induction L generalizing η with
  | nil =>
    change lawFrom N η y ≤ 1
    rw [← sum_lawFrom hN η]
    exact Finset.single_le_sum (fun z _ => lawFrom_nonneg hN η z) (Finset.mem_univ y)
  | cons i L ih =>
    change stab N Finset.univ (fun ζ => W N y L (addParticle ζ i)) η ≤ 1
    refine (stab_mono hN (g := fun _ => 1) (fun ζ _ => ih _) η).trans_eq ?_
    exact stab_const hN 1 η

/-- The stationary law is not changed by the additions. -/
lemma average_W (L : List V) :
    ∑ x, law N (fun _ => 1) x * W N y L (ofPattern x) = law N (fun _ => 1) y := by
  induction L with
  | nil =>
    change ∑ x, law N (fun _ => 1) x * lawFrom N (ofPattern x) y = _
    simp [lawFrom_stable _ hN (stableOn_ofPattern _), pattern_ofPattern]
  | cons i L ih =>
    have hinv := (wiredSampling V N hN).1 i
    calc ∑ x, law N (fun _ => 1) x * W N y (i :: L) (ofPattern x)
        = ∑ x, ∑ z, law N (fun _ => 1) x
            * lawFrom N (addParticle (ofPattern x) i) z * W N y L (ofPattern z) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [W_cons_stable y i L (stableOn_ofPattern x), W_mix y hN, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => (mul_assoc _ _ _).symm
      _ = ∑ z, addAt N i (law N (fun _ => 1)) z * W N y L (ofPattern z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [addAt, Finset.sum_mul]
          rfl
      _ = law N (fun _ => 1) y := by rw [hinv]; exact ih

end Chain

/-! ### One letter of an independent array -/

lemma map_update {ι A : Type*} [DecidableEq ι] [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (i : ι) :
    (μ.prod (Measure.infinitePi fun _ : ι => μ)).map (fun p => Function.update p.2 i p.1)
      = Measure.infinitePi fun _ : ι => μ := by
  have hm : Measurable fun p : A × (ι → A) => Function.update p.2 i p.1 :=
    (measurable_update' (a := i)).comp measurable_swap
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun j _ => ht j)]
  have e : (fun p : A × (ι → A) => Function.update p.2 i p.1) ⁻¹' Set.pi s t
      = (if i ∈ s then t i else Set.univ) ×ˢ Set.pi (s.erase i) t := by
    ext ⟨a, c⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      constructor
      · split_ifs with hi
        · simpa using h i hi
        · trivial
      · intro j hj
        simpa [Function.update_of_ne hj.1] using h j hj.2
    · rintro ⟨h1, h2⟩ j hj
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left hj] at h1
        simpa using h1
      · rw [Function.update_of_ne hji]
        exact h2 j ⟨hji, hj⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun j _ => ht j]
  split_ifs with hi
  · exact Finset.mul_prod_erase s (fun j => μ (t j)) hi
  · rw [Finset.erase_eq_of_notMem hi, measure_univ, one_mul]

/-- The letter at `i` is independent of a function which does not look at it. -/
lemma integral_at {ι A : Type*} [DecidableEq ι] [MeasurableSpace A] [MeasurableSingletonClass A]
    [DecidableEq A] (μ : Measure A) [IsProbabilityMeasure μ] (i : ι) (a : A)
    (F : (ι → A) → ℝ) (hF : Measurable F) (hi : ∀ c b, F (Function.update c i b) = F c) :
    ∫ c, (if c i = a then F c else 0) ∂Measure.infinitePi (fun _ : ι => μ)
      = μ.real {a} * ∫ c, F c ∂Measure.infinitePi (fun _ : ι => μ) := by
  have hm : Measurable fun p : A × (ι → A) => Function.update p.2 i p.1 :=
    (measurable_update' (a := i)).comp measurable_swap
  have hG : Measurable fun c : ι → A => if c i = a then F c else 0 :=
    Measurable.ite (show MeasurableSet {c : ι → A | c i = a} from
      (measurableSet_singleton a).preimage (measurable_pi_apply i)) hF measurable_const
  conv_lhs => rw [← map_update μ i]
  rw [integral_map hm.aemeasurable hG.aestronglyMeasurable]
  have e : (fun p : A × (ι → A) => if Function.update p.2 i p.1 i = a
        then F (Function.update p.2 i p.1) else 0)
      = fun p => Set.indicator {a} (fun _ => (1 : ℝ)) p.1 * F p.2 := by
    funext p
    rw [Function.update_self, hi]
    by_cases h : p.1 = a
    · rw [ite_eq_left h, Set.indicator_of_mem (by exact h), one_mul]
    · rw [ite_eq_right h, Set.indicator_of_notMem (by exact h), zero_mul]
  rw [e, integral_prod_mul (Set.indicator {a} fun _ => (1 : ℝ)) F,
    integral_indicator_const _ (measurableSet_singleton a), smul_eq_mul, mul_one]

/-! ### The run on instructions indexed by places -/

lemma mem_dom_pt (n : ℕ) (x : Site 1) (h : x ∈ dom n) :
    pt (x 0).toNat = x ∧ (x 0).toNat ∈ Finset.Icc 1 n := by
  unfold dom ArwHyper.seg at h
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 h
  rw [Finset.mem_Ico] at hz
  refine ⟨funext fun k => ?_, ?_⟩
  · change ((z.toNat : ℕ) : ℤ) = z
    omega
  · change z.toNat ∈ Finset.Icc 1 n
    rw [Finset.mem_Icc]
    omega

lemma card_dom (n : ℕ) : (dom n).card = n := by
  unfold dom ArwHyper.seg
  rw [Finset.card_map, Int.card_Ico]
  omega

lemma firstActive_some {n : ℕ} {η : Site 1 → Option ℕ} {x : Site 1}
    (h : firstActive n η = some x) : x ∈ dom n ∧ 0 < actives (η x) := by
  refine ⟨?_, by simpa using List.find?_some h⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  rw [List.mem_range] at hk
  unfold dom ArwHyper.seg
  refine Finset.mem_map.2 ⟨((k + 1 : ℕ) : ℤ), ?_, rfl⟩
  rw [Finset.mem_Ico]
  omega

lemma firstActive_none {n : ℕ} {η : Site 1 → Option ℕ} (h : firstActive n η = none) :
    ∀ x ∈ dom n, actives (η x) = 0 := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := mem_dom_pt n x hx
  rw [Finset.mem_Icc] at hx2
  have hmem : x ∈ (List.range n).map fun k => pt (k + 1) :=
    List.mem_map.2 ⟨(x 0).toNat - 1, List.mem_range.2 (by omega), by
      rw [Nat.sub_add_cancel hx2.1, hx1]⟩
  have := List.find?_eq_none.1 h x hmem
  simpa using this

variable (n : ℕ) (X : Fin n → dom n)

/-- One toppling with a given instruction. -/
def topl (s : State) (x : Site 1) (a : Instr 1) : State :=
  (useInstr 1 x a s.1, Function.update s.2.1 x (s.2.1 x + 1), s.2.2)

/-- The next addition, if one is left. -/
def adv (s : State) : State :=
  if h : s.2.2 < n then
    (Function.update s.1 (X ⟨s.2.2, h⟩) (arrive (s.1 (X ⟨s.2.2, h⟩))), s.2.1, s.2.2 + 1)
  else s

/-- One step of the run, the instructions indexed by places. -/
def stp (c : Coord → Instr 1) (s : State) : State :=
  match firstActive n s.1 with
  | some x => topl s x (c (x, s.2.1 x))
  | none => adv n X s

lemma step_eq (ξ : dom n → Bool) (c : Coord → Instr 1) :
    step n (ξ, X, Function.curry c) = stp n X c := by
  funext s
  unfold step stp
  cases firstActive n s.1 <;> rfl

lemma stp_some {c : Coord → Instr 1} {s : State} {x : Site 1} (h : firstActive n s.1 = some x) :
    stp n X c s = topl s x (c (x, s.2.1 x)) := by
  unfold stp
  rw [h]

lemma stp_none {c : Coord → Instr 1} {s : State} (h : firstActive n s.1 = none) :
    stp n X c s = adv n X s := by
  unfold stp
  rw [h]

lemma le_used_topl (s : State) (x : Site 1) (a : Instr 1) (z : Site 1) :
    s.2.1 z ≤ (topl s x a).2.1 z := by
  unfold topl
  dsimp only
  rw [Function.update_apply]
  split_ifs with h
  · subst h; omega
  · rfl

lemma le_used_stp (c : Coord → Instr 1) (s : State) (z : Site 1) :
    s.2.1 z ≤ (stp n X c s).2.1 z := by
  cases h : firstActive n s.1 with
  | some x =>
    rw [stp_some n X h]
    exact le_used_topl _ _ _ _
  | none =>
    rw [stp_none n X h]
    unfold adv
    split_ifs <;> exact le_rfl

/-- The run from a state does not look at the instructions which are used already. -/
lemma run_congr (t : ℕ) (s : State) (c c' : Coord → Instr 1)
    (h : ∀ x k, s.2.1 x ≤ k → c (x, k) = c' (x, k)) :
    (stp n X c)^[t] s = (stp n X c')^[t] s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have e : stp n X c s = stp n X c' s := by
      cases hf : firstActive n s.1 with
      | some x => rw [stp_some n X hf, stp_some n X hf, h x _ le_rfl]
      | none => rw [stp_none n X hf, stp_none n X hf]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e]
    exact ih _ fun x k hk => h x k ((le_used_stp n X c' s x).trans hk)

lemma sum_letters (i : Coord) (F : Instr 1 → (Coord → Instr 1) → ℝ) (c : Coord → Instr 1) :
    F (c i) c = ∑ a, if c i = a then F a c else 0 := by
  rw [Finset.sum_ite_eq Finset.univ (c i) fun a => F a c, ite_eq_left (Finset.mem_univ _)]

lemma measurable_run (t : ℕ) (s : State) (H : State → ℝ) :
    Measurable fun c => H ((stp n X c)^[t] s) := by
  induction t generalizing s with
  | zero => exact (measurable_const : Measurable fun _ : Coord → Instr 1 => H s)
  | succ t ih =>
    simp only [Function.iterate_succ_apply]
    cases hf : firstActive n s.1 with
    | none =>
      simp only [stp_none n X hf]
      exact ih _
    | some x =>
      simp only [stp_some n X hf]
      have e : (fun c => H ((stp n X c)^[t] (topl s x (c (x, s.2.1 x)))))
          = fun c => ∑ a, if c (x, s.2.1 x) = a
              then H ((stp n X c)^[t] (topl s x a)) else 0 :=
        funext fun c => sum_letters (x, s.2.1 x)
          (fun a c => H ((stp n X c)^[t] (topl s x a))) c
      rw [e]
      refine Finset.measurable_sum _ fun a _ => ?_
      exact Measurable.ite (show MeasurableSet {c : Coord → Instr 1 | c (x, s.2.1 x) = a} from
        (measurableSet_singleton a).preimage (measurable_pi_apply (x, s.2.1 x)))
        (ih _) measurable_const

/-! ### The number which does not change in mean -/

/-- The configuration on the interval. -/
def rest (η : Site 1 → Option ℕ) : Conf (dom n) := fun x => η x

lemma rest_update (η : Site 1 → Option ℕ) (x : dom n) (o : Option ℕ) :
    rest n (Function.update η x o) = Function.update (rest n η) x o := by
  funext z
  unfold rest
  by_cases h : z = x
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (Subtype.ext h')]

lemma rest_update_out (η : Site 1 → Option ℕ) (x : Site 1) (hx : x ∉ dom n) (o : Option ℕ) :
    rest n (Function.update η x o) = rest n η := by
  funext z
  unfold rest
  rw [Function.update_of_ne]
  rintro h
  exact hx (h ▸ z.2)

/-- The probability of the final pattern `y`, read at a state of the run. -/
noncomputable def val (lam : ℝ) (y : dom n → Bool) (s : State) : ℝ :=
  W (grid 1 lam (dom n)) y ((List.ofFn X).drop s.2.2) (rest n s.1)

section
variable {lam : ℝ} (hlam : 0 < lam) (y : dom n → Bool)
include hlam

lemma admissible : Admissible (grid 1 lam (dom n)) :=
  gridAdmissible 1 le_rfl lam hlam (dom n)

lemma val_nonneg (s : State) : 0 ≤ val n X lam y s :=
  W_nonneg _ (admissible n hlam) _ _

lemma val_le_one (s : State) : val n X lam y s ≤ 1 :=
  W_le_one _ (admissible n hlam) _ _

omit hlam in
lemma val_adv (s : State) (h : firstActive n s.1 = none) :
    val n X lam y (adv n X s) = val n X lam y s := by
  unfold adv
  split_ifs with hm
  · have hlen : s.2.2 < (List.ofFn X).length := by simpa using hm
    have hst : StableOn Finset.univ (rest n s.1) := fun z _ => firstActive_none h z z.2
    unfold val
    rw [List.drop_eq_getElem_cons hlen, List.getElem_ofFn, W_cons_stable y _ _ hst,
      rest_update]
    rfl
  · rfl

/-- One toppling does not change the mean. -/
lemma sum_val_topl (s : State) (x : Site 1) (hx : x ∈ dom n) (ha : 0 < actives (s.1 x)) :
    ∑ a, (instrLaw 1 lam).real {a} * val n X lam y (topl s x a) = val n X lam y s := by
  set N := grid 1 lam (dom n) with hN
  set i : dom n := ⟨x, hx⟩ with hi
  set H := W N y ((List.ofFn X).drop s.2.2) with hH
  have hharm : topple N i H (rest n s.1) = H (rest n s.1) :=
    harmonic_W y (admissible n hlam) _ (rest n s.1) i (Finset.mem_univ _) ha
  change _ = H (rest n s.1)
  rw [← hharm]
  have hv : ∀ a, val n X lam y (topl s x a) = H (rest n (useInstr 1 x a s.1)) := fun _ => rfl
  simp only [hv]
  have hnone : (instrLaw 1 lam).real {none} = lam / (1 + lam) := by
    rw [measureReal_def]
    have : instrLaw 1 lam {none} = ENNReal.ofReal (lam / (1 + lam)) := by
      simp [instrLaw, Measure.dirac_apply' _ (Ins.measurableSet_instr _)]
    rw [this, ENNReal.toReal_ofReal (by positivity)]
  have hsome : ∀ p : Fin 1 × Bool,
      (instrLaw 1 lam).real {some p} = 1 / ((1 + lam) * 2) := by
    intro p
    rw [measureReal_def]
    have : instrLaw 1 lam {some p} = ENNReal.ofReal (1 / ((1 + lam) * 2)) := by
      obtain ⟨d, b⟩ := p
      obtain rfl : d = 0 := Subsingleton.elim _ _
      simp [instrLaw, Measure.dirac_apply' _ (Ins.measurableSet_instr _), Fintype.sum_prod_type,
        Set.indicator_apply]
      cases b <;> simp
    rw [this, ENNReal.toReal_ofReal (by positivity)]
  have hatt : rest n (useInstr 1 x none s.1) = attempt (rest n s.1) i := by
    change rest n (Function.update s.1 (i : Site 1) (sleepTry (s.1 x))) = _
    rw [rest_update]
    rfl
  -- a jump, to a neighbour in the interval or out of it
  have hin : ∀ (p : Fin 1 × Bool) (h : nbr x p ∈ dom n),
      rest n (useInstr 1 x (some p) s.1) = jump (rest n s.1) i ⟨nbr x p, h⟩ := by
    intro p h
    have hl : rest n (Function.update s.1 x (some (actives (s.1 x) - 1)))
        = leave (rest n s.1) i := rest_update n s.1 i _
    change rest n (Function.update (Function.update s.1 x (some (actives (s.1 x) - 1)))
      ((⟨nbr x p, h⟩ : dom n) : Site 1)
      (arrive (Function.update s.1 x (some (actives (s.1 x) - 1)) (nbr x p)))) = _
    rw [rest_update, hl]
    unfold jump
    rw [← hl]
    rfl
  have hout : ∀ (p : Fin 1 × Bool), nbr x p ∉ dom n →
      rest n (useInstr 1 x (some p) s.1) = leave (rest n s.1) i := by
    intro p h
    change rest n (Function.update (Function.update s.1 x (some (actives (s.1 x) - 1)))
      (nbr x p) (arrive (Function.update s.1 x (some (actives (s.1 x) - 1)) (nbr x p)))) = _
    rw [rest_update_out n _ _ h]
    exact rest_update n s.1 i _
  -- the neighbours in the interval
  have hadj : ∀ j : dom n, N.P i j
      = ∑ b : Bool, if (j : Site 1) = nbr x (0, b) then (1 / 2 : ℝ) else 0 := by
    intro j
    have hP : N.P i j = if Adj x (j : Site 1) then 1 / (2 * ((1 : ℕ) : ℝ)) else 0 := rfl
    have key : Adj x (j : Site 1) ↔
        (j : Site 1) = nbr x (0, true) ∨ (j : Site 1) = nbr x (0, false) := by
      have e : ∀ b : Bool, (j : Site 1) = nbr x (0, b) ↔
          (j : Site 1) 0 = x 0 + if b then 1 else -1 := by
        intro b
        constructor
        · intro h
          rw [h]
          simp [nbr]
        · intro h
          funext k
          obtain rfl : k = 0 := Subsingleton.elim _ _
          simpa [nbr] using h
      rw [e, e]
      unfold Adj
      rw [Fin.sum_univ_one]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      omega
    have hne : nbr x (0, true) ≠ nbr x (0, false) := by
      intro h
      have := congrFun h 0
      simp [nbr] at this
    rw [hP, Fintype.sum_bool]
    by_cases h1 : (j : Site 1) = nbr x (0, true)
    · have h2 : (j : Site 1) ≠ nbr x (0, false) := h1 ▸ hne
      rw [ite_eq_left (key.2 (Or.inl h1)), ite_eq_left h1, ite_eq_right h2]
      norm_num
    · by_cases h2 : (j : Site 1) = nbr x (0, false)
      · rw [ite_eq_left (key.2 (Or.inr h2)), ite_eq_right h1, ite_eq_left h2]
        norm_num
      · rw [ite_eq_right (fun h => (key.1 h).elim h1 h2), ite_eq_right h1, ite_eq_right h2,
          add_zero]
  have hjump : ∑ j, N.P i j * H (jump (rest n s.1) i j)
        + (1 - ∑ j, N.P i j) * H (leave (rest n s.1) i)
      = ∑ b : Bool, (1 / 2 : ℝ) * H (rest n (useInstr 1 x (some (0, b)) s.1)) := by
    have e : ∑ j, N.P i j * H (jump (rest n s.1) i j)
          + (1 - ∑ j, N.P i j) * H (leave (rest n s.1) i)
        = ∑ j, N.P i j * (H (jump (rest n s.1) i j) - H (leave (rest n s.1) i))
          + H (leave (rest n s.1) i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have one : ∀ b : Bool, ∑ j : dom n, (if (j : Site 1) = nbr x (0, b) then (1 / 2 : ℝ) else 0)
          * (H (jump (rest n s.1) i j) - H (leave (rest n s.1) i))
        = (1 / 2) * (H (rest n (useInstr 1 x (some (0, b)) s.1))
            - H (leave (rest n s.1) i)) := by
      intro b
      by_cases h : nbr x (0, b) ∈ dom n
      · rw [Finset.sum_eq_single (⟨nbr x (0, b), h⟩ : dom n)]
        · rw [ite_eq_left rfl, hin _ h]
        · intro j _ hj
          rw [ite_eq_right fun h' => hj (Subtype.ext h'), zero_mul]
        · exact fun h' => absurd (Finset.mem_univ _) h'
      · rw [hout _ h, sub_self, mul_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : (j : Site 1) ≠ nbr x (0, b) := fun h' => h (h' ▸ j.2)
        rw [ite_eq_right this, zero_mul]
    rw [e]
    simp only [hadj, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [one, Fintype.sum_bool]
    ring
  have hsleep : sleepProb N i = lam / (1 + lam) := rfl
  unfold topple
  rw [hsleep, hjump, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_one, hnone, hatt]
  simp only [hsome, Fintype.sum_bool]
  have h1 : (1 : ℝ) + lam ≠ 0 := by positivity
  field_simp
  ring

/-- The mean of `val` along the run is its first value. -/
lemma integral_val (t : ℕ) (s : State) :
    ∫ c, val n X lam y ((stp n X c)^[t] s) ∂coordLaw lam = val n X lam y s := by
  have := Ins.isProbabilityMeasure_instr hlam
  have hprob : IsProbabilityMeasure (coordLaw lam) := by unfold coordLaw; infer_instance
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    simp only [Function.iterate_succ_apply]
    cases hf : firstActive n s.1 with
    | none =>
      simp only [stp_none n X hf]
      rw [ih, val_adv n X y s hf]
    | some x =>
      obtain ⟨hx, ha⟩ := firstActive_some hf
      simp only [stp_some n X hf]
      set i : Coord := (x, s.2.1 x) with hi
      set F : Instr 1 → (Coord → Instr 1) → ℝ :=
        fun a c => val n X lam y ((stp n X c)^[t] (topl s x a)) with hF
      have hFm : ∀ a, Measurable (F a) := fun a => measurable_run n X t _ _
      have hFi : ∀ a c b, F a (Function.update c i b) = F a c := by
        intro a c b
        change val n X lam y ((stp n X (Function.update c i b))^[t] (topl s x a))
          = val n X lam y ((stp n X c)^[t] (topl s x a))
        refine congrArg _ (run_congr n X t _ _ _ fun z k hk => ?_)
        refine Function.update_of_ne (fun h => ?_) _ _
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp [topl] at hk
      have hint : ∀ a, Integrable (fun c => if c i = a then F a c else 0) (coordLaw lam) := by
        intro a
        refine Integrable.of_bound (Measurable.ite
          (show MeasurableSet {c : Coord → Instr 1 | c i = a} from
            (measurableSet_singleton a).preimage (measurable_pi_apply i)) (hFm a)
          measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun c => ?_)
        rw [Real.norm_eq_abs, abs_le]
        split_ifs
        · exact ⟨by linarith [val_nonneg n X hlam y ((stp n X c)^[t] (topl s x a))],
            val_le_one n X hlam y _⟩
        · norm_num
      have e : (fun c => val n X lam y ((stp n X c)^[t] (topl s x (c i))))
          = fun c => ∑ a, if c i = a then F a c else 0 :=
        funext fun c => sum_letters i F c
      rw [e, integral_finsetSum _ fun a _ => hint a, ← sum_val_topl n X hlam y s x hx ha]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h := integral_at (instrLaw 1 lam) i a (F a) (hFm a) (hFi a)
      unfold coordLaw at ih ⊢
      rw [h, hF, ih]

end

/-! ### The final pattern -/

lemma done_stp {c : Coord → Instr 1} {s : State} (h : Done n s) : stp n X c s = s := by
  rw [stp_none n X h.1]
  unfold adv
  rw [dite_eq_right (by rw [h.2]; exact lt_irrefl n)]

lemma done_stable {c : Coord → Instr 1} {s : State} {t u : ℕ} (h : Done n ((stp n X c)^[t] s))
    (htu : t ≤ u) : (stp n X c)^[u] s = (stp n X c)^[t] s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htu
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed (done_stp n X h) k

/-- The pattern of a state. -/
def patt (s : State) : dom n → Bool := pattern (rest n s.1)

/-- The run is done at some time and then has the pattern `y`. -/
def Ends (ξ : dom n → Bool) (y : dom n → Bool) (c : Coord → Instr 1) : Prop :=
  ∃ t, Done n ((stp n X c)^[t] (startState n ξ)) ∧ patt n ((stp n X c)^[t] (startState n ξ)) = y

lemma measurableSet_ends (ξ y : dom n → Bool) : MeasurableSet {c | Ends n X ξ y c} := by
  classical
  have e : {c | Ends n X ξ y c}
      = ⋃ t, (fun c => if Done n ((stp n X c)^[t] (startState n ξ))
          ∧ patt n ((stp n X c)^[t] (startState n ξ)) = y then (1 : ℝ) else 0) ⁻¹' {1} := by
    ext c
    simp [Ends]
  rw [e]
  refine MeasurableSet.iUnion fun t => ?_
  exact measurable_run n X t (startState n ξ)
    (fun s => if Done n s ∧ patt n s = y then (1 : ℝ) else 0) (measurableSet_singleton 1)

lemma rest_start (ξ : dom n → Bool) : rest n (startState n ξ).1 = ofPattern ξ := by
  funext z
  simp [rest, startState, z.2]

lemma measure_ends {lam : ℝ} (hlam : 0 < lam) (ξ y : dom n → Bool)
    (hdone : ∀ᵐ c ∂coordLaw lam, ∃ t, Done n ((stp n X c)^[t] (startState n ξ))) :
    coordLaw lam {c | Ends n X ξ y c}
      = ENNReal.ofReal (W (grid 1 lam (dom n)) y (List.ofFn X) (ofPattern ξ)) := by
  classical
  have := Ins.isProbabilityMeasure_instr hlam
  have hprob : IsProbabilityMeasure (coordLaw lam) := by unfold coordLaw; infer_instance
  set E := {c | Ends n X ξ y c} with hE
  have hlim : Tendsto
      (fun t => ∫ c, val n X lam y ((stp n X c)^[t] (startState n ξ)) ∂coordLaw lam) atTop
      (𝓝 (∫ c, E.indicator (fun _ => (1 : ℝ)) c ∂coordLaw lam)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun t => (measurable_run n X t _ _).aestronglyMeasurable) (integrable_const _)
      (fun t => ae_of_all _ fun c => ?_) ?_
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [val_nonneg n X hlam y ((stp n X c)^[t] (startState n ξ))],
        val_le_one n X hlam y _⟩
    · filter_upwards [hdone] with c hc
      obtain ⟨t, ht⟩ := hc
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t] with u hu
      rw [done_stable n X ht hu]
      set s := (stp n X c)^[t] (startState n ξ) with hs
      have hv : val n X lam y s = if patt n s = y then 1 else 0 := by
        unfold val patt
        rw [List.drop_of_length_le (by rw [List.length_ofFn, ht.2])]
        exact lawFrom_stable y (admissible n hlam) fun z _ => firstActive_none ht.1 z z.2
      have hiff : c ∈ E ↔ patt n s = y := by
        constructor
        · rintro ⟨u', hd, hp⟩
          have h1 := done_stable n X ht (le_max_left t u')
          have h2 := done_stable n X hd (le_max_right t u')
          rw [hs, ← h1, h2]
          exact hp
        · exact fun hp => ⟨t, ht, hp⟩
      rw [hv, Set.indicator_apply]
      simp only [hiff]
  have hconst : ∀ t, ∫ c, val n X lam y ((stp n X c)^[t] (startState n ξ)) ∂coordLaw lam
      = W (grid 1 lam (dom n)) y (List.ofFn X) (ofPattern ξ) := by
    intro t
    rw [integral_val n X hlam y t]
    unfold val
    rw [rest_start]
    rfl
  simp only [hconst] at hlim
  have h := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [integral_indicator_const _ (measurableSet_ends n X ξ y), smul_eq_mul, mul_one] at h
  rw [h, ofReal_measureReal]

/-! ### The sample law -/

lemma step_done {ω : Sample n} {s : State} (h : Done n s) : step n ω s = s := by
  unfold step
  rw [h.1]
  exact dite_eq_right (by rw [h.2]; exact lt_irrefl n)

lemma run_done {ω : Sample n} {t u : ℕ} (h : Done n (run n ω t)) (htu : t ≤ u) :
    run n ω u = run n ω t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htu
  unfold run at h ⊢
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed (step_done n h) k

lemma of_ae_atom {A : Type*} [MeasurableSpace A] {μ : Measure A} {p : A → Prop}
    (h : ∀ᵐ a ∂μ, p a) {a : A} (ha : μ {a} ≠ 0) : p a := by
  by_contra hp
  refine ha (measure_mono_null ?_ (ae_iff.1 h))
  rintro b rfl
  exact hp

lemma firstLaw_singleton (lam : ℝ) (y : dom n → Bool) :
    firstLaw lam n {y} = ENNReal.ofReal (wired 1 lam (dom n) y) := by
  unfold firstLaw
  rw [Measure.finsetSum_apply, Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    simp [hz]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma wired_nonneg' {lam : ℝ} (hlam : 0 < lam) (y : dom n → Bool) :
    0 ≤ wired 1 lam (dom n) y :=
  lawFrom_nonneg (admissible n hlam) _ _

lemma isProbabilityMeasure_firstLaw {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (firstLaw lam n) := by
  constructor
  have h1 : ∑ y : dom n → Bool, wired 1 lam (dom n) y = 1 :=
    sum_lawFrom (admissible n hlam) _
  unfold firstLaw
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => wired_nonneg' n hlam y, h1,
    ENNReal.ofReal_one]

lemma isProbabilityMeasure_addLaw : IsProbabilityMeasure (addLaw n) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (dom n))) := by
    intro i
    have hn : n ≠ 0 := (Fin.pos i).ne'
    constructor
    rw [Measure.smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
      Fintype.card_coe, card_dom, smul_eq_mul,
      ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)]
  unfold addLaw
  infer_instance

end LawSt

open LawSt in
/-- F2: the first state and the final state have the stationary law. -/
theorem lawStates_holds : LawStatesPiece := by
  intro _ hT _ _ lam hlam n y
  classical
  have := Ins.isProbabilityMeasure_instr hlam
  have h1 := isProbabilityMeasure_firstLaw n hlam
  have h2 := isProbabilityMeasure_addLaw n
  have h3 : IsProbabilityMeasure (insLaw lam) := by unfold insLaw; infer_instance
  have hxi : {ω : Sample n | ∀ x : dom n,
      modelXi n (((x : Site 1) 0).toNat) ω = if y x then 1 else 0} = {y} ×ˢ Set.univ := by
    ext ω
    have key : ∀ x : dom n, modelXi n (((x : Site 1) 0).toNat) ω = if ω.1 x then 1 else 0 := by
      intro x
      have e := (mem_dom_pt n x x.2).1
      unfold modelXi
      rw [dite_eq_left (e ▸ x.2)]
      have : (⟨pt ((x : Site 1) 0).toNat, e ▸ x.2⟩ : dom n) = x := Subtype.ext e
      rw [this]
    simp only [Set.mem_ofPred_eq, key, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
      and_true]
    constructor
    · intro h
      funext x
      have := h x
      revert this
      cases ω.1 x <;> cases y x <;> simp
    · rintro rfl x
      rfl
  have heta : {ω : Sample n | ∀ x : dom n,
      modelEta n (((x : Site 1) 0).toNat) ω = if y x then 1 else 0}
      = {ω | patt n (final n ω) = y} := by
    ext ω
    have key : ∀ x : dom n, modelEta n (((x : Site 1) 0).toNat) ω
        = if patt n (final n ω) x then 1 else 0 := by
      intro x
      have e := (mem_dom_pt n x x.2).1
      unfold modelEta patt pattern rest
      rw [e]
      simp [x.2]
    simp only [Set.mem_ofPred_eq, key]
    constructor
    · intro h
      funext x
      have := h x
      revert this
      cases patt n (final n ω) x <;> cases y x <;> simp
    · rintro h x
      rw [h]
  change sampleLaw lam n {ω | ∀ x : dom n,
      modelXi n (((x : Site 1) 0).toNat) ω = if y x then 1 else 0} = _ ∧
    sampleLaw lam n {ω | ∀ x : dom n,
      modelEta n (((x : Site 1) 0).toNat) ω = if y x then 1 else 0} = _
  rw [hxi, heta]
  constructor
  · unfold sampleLaw
    rw [Measure.prod_prod, measure_univ, mul_one, firstLaw_singleton]
  -- the final state
  have hc : MeasurePreserving (MeasurableEquiv.curry (Site 1) ℕ (Instr 1)) (coordLaw lam)
      (insLaw lam) :=
    MeasurePreserving.symm (MeasurableEquiv.curry (Site 1) ℕ (Instr 1)).symm
      (uncurryLaw_holds lam hlam)
  have hrun : ∀ (ξ : dom n → Bool) (X : Fin n → dom n) (c : Coord → Instr 1) (t : ℕ),
      run n (ξ, X, Function.curry c) t = (stp n X c)^[t] (startState n ξ) := by
    intro ξ X c t
    unfold run
    rw [step_eq]
  set E : Set (Sample n) :=
    {ω | ∃ t, Done n (run n ω t) ∧ patt n (run n ω t) = y} with hE
  have hsec : ∀ ξ X, {ins | (ξ, X, ins) ∈ E}
      = (MeasurableEquiv.curry (Site 1) ℕ (Instr 1)).symm ⁻¹' {c | Ends n X ξ y c} := by
    intro ξ X
    ext ins
    have e : Function.curry ((MeasurableEquiv.curry (Site 1) ℕ (Instr 1)).symm ins) = ins := rfl
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hE, Ends]
    refine exists_congr fun t => ?_
    rw [← hrun, e]
  have hEm : MeasurableSet E := by
    have hf : Measurable fun p : ((dom n → Bool) × (Fin n → dom n)) × (Site 1 → ℕ → Instr 1) =>
        decide ((p.1.1, p.1.2, p.2) ∈ E) := by
      refine measurable_from_prod_countable_right fun q => ?_
      refine measurable_to_bool ?_
      have e : (fun ins => decide ((q.1, q.2, ins) ∈ E)) ⁻¹' {true}
          = {ins | (q.1, q.2, ins) ∈ E} := by
        ext ins
        simp
      rw [e, hsec]
      exact (MeasurableEquiv.curry (Site 1) ℕ (Instr 1)).symm.measurable
        (measurableSet_ends n q.2 q.1 y)
    have hg : Measurable fun ω : Sample n => ((ω.1, ω.2.1), ω.2.2) :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
    have e : E = (fun ω : Sample n => decide ((ω.1, ω.2.1, ω.2.2) ∈ E)) ⁻¹' {true} := by
      ext ω
      simp
    rw [e]
    exact (hf.comp hg) (measurableSet_singleton true)
  have hae : {ω : Sample n | patt n (final n ω) = y} =ᵐ[sampleLaw lam n] E := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hT lam hlam n] with ω hω
    classical
    have hfin : final n ω = run n ω (Nat.find hω) := by
      unfold final
      rw [dite_eq_left hω]
    change patt n (final n ω) = y ↔ ω ∈ E
    constructor
    · exact fun h => ⟨Nat.find hω, Nat.find_spec hω, hfin ▸ h⟩
    · rintro ⟨t, ht, hp⟩
      have e : run n ω t = run n ω (Nat.find hω) :=
        run_done n (Nat.find_spec hω) (Nat.find_min' hω ht)
      rw [hfin, ← e]
      exact hp
  rw [measure_congr hae]
  -- integrate over the first state and the additions
  set G : (dom n → Bool) → (Fin n → dom n) → ℝ≥0∞ :=
    fun ξ X => insLaw lam {ins | (ξ, X, ins) ∈ E} with hG
  have hmu : sampleLaw lam n E = ∫⁻ ξ, ∫⁻ X, G ξ X ∂addLaw n ∂firstLaw lam n := by
    unfold sampleLaw
    rw [Measure.prod_apply hEm]
    refine lintegral_congr fun ξ => ?_
    rw [Measure.prod_apply (measurable_prodMk_left hEm)]
    rfl
  have hGW : ∀ ξ X, ENNReal.ofReal (wired 1 lam (dom n) ξ) * G ξ X
      = ENNReal.ofReal (wired 1 lam (dom n) ξ
          * W (grid 1 lam (dom n)) y (List.ofFn X) (ofPattern ξ)) := by
    intro ξ X
    rw [ENNReal.ofReal_mul (wired_nonneg' n hlam ξ)]
    by_cases h0 : ENNReal.ofReal (wired 1 lam (dom n) ξ) = 0
    · rw [h0, zero_mul, zero_mul]
    congr 1
    have hdone : ∀ᵐ ins ∂insLaw lam, ∃ t, Done n (run n (ξ, X, ins) t) := by
      have h := Measure.ae_ae_of_ae_prod
        (show ∀ᵐ ω ∂(firstLaw lam n).prod ((addLaw n).prod (insLaw lam)),
          ∃ t, Done n (run n ω t) from hT lam hlam n)
      have h' := of_ae_atom h (a := ξ) (by rwa [firstLaw_singleton])
      have h'' := Measure.ae_ae_of_ae_prod h'
      have hn : ∀ i : Fin n, IsProbabilityMeasure
          ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (dom n))) := by
        intro i
        have hn : n ≠ 0 := (Fin.pos i).ne'
        constructor
        rw [Measure.smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
          Fintype.card_coe, card_dom, smul_eq_mul,
          ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)]
      refine of_ae_atom h'' (a := X) ?_
      unfold addLaw
      rw [← Set.univ_pi_singleton, Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      rw [Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
      exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
    have hdone' : ∀ᵐ c ∂coordLaw lam, ∃ t, Done n ((stp n X c)^[t] (startState n ξ)) := by
      have h := hc.quasiMeasurePreserving.ae hdone
      filter_upwards [h] with c hcc
      obtain ⟨t, ht⟩ := hcc
      exact ⟨t, hrun ξ X c t ▸ ht⟩
    change insLaw lam {ins | (ξ, X, ins) ∈ E} = _
    rw [hsec, ← hc.measure_preimage_equiv]
    exact measure_ends n X hlam ξ y hdone'
  rw [hmu]
  unfold firstLaw
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hsum : ∀ ξ : dom n → Bool,
      ENNReal.ofReal (wired 1 lam (dom n) ξ) * ∫⁻ X, G ξ X ∂addLaw n
        = ∫⁻ X, ENNReal.ofReal (wired 1 lam (dom n) ξ
            * W (grid 1 lam (dom n)) y (List.ofFn X) (ofPattern ξ)) ∂addLaw n := by
    intro ξ
    rw [← lintegral_const_mul _ (measurable_of_finite _)]
    exact lintegral_congr fun X => hGW ξ X
  simp only [hsum]
  rw [← lintegral_finsetSum _ fun ξ _ => measurable_of_finite _]
  have htot : ∀ X : Fin n → dom n, ∑ ξ : dom n → Bool, ENNReal.ofReal (wired 1 lam (dom n) ξ
        * W (grid 1 lam (dom n)) y (List.ofFn X) (ofPattern ξ))
      = ENNReal.ofReal (wired 1 lam (dom n) y) := by
    intro X
    rw [← ENNReal.ofReal_sum_of_nonneg fun ξ _ =>
      mul_nonneg (wired_nonneg' n hlam ξ) (W_nonneg _ (admissible n hlam) _ _)]
    exact congrArg _ (average_W y (admissible n hlam) _)
  simp only [htot]
  rw [lintegral_const, measure_univ, mul_one]

end ArwInterface
