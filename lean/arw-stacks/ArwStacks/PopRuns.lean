/-
Runs of popping in a network whose letters are the heads: they depend on finitely many letters, their
probability factors, and popping stops at exactly one cursor.
-/
import ArwStacks.PopStops
import ArwStacks.PopUnique

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

namespace ArwStacks

universe u v

namespace Tail

local instance instOptionSpace (V : Type u) : MeasurableSpace (Option V) := ⊤

local instance instOptionSingle (V : Type u) : MeasurableSingletonClass (Option V) :=
  ⟨fun _ => trivial⟩

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Runs of popping depend on finitely many letters -/

variable (H : Net V (fun _ : V => Option V))

omit [Fintype V] in
lemma step_le {e : Dirs fun _ : V => Option V} {k l : V → ℕ} (h : H.PopStep e k l) : k ≤ l := by
  obtain ⟨C, -, -, rfl⟩ := h
  intro i
  dsimp only
  split <;> omega

lemma run_congr {e e' : Dirs fun _ : V => Option V} {l : V → ℕ}
    (h : Relation.ReflTransGen (H.PopStep e) 0 l)
    (he : ∀ i (n : ℕ), n < l i → e i (-(n : ℤ)) = e' i (-(n : ℤ))) :
    Relation.ReflTransGen (H.PopStep e') 0 l := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    have hle := step_le H hbc
    refine (ih fun i n hn => he i n (lt_of_lt_of_le hn (hle i))).tail ?_
    obtain ⟨C, hC, ⟨σ, hσ⟩, rfl⟩ := hbc
    refine ⟨C, hC, ⟨σ, fun i => ?_⟩, rfl⟩
    have h1 : e i.1 (-(b i.1 : ℤ)) = e' i.1 (-(b i.1 : ℤ)) :=
      he i.1 (b i.1) (by dsimp only; rw [ite_eq_left i.2]; omega)
    rw [← h1]
    exact hσ i

omit [Fintype V] in
/-- Every popped letter has its head in the set. -/
lemma run_some (hH : ∀ i a, H.head i a = a) {e : Dirs fun _ : V => Option V} {l : V → ℕ}
    (h : Relation.ReflTransGen (H.PopStep e) 0 l) :
    ∀ i (n : ℕ), n < l i → e i (-(n : ℤ)) ≠ none := by
  induction h with
  | refl => intro i n hn; exact absurd hn (Nat.not_lt_zero _)
  | @tail b c _ hbc ih =>
    obtain ⟨C, -, ⟨σ, hσ⟩, rfl⟩ := hbc
    intro i n hn
    dsimp only at hn
    by_cases hlt : n < b i
    · exact ih i n hlt
    · by_cases hi : i ∈ C
      · rw [ite_eq_left hi] at hn
        have hnb : n = b i := by omega
        have h1 := hσ ⟨i, hi⟩
        rw [hH] at h1
        rw [hnb]
        change e i (-(b i : ℤ)) = some _ at h1
        rw [h1]
        simp
      · rw [ite_eq_right hi] at hn
        exact absurd hn hlt

/-- The letters given by a finite table, `b i n` at index `-n`. -/
def ofTable (k : V → ℕ) (b : ∀ i : V, Fin (k i) → Option V) : Dirs fun _ : V => Option V :=
  fun i l => if h : (-l).toNat < k i then b i ⟨(-l).toNat, h⟩ else none

omit [Fintype V] [DecidableEq V] in
lemma ofTable_neg (k : V → ℕ) (b : ∀ i : V, Fin (k i) → Option V) (i : V) (n : ℕ) (h : n < k i) :
    ofTable k b i (-(n : ℤ)) = b i ⟨n, h⟩ := by
  have e : (-(-(n : ℤ))).toNat = n := by omega
  unfold ofTable
  rw [dite_eq_left (show (-(-(n : ℤ))).toNat < k i by rw [e]; exact h)]
  simp only [e]

/-- The tables of letters along which a run reaches `k`. -/
def Runs (k : V → ℕ) (b : ∀ i : V, Fin (k i) → Option V) : Prop :=
  Relation.ReflTransGen (H.PopStep (ofTable k b)) 0 k

/-- The sum of the weights of those tables. -/
noncomputable def runWeight (k : V → ℕ) : ℝ≥0∞ :=
  ∑ b : ∀ i : V, Fin (k i) → Option V, if Runs H k b then ∏ i, ∏ n, H.p i (b i n) else 0

/-- The weight of the choices of one letter per site which have no cycle. -/
noncomputable def acyWeight : ℝ≥0∞ :=
  ∑ d : V → Option V, if H.Acyclic d then ∏ i, H.p i (d i) else 0

omit [DecidableEq V] in
lemma cyl_eq (k : V → ℕ) (c : ∀ i : V, Fin (k i + 1) → Option V) :
    {e : Dirs fun _ : V => Option V | ∀ i (n : Fin (k i + 1)), e i (-((n : ℕ) : ℤ)) = c i n}
      = Set.pi (Finset.univ : Finset V) fun i =>
          Set.pi ((Finset.univ : Finset (Fin (k i + 1))).image fun n : Fin (k i + 1) => -((n : ℕ) : ℤ))
            fun l => {x | ∀ n : Fin (k i + 1), -((n : ℕ) : ℤ) = l → x = c i n} := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_univ, Set.mem_univ, forall_const,
    Finset.coe_image, Set.forall_mem_image]
  constructor
  · intro h i n m hm
    have : m = n := Fin.ext (by omega)
    subst this
    exact h i _
  · intro h i n
    exact h i n rfl

omit [DecidableEq V] in
lemma measurableSet_cyl (k : V → ℕ) (c : ∀ i : V, Fin (k i + 1) → Option V) :
    MeasurableSet
      {e : Dirs fun _ : V => Option V | ∀ i (n : Fin (k i + 1)), e i (-((n : ℕ) : ℤ)) = c i n} := by
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => ?_
  have : Measurable fun e : Dirs fun _ : V => Option V => e i (-((n : ℕ) : ℤ)) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  exact this (measurableSet_singleton _)

lemma measure_cyl (k : V → ℕ) (c : ∀ i : V, Fin (k i + 1) → Option V) :
    H.dirLaw {e | ∀ i (n : Fin (k i + 1)), e i (-((n : ℕ) : ℤ)) = c i n}
      = ∏ i, ∏ n, H.p i (c i n) := by
  unfold Net.dirLaw
  rw [cyl_eq, Measure.infinitePi_pi]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hinj : Function.Injective fun n : Fin (k i + 1) => -((n : ℕ) : ℤ) := by
      intro a b h
      exact Fin.ext (by simpa using h)
    rw [Measure.infinitePi_pi, Finset.prod_image fun a _ b _ h => hinj h]
    · refine Finset.prod_congr rfl fun n _ => ?_
      have : {x : Option V | ∀ m : Fin (k i + 1), -((m : ℕ) : ℤ) = -((n : ℕ) : ℤ) → x = c i m}
          = {c i n} := by
        ext x
        constructor
        · intro h
          exact h n rfl
        · intro h m hm
          rw [hinj hm]
          exact h
      rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    · intro l _
      exact trivial
  · intro i _
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => trivial

lemma popsTo_table (k : V → ℕ) (e : Dirs fun _ : V => Option V)
    (b : ∀ i : V, Fin (k i) → Option V) (d : V → Option V)
    (hb : ∀ i (n : ℕ) (h : n < k i), e i (-(n : ℤ)) = b i ⟨n, h⟩)
    (hd : ∀ i, e i (-(k i : ℤ)) = d i) :
    H.PopsTo e k ↔ Runs H k b ∧ H.Acyclic d := by
  have hag : ∀ i (n : ℕ), n < k i → e i (-(n : ℤ)) = ofTable k b i (-(n : ℤ)) := by
    intro i n hn
    rw [hb i n hn, ofTable_neg k b i n hn]
  have hde : (fun i => e i (-(k i : ℤ))) = d := funext hd
  unfold Net.PopsTo Runs
  rw [hde]
  exact and_congr_left' ⟨fun h => run_congr H h hag,
    fun h => run_congr H h fun i n hn => (hag i n hn).symm⟩

/-- The tables `b` of the popped letters together with the letters `d` left on top. -/
def glue (k : V → ℕ) :
    ((∀ i : V, Fin (k i) → Option V) × (V → Option V)) ≃ (∀ i : V, Fin (k i + 1) → Option V) where
  toFun q i := Fin.snoc (q.1 i) (q.2 i)
  invFun c := (fun i n => c i n.castSucc, fun i => c i (Fin.last _))
  left_inv q := by
    refine Prod.ext (funext fun i => funext fun n => ?_) (funext fun i => ?_)
    · simp
    · simp
  right_inv c := by
    funext i
    exact Fin.snoc_init_self (c i)

lemma popsTo_eq (k : V → ℕ) :
    {e : Dirs fun _ : V => Option V | H.PopsTo e k}
      = ⋃ q ∈ (Finset.univ.filter fun q : (∀ i : V, Fin (k i) → Option V) × (V → Option V) =>
          Runs H k q.1 ∧ H.Acyclic q.2),
        {e | ∀ i (n : Fin (k i + 1)), e i (-((n : ℕ) : ℤ)) = glue k q i n} := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_prop]
  have hcyl : ∀ q : (∀ i : V, Fin (k i) → Option V) × (V → Option V),
      (∀ i (n : Fin (k i + 1)), e i (-((n : ℕ) : ℤ)) = glue k q i n) →
      (H.PopsTo e k ↔ Runs H k q.1 ∧ H.Acyclic q.2) := by
    intro q hq
    refine popsTo_table H k e q.1 q.2 (fun i n hn => ?_) fun i => ?_
    · have h1 : glue k q i (Fin.castSucc ⟨n, hn⟩) = q.1 i ⟨n, hn⟩ := by
        change (Fin.snoc (q.1 i) (q.2 i) : Fin (k i + 1) → Option V) (Fin.castSucc ⟨n, hn⟩) = _
        rw [Fin.snoc_castSucc]
      exact (hq i (Fin.castSucc ⟨n, hn⟩)).trans h1
    · have := hq i (Fin.last _)
      simpa [glue] using this
  constructor
  · intro h
    set c : ∀ i : V, Fin (k i + 1) → Option V := fun i n => e i (-((n : ℕ) : ℤ)) with hc
    have hq : ∀ i (n : Fin (k i + 1)),
        e i (-((n : ℕ) : ℤ)) = glue k ((glue k).symm c) i n := by
      intro i n
      rw [Equiv.apply_symm_apply]
    exact ⟨(glue k).symm c, (hcyl _ hq).1 h, hq⟩
  · rintro ⟨q, hq, hc⟩
    exact (hcyl q hc).2 hq

lemma measurableSet_popsTo (k : V → ℕ) :
    MeasurableSet {e : Dirs fun _ : V => Option V | H.PopsTo e k} := by
  rw [popsTo_eq]
  exact Finset.measurableSet_biUnion _ fun q _ => measurableSet_cyl k _

/-- The probability of a run to `k` which ends there. -/
lemma measure_popsTo (k : V → ℕ) :
    H.dirLaw {e | H.PopsTo e k} = runWeight H k * acyWeight H := by
  rw [popsTo_eq, measure_biUnion_finset]
  · simp only [measure_cyl]
    rw [Finset.sum_filter, Fintype.sum_prod_type, runWeight, acyWeight, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    have hprod : ∏ i, ∏ n, H.p i (glue k (b, d) i n)
        = (∏ i, ∏ n, H.p i (b i n)) * ∏ i, H.p i (d i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_castSucc]
      simp [glue]
    by_cases hb : Runs H k b
    · by_cases hd : H.Acyclic d
      · rw [ite_eq_left (And.intro hb hd), ite_eq_left hb, ite_eq_left hd, hprod]
      · rw [ite_eq_right (fun h => hd h.2), ite_eq_right hd, mul_zero]
    · rw [ite_eq_right (fun h => hb h.1), ite_eq_right hb, zero_mul]
  · intro q _ q' _ hne
    refine Set.disjoint_left.2 fun e h h' => hne ((glue k).injective ?_)
    funext i n
    exact (h i n).symm.trans (h' i n)
  · exact fun q _ => measurableSet_cyl k _

/-- Popping stops at exactly one cursor, so the probabilities add to `1`. -/
lemma tsum_popsTo (hH : H.Transient) : ∑' k : V → ℕ, H.dirLaw {e | H.PopsTo e k} = 1 := by
  have hprob : IsProbabilityMeasure H.dirLaw := by unfold Net.dirLaw; infer_instance
  have hd : Pairwise (Function.onFun Disjoint fun k => {e | H.PopsTo e k}) := by
    intro k k' hne
    exact Set.disjoint_left.2 fun e h h' => hne (PopUnique_holds H e k k' h h')
  rw [← measure_iUnion hd fun k => measurableSet_popsTo H k]
  have hae : ∀ᵐ e ∂H.dirLaw, e ∈ ⋃ k, {e | H.PopsTo e k} :=
    (PopStops_holds H hH).mono fun e h => Set.mem_iUnion.2 h
  refine le_antisymm prob_le_one ?_
  rw [← measure_univ (μ := H.dirLaw)]
  exact measure_mono_ae (hae.mono fun e h _ => h)

end Tail

end ArwStacks
