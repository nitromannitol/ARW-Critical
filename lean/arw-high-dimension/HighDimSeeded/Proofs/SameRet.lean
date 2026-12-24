/-
The first returns by four-step paths `(v,i,y,i,v)` (`d4:lem:expansion`, l.263): the past is
integrated out, the sleepers at unvisited `i` and `y` are fresh, and the sum over `v` is the
expected range.
-/
import HighDimSeeded.Proofs.Shared.RetReduce
import HighDimSeeded.Proofs.SameRetLocal
import HighDimSeeded.Proofs.NbJoin
import ArwPoint.Toppling

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded
namespace SameRetAsm

variable {d : ℕ}

/-- The pairs `(e, f)` whose two steps from `v` do not come back to `v`. -/
noncomputable def pairs (v : Site d) : Finset ((Fin d × Bool) × (Fin d × Bool)) :=
  Finset.univ.filter fun z => nbr (nbr v z.1) z.2 ≠ v

/-- The stacks on which `v` is reached again through `i` and one further site, and not through one
neighbour alone. -/
def retEvent (η : Site d → Option ℕ) (v : Site d) :
    Set ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) :=
  {ξ | (∃ e f : Fin d × Bool, nbr (nbr v e) f ≠ v ∧
      RetFrom η ξ v {nbr v e, nbr (nbr v e) f}) ∧ ¬∃ e : Fin d × Bool, RetFrom η ξ v {nbr v e}}

lemma sum_pairs (v : Site d) (w : (Fin d × Bool) → (Fin d × Bool) → ℝ) :
    ∑ e : Fin d × Bool, ∑ f : Fin d × Bool, (if nbr (nbr v e) f = v then 0 else w e f)
      = ∑ z ∈ pairs v, w z.1 z.2 := by
  rw [pairs, Finset.sum_filter]
  refine Eq.trans ?_ (Fintype.sum_prod_type (f := fun z : (Fin d × Bool) × (Fin d × Bool) =>
    if nbr (nbr v z.1) z.2 ≠ v then w z.1 z.2 else 0)).symm
  simp only [ne_eq, ite_not]

/-! ## Counting the pairs -/

lemma nbr_two_eq (v : Site d) (e f : Fin d × Bool) :
    nbr (nbr v e) f = v ↔ f = (e.1, !e.2) := by
  constructor
  · intro h
    exact ArwStacks.Trap.nbr_inj (nbr v e) (h.trans (ArwPoint.nbr_back v e).symm)
  · rintro rfl
    exact ArwPoint.nbr_back v e

lemma card_pairs (v : Site d) :
    ((pairs v).card : ℝ) = 2 * d * (2 * d - 1) := by
  have h : pairs v = Finset.univ.filter fun z : (Fin d × Bool) × (Fin d × Bool) =>
      ¬ z.2 = (z.1.1, !z.1.2) := by
    unfold pairs
    exact Finset.filter_congr fun z _ => not_congr (nbr_two_eq v z.1 z.2)
  have h2 : (Finset.univ.filter fun z : (Fin d × Bool) × (Fin d × Bool) =>
      z.2 = (z.1.1, !z.1.2)) = Finset.univ.image fun e : Fin d × Bool => (e, (e.1, !e.2)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨z.1, Prod.ext rfl hz.symm⟩
    · rintro ⟨e, rfl⟩
      rfl
  have h3 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ((Fin d × Bool) × (Fin d × Bool))))
    (fun z => z.2 = (z.1.1, !z.1.2))
  rw [h2, Finset.card_image_of_injective _ (fun a b hab => (Prod.ext_iff.1 hab).1), ← h] at h3
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h3
  have h4 : (((d * 2 : ℕ)) : ℝ) + (pairs v).card = ((d * 2 * (d * 2) : ℕ) : ℝ) := by
    exact_mod_cast h3
  push_cast at h4
  linear_combination h4

/-- The number of pairs one of whose two sites lies in `V`. -/
lemma sum_bad_le (v : Site d) (V : Finset (Site d)) :
    ∑ z ∈ pairs v,
        (if nbr v z.1 ∈ V ∨ nbr (nbr v z.1) z.2 ∈ V then (1 : ℝ) else 0)
      ≤ 2 * (2 * d) * V.card := by
  classical
  have h1 : ∀ x : Site d, ∑ f : Fin d × Bool, (if nbr x f ∈ V then (1 : ℝ) else 0) ≤ V.card := by
    intro x
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_card_of_injOn (nbr x)
      (fun f hf => (Finset.mem_filter.1 hf).2) (ArwStacks.Trap.nbr_inj x).injOn
  have hcard : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by
    simp [mul_comm]
  have hA : ∑ z : (Fin d × Bool) × (Fin d × Bool), (if nbr v z.1 ∈ V then (1 : ℝ) else 0)
      ≤ (2 * d) * V.card := by
    rw [Fintype.sum_prod_type_right]
    refine (Finset.sum_le_sum fun f _ => h1 v).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    push_cast
    ring
  have hB : ∑ z : (Fin d × Bool) × (Fin d × Bool),
      (if nbr (nbr v z.1) z.2 ∈ V then (1 : ℝ) else 0) ≤ (2 * d) * V.card := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun e _ => h1 (nbr v e)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    push_cast
    ring
  have h0 : ∀ z : (Fin d × Bool) × (Fin d × Bool),
      (if nbr v z.1 ∈ V ∨ nbr (nbr v z.1) z.2 ∈ V then (1 : ℝ) else 0)
        ≤ (if nbr v z.1 ∈ V then (1 : ℝ) else 0)
          + (if nbr (nbr v z.1) z.2 ∈ V then (1 : ℝ) else 0) := by
    intro z
    by_cases b : nbr v z.1 ∈ V <;> by_cases c : nbr (nbr v z.1) z.2 ∈ V <;> simp [b, c]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => by
    split_ifs <;> norm_num).trans ?_
  refine (Finset.sum_le_sum fun z _ => h0 z).trans ?_
  rw [Finset.sum_add_distrib]
  linarith

/-! ## The bits -/

lemma integral_coin01 (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    ∫ b, (a + (b.toNat : ℝ)) ∂coin01 r = a + r := by
  have h0 : max 0 (min r 1) = r := by rw [min_eq_left hr.2, max_eq_right hr.1]
  rw [integral_fintype (Integrable.of_finite)]
  have h1 : ∀ b : Bool, (coin01 r).real {b} = if b then r else 1 - r := by
    intro b
    unfold coin01 coin
    rw [h0, measureReal_def]
    cases b <;> simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hr.1, sub_nonneg.2 hr.2]
  rw [Fintype.sum_bool, h1, h1]
  simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul, Bool.toNat_true,
    Bool.toNat_false, Nat.cast_one, Nat.cast_zero, add_zero]
  ring

/-- The mean of the weight under independent bits at two different sites. -/
lemma integral_two {i y : Site d} (h : i ≠ y) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (a c : ℝ)
    (hi : i ∈ ({i, y} : Finset (Site d))) (hy : y ∈ ({i, y} : Finset (Site d))) :
    ∫ b : ({i, y} : Finset (Site d)) → Bool,
        (a + ((b ⟨i, hi⟩).toNat : ℝ)) * (c + ((b ⟨y, hy⟩).toNat : ℝ))
        ∂(Measure.pi fun _ => coin01 r)
      = (a + r) * (c + r) := by
  classical
  let f : ({i, y} : Finset (Site d)) → Bool → ℝ := fun w b =>
    (if (w : Site d) = i then a else c) + (b.toNat : ℝ)
  have hu : (Finset.univ : Finset ({i, y} : Finset (Site d))) = {⟨i, hi⟩, ⟨y, hy⟩} := by
    ext ⟨w, hw⟩
    refine iff_of_true (Finset.mem_univ _) ?_
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_insert.1 hw with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.1 h))
  have hne : (⟨i, hi⟩ : ({i, y} : Finset (Site d))) ≠ ⟨y, hy⟩ := fun e => h (congrArg Subtype.val e)
  have h1 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ({i, y} : Finset (Site d)) =>
    coin01 r) f
  simp only [hu, Finset.prod_pair hne, f, h.symm, ite_true, ite_false] at h1
  rw [h1, integral_coin01 r hr, integral_coin01 r hr]

/-! ## One site -/

/-- After the weak stabilization the state is the one of `holdK`. -/
lemma relSt_zero {κ : KEnv d} (hκ : WalkBounded κ) (v : Site d) :
    relSt κ (relList v κ 0) = (holdK nbr Set.univ {v} (δ₀ d) κ).1 := by
  have hstab := RetReduce.stable_relList hκ v 0
  have hex : ∃ l : List (Site d),
      (∀ (k : ℕ) (hk : k < l.length),
        keepsW {v} l[k] < actives ((runListK nbr (δ₀ d) κ ([] ++ l.take k)).1 l[k])) ∧
      (∀ x, actives ((runListK nbr (δ₀ d) κ ([] ++ l)).1 x) ≤ keepsW {v} x) := by
    by_contra h
    have e : relList v κ 0 = [] := by
      change relExt {v} κ [] = []
      exact dite_eq_right h
    rw [e] at hstab
    exact h ⟨[], fun k hk => absurd hk (by simp), by simpa [relSt] using hstab⟩
  have e : relList v κ 0 = hex.choose := by
    change relExt {v} κ [] = hex.choose
    rw [relExt, dite_eq_left hex, List.nil_append]
  have h0 : RelChain v κ 0 (relList v κ 0) := by
    refine ⟨fun k hk => ⟨Set.mem_univ _, ?_⟩, fun x _ => hstab x⟩
    have := hex.choose_spec.1 k (e ▸ hk)
    simpa only [e, List.nil_append] using this
  have hH : ∃ l : List (Site d), LegalW nbr Set.univ {v} (δ₀ d) κ l ∧
      StableW nbr Set.univ {v} (δ₀ d) κ l := ⟨_, h0⟩
  have h1 : (holdK nbr Set.univ {v} (δ₀ d) κ).1 = relSt κ hH.choose := by
    rw [holdK, dite_eq_left hH]
    rfl
  rw [h1]
  exact ((ReleaseDetStmt_holds LeastWStmt_holds d κ hκ v).2.1 0 _ _ h0 hH.choose_spec).2

lemma visitedW_sub (v : Site d) (κ : KEnv d) :
    VisitedW nbr Set.univ {v} (δ₀ d) κ ⊆ VisitedK nbr (δ₀ d) κ := by
  rintro x ⟨-, l, hl, hx⟩
  exact ⟨l, fun k hk => lt_of_le_of_lt (Nat.zero_le _) (hl k hk).2, hx⟩

lemma measurable_weakBit (meas : MeasWStmt) (v x : Site d) :
    Measurable fun κ : KEnv d => ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 x).toNat : ℝ) := by
  classical
  have h := ((meas (Site d) d nbr Set.univ {v} (δ₀ d)).2 x).2.1 (some 0)
  have he : (fun κ : KEnv d => ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 x).toNat : ℝ))
      = fun κ => if (holdK nbr Set.univ {v} (δ₀ d) κ).1 x = some 0 then 0 else 1 := by
    funext κ
    by_cases hx : (holdK nbr Set.univ {v} (δ₀ d) κ).1 x = some 0 <;> simp [occW, hx]
  rw [he]
  exact Measurable.ite h measurable_const measurable_const

lemma measurableSet_retEvent (v : Site d) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    MeasurableSet {z : (Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) |
      z.2 ∈ retEvent z.1 v ∧ HeldState v z.1} := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  have h1 : MeasurableSet
      {z : (Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) |
        ∃ e f : Fin d × Bool, nbr (nbr v e) f ≠ v ∧
          RetFrom z.1 z.2 v {nbr v e, nbr (nbr v e) f}} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun f =>
      (MeasurableSet.const _).inter (RetReduce.measurableSet_retFrom v _)
  have h2 : MeasurableSet
      {z : (Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) |
        ∃ e : Fin d × Bool, RetFrom z.1 z.2 v {nbr v e}} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun e => RetReduce.measurableSet_retFrom v _
  exact (h1.inter h2.compl).inter (measurable_fst (RetReduce.measurableSet_heldState v))

/-- One site: the returns against the main term on the event that `v` is visited. -/
lemma site (fresh : FreshGoal) (unv : UnvisitedGoal) (meas : MeasWStmt) {lam r p C : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d)
    (hC : ∀ η : Site d → Option ℕ, HeldState v η →
      |(stackLaw d lam p).real (retEvent η v)
        - uOf lam * p ^ 4 * tauOf d ^ 4 * ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
            (if nbr (nbr v e) f = v then 0 else
              (uOf lam ^ 2 + ((occW η (nbr v e)).toNat : ℝ))
                * (uOf lam + ((occW η (nbr (nbr v e) f)).toNat : ℝ)))|
        ≤ C * tauOf d ^ 3)
    (hR : ∫⁻ κ, (NbJoin.Vis v).indicator
      (fun κ => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞)) κ ∂lawK d lam r p ≠ ⊤)
    (hRfin : ∀ᵐ κ ∂lawK d lam r p, (RK nbr (δ₀ d) κ : ℕ∞) ≠ ⊤) :
    |(lawK d lam r p).real {κ | SameRet v κ ∧ ¬TwoRet v 0 κ}
      - (pairs v).card * (uOf lam * (p * tauOf d) ^ 4 * ((uOf lam ^ 2 + r) * (uOf lam + r)))
          * (lawK d lam r p).real (NbJoin.Vis v)|
    ≤ C * tauOf d ^ 3 * (lawK d lam r p).real (NbJoin.Vis v)
      + 4 * (uOf lam * (p * tauOf d) ^ 4) * (2 * (2 * d))
        * (∫⁻ κ, (NbJoin.Vis v).indicator
            (fun κ => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞)) κ ∂lawK d lam r p).toReal := by
  classical
  let _ : MeasurableSpace (Option ℕ) := ⊤
  set μ := lawK d lam r p with hμ
  have : IsProbabilityMeasure μ := by
    have := isProbabilityMeasure_instrLaw d lam hd hlam
    have hc : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    have : IsProbabilityMeasure (coin r) := by rw [hc]; infer_instance
    rw [hμ]; unfold lawK lawKV
    infer_instance
  have : IsProbabilityMeasure (stackLaw d lam p) := by
    have := isProbabilityMeasure_instrLaw d lam hd hlam
    unfold stackLaw
    infer_instance
  have hu : 0 ≤ uOf lam ∧ uOf lam ≤ 1 := by
    have h : uOf lam = 1 / (1 + lam) := by
      unfold uOf sOf
      field_simp
      ring
    rw [h]
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  set c : ℝ := uOf lam * (p * tauOf d) ^ 4 with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ tauOf d := by unfold tauOf; positivity
    exact mul_nonneg hu.1 (pow_nonneg (mul_nonneg hp.1 this) 4)
  have hV : MeasurableSet (NbJoin.Vis (d := d) v) := NbJoin.measurableSet_vis meas v
  -- the past is integrated out
  set E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))) :=
    {z | z.2 ∈ retEvent z.1 v ∧ HeldState v z.1} with hE
  have hEm : MeasurableSet E := measurableSet_retEvent v
  set f : KEnv d → ℝ := fun κ =>
    (stackLaw d lam p).real {ξ | (relSt κ (relList v κ 0), ξ) ∈ E} with hf
  have hP : μ.real {κ | SameRet v κ ∧ ¬TwoRet v 0 κ} = ∫ κ, f κ ∂μ := by
    have h1 : μ.real {κ | SameRet v κ ∧ ¬TwoRet v 0 κ}
        = μ.real {κ | (relSt κ (relList v κ 0), kShift κ (relCount v κ 0)) ∈ E} := by
      refine measureReal_congr ?_
      filter_upwards [hfin] with κ hκ
      refine propext ?_
      change SameRet v κ ∧ ¬TwoRet v 0 κ ↔
        ((∃ e f : Fin d × Bool, nbr (nbr v e) f ≠ v ∧
          RetFrom (relSt κ (relList v κ 0)) (kShift κ (relCount v κ 0)) v
            {nbr v e, nbr (nbr v e) f}) ∧
          ¬∃ e : Fin d × Bool, RetFrom (relSt κ (relList v κ 0))
            (kShift κ (relCount v κ 0)) v {nbr v e}) ∧ HeldState v (relSt κ (relList v κ 0))
      unfold SameRet TwoRet
      rw [← RetReduce.held_iff_heldState hκ v 0]
      simp only [← RetReduce.retAt_iff hκ v 0]
      constructor
      · rintro ⟨⟨hH, he⟩, h2⟩
        exact ⟨⟨he, fun h => h2 ⟨hH, h⟩⟩, hH⟩
      · rintro ⟨⟨he, h2⟩, hH⟩
        exact ⟨⟨hH, he⟩, fun h => h2 h.2⟩
    rw [h1]
    exact RetReduce.real_past_fresh fresh hd hlam hr hp hfin v 0 E hEm
  have hfm : AEMeasurable f μ := by
    have h := (RetReduce.measure_past_fresh fresh hd hlam hr hp hfin v 0 E hEm).2
    exact h.ennreal_toReal
  have hfi : Integrable f μ :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun κ => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  -- the weight of one pair
  set g : (Fin d × Bool) × (Fin d × Bool) → KEnv d → ℝ := fun z κ =>
    (uOf lam ^ 2 + ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v z.1)).toNat : ℝ))
      * (uOf lam + ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr (nbr v z.1) z.2)).toNat : ℝ))
    with hg
  have hbit : ∀ b : Bool, 0 ≤ (b.toNat : ℝ) ∧ (b.toNat : ℝ) ≤ 1 := by
    intro b; cases b <;> simp
  have hw : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      0 ≤ (uOf lam ^ 2 + a) * (uOf lam + b) ∧ (uOf lam ^ 2 + a) * (uOf lam + b) ≤ 4 := by
    intro a b ha ha1 hb hb1
    have h2 : uOf lam ^ 2 ≤ 1 := pow_le_one₀ hu.1 hu.2
    have h3 := sq_nonneg (uOf lam)
    refine ⟨mul_nonneg (by linarith) (by linarith [hu.1]), ?_⟩
    refine (mul_le_mul (show uOf lam ^ 2 + a ≤ 2 by linarith)
      (show uOf lam + b ≤ 2 by linarith [hu.2]) (by linarith [hu.1]) (by norm_num)).trans_eq ?_
    norm_num
  have hg4 : ∀ z κ, 0 ≤ g z κ ∧ g z κ ≤ 4 := fun z κ =>
    hw _ _ (hbit _).1 (hbit _).2 (hbit _).1 (hbit _).2
  have hgm : ∀ z, Measurable (g z) := fun z =>
    ((measurable_weakBit meas v _).const_add _).mul ((measurable_weakBit meas v _).const_add _)
  have hgi : ∀ z, Integrable ((NbJoin.Vis v).indicator (g z)) μ := by
    intro z
    refine (Integrable.of_bound (hgm z).aestronglyMeasurable 4 (ae_of_all _ fun κ => ?_)).indicator
      hV
    rw [Real.norm_eq_abs, abs_of_nonneg (hg4 z κ).1]
    exact (hg4 z κ).2
  -- the local estimate under the integral
  set G : KEnv d → ℝ := fun κ => ∑ z ∈ pairs v, c * (NbJoin.Vis v).indicator (g z) κ with hG
  have hGi : Integrable G μ := integrable_finsetSum _ fun z _ => (hgi z).const_mul c
  have h1 : |(∫ κ, f κ ∂μ) - ∫ κ, G κ ∂μ| ≤ C * tauOf d ^ 3 * μ.real (NbJoin.Vis v) := by
    rw [← integral_sub hfi hGi, mul_comm (C * tauOf d ^ 3), ← smul_eq_mul,
      ← integral_indicator_const (μ := μ) (C * tauOf d ^ 3) hV]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (hfi.sub hGi).abs
      ((integrable_const _).indicator hV) ?_)
    filter_upwards [hfin] with κ hκ
    have hiff : HeldState v (relSt κ (relList v κ 0)) ↔ κ ∈ NbJoin.Vis v :=
      (RetReduce.held_iff_heldState hκ v 0).symm.trans (RetReduce.held_zero_iff_visited hκ v)
    by_cases hv : κ ∈ NbJoin.Vis v
    · have hH := hiff.2 hv
      have e1 : f κ = (stackLaw d lam p).real (retEvent (relSt κ (relList v κ 0)) v) := by
        simp only [hf, hE, Set.mem_ofPred_eq, hH, and_true, Set.ofPred_mem_eq]
      have e2 : G κ = uOf lam * p ^ 4 * tauOf d ^ 4 * ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
          (if nbr (nbr v e) f = v then 0 else
            (uOf lam ^ 2 + ((occW (relSt κ (relList v κ 0)) (nbr v e)).toNat : ℝ))
              * (uOf lam
                + ((occW (relSt κ (relList v κ 0)) (nbr (nbr v e) f)).toNat : ℝ))) := by
        rw [sum_pairs, Finset.mul_sum, relSt_zero hκ v]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Set.indicator_of_mem hv, hc]
        simp only [hg]
        ring
      change |f κ - G κ| ≤ _
      rw [e1, e2, Set.indicator_of_mem hv]
      exact hC _ hH
    · have hH : ¬HeldState v (relSt κ (relList v κ 0)) := fun h => hv (hiff.1 h)
      have e1 : f κ = 0 := by
        have : {ξ | (relSt κ (relList v κ 0), ξ) ∈ E} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ξ hξ => hH hξ.2
        simp only [hf, this, measureReal_empty]
      have e2 : G κ = 0 := Finset.sum_eq_zero fun z _ => by
        rw [Set.indicator_of_notMem hv, mul_zero]
      change |f κ - G κ| ≤ _
      rw [e1, e2, Set.indicator_of_notMem hv, sub_zero, abs_zero]
  -- the bits of the unvisited sites are fresh
  set m : ℝ := (uOf lam ^ 2 + r) * (uOf lam + r) with hm
  have hm0 : 0 ≤ m ∧ m ≤ 4 := hw r r hr.1 hr.2 hr.1 hr.2
  set B : (Fin d × Bool) × (Fin d × Bool) → Set (KEnv d) := fun z =>
    {κ | nbr v z.1 ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ ∨
      nbr (nbr v z.1) z.2 ∈ VisitedW nbr Set.univ {v} (δ₀ d) κ} with hB
  have hBm : ∀ z, MeasurableSet (B z) := fun z =>
    (((meas (Site d) d nbr Set.univ {v} (δ₀ d)).2 _).1).union
      (((meas (Site d) d nbr Set.univ {v} (δ₀ d)).2 _).1)
  have h2 : ∀ z ∈ pairs v, |(∫ κ, (NbJoin.Vis v).indicator (g z) κ ∂μ)
      - m * μ.real (NbJoin.Vis v)| ≤ 4 * μ.real (NbJoin.Vis v ∩ B z) := by
    intro z hz
    have hy : nbr (nbr v z.1) z.2 ≠ v := (Finset.mem_filter.1 hz).2
    set i := nbr v z.1 with hi
    set y := nbr i z.2 with hy'
    have hiy : i ≠ y := fun h => by
      have := congrFun h z.2.1
      rw [hy'] at this
      unfold nbr at this
      rw [Function.update_self] at this
      split_ifs at this <;> omega
    have hiW : i ∈ ({i, y} : Finset (Site d)) := Finset.mem_insert_self _ _
    have hyW : y ∈ ({i, y} : Finset (Site d)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hU := unv d lam r p hd hlam hr hp hfin v {i, y} (fun b =>
      (uOf lam ^ 2 + ((b ⟨i, hiW⟩).toNat : ℝ)) * (uOf lam + ((b ⟨y, hyW⟩).toNat : ℝ)))
    rw [integral_two hiy r hr _ _ hiW hyW] at hU
    have hset : {κ : KEnv d | v ∈ VisitedK nbr (δ₀ d) κ ∧
        ∀ w ∈ ({i, y} : Finset (Site d)), w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ}
        = NbJoin.Vis v \ B z := by
      ext κ
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        Set.mem_ofPred_eq, Set.mem_sdiff, NbJoin.Vis, hB, not_or, ← hi, ← hy']
    have hU' : ∫ κ, (NbJoin.Vis v \ B z).indicator (g z) κ ∂μ
        = μ.real (NbJoin.Vis v \ B z) * m := by
      rw [← hμ] at hU
      rw [← hset]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun κ => ?_)) hU
      rw [Set.indicator_apply]
      rfl
    have hsplit : ∫ κ, (NbJoin.Vis v).indicator (g z) κ ∂μ
        = (∫ κ, (NbJoin.Vis v \ B z).indicator (g z) κ ∂μ)
          + ∫ κ, (NbJoin.Vis v ∩ B z).indicator (g z) κ ∂μ := by
      have hb : ∀ s : Set (KEnv d), MeasurableSet s → s ⊆ NbJoin.Vis v →
          Integrable (s.indicator (g z)) μ := by
        intro s hs hsv
        have e : s.indicator (g z) = s.indicator ((NbJoin.Vis v).indicator (g z)) := by
          rw [Set.indicator_indicator, Set.inter_eq_left.2 hsv]
        rw [e]
        exact (hgi z).indicator hs
      rw [← integral_add (hb _ (hV.diff (hBm z)) Set.sdiff_subset)
        (hb _ (hV.inter (hBm z)) Set.inter_subset_left)]
      refine integral_congr_ae (ae_of_all _ fun κ => ?_)
      by_cases h1 : κ ∈ NbJoin.Vis v <;> by_cases h2 : κ ∈ B z <;>
        simp [h1, h2]
    have hrest : |(∫ κ, (NbJoin.Vis v ∩ B z).indicator (g z) κ ∂μ)
        - m * μ.real (NbJoin.Vis v ∩ B z)| ≤ 4 * μ.real (NbJoin.Vis v ∩ B z) := by
      have h0 : 0 ≤ ∫ κ, (NbJoin.Vis v ∩ B z).indicator (g z) κ ∂μ :=
        integral_nonneg fun κ => Set.indicator_nonneg
          (fun κ _ => (hg4 z κ).1) κ
      have h4 : ∫ κ, (NbJoin.Vis v ∩ B z).indicator (g z) κ ∂μ
          ≤ 4 * μ.real (NbJoin.Vis v ∩ B z) := by
        rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const (μ := μ) (4 : ℝ) (hV.inter (hBm z))]
        refine integral_mono_of_nonneg (ae_of_all _ fun κ => Set.indicator_nonneg
            (fun κ _ => (hg4 z κ).1) κ)
          ((integrable_const _).indicator (hV.inter (hBm z))) (ae_of_all _ fun κ => ?_)
        exact Set.indicator_le_indicator
          (hg4 z κ).2
      have h5 := mul_le_mul_of_nonneg_right hm0.2
        (measureReal_nonneg (μ := μ) (s := NbJoin.Vis v ∩ B z))
      have h6 := mul_nonneg hm0.1 (measureReal_nonneg (μ := μ) (s := NbJoin.Vis v ∩ B z))
      rw [abs_le]
      constructor <;> linarith
    have hadd : μ.real (NbJoin.Vis v ∩ B z) + μ.real (NbJoin.Vis v \ B z)
        = μ.real (NbJoin.Vis v) := measureReal_inter_add_sdiff (hBm z)
    rw [hsplit, hU', ← hadd]
    refine le_of_eq_of_le (congrArg abs ?_) hrest
    ring
  -- the visited sites among `i` and `y`
  have h3 : ∑ z ∈ pairs v, μ.real (NbJoin.Vis v ∩ B z)
      ≤ (2 * (2 * d)) * (∫⁻ κ, (NbJoin.Vis v).indicator
          (fun κ => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞)) κ ∂μ).toReal := by
    set H : KEnv d → ℝ≥0∞ :=
      (NbJoin.Vis v).indicator fun κ => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) with hH
    have hRm : Measurable fun κ : KEnv d => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) := by
      have e : (fun κ : KEnv d => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞))
          = fun κ => ∑' x : Site d, (NbJoin.Vis x).indicator 1 κ := by
        funext κ
        unfold RK
        rw [← ENNReal.tsum_set_one, tsum_subtype (VisitedK nbr (δ₀ d) κ) fun _ => (1 : ℝ≥0∞)]
        exact tsum_congr fun x => by simp [Set.indicator_apply, NbJoin.Vis]
      rw [e]
      exact Measurable.tsum fun x => measurable_one.indicator (NbJoin.measurableSet_vis meas x)
    have hHm : Measurable H := hRm.indicator hV
    have hHi : Integrable (fun κ => (H κ).toReal) μ :=
      integrable_toReal_of_lintegral_ne_top hHm.aemeasurable hR
    have hHt : ∫ κ, (H κ).toReal ∂μ = (∫⁻ κ, H κ ∂μ).toReal :=
      integral_toReal hHm.aemeasurable (ae_lt_top hHm hR)
    have hI : ∀ z, Integrable ((NbJoin.Vis v ∩ B z).indicator fun _ => (1 : ℝ)) μ := fun z =>
      (integrable_const _).indicator (hV.inter (hBm z))
    have h : ∑ z ∈ pairs v, μ.real (NbJoin.Vis v ∩ B z)
        = ∫ κ, (∑ z ∈ pairs v, (NbJoin.Vis v ∩ B z).indicator (fun _ => (1 : ℝ)) κ) ∂μ := by
      rw [integral_finsetSum _ fun z _ => hI z]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [integral_indicator_const (1 : ℝ) (hV.inter (hBm z)), smul_eq_mul, mul_one]
    rw [h, ← hHt, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun z _ => hI z) (hHi.const_mul _) ?_
    filter_upwards [hRfin] with κ hκ
    by_cases hv : κ ∈ NbJoin.Vis v
    · have hfinS : (VisitedK nbr (δ₀ d) κ).Finite := Set.encard_ne_top_iff.1 hκ
      set V := hfinS.toFinset with hVdef
      have hRV : (H κ).toReal = V.card := by
        rw [hH, Set.indicator_of_mem hv]
        unfold RK
        rw [hfinS.encard_eq_coe_toFinset_card]
        simp [V]
      change _ ≤ (2 * (2 * d) : ℝ) * (H κ).toReal
      rw [hRV]
      refine le_trans (Finset.sum_le_sum fun z _ => ?_) (sum_bad_le v V)
      rw [Set.indicator_apply]
      split_ifs with a b
      · exact le_rfl
      · refine absurd ?_ b
        rcases a.2 with h | h
        · exact Or.inl (hfinS.mem_toFinset.2 (visitedW_sub v κ h))
        · exact Or.inr (hfinS.mem_toFinset.2 (visitedW_sub v κ h))
      · norm_num
      · exact le_rfl
    · have : (∑ z ∈ pairs v, (NbJoin.Vis v ∩ B z).indicator (fun _ => (1 : ℝ)) κ) = 0 :=
        Finset.sum_eq_zero fun z _ => Set.indicator_of_notMem (fun h => hv h.1) _
      rw [this]
      positivity
  -- together
  have h4 : |(∫ κ, G κ ∂μ) - (pairs v).card * (c * m) * μ.real (NbJoin.Vis v)|
      ≤ 4 * c * (2 * (2 * d)) * (∫⁻ κ, (NbJoin.Vis v).indicator
          (fun κ => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞)) κ ∂μ).toReal := by
    have e : (∫ κ, G κ ∂μ) - (pairs v).card * (c * m) * μ.real (NbJoin.Vis v)
        = ∑ z ∈ pairs v, c * ((∫ κ, (NbJoin.Vis v).indicator (g z) κ ∂μ)
            - m * μ.real (NbJoin.Vis v)) := by
      simp only [hG]
      rw [integral_finsetSum _ fun z _ => (hgi z).const_mul c]
      simp only [integral_const_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z hz => show _ ≤ (4 * c) * μ.real (NbJoin.Vis v ∩ B z) by
      rw [abs_mul, abs_of_nonneg hc0]
      exact (mul_le_mul_of_nonneg_left (h2 z hz) hc0).trans_eq (by ring)).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h3 (by linarith)).trans_eq (by ring)
  rw [hP]
  exact (abs_sub_le _ (∫ κ, G κ ∂μ) _).trans (add_le_add h1 h4)

end SameRetAsm

open SameRetAsm in
/-- The first returns through one neighbour and one further site, from the local estimate. -/
theorem sameRet_of_core (core : SameRetCore) (con : ConservGoal) (fin : WalkFiniteGoal)
    (meas : MeasWStmt) (fresh : FreshGoal) (unv : UnvisitedGoal) : SameRetGoal := by
  classical
  intro lam hlam p hp0 hp8
  obtain ⟨C₁, ρ, d₀, hρ, h₁⟩ := con lam hlam p hp0 hp8
  obtain ⟨C₂, h₂⟩ := fin lam hlam p hp0 hp8 2
  obtain ⟨C₃, h₃⟩ := core
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf; rw [div_lt_one (by linarith)]; linarith
  have hu : 0 ≤ uOf lam ∧ uOf lam ≤ 1 := by
    unfold uOf; exact ⟨by linarith, by linarith⟩
  refine ⟨(max C₃ 0 + 12) * max C₂ 0, min ρ (min (sOf lam) (1 - sOf lam)), max d₀ 1,
    lt_min hρ (lt_min hs0 (by linarith)), fun d hd₀ r hrρ => ?_⟩
  have hd : 0 < d := le_trans (le_max_right _ _) hd₀
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    have a1 := abs_le.1 (hrρ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have a2 := abs_le.1 (hrρ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨by linarith [a1.1], by linarith [a2.2]⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  obtain ⟨hsum, hTm, -, -⟩ := h₁ d ((le_max_left _ _).trans hd₀) r (hrρ.trans (min_le_left _ _))
  obtain ⟨hbd, hmom⟩ := h₂ d r hd hr
  set μ := lawK d lam r p with hμ
  have : IsProbabilityMeasure μ := by
    have := isProbabilityMeasure_instrLaw d lam hd hlam
    have hc : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    have : IsProbabilityMeasure (coin r) := by rw [hc]; infer_instance
    rw [hμ]; unfold lawK lawKV
    infer_instance
  set R : KEnv d → ℝ≥0∞ := fun κ => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) with hR
  have hRsum : ∀ κ, R κ = ∑' x : Site d, (NbJoin.Vis x).indicator 1 κ := by
    intro κ
    simp only [hR, RK]
    rw [← ENNReal.tsum_set_one, tsum_subtype (VisitedK nbr (δ₀ d) κ) fun _ => (1 : ℝ≥0∞)]
    exact tsum_congr fun x => by simp [Set.indicator_apply, NbJoin.Vis]
  have hRm : Measurable R := by
    have e : R = fun κ => ∑' x : Site d, (NbJoin.Vis x).indicator 1 κ := funext hRsum
    rw [e]
    exact Measurable.tsum fun x => measurable_one.indicator (NbJoin.measurableSet_vis meas x)
  have hR2 : ∫⁻ κ, R κ ^ 2 ∂μ ≤ ENNReal.ofReal (max C₂ 0) :=
    hmom.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hR2top : ∫⁻ κ, R κ ^ 2 ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR2
  have hRfin : ∀ᵐ κ ∂μ, (RK nbr (δ₀ d) κ : ℕ∞) ≠ ⊤ := by
    filter_upwards [ae_lt_top (hRm.pow_const 2) hR2top] with κ h e
    simp [hR, e] at h
  -- the sum of the second moments
  set I : Site d → ℝ≥0∞ := fun v => ∫⁻ κ, (NbJoin.Vis v).indicator R κ ∂μ with hI
  have hIsum : ∑' v, I v = ∫⁻ κ, R κ ^ 2 ∂μ := by
    simp only [hI]
    rw [← lintegral_tsum fun v =>
      (hRm.indicator (NbJoin.measurableSet_vis meas v)).aemeasurable]
    refine lintegral_congr fun κ => ?_
    rw [sq]
    conv_rhs => arg 2; rw [hRsum]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    by_cases h : κ ∈ NbJoin.Vis v <;> simp [h]
  have hIle : ∑' v, I v ≤ ENNReal.ofReal (max C₂ 0) := hIsum ▸ hR2
  have hItop : ∑' v, I v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hIle
  have hIs : Summable fun v => (I v).toReal := ENNReal.summable_toReal hItop
  have hIt : ∑' v, (I v).toReal ≤ max C₂ 0 := by
    rw [← ENNReal.tsum_toReal_eq fun v => ENNReal.ne_top_of_tsum_ne_top hItop v]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) hIle
  -- the visit probabilities
  have hpRel : ∀ v : Site d, pRel d lam r p v 0 = μ.real (NbJoin.Vis v) := by
    intro v
    refine measureReal_congr ?_
    filter_upwards [hbd] with κ hκ
    exact propext (RetReduce.held_zero_iff_visited hκ v)
  have hPs : Summable fun v : Site d => μ.real (NbJoin.Vis v) := hsum.congr hpRel
  have hPt : ∑' v : Site d, μ.real (NbJoin.Vis v) = Tm d lam r p := by
    rw [hTm]
    exact (tsum_congr hpRel).symm
  have hPI : ∀ v : Site d, μ.real (NbJoin.Vis v) ≤ (I v).toReal := by
    intro v
    refine ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hItop v) ?_
    refine (lintegral_indicator_one (NbJoin.measurableSet_vis meas v)).symm.le.trans
      (lintegral_mono fun κ => ?_)
    by_cases h : κ ∈ NbJoin.Vis v
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      have : (1 : ℕ∞) ≤ RK nbr (δ₀ d) κ :=
        Set.one_le_encard_iff_nonempty.2 ⟨v, h⟩
      simpa [hR] using ENat.toENNReal_le.2 this
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  have hTm0 : 0 ≤ Tm d lam r p ∧ Tm d lam r p ≤ max C₂ 0 := by
    rw [← hPt]
    exact ⟨tsum_nonneg fun _ => measureReal_nonneg, (hPs.tsum_le_tsum hPI hIs).trans hIt⟩
  -- the sum over sites
  set D : ℝ := 2 * d with hD
  have hD0 : 0 < D := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hτ : tauOf d = 1 / D := rfl
  have hτ0 : 0 ≤ tauOf d := by rw [hτ]; positivity
  set c : ℝ := uOf lam * (p * tauOf d) ^ 4 with hc
  have hc0 : 0 ≤ c := mul_nonneg hu.1 (pow_nonneg (mul_nonneg hp.1 hτ0) 4)
  set m : ℝ := (uOf lam ^ 2 + r) * (uOf lam + r) with hm
  have hsite := fun v : Site d => site (C := C₃) fresh unv meas hd hlam hr hp hbd v
    (h₃ d lam p hd hlam ⟨hp0.le, hp8.le⟩ v) (ENNReal.ne_top_of_tsum_ne_top hItop v) hRfin
  set P : Site d → ℝ := fun v => μ.real {κ | SameRet v κ ∧ ¬TwoRet v 0 κ} with hPdef
  have hPsum : Summable P := by
    refine Summable.of_nonneg_of_le (fun v => measureReal_nonneg) (fun v => ?_) hPs
    refine (measureReal_mono (fun κ h => h.1.1) (measure_ne_top _ _)).trans (le_of_eq ?_)
    exact hpRel v
  set K : ℝ := D * (D - 1) * (c * m) with hK
  have hmain : |(∑' v, P v) - K * Tm d lam r p|
      ≤ max C₃ 0 * tauOf d ^ 3 * Tm d lam r p + 4 * c * (2 * D) * max C₂ 0 := by
    have hterm : ∀ v : Site d, |P v - K * μ.real (NbJoin.Vis v)|
        ≤ max C₃ 0 * tauOf d ^ 3 * μ.real (NbJoin.Vis v) + 4 * c * (2 * D) * (I v).toReal := by
      intro v
      have h := hsite v
      rw [card_pairs v] at h
      refine h.trans (add_le_add ?_ le_rfl)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg hτ0 3)) measureReal_nonneg
    have hb : Summable fun v : Site d => max C₃ 0 * tauOf d ^ 3 * μ.real (NbJoin.Vis v)
        + 4 * c * (2 * D) * (I v).toReal := (hPs.mul_left _).add (hIs.mul_left _)
    have habs : Summable fun v : Site d => ‖P v - K * μ.real (NbJoin.Vis v)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => hterm v) hb
    have h := (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum (fun v => hterm v) hb)
    rw [Summable.tsum_sub hPsum (hPs.mul_left _), Summable.tsum_add (hPs.mul_left _)
      (hIs.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left, hPt, Real.norm_eq_abs] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hIt
      (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith))))
  -- the main terms
  have hp1 : p ^ 4 ≤ 1 := pow_le_one₀ hp.1 hp.2
  have hm0 : 0 ≤ m ∧ m ≤ 4 := by
    have h2 : uOf lam ^ 2 ≤ 1 := pow_le_one₀ hu.1 hu.2
    have h3 := sq_nonneg (uOf lam)
    refine ⟨mul_nonneg (by linarith [hr.1]) (by linarith [hr.1, hu.1]), ?_⟩
    refine (mul_le_mul (show uOf lam ^ 2 + r ≤ 2 by linarith [hr.2])
      (show uOf lam + r ≤ 2 by linarith [hr.2, hu.2]) (by linarith [hr.1, hu.1])
      (by norm_num)).trans_eq (by norm_num)
  have hDτ : D * tauOf d = 1 := by rw [hτ]; field_simp
  have hτ3 : 0 ≤ tauOf d ^ 3 := pow_nonneg hτ0 3
  have eK : uOf lam * p ^ 4 * m * tauOf d ^ 2 - K = uOf lam * p ^ 4 * m * tauOf d ^ 3 := by
    rw [hK, hc]
    linear_combination (-(uOf lam * p ^ 4 * m * tauOf d ^ 2)
      * (D * tauOf d + 1 - tauOf d)) * hDτ
  have ec : 4 * c * (2 * D) = 8 * (uOf lam * p ^ 4) * tauOf d ^ 3 := by
    rw [hc]
    linear_combination (8 * uOf lam * p ^ 4 * tauOf d ^ 3) * hDτ
  have hup : 0 ≤ uOf lam * p ^ 4 ∧ uOf lam * p ^ 4 ≤ 1 :=
    ⟨mul_nonneg hu.1 (pow_nonneg hp.1 4),
      (mul_le_mul hu.2 hp1 (pow_nonneg hp.1 4) zero_le_one).trans_eq (one_mul _)⟩
  have h5 : 4 * c * (2 * D) * max C₂ 0 ≤ 8 * tauOf d ^ 3 * max C₂ 0 := by
    rw [ec]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hτ3) (le_max_right _ _)
    linarith [hup.2]
  have h6 : |K * Tm d lam r p - uOf lam * p ^ 4 * m * tauOf d ^ 2 * Tm d lam r p|
      ≤ 4 * tauOf d ^ 3 * max C₂ 0 := by
    rw [abs_sub_comm, ← sub_mul, eK,
      abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hup.1 hm0.1) hτ3) hTm0.1)]
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hτ3) hTm0.2 hTm0.1
      (mul_nonneg (by norm_num) hτ3)
    exact (mul_le_mul hup.2 hm0.2 hm0.1 zero_le_one).trans_eq (one_mul _)
  have h7 : max C₃ 0 * tauOf d ^ 3 * Tm d lam r p ≤ max C₃ 0 * tauOf d ^ 3 * max C₂ 0 :=
    mul_le_mul_of_nonneg_left hTm0.2 (mul_nonneg (le_max_right _ _) hτ3)
  have h8 := abs_sub_le (∑' v, P v) (K * Tm d lam r p)
    (uOf lam * p ^ 4 * m * tauOf d ^ 2 * Tm d lam r p)
  linear_combination h8 + hmain + h7 + h5 + h6

/-- The statement of the piece, from the local estimate. -/
theorem sameRetStmt_of_core (core : SameRetCore) : SameRetStmt :=
  fun con _ _ fin _ meas fresh unv _ => sameRet_of_core core con fin meas fresh unv

theorem SameRetStmt_holds : SameRetStmt :=
  sameRetStmt_of_core sameRetCore_holds

end ArwHighDim.Seeded
