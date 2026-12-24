/-
The probability that a path of proposals from `v` reaches `w` and that other proposal edges lead
back to `v` is at most a constant times a sum of products of two walk probabilities.

For a fixed path and a fixed list of edges the directions used are distinct independent uniform
steps; the number of choices of the path and of the edges depends on the depth only.
-/
import HighDimSeeded.Lower.Cuts.AdjPath
import HighDimSeeded.Lower.Proofs.Shared.WalkPow

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace PathProb

variable {d n : ℕ}

export ArwHighDim.Seeded.Lower.LowerCut (walk_pow walk_nonneg)

private noncomputable abbrev unif (d : ℕ) : Measure (Fin d × Bool) :=
  ((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e

private lemma unif_prob (hd : 0 < d) : IsProbabilityMeasure (unif d) := by
  constructor
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [mul_comm d 2]
  refine ENNReal.inv_mul_cancel ?_ (ENNReal.natCast_ne_top _)
  exact_mod_cast (by omega : 2 * d ≠ 0)

private lemma coin_prob {lam : ℝ} (hlam : 0 < lam) : IsProbabilityMeasure (coin (sOf lam)) := by
  have h0 : 0 ≤ sOf lam := by unfold sOf; positivity
  have h1 : sOf lam ≤ 1 := by
    unfold sOf
    rw [div_le_one (by positivity)]
    linarith
  have : coin (sOf lam) = coin01 (sOf lam) := by
    unfold coin01
    rw [min_eq_left h1, max_eq_right h0]
  rw [this]
  infer_instance

private lemma tree_prob {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    IsProbabilityMeasure (treeLaw d lam p) := by
  have := coin_prob hlam
  have := unif_prob hd
  unfold treeLaw
  infer_instance

/-- The directions of distinct edges are independent and uniform. -/
private lemma cylinder {ι : Type} [Fintype ι] {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (ed : ι → List (Fin 2) × Fin 2) (hed : Function.Injective ed) (f : ι → Fin d × Bool) :
    (treeLaw d lam p).real {t | ∀ j, ((t (ed j).1).2 (ed j).2).1 = f j}
      = (1 / (2 * d : ℝ)) ^ Fintype.card ι := by
  classical
  have := coin_prob hlam
  have := unif_prob hd
  set c : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)⁻¹ with hc
  have sing : ∀ x : Fin d × Bool, unif d {x} = c := by
    intro x
    simp [unif, hc, Set.indicator_apply]
  let S : List (Fin 2) → Fin 2 → Set ((Fin d × Bool) × Bool) :=
    fun u i => {q | ∀ j, ed j = (u, i) → q.1 = f j}
  let T : List (Fin 2) → Set (TreeDatum d) := fun u => Set.univ ×ˢ Set.pi Set.univ (S u)
  set A := Finset.univ.image fun j => (ed j).1 with hA
  have hset : {t : List (Fin 2) → TreeDatum d | ∀ j, ((t (ed j).1).2 (ed j).2).1 = f j}
      = Set.pi ↑A T := by
    ext t
    simp only [Set.mem_pi, T, S, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq,
      true_implies]
    constructor
    · intro h u _ i j hj
      have := h j
      rw [hj] at this
      exact this
    · intro h j
      exact h (ed j).1 (by simp [hA]) (ed j).2 j rfl
  have hS : ∀ u i, (unif d).prod (coin01 p) (S u i)
      = if (u, i) ∈ Finset.univ.image ed then c else 1 := by
    intro u i
    split_ifs with h
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      have : S u i = {f j} ×ˢ Set.univ := by
        ext q
        simp only [S, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
          and_true]
        constructor
        · intro hq
          exact hq j hj
        · intro hq j' hj'
          rw [hq, hed (hj.trans hj'.symm)]
      rw [this, Measure.prod_prod, sing, measure_univ, mul_one]
    · have : S u i = Set.univ := by
        ext q
        simp only [S, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro j hj
        exact (h (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)).elim
      rw [this, measure_univ]
  have key : treeLaw d lam p (Set.pi ↑A T) = c ^ Fintype.card ι := by
    rw [show treeLaw d lam p = Measure.infinitePi (fun _ : List (Fin 2) =>
      (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => (unif d).prod (coin01 p))) from rfl,
      Measure.infinitePi_pi _ fun u _ => MeasurableSet.of_discrete]
    have hT : ∀ u, (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => (unif d).prod (coin01 p))
        (T u) = ∏ i : Fin 2, if (u, i) ∈ Finset.univ.image ed then c else 1 := by
      intro u
      simp only [T, Measure.prod_prod, Measure.pi_pi, measure_univ, one_mul]
      exact Finset.prod_congr rfl fun i _ => hS u i
    simp only [hT]
    refine (Finset.prod_product (s := A) (t := Finset.univ)
      (f := fun q => if q ∈ Finset.univ.image ed then c else 1)).symm.trans ?_
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2, Finset.prod_const,
      Finset.card_image_of_injective _ hed, Finset.card_univ]
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    simp [hA]
  rw [measureReal_def, hset, key, hc]
  simp

lemma propSite_eq (t : List (Fin 2) → TreeDatum d) (v : Torus d n) (x : List (Fin 2)) :
    propSite t v x = (List.ofFn fun j : Fin x.length =>
      ((t (x.take j)).2 (x[(j : ℕ)])).1).foldl tstep v := by
  have gen : ∀ (x pre : List (Fin 2)) (y : Torus d n),
      x.foldl (fun (q : Torus d n × List (Fin 2)) i =>
          (tstep q.1 ((t q.2).2 i).1, q.2 ++ [i])) (y, pre)
        = ((List.ofFn fun j : Fin x.length =>
            ((t (pre ++ x.take j)).2 (x[(j : ℕ)])).1).foldl tstep y, pre ++ x) := by
    intro x
    induction x with
    | nil => simp
    | cons i x ih =>
      intro pre y
      rw [List.foldl_cons, ih]
      simp [List.ofFn_succ]
  unfold propSite
  rw [gen]
  simp

/-- The directions of distinct edges, as a union over the walks: one path and one list of
edges. -/
lemma witness_le {d n : ℕ} {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (v w : Torus d n)
    (x : List (Fin 2)) (es : List (List (Fin 2) × Fin 2)) (hn : es.Nodup)
    (ho : ∀ e ∈ es, ¬(e.1 ++ [e.2]) <+: x) :
    (treeLaw d lam p).real {t | propSite t v x = w ∧
        es.foldl (fun y e => tstep y ((t e.1).2 e.2).1) w = v}
      ≤ (walkT d n ^ x.length) v w * (walkT d n ^ es.length) w v := by
  classical
  have := tree_prob (p := p) hd hlam
  let ed : Fin x.length ⊕ Fin es.length → List (Fin 2) × Fin 2 :=
    Sum.elim (fun j => (x.take j, x[(j : ℕ)])) (fun k => es[(k : ℕ)])
  have off : ∀ (j : Fin x.length) (k : Fin es.length), es[(k : ℕ)] ≠ (x.take j, x[(j : ℕ)]) := by
    intro j k h
    apply ho _ (List.getElem_mem k.2)
    rw [h]
    dsimp only
    rw [← List.take_succ_eq_append_getElem j.2]
    exact List.take_prefix _ _
  have hed : Function.Injective ed := by
    rintro (j | k) (j' | k') h
    · have h1 := congrArg (fun e => e.1.length) h
      simp only [ed, Sum.elim_inl, List.length_take] at h1
      have := j.2
      have := j'.2
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact (off j k' h.symm).elim
    · exact (off j' k h).elim
    · exact congrArg Sum.inr (Fin.ext (hn.getElem_inj_iff.1 h))
  set Gv := Finset.univ.filter fun g : Fin x.length → Fin d × Bool =>
    (List.ofFn g).foldl tstep v = w with hGv
  set Gw := Finset.univ.filter fun g : Fin es.length → Fin d × Bool =>
    (List.ofFn g).foldl tstep w = v with hGw
  have cov : {t : List (Fin 2) → TreeDatum d | propSite t v x = w ∧
        es.foldl (fun y e => tstep y ((t e.1).2 e.2).1) w = v}
      ⊆ ⋃ g ∈ Gv, ⋃ h ∈ Gw, {t | ∀ j, ((t (ed j).1).2 (ed j).2).1 = Sum.elim g h j} := by
    rintro t ⟨hp, hf⟩
    refine Set.mem_iUnion₂.2 ⟨fun j => ((t (x.take j)).2 (x[(j : ℕ)])).1, ?_,
      Set.mem_iUnion₂.2 ⟨fun k => ((t (es[(k : ℕ)]).1).2 (es[(k : ℕ)]).2).1, ?_, ?_⟩⟩
    · rw [hGv, Finset.mem_filter, ← propSite_eq]
      exact ⟨Finset.mem_univ _, hp⟩
    · rw [hGw, Finset.mem_filter,
        List.ofFn_getElem_eq_map es (fun e => ((t e.1).2 e.2).1), List.foldl_map]
      exact ⟨Finset.mem_univ _, hf⟩
    · rintro (j | k) <;> rfl
  refine (measureReal_mono cov (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun g _ => measureReal_biUnion_finset_le _ _).trans ?_
  simp only [cylinder hd hlam ed hed, Fintype.card_sum, Fintype.card_fin, Finset.sum_const,
    nsmul_eq_mul]
  rw [walk_pow, walk_pow, Finset.sum_boole, Finset.sum_boole, ← hGv, ← hGw, pow_add]
  exact le_of_eq (by ring)

/-- The lists of length at most `k`. -/
def short : ℕ → Finset (List (Fin 2))
  | 0 => {[]}
  | k + 1 => insert [] ((short k).biUnion fun l => {0 :: l, 1 :: l})

lemma mem_short : ∀ (k : ℕ) (l : List (Fin 2)), l.length ≤ k → l ∈ short k := by
  intro k
  induction k with
  | zero =>
    intro l hl
    simp [short, List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)]
  | succ k ih =>
    intro l hl
    cases l with
    | nil => simp [short]
    | cons i l =>
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨l, ih l (by simpa using hl), ?_⟩)
      fin_cases i <;> simp

private lemma card_short (k : ℕ) : (short k).card + 1 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp [short]
  | succ k ih =>
    have h1 : (short (k + 1)).card ≤ (short k).card * 2 + 1 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact Finset.card_biUnion_le_card_mul _ _ 2 fun _ _ => Finset.card_le_two
    rw [pow_succ]
    omega

end PathProb

open PathProb in
theorem PathProbStmt_holds : PathProbStmt := by
  intro b
  classical
  set Ed : Finset (List (Fin 2) × Fin 2) := short (b - 1) ×ˢ Finset.univ with hEd
  set Y : Finset (List (List (Fin 2) × Fin 2)) :=
    (List.finite_length_le ↥Ed Ed.card).toFinset.image (List.map Subtype.val) with hY
  refine ⟨((short b ×ˢ Y).card : ℝ), Nat.cast_nonneg _, ?_⟩
  intro d n lam p hd hlam _ v w hwv
  have := tree_prob (p := p) hd hlam
  set N := 2 ^ (b + 1) with hN
  set P := ∑ ℓ ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
    (walkT d n ^ ℓ) v w * (walkT d n ^ m) w v with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (walk_nonneg _ _ _) (walk_nonneg _ _ _)
  let E : List (Fin 2) × List (List (Fin 2) × Fin 2) → Set (List (Fin 2) → TreeDatum d) :=
    fun c => {t | c.2.Nodup ∧ (∀ e ∈ c.2, e.1.length < b ∧ ¬(e.1 ++ [e.2]) <+: c.1) ∧
      c.1.length ≤ b ∧ propSite t v c.1 = w ∧
      c.2.foldl (fun y e => tstep y ((t e.1).2 e.2).1) w = v}
  have inEd : ∀ es : List (List (Fin 2) × Fin 2), (∀ e ∈ es, e.1.length < b) →
      ∀ e ∈ es, e ∈ Ed := by
    intro es h e he
    have := h e he
    exact Finset.mem_product.2 ⟨mem_short _ _ (by omega), Finset.mem_univ _⟩
  have len : ∀ es : List (List (Fin 2) × Fin 2), es.Nodup → (∀ e ∈ es, e ∈ Ed) →
      es.length ≤ Ed.card := by
    intro es hn h
    rw [← List.toFinset_card_of_nodup hn]
    exact Finset.card_le_card fun e he => h e (List.mem_toFinset.1 he)
  have sub : {t | TwoPaths t v w b} ⊆ ⋃ c ∈ short b ×ˢ Y, E c := by
    rintro t ⟨x, hx, hp, es, hn, ho, hf⟩
    have hm := inEd es fun e he => (ho e he).1
    refine Set.mem_iUnion₂.2 ⟨(x, es), Finset.mem_product.2 ⟨mem_short _ _ hx, ?_⟩,
      hn, ho, hx, hp, hf⟩
    refine Finset.mem_image.2 ⟨es.attachWith (· ∈ Ed) hm, ?_, List.attachWith_map_subtype_val _⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, List.length_attachWith]
    exact len es hn hm
  have each : ∀ c ∈ short b ×ˢ Y, (treeLaw d lam p).real (E c) ≤ P := by
    rintro ⟨x, es⟩ _
    rcases (E (x, es)).eq_empty_or_nonempty with h | ⟨t₀, hn, ho, hx, hp₀, hf₀⟩
    · rw [h, measureReal_empty]
      exact hP0
    dsimp only at hn ho hx hp₀ hf₀
    have hx0 : 1 ≤ x.length := by
      rcases x with _ | ⟨i, x⟩
      · exact (hwv hp₀.symm).elim
      · simp
    have hes0 : 1 ≤ es.length := by
      rcases es with _ | ⟨e, es⟩
      · exact (hwv hf₀).elim
      · simp
    have hb1 : 1 ≤ b := hx0.trans hx
    have hxN : x.length ≤ N := hx.trans (by
      have := Nat.lt_two_pow_self (n := b + 1)
      omega)
    have hesN : es.length ≤ N := by
      refine (len es hn (inEd es fun e he => (ho e he).1)).trans ?_
      have h1 := card_short (b - 1)
      rw [show b - 1 + 1 = b by omega] at h1
      rw [hEd, Finset.card_product, Finset.card_univ, Fintype.card_fin, hN, pow_succ]
      omega
    have bound : (treeLaw d lam p).real (E (x, es))
        ≤ (walkT d n ^ x.length) v w * (walkT d n ^ es.length) w v :=
      (measureReal_mono (s₂ := {t | propSite t v x = w ∧
          es.foldl (fun y e => tstep y ((t e.1).2 e.2).1) w = v})
        (fun t h => ⟨h.2.2.2.1, h.2.2.2.2⟩) (measure_ne_top _ _)).trans
        (witness_le hd hlam v w x es hn fun e he => (ho e he).2)
    refine bound.trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun ℓ _ => Finset.sum_nonneg fun m _ =>
      mul_nonneg (walk_nonneg v w ℓ) (walk_nonneg w v m))
      (Finset.mem_Icc.2 ⟨hx0, hxN⟩))
    exact Finset.single_le_sum (f := fun m => (walkT d n ^ x.length) v w * (walkT d n ^ m) w v)
      (fun m _ => mul_nonneg (walk_nonneg _ _ _) (walk_nonneg _ _ _))
      (Finset.mem_Icc.2 ⟨hes0, hesN⟩)
  refine (measureReal_mono sub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum each).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]

end ArwHighDim.Seeded.Lower.LowerCut
