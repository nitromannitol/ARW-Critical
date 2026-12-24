/-
The laws of the data of the release tree: `sOf lam` lies in `(0, 1)`; the coin, the law of the
data of one address, the bits and their products are probabilities; finitely many addresses are
independent.
-/
import HighDimSeeded.Lower.Cuts.Poly
import HighDimSeeded.Proofs.PointBound

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.TreeLaw

open LowerCut PointBound

variable {d n b : ℕ} {lam r p x : ℝ}

/-! ## The coin -/

lemma sOf_mem (hlam : 0 < lam) : sOf lam ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold sOf
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

lemma sOf_mem_Icc (hlam : 0 < lam) : sOf lam ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (sOf_mem hlam)

lemma coin_eq_coin01 (hx : x ∈ Set.Icc (0 : ℝ) 1) : coin x = coin01 x := by
  rw [coin01, min_eq_left hx.2, max_eq_right hx.1]

lemma isProbabilityMeasure_coin (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (coin x) := by
  rw [coin_eq_coin01 hx]
  infer_instance

lemma isProbabilityMeasure_coin_sOf (hlam : 0 < lam) : IsProbabilityMeasure (coin (sOf lam)) :=
  isProbabilityMeasure_coin (sOf_mem_Icc hlam)

lemma coin_real (hx : x ∈ Set.Icc (0 : ℝ) 1) (β : Bool) :
    (coin x).real {β} = if β then x else 1 - x := by
  have h1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
  cases β <;> simp [coin, measureReal_def, hx.1, h1]

lemma coin01_real (hx : x ∈ Set.Icc (0 : ℝ) 1) (β : Bool) :
    (coin01 x).real {β} = if β then x else 1 - x := by
  rw [← coin_eq_coin01 hx, coin_real hx]

lemma unif_real (e : Fin d × Bool) : (unif d).real {e} = tauOf d := by
  rw [measureReal_def, unif_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast, tauOf]
  push_cast
  rw [one_div]

/-! ## The laws of one address, and the products -/

/-- The data at one address when the directions are kept apart: the new bit and the two
retentions. -/
noncomputable abbrev nodeLaw (lam p : ℝ) : Measure NodeDatum :=
  (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => coin01 p)

/-- The data at one address with its directions: the factor of `treeLaw`. -/
noncomputable abbrev addrLaw (d : ℕ) (lam p : ℝ) : Measure (TreeDatum d) :=
  (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => (unif d).prod (coin01 p))

lemma treeLaw_eq : treeLaw d lam p = Measure.infinitePi fun _ => addrLaw d lam p := rfl

lemma isProbabilityMeasure_nodeLaw (hlam : 0 < lam) : IsProbabilityMeasure (nodeLaw lam p) := by
  have := isProbabilityMeasure_coin_sOf hlam
  unfold nodeLaw
  infer_instance

instance isProbabilityMeasure_bitLaw : IsProbabilityMeasure (bitLaw d n r) := by
  unfold bitLaw
  infer_instance

/-- The initial bits together with the data of the addresses of length at most `b`. -/
lemma isProbabilityMeasure_bits_nodes (hlam : 0 < lam) :
    IsProbabilityMeasure
      ((bitLaw d n r).prod (Measure.pi fun _ : LowerCut.Node b => nodeLaw lam p)) := by
  have := isProbabilityMeasure_nodeLaw (p := p) hlam
  infer_instance

lemma isProbabilityMeasure_addrLaw (hd : 0 < d) (hlam : 0 < lam) :
    IsProbabilityMeasure (addrLaw d lam p) := by
  have := isProbabilityMeasure_coin_sOf hlam
  have := unif_prob hd
  unfold addrLaw
  infer_instance

lemma isProbabilityMeasure_treeLaw (hd : 0 < d) (hlam : 0 < lam) :
    IsProbabilityMeasure (treeLaw d lam p) := by
  have := isProbabilityMeasure_addrLaw (p := p) hd hlam
  rw [treeLaw_eq]
  infer_instance

/-! ## Finitely many addresses -/

/-- Finitely many coordinates of a finite product of one law are independent. -/
lemma pi_real_forall {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Finset ι) (A : ι → Set α) :
    (Measure.pi fun _ : ι => μ).real {z | ∀ k ∈ s, z k ∈ A k} = ∏ k ∈ s, μ.real (A k) := by
  classical
  have e : {z : ι → α | ∀ k ∈ s, z k ∈ A k}
      = Set.univ.pi fun k => if k ∈ s then A k else Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine forall_congr' fun k => ?_
    by_cases hk : k ∈ s <;> simp [hk]
  have h (k : ι) : (μ (if k ∈ s then A k else Set.univ)).toReal
      = if k ∈ s then μ.real (A k) else 1 := by
    split_ifs <;> simp [measureReal_def]
  rw [e, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [h]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- The initial bits and finitely many addresses are independent. -/
lemma bits_nodes_real (hlam : 0 < lam) (S : Set (Torus d n → Bool)) (s : Finset (LowerCut.Node b))
    (A : LowerCut.Node b → Set NodeDatum) :
    ((bitLaw d n r).prod (Measure.pi fun _ : LowerCut.Node b => nodeLaw lam p)).real
        {z | z.1 ∈ S ∧ ∀ k ∈ s, z.2 k ∈ A k}
      = (bitLaw d n r).real S * ∏ k ∈ s, (nodeLaw lam p).real (A k) := by
  have := isProbabilityMeasure_nodeLaw (p := p) hlam
  have e : {z : (Torus d n → Bool) × (LowerCut.Node b → NodeDatum) | z.1 ∈ S ∧ ∀ k ∈ s, z.2 k ∈ A k}
      = S ×ˢ {z | ∀ k ∈ s, z k ∈ A k} := rfl
  rw [e, measureReal_prod_prod, pi_real_forall]

/-- `bits_nodes_real` for three distinct addresses. -/
lemma bits_three_real (hlam : 0 < lam) (S : Set (Torus d n → Bool)) {n₀ n₁ n₂ : LowerCut.Node b}
    (h01 : n₀ ≠ n₁) (h02 : n₀ ≠ n₂) (h12 : n₁ ≠ n₂) (A B C : Set NodeDatum) :
    ((bitLaw d n r).prod (Measure.pi fun _ : LowerCut.Node b => nodeLaw lam p)).real
        {z | z.1 ∈ S ∧ z.2 n₀ ∈ A ∧ z.2 n₁ ∈ B ∧ z.2 n₂ ∈ C}
      = (bitLaw d n r).real S * ((nodeLaw lam p).real A * (nodeLaw lam p).real B
          * (nodeLaw lam p).real C) := by
  classical
  set f : LowerCut.Node b → Set NodeDatum := fun k => if k = n₀ then A else if k = n₁ then B else C
    with hf
  have f0 : f n₀ = A := by simp [hf]
  have f1 : f n₁ = B := by simp [hf, h01.symm]
  have f2 : f n₂ = C := by simp [hf, h02.symm, h12.symm]
  have e : {z : (Torus d n → Bool) × (LowerCut.Node b → NodeDatum) |
        z.1 ∈ S ∧ z.2 n₀ ∈ A ∧ z.2 n₁ ∈ B ∧ z.2 n₂ ∈ C}
      = {z | z.1 ∈ S ∧ ∀ k ∈ ({n₀, n₁, n₂} : Finset (LowerCut.Node b)), z.2 k ∈ f k} := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      f0, f1, f2]
  rw [e, bits_nodes_real hlam, Finset.prod_insert (by simp [h01, h02]), Finset.prod_pair h12,
    f0, f1, f2, mul_assoc ((nodeLaw lam p).real A)]

/-- Finitely many addresses of the infinite tree are independent. -/
lemma treeLaw_real_forall (hd : 0 < d) (hlam : 0 < lam) (s : Finset (List (Fin 2)))
    (A : List (Fin 2) → Set (TreeDatum d)) :
    (treeLaw d lam p).real {t | ∀ u ∈ s, t u ∈ A u} = ∏ u ∈ s, (addrLaw d lam p).real (A u) := by
  have := isProbabilityMeasure_addrLaw (p := p) hd hlam
  have e : {t : List (Fin 2) → TreeDatum d | ∀ u ∈ s, t u ∈ A u} = Set.pi ↑s A := rfl
  rw [e, measureReal_def, treeLaw_eq,
    Measure.infinitePi_pi _ fun u _ => MeasurableSet.of_discrete, ENNReal.toReal_prod]
  rfl

/-- The directions of distinct edges of the tree are independent and uniform. -/
lemma treeLaw_dirs {ι : Type*} [Fintype ι] (hd : 0 < d) (hlam : 0 < lam)
    (ed : ι → List (Fin 2) × Fin 2) (hed : Function.Injective ed) (f : ι → Fin d × Bool) :
    (treeLaw d lam p).real {t | ∀ j, ((t (ed j).1).2 (ed j).2).1 = f j}
      = tauOf d ^ Fintype.card ι := by
  classical
  have := isProbabilityMeasure_coin_sOf hlam
  have := unif_prob hd
  set c : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)⁻¹ with hc
  let S : List (Fin 2) → Fin 2 → Set ((Fin d × Bool) × Bool) :=
    fun u i => {q | ∀ j, ed j = (u, i) → q.1 = f j}
  let T : List (Fin 2) → Set (TreeDatum d) := fun u => Set.univ ×ˢ Set.pi Set.univ (S u)
  set A := Finset.univ.image fun j => (ed j).1 with hA
  have hset : {t : List (Fin 2) → TreeDatum d | ∀ j, ((t (ed j).1).2 (ed j).2).1 = f j}
      = {t | ∀ u ∈ A, t u ∈ T u} := by
    ext t
    simp only [T, S, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_univ_pi]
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
      rw [this, Measure.prod_prod, unif_singleton, measure_univ, mul_one]
    · have : S u i = Set.univ := by
        ext q
        simp only [S, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro j hj
        exact (h (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)).elim
      rw [this, measure_univ]
  have hT : ∀ u, addrLaw d lam p (T u)
      = ∏ i : Fin 2, if (u, i) ∈ Finset.univ.image ed then c else 1 := by
    intro u
    simp only [T, addrLaw, Measure.prod_prod, Measure.pi_pi, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun i _ => hS u i
  have key : ∏ u ∈ A, addrLaw d lam p (T u) = c ^ Fintype.card ι := by
    simp only [hT]
    refine (Finset.prod_product (s := A) (t := Finset.univ)
      (f := fun q => if q ∈ Finset.univ.image ed then c else 1)).symm.trans ?_
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2, Finset.prod_const,
      Finset.card_image_of_injective _ hed, Finset.card_univ]
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    simp [hA]
  rw [hset, treeLaw_real_forall hd hlam]
  simp only [measureReal_def]
  rw [← ENNReal.toReal_prod, key, ENNReal.toReal_pow, hc, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, tauOf]
  push_cast
  rw [one_div]

end ArwHighDim.Seeded.Lower.TreeLaw
