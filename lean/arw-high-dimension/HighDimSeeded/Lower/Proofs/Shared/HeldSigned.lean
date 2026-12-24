/-
`HeldReadStmt` (o.323-331) as an equation of signed integrals. `relSeen` is what the release
returns at the depths `≤ b₀`, `treeBits` the law of the bits and of the data of the tree.

For bounded `Φ`, `integral_relSeen` reads the expectation of `Φ (bits, relSeen)` on the tree.
`G1_eq_read` writes `G1` as a function of `relSeen`, and `measurable_G1` follows.
-/
import HighDimSeeded.Lower.Pieces3
import HighDimSeeded.Lower.Proofs.Shared.ReleaseFib
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-! ## What the release returns -/

section
variable {d n b₀ : ℕ}

/-- The states and pending sites of the depths `≤ b₀`. -/
abbrev LevelSeen (d n b₀ : ℕ) := Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)

/-- The states and the pending sites of the depths `≤ b₀` of the release at `j` with `H` held and
`E` hit. -/
noncomputable def relSeen (b₀ : ℕ) (κ : KEnvV (Torus d n) d) (H E : Finset (Torus d n))
    (j : Torus d n) : LevelSeen d n b₀ :=
  fun k => ((relE κ H j E k).1.1, (relE κ H j E k).2)

/-- A function of the bits and of `relSeen` is measurable. -/
lemma measurable_relSeen {γ : Type*} [MeasurableSpace γ] (b₀ : ℕ) (H E : Finset (Torus d n))
    (j : Torus d n) (Ξ : (Torus d n → Bool) → LevelSeen d n b₀ → γ) :
    Measurable fun κ : KEnvV (Torus d n) d => Ξ κ.1.1 (relSeen b₀ κ H E j) := by
  let f : KEnvV (Torus d n) d → (Torus d n → Bool) × LevelSeen d n b₀ :=
    fun κ => (κ.1.1, relSeen b₀ κ H E j)
  have hf : ∀ c, MeasurableSet {κ | f κ = c} := by
    rintro ⟨a, w⟩
    have ha : MeasurableSet {κ : KEnvV (Torus d n) d | κ.1.1 = a} :=
      (measurable_fst.comp measurable_fst) (measurableSet_singleton a)
    have hk : ∀ k : Fin (b₀ + 1), MeasurableSet {κ : KEnvV (Torus d n) d |
        ((levelW tstep κ ↑H j (hitState E a, fun _ => 0) k).1.1,
          (levelW tstep κ ↑H j (hitState E a, fun _ => 0) k).2) = w k} := by
      intro k
      have e : {κ : KEnvV (Torus d n) d |
          ((levelW tstep κ ↑H j (hitState E a, fun _ => 0) k).1.1,
            (levelW tstep κ ↑H j (hitState E a, fun _ => 0) k).2) = w k}
          = ⋃ (c : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n))
              (_ : (c.1.1, c.2) = w k),
              {κ | levelW tstep κ ↑H j (hitState E a, fun _ => 0) k = c} := by
        ext κ
        simp
      rw [e]
      exact .iUnion fun c => .iUnion fun _ => measurableSet_levelW tstep _ _ _ _ c
    have e : {κ | f κ = (a, w)} = {κ : KEnvV (Torus d n) d | κ.1.1 = a} ∩
        ⋂ k : Fin (b₀ + 1), {κ |
          ((levelW tstep κ ↑H j (hitState E a, fun _ => 0) k).1.1,
            (levelW tstep κ ↑H j (hitState E a, fun _ => 0) k).2) = w k} := by
      ext κ
      simp only [f, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_inter_iff, Set.mem_iInter]
      refine and_congr_right fun h => ?_
      rw [funext_iff]
      refine forall_congr' fun k => ?_
      unfold relSeen relE
      rw [h]
    rw [e]
    exact ha.inter (.iInter hk)
  intro s _
  have e : (fun κ => Ξ κ.1.1 (relSeen b₀ κ H E j)) ⁻¹' s
      = ⋃ (c : (Torus d n → Bool) × LevelSeen d n b₀) (_ : Ξ c.1 c.2 ∈ s), {κ | f κ = c} := by
    ext κ
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, f]
    exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨c, h, rfl⟩; exact h⟩
  rw [e]
  exact .iUnion fun c => .iUnion fun _ => hf c

lemma measurableSet_relSeen (b₀ : ℕ) (H E : Finset (Torus d n)) (j : Torus d n)
    (Q : (Torus d n → Bool) → LevelSeen d n b₀ → Prop) :
    MeasurableSet {κ : KEnvV (Torus d n) d | Q κ.1.1 (relSeen b₀ κ H E j)} :=
  (measurable_relSeen b₀ H E j Q).setOf

/-! ## `G1` -/

/-- The value of `G1` when `j` is hit, as a function of what the release returns. -/
noncomputable def G1Read (r : ℝ) (F C E : Finset (Torus d n)) (w : LevelSeen d n b₀) : ℝ :=
  (∏ i ∈ F, if i ∈ E ∨ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧ i ∈ (w k).2 then 1 else 0) *
    ∏ x ∈ C, ((if occW (w (Fin.last b₀)).1 x then 1 else 0) - r)

open scoped Classical in
lemma G1_eq_read (r : ℝ) (H F C : Finset (Torus d n)) (j : Torus d n) (E : Finset (Torus d n))
    (κ : KEnvV (Torus d n) d) :
    G1 r b₀ H F C j E κ = if j ∈ E then G1Read r F C E (relSeen b₀ κ H E j) else 0 := by
  unfold G1
  by_cases hj : j ∈ E
  · rw [ite_eq_left hj, ite_eq_left hj]
    unfold G1Read
    refine congrArg₂ (· * ·) ?_ rfl
    refine Finset.prod_congr rfl fun i _ => ?_
    refine ite_congr (propext (or_congr_right ?_)) (fun _ => rfl) (fun _ => rfl)
    constructor
    · rintro ⟨k, hk, h⟩
      exact ⟨⟨k, by omega⟩, hk, h⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨k.val, hk, h⟩
  · rw [ite_eq_right hj, ite_eq_right hj]

lemma abs_G1Read_le {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (F C E : Finset (Torus d n))
    (w : LevelSeen d n b₀) : |G1Read r F C E w| ≤ 1 := by
  have key : ∀ (s : Finset (Torus d n)) (f : Torus d n → ℝ), (∀ i ∈ s, |f i| ≤ 1) →
      |∏ i ∈ s, f i| ≤ 1 := fun s f h => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) h
  unfold G1Read
  rw [abs_mul]
  refine (mul_le_mul (key _ _ fun i _ => ?_) (key _ _ fun x _ => ?_) (abs_nonneg _)
    zero_le_one).trans_eq (mul_one 1)
  · split <;> simp
  · obtain ⟨h0, h1⟩ := hr
    rw [abs_le]
    split <;> constructor <;> linarith

lemma measurable_G1 (r : ℝ) (b₀ : ℕ) (H F C : Finset (Torus d n)) (j : Torus d n)
    (E : Finset (Torus d n)) : Measurable (G1 (d := d) r b₀ H F C j E) := by
  classical
  have e : G1 r b₀ H F C j E = fun κ =>
      if j ∈ E then G1Read r F C E (relSeen b₀ κ H E j) else 0 :=
    funext fun κ => G1_eq_read r H F C j E κ
  rw [e]
  exact measurable_relSeen b₀ H E j fun _ w => if j ∈ E then G1Read r F C E w else 0

end

/-! ## The signed form of `HeldReadStmt` -/

/-- The law of the initial bits and of the data of the addresses. -/
noncomputable def treeBits (d n b : ℕ) (lam r p : ℝ) :
    Measure ((Torus d n → Bool) × (Node b → NodeDatum)) :=
  (bitLaw d n r).prod (Measure.pi fun _ : Node b =>
    (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => coin01 p))

lemma isProbabilityMeasure_treeBits (d n b : ℕ) {lam : ℝ} (r p : ℝ) (hlam : 0 < lam) :
    IsProbabilityMeasure (treeBits d n b lam r p) := by
  have := TreeLaw.isProbabilityMeasure_coin_sOf hlam
  unfold treeBits bitLaw
  infer_instance

/-- `HeldReadStmt` for a bounded signed function. -/
theorem integral_relSeen (held : HeldReadStmt) (b₀ : ℕ) {d n : ℕ} {lam r p : ℝ} (hd : 0 < d)
    (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    {H E : Finset (Torus d n)} {j : Torus d n} (hj : j ∉ H) (hjE : j ∈ E) (hE : E ⊆ insert j H)
    (Φ : (Torus d n → Bool) → LevelSeen d n b₀ → ℝ) (hΦ : ∀ a w, |Φ a w| ≤ 1) :
    ∫ κ, Φ κ.1.1 (relSeen b₀ κ H E j) ∂lawT d n lam r p
      = (∑ σ : Steps d (b₀ + 1), ∫ z,
          Φ z.1 (runSeen (addrSite tstep σ j) H (extD z.2) (hitV E z.1) b₀)
          ∂treeBits d n (b₀ + 1) lam r p) / (Fintype.card (Steps d (b₀ + 1)) : ℝ) := by
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold sOf
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have := TreeLaw.isProbabilityMeasure_coin hs
  have := TreeLaw.isProbabilityMeasure_coin hr
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (lawT d n lam r p) := by
    unfold lawT lawKV
    infer_instance
  have : IsProbabilityMeasure (bitLaw d n r) := by
    unfold bitLaw
    infer_instance
  have : NeZero d := ⟨hd.ne'⟩
  have hprod : ∀ σ : Steps d (b₀ + 1), ∫ z,
        Φ z.1 (runSeen (addrSite tstep σ j) H (extD z.2) (hitV E z.1) b₀)
        ∂treeBits d n (b₀ + 1) lam r p
      = ∫ a, ∫ D, Φ a (runSeen (addrSite tstep σ j) H (extD D) (hitV E a) b₀)
          ∂(Measure.pi fun _ : Node (b₀ + 1) =>
              (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => coin01 p))
          ∂bitLaw d n r := fun σ => by
    unfold treeBits
    exact integral_prod _ .of_finite
  simp only [hprod]
  set μ : Measure (Node (b₀ + 1) → NodeDatum) := Measure.pi fun _ : Node (b₀ + 1) =>
    (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => coin01 p) with hμ
  set N : ℕ := Fintype.card (Steps d (b₀ + 1)) with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have h0 : ∀ a w, 0 ≤ Φ a w + 1 := fun a w => by linarith [(abs_le.1 (hΦ a w)).1]
  let R : Steps d (b₀ + 1) → (Torus d n → Bool) → (Node (b₀ + 1) → NodeDatum) → ℝ :=
    fun σ a D => Φ a (runSeen (addrSite tstep σ j) H (extD D) (hitV E a) b₀)
  have key := held b₀ d n lam r p hd hlam hr hp H E j hj hjE hE
    (fun a w => ENNReal.ofReal (Φ a w + 1))
  have hin : ∀ σ, ∫⁻ a, ∫⁻ D, ENNReal.ofReal (R σ a D + 1) ∂μ ∂bitLaw d n r
      = ENNReal.ofReal ((∫ a, ∫ D, R σ a D ∂μ ∂bitLaw d n r) + 1) := by
    intro σ
    have e1 : ∀ a, ∫⁻ D, ENNReal.ofReal (R σ a D + 1) ∂μ
        = ENNReal.ofReal ((∫ D, R σ a D ∂μ) + 1) := fun a => by
      rw [← ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ fun D => h0 _ _),
        integral_add .of_finite .of_finite, integral_const, probReal_univ, one_smul]
    have e2 : ∀ a, 0 ≤ (∫ D, R σ a D ∂μ) + 1 := fun a => by
      have : 0 ≤ ∫ D, (R σ a D + 1) ∂μ := integral_nonneg fun D => h0 _ _
      rwa [integral_add .of_finite .of_finite, integral_const, probReal_univ, one_smul] at this
    simp only [e1]
    rw [← ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ e2),
      integral_add .of_finite .of_finite, integral_const, probReal_univ, one_smul]
  have hpos : ∀ σ, 0 ≤ (∫ a, ∫ D, R σ a D ∂μ ∂bitLaw d n r) + 1 := fun σ => by
    have : -1 ≤ ∫ a, ∫ D, R σ a D ∂μ ∂bitLaw d n r := by
      have h := norm_integral_le_of_norm_le_const (μ := bitLaw d n r) (C := 1)
        (f := fun a => ∫ D, R σ a D ∂μ) (ae_of_all _ fun a => by
          have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (f := fun D => R σ a D)
            (ae_of_all _ fun D => by rw [Real.norm_eq_abs]; exact hΦ _ _)
          rwa [probReal_univ, mul_one] at h)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
      exact (abs_le.1 h).1
    linarith
  have hm : Measurable fun κ : KEnvV (Torus d n) d => Φ κ.1.1 (relSeen b₀ κ H E j) :=
    measurable_relSeen b₀ H E j Φ
  have hi : Integrable (fun κ => Φ κ.1.1 (relSeen b₀ κ H E j)) (lawT d n lam r p) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun κ => by rw [Real.norm_eq_abs]; exact hΦ _ _)
  have hL : ∫⁻ κ, ENNReal.ofReal (Φ κ.1.1 (relSeen b₀ κ H E j) + 1) ∂lawT d n lam r p
      = ENNReal.ofReal ((∫ κ, Φ κ.1.1 (relSeen b₀ κ H E j) ∂lawT d n lam r p) + 1) := by
    have h := ofReal_integral_eq_lintegral_ofReal (hi.add (integrable_const (1 : ℝ)))
      (ae_of_all _ fun κ => h0 κ.1.1 (relSeen b₀ κ H E j))
    simp only [Pi.add_apply] at h
    rw [← h, integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
  have hLpos : 0 ≤ (∫ κ, Φ κ.1.1 (relSeen b₀ κ H E j) ∂lawT d n lam r p) + 1 := by
    have : 0 ≤ ∫ κ, (Φ κ.1.1 (relSeen b₀ κ H E j) + 1) ∂lawT d n lam r p :=
      integral_nonneg fun κ => h0 _ _
    rwa [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul] at this
  have key' : ∫⁻ κ, ENNReal.ofReal (Φ κ.1.1 (relSeen b₀ κ H E j) + 1) ∂lawT d n lam r p
      = (∑ σ, ∫⁻ a, ∫⁻ D, ENNReal.ofReal (R σ a D + 1) ∂μ ∂bitLaw d n r) / (N : ℝ≥0∞) := key
  simp only [hin] at key'
  rw [hL, ← ENNReal.ofReal_sum_of_nonneg fun σ _ => hpos σ, ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_div_of_pos hN0] at key'
  have h := (ENNReal.ofReal_eq_ofReal_iff hLpos
    (div_nonneg (Finset.sum_nonneg fun σ _ => hpos σ) hN0.le)).1 key'
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hN, nsmul_eq_mul, mul_one,
    add_div, div_self hN0.ne'] at h
  exact add_right_cancel h

end ArwHighDim.Seeded.Lower.LowerCut
