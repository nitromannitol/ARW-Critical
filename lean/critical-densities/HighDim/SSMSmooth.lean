/-
The parity bits of the sandpile: the probability that the bits of finitely many elementary events
are compatible has bounded derivatives of orders one and two in the tilt parameter, uniformly in the
finite set of sites. The bits of one site are a fixed function of one tilted coin, so this
probability is a finite sum of terms `q ^ a * (1 - q) ^ b` with bounded exponents, where `q` is
the tilted mean.
-/
import HighDim.SSMPieces
import HighDim.SmoothARW

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

open SmoothAux

/-- The bits of one site as a function of its coin. -/
private def parity (h : Bool) (k : ℤ) : Bool := xor h (decide (Odd k))

/-- The bit part of a family of at most `M` events is a sum of a bounded number of terms
`c * q ^ a * (1 - q) ^ b` with `|c| ≤ 1` and `a, b ≤ M ℓ`, where `q` is the tilted mean. -/
private lemma parity_rep (ℓ M : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (F : Finset (Spec V ℓ)) (hF : F.card ≤ M) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (a b : ι → ℕ),
      Fintype.card ι ≤ 2 ^ (M * ℓ) ∧ (∀ σ, |c σ| ≤ 1 ∧ a σ ≤ M * ℓ ∧ b σ ≤ M * ℓ) ∧
      bitP ssmSite F =
        fun t => ∑ σ, c σ * (tilt (1 / 2) t ^ a σ * (1 - tilt (1 / 2) t) ^ b σ) := by
  set A : Finset V := F.biUnion fun S => S.1.image Prod.fst with hAdef
  have hA : A.card ≤ M * ℓ :=
    calc A.card ≤ ∑ S ∈ F, (S.1.image Prod.fst).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ F, ℓ := Finset.sum_le_sum fun S _ => Finset.card_image_le.trans S.2.card_le
      _ = F.card * ℓ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M * ℓ := Nat.mul_le_mul_right _ hF
  set E : Set (Bits V) :=
    {b | ∀ S ∈ F, ∀ x ∈ S.1, (x.2.1.val : ℤ) < rr b x.1 (nin S.1 x.1)} with hE
  set G : (V → Bool) → Bits V := fun h i => parity (h i) with hG
  set res : (V → Bool) → A → Bool := fun h i => h i.1 with hres
  set T : Finset (A → Bool) := Finset.univ.filter fun σ => ∃ h, G h ∈ E ∧ res h = σ with hT
  have hsat : ∀ h h' : V → Bool, res h = res h' → G h ∈ E → G h' ∈ E := by
    intro h h' he hh S hS x hx
    have hi : x.1 ∈ A := Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_image_of_mem _ hx⟩
    have h1 : h x.1 = h' x.1 := congrFun he ⟨x.1, hi⟩
    have hx' := hh S hS x hx
    simp only [rr, hG] at hx' ⊢
    rwa [← h1]
  have hET : G ⁻¹' E = res ⁻¹' ↑T := by
    ext h
    simp only [hT, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun hh => ⟨h, hh, rfl⟩, fun ⟨h', hh', he⟩ => hsat h' h he hh'⟩
  set fill : (A → Bool) → V → Bool :=
    fun σ i => if hi : i ∈ A then σ ⟨i, hi⟩ else false with hfill
  have fib : ∀ σ, res ⁻¹' {σ} = Set.pi (A : Set V) fun i => ({fill σ i} : Set Bool) := by
    intro σ
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe]
    constructor
    · rintro rfl i hi
      simp [hfill, hres, hi]
    · intro hh
      funext i
      simpa [hfill, hres] using hh i.1 i.2
  have hmeas : ∀ σ, MeasurableSet (res ⁻¹' {σ}) := fun σ => by
    rw [fib]
    exact MeasurableSet.pi A.countable_toSet fun _ _ => measurableSet_singleton _
  refine ⟨A → Bool, inferInstance, fun σ => if σ ∈ T then 1 else 0,
    fun σ => (A.filter fun i => fill σ i = true).card,
    fun σ => (A.filter fun i => ¬ fill σ i = true).card, ?_, fun σ => ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by positivity) hA
  · dsimp only
    split_ifs <;> simp
  · exact (Finset.card_filter_le _ _).trans hA
  · exact (Finset.card_filter_le _ _).trans hA
  · funext t
    have hq := tilt_mem (s := 1 / 2) (by norm_num) (by norm_num) t
    set μ : Measure (V → Bool) :=
      Measure.infinitePi fun _ : V => (coin (tilt (1 / 2) t)).toMeasure with hμ
    have hlaw : bitsT (V := V) ssmSite t = μ.map G :=
      (Measure.infinitePi_map_pi (fun _ : V => (coin (tilt (1 / 2) t)).toMeasure)
        (f := fun _ => parity) fun _ => Measurable.of_discrete).symm
    have hGm : Measurable G :=
      Measurable.of_eval fun i =>
        (Measurable.of_discrete (f := parity)).comp (measurable_pi_apply i)
    have hEm : MeasurableSet E := by
      have : E = ⋂ S ∈ F, ⋂ x ∈ S.1,
          {b : Bits V | (x.2.1.val : ℤ) < rr b x.1 (nin S.1 x.1)} := by
        ext b
        simp [hE]
      rw [this]
      refine F.measurableSet_biInter fun S _ => S.1.measurableSet_biInter fun x _ => ?_
      have hm : Measurable fun b : Bits V =>
          (b x.1 (-(nin S.1 x.1 : ℤ)), b x.1 0) :=
        ((measurable_pi_apply _).comp (measurable_pi_apply x.1)).prodMk
          ((measurable_pi_apply _).comp (measurable_pi_apply x.1))
      exact hm (MeasurableSet.of_discrete (s := {p : Bool × Bool | (x.2.1.val : ℤ) <
        (nin S.1 x.1 : ℤ) + (if p.1 then 1 else 0) - (if p.2 then 1 else 0)}))
    show (bitsT ssmSite t E).toReal = _
    rw [hlaw, Measure.map_apply hGm hEm, hET,
      ← sum_measure_preimage_singleton T fun σ _ => hmeas σ,
      ENNReal.toReal_sum fun σ _ => measure_ne_top _ _]
    refine (Finset.sum_congr rfl fun σ hσ => ?_).trans
      (Finset.sum_subset (Finset.subset_univ T) fun σ _ hσ => ?_)
    · dsimp only
      rw [ite_eq_left hσ, one_mul, fib, hμ,
        Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _, ENNReal.toReal_prod,
        Finset.prod_congr rfl fun i _ => coin_toReal hq.1 hq.2 (fill σ i), Finset.prod_ite,
        Finset.prod_const, Finset.prod_const]
    · dsimp only
      rw [ite_eq_right hσ, zero_mul]

/-- **Smoothness of the bit part for the sandpile.** -/
theorem SmoothSSM_holds : SmoothSSM := by
  intro ℓ M
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨D, hD⟩ := bound hs hs1 (M * ℓ)
  refine ⟨((2 ^ (M * ℓ) : ℕ) : ℝ) * D, fun V _ _ F hF => ?_⟩
  obtain ⟨ι, _, c, a, b, hcard, hc, heq⟩ := parity_rep ℓ M V F hF
  rw [heq]
  exact assemble (2 ^ (M * ℓ)) (M * ℓ) D
    (fun a b t => tilt (1 / 2) t ^ a * (1 - tilt (1 / 2) t) ^ b) (hpow hs hs1) hD c a b hcard hc

end ArwHighDim
