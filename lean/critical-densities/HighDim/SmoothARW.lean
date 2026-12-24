/-
For activated random walk, the probability that the bits of finitely many elementary events are
compatible has bounded derivatives of order one and two in the tilt parameter, uniformly over the
finite set of sites. Only the bits at index zero depend on the tilt, so this probability is a
finite sum of constants in `[0,1]` times `q ^ a * (1 - q) ^ b`, where `q` is the tilted mean
and `a + b` is bounded; the number of summands is bounded as well.
-/
import HighDim.Pieces
import HighDim.Shared
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Int.Interval

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

namespace SmoothAux

/-- The tilted mean is a smooth function of the tilt. -/
lemma tilt_contDiff {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : ContDiff ℝ 2 (tilt s) := by
  show ContDiff ℝ 2 (fun t => s * Real.exp t / (1 - s + s * Real.exp t))
  exact ContDiff.div (f := fun t => s * Real.exp t) (g := fun t => 1 - s + s * Real.exp t)
    (contDiff_const.mul Real.contDiff_exp)
    (contDiff_const.add (contDiff_const.mul Real.contDiff_exp))
    fun t => (add_pos (by linarith) (mul_pos hs (Real.exp_pos t))).ne'

lemma hpow {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (a b : ℕ) :
    ContDiff ℝ 2 (fun t => tilt s t ^ a * (1 - tilt s t) ^ b) :=
  ((tilt_contDiff hs hs1).pow a).mul ((contDiff_const.sub (tilt_contDiff hs hs1)).pow b)

/-- The derivatives of order one and two of `q ^ a * (1 - q) ^ b` are bounded on `[-1,1]`, uniformly
for `a, b ≤ N`. -/
lemma bound {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    ∃ D : ℝ, ∀ a ≤ N, ∀ b ≤ N, ∀ k ≤ 2, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDeriv k (fun t => tilt s t ^ a * (1 - tilt s t) ^ b) t| ≤ D := by
  have h1 : ∀ a b k : ℕ, ∃ C : ℝ, k ≤ 2 → ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDeriv k (fun t => tilt s t ^ a * (1 - tilt s t) ^ b) t| ≤ C := by
    intro a b k
    by_cases hk : k ≤ 2
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hpow hs hs1 a b).continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousOn
      exact ⟨C, fun _ t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose C hC using h1
  refine ⟨∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), ∑ k ∈ Finset.range 3,
    |C a b k|, fun a ha b hb k hk t ht => ?_⟩
  calc _ ≤ |C a b k| := (hC a b k hk t ht).trans (le_abs_self _)
    _ ≤ ∑ k' ∈ Finset.range 3, |C a b k'| :=
        Finset.single_le_sum (f := fun k' => |C a b k'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))
    _ ≤ ∑ b' ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range 3, |C a b' k'| :=
        Finset.single_le_sum (f := fun b' => ∑ k' ∈ Finset.range 3, |C a b' k'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    _ ≤ _ :=
        Finset.single_le_sum
          (f := fun a' => ∑ b' ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range 3, |C a' b' k'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))

/-- A sum of at most `L` terms `c * h a b` with `|c| ≤ 1` has derivatives bounded by `L * D`
when those of every `h a b` are bounded by `D`. -/
lemma assemble {ι : Type} [Fintype ι] (L N : ℕ) (D : ℝ) (h : ℕ → ℕ → ℝ → ℝ)
    (hh : ∀ a b, ContDiff ℝ 2 (h a b))
    (hD : ∀ a ≤ N, ∀ b ≤ N, ∀ k ≤ 2, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv k (h a b) t| ≤ D)
    (c : ι → ℝ) (a b : ι → ℕ) (hcard : Fintype.card ι ≤ L)
    (hc : ∀ σ, |c σ| ≤ 1 ∧ a σ ≤ N ∧ b σ ≤ N) :
    ContDiff ℝ 2 (fun t => ∑ σ, c σ * h (a σ) (b σ) t) ∧
      ∀ k ≤ 2, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |iteratedDeriv k (fun t => ∑ σ, c σ * h (a σ) (b σ) t) t| ≤ L * D := by
  have hcd : ∀ σ, ContDiff ℝ 2 (fun t => c σ * h (a σ) (b σ) t) :=
    fun σ => contDiff_const.mul (hh _ _)
  refine ⟨ContDiff.sum fun σ _ => hcd σ, fun k hk t ht => ?_⟩
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 (Nat.zero_le _) 0 (Nat.zero_le _) 0
    (Nat.zero_le _) t ht)
  rw [iteratedDeriv_fun_sum fun σ _ => (hcd σ).contDiffAt.of_le (by exact_mod_cast hk)]
  calc _ ≤ ∑ _σ : ι, D := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        rw [iteratedDeriv_const_mul_field, abs_mul]
        exact (mul_le_mul (hc σ).1 (hD _ (hc σ).2.1 _ (hc σ).2.2 k hk t ht) (abs_nonneg _)
          zero_le_one).trans (one_mul D).le
    _ ≤ L * D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD0

/-- Restriction of the bits to the sites of `A` and the indices of `K`. -/
def res {V : Type} (A : Finset V) (K : Finset ℤ) (b : Bits V) : A → K → Bool :=
  fun i k => b i.1 k.1

/-- Some bits whose restriction to `A` and `K` is `σ`. -/
noncomputable def fill {V : Type} (A : Finset V) (K : Finset ℤ) (σ : A → K → Bool) :
    Bits V :=
  fun i k => if h : i ∈ A then if hk : k ∈ K then σ ⟨i, h⟩ ⟨k, hk⟩ else false else false

lemma fib {V : Type} (A : Finset V) (K : Finset ℤ) (σ : A → K → Bool) :
    res A K ⁻¹' {σ} =
      Set.pi (A : Set V) fun i => Set.pi (K : Set ℤ) fun k => ({fill A K σ i k} : Set Bool) := by
  ext b
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe]
  constructor
  · rintro rfl i hi k hk
    simp [fill, res, hi, hk]
  · intro h
    funext i k
    simpa [fill, res] using h i.1 i.2 k.1 k.2

/-- The mass of a cylinder of bits is a product over sites and indices. -/
lemma mass {V : Type} [Fintype V] [DecidableEq V] {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (t : ℝ) (A : Finset V) (K : Finset ℤ) (g : Bits V) :
    (bitsT (arwSite s) t
        (Set.pi (A : Set V) fun i => Set.pi (K : Set ℤ) fun k => ({g i k} : Set Bool))).toReal
      = ∏ i ∈ A, ∏ k ∈ K, bitMass (if k = 0 then tilt s t else s) (g i k) := by
  have hq := tilt_mem hs hs1 t
  unfold bitsT
  rw [Measure.infinitePi_pi _ fun i _ => MeasurableSet.pi K.countable_toSet
    fun k _ => measurableSet_singleton _, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold arwSite
  rw [Measure.infinitePi_pi _ fun k _ => measurableSet_singleton _, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ => coin_toReal ?_ ?_ _ <;> split_ifs <;> linarith

/-- Only the factors at index zero depend on the tilt; they give `q ^ a * (1 - q) ^ b`. -/
lemma prod_split {V : Type} (A : Finset V) (K : Finset ℤ) (h0 : (0 : ℤ) ∈ K)
    (q s : ℝ) (g : Bits V) :
    ∏ i ∈ A, ∏ k ∈ K, bitMass (if k = 0 then q else s) (g i k)
      = (∏ i ∈ A, ∏ k ∈ K.erase 0, bitMass s (g i k)) *
        (q ^ (A.filter fun i => g i 0 = true).card *
          (1 - q) ^ (A.filter fun i => ¬ g i 0 = true).card) := by
  have h1 : ∀ i, ∏ k ∈ K, bitMass (if k = 0 then q else s) (g i k)
      = bitMass q (g i 0) * ∏ k ∈ K.erase 0, bitMass s (g i k) := by
    intro i
    rw [← Finset.mul_prod_erase K _ h0, ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib,
    mul_comm (∏ i ∈ A, bitMass q (g i 0))]
  congr 1
  simp only [bitMass]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]

/-- The bit part of a family of at most `M` events is a sum of a bounded number of terms
`c * q ^ a * (1 - q) ^ b` with `|c| ≤ 1` and `a, b ≤ M ℓ`, where `q` is the tilted mean. -/
lemma rep {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (ℓ M : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (F : Finset (Spec V ℓ)) (hF : F.card ≤ M) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (a b : ι → ℕ),
      Fintype.card ι ≤ (2 ^ (ℓ + 1)) ^ (M * ℓ) ∧ (∀ σ, |c σ| ≤ 1 ∧ a σ ≤ M * ℓ ∧ b σ ≤ M * ℓ) ∧
      bitP (arwSite s) F = fun t => ∑ σ, c σ * (tilt s t ^ a σ * (1 - tilt s t) ^ b σ) := by
  set A : Finset V := F.biUnion fun S => S.1.image Prod.fst
  set K : Finset ℤ := Finset.Icc (-(ℓ : ℤ)) 0 with hKdef
  have hA : A.card ≤ M * ℓ :=
    calc A.card ≤ ∑ S ∈ F, (S.1.image Prod.fst).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ F, ℓ := Finset.sum_le_sum fun S _ => Finset.card_image_le.trans S.2.card_le
      _ = F.card * ℓ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M * ℓ := Nat.mul_le_mul_right _ hF
  have hK : K.card = ℓ + 1 := by rw [hKdef, Int.card_Icc]; omega
  have h0K : (0 : ℤ) ∈ K := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  set E : Set (Bits V) :=
    {b | ∀ S ∈ F, ∀ x ∈ S.1, (x.2.1.val : ℤ) < rr b x.1 (nin S.1 x.1)}
  have hsat : ∀ b b' : Bits V, res A K b = res A K b' → b ∈ E → b' ∈ E := by
    intro b b' h hb S hS x hx
    have hi : x.1 ∈ A := Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_image_of_mem _ hx⟩
    have key : ∀ m : ℕ, m ≤ ℓ → b x.1 (-(m : ℤ)) = b' x.1 (-(m : ℤ)) := fun m hm =>
      congrFun (congrFun h ⟨x.1, hi⟩) ⟨-(m : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    have hn : nin S.1 x.1 ≤ ℓ := (Finset.card_filter_le _ _).trans S.2.card_le
    have h0 : b x.1 0 = b' x.1 0 := by simpa using key 0 (Nat.zero_le _)
    have hx' := hb S hS x hx
    simp only [rr] at hx' ⊢
    rwa [← key _ hn, ← h0]
  set T : Finset (A → K → Bool) := Finset.univ.filter fun σ => ∃ b ∈ E, res A K b = σ with hT
  have hET : E = res A K ⁻¹' ↑T := by
    ext b
    simp only [hT, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun hb => ⟨b, hb, rfl⟩, fun ⟨b', hb', h⟩ => hsat b' b h hb'⟩
  have hmeas : ∀ σ, MeasurableSet (res A K ⁻¹' {σ}) := fun σ => by
    rw [fib]
    exact MeasurableSet.pi A.countable_toSet fun i _ =>
      MeasurableSet.pi K.countable_toSet fun k _ => measurableSet_singleton _
  have hcr : ∀ b, 0 ≤ bitMass s b ∧ bitMass s b ≤ 1 := fun b => by
    unfold bitMass; split_ifs <;> constructor <;> linarith
  refine ⟨A → K → Bool, inferInstance,
    fun σ => if σ ∈ T then ∏ i ∈ A, ∏ k ∈ K.erase 0, bitMass s (fill A K σ i k) else 0,
    fun σ => (A.filter fun i => fill A K σ i 0 = true).card,
    fun σ => (A.filter fun i => ¬ fill A K σ i 0 = true).card, ?_, fun σ => ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hK]
    exact Nat.pow_le_pow_right (by positivity) hA
  · dsimp only
    split_ifs
    · rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun k _ => (hcr _).1)]
      exact Finset.prod_le_one₀ (fun i _ => Finset.prod_nonneg fun k _ => (hcr _).1)
        fun i _ => Finset.prod_le_one₀ (fun k _ => (hcr _).1) fun k _ => (hcr _).2
    · simp
  · exact (Finset.card_filter_le _ _).trans hA
  · exact (Finset.card_filter_le _ _).trans hA
  · funext t
    show (bitsT (arwSite s) t E).toReal = _
    have : IsProbabilityMeasure (bitsT (V := V) (arwSite s) t) := by unfold bitsT; infer_instance
    rw [hET, ← sum_measure_preimage_singleton T fun σ _ => hmeas σ,
      ENNReal.toReal_sum fun σ _ => measure_ne_top _ _]
    refine (Finset.sum_congr rfl fun σ hσ => ?_).trans
      (Finset.sum_subset (Finset.subset_univ T) fun σ _ hσ => ?_)
    · dsimp only
      rw [ite_eq_left hσ, fib, mass hs hs1, prod_split A K h0K]
    · dsimp only
      rw [ite_eq_right hσ, zero_mul]

end SmoothAux

open SmoothAux

/-- **Smoothness of the bit part for activated random walk.** For `0 < s < 1`, the probability
that the bits are compatible with a family of at most `M` elementary events has two derivatives
in the tilt, bounded on `[-1,1]` uniformly in the finite set of sites. -/
theorem SmoothARW_holds : SmoothARW := by
  intro s hs hs1 ℓ M
  obtain ⟨D, hD⟩ := bound hs hs1 (M * ℓ)
  refine ⟨(((2 ^ (ℓ + 1)) ^ (M * ℓ) : ℕ) : ℝ) * D, fun V _ _ F hF => ?_⟩
  obtain ⟨ι, _, c, a, b, hcard, hc, heq⟩ := rep hs hs1 ℓ M V F hF
  rw [heq]
  exact assemble ((2 ^ (ℓ + 1)) ^ (M * ℓ)) (M * ℓ) D
    (fun a b t => tilt s t ^ a * (1 - tilt s t) ^ b) (hpow hs hs1) hD c a b hcard hc

end ArwHighDim
