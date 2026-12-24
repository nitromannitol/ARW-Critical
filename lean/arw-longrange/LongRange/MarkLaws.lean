/-
The laws from which the marks are made: what the hypotheses and `SplitPiece` give about them, and
two facts on infinite products of pairs.
-/
import LongRange.ShortPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace MarkLaws

/-! ## Infinite products of pairs -/

lemma infinitePi_zip {ι A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ι → Measure A) (ν : ι → Measure B) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (fun p i => (p.1 i, p.2 i))
      = Measure.infinitePi fun i => (μ i).prod (ν i) := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable fun (p : (ι → A) × (ι → B)) i => (p.1 i, p.2 i) := by fun_prop
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have h : (fun (p : (ι → A) × (ι → B)) i => (p.1 i, p.2 i)) ⁻¹' Set.pi s t
      = Prod.map s.restrict s.restrict ⁻¹'
          ((MeasurableEquiv.arrowProdEquivProdArrow A B s).symm ⁻¹'
            Set.univ.pi fun i : s => t i) := by
    ext p
    constructor
    · intro h i _
      exact h i.1 i.2
    · intro h i hi
      exact h ⟨i, hi⟩ (Set.mem_univ _)
  have hbox : MeasurableSet (Set.univ.pi fun i : s => t i) := .univ_pi fun i => ht _
  have hrA : Measurable (s.restrict : (ι → A) → (s → A)) := Finset.measurable_restrict s
  have hrB : Measurable (s.restrict : (ι → B) → (s → B)) := Finset.measurable_restrict s
  rw [h, ← Measure.map_apply (hrA.prodMap hrB)
      ((MeasurableEquiv.arrowProdEquivProdArrow A B s).symm.measurable hbox),
    ← Measure.map_prod_map _ _ hrA hrB, Measure.infinitePi_map_restrict,
    Measure.infinitePi_map_restrict,
    (MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow A B s
      (fun i => μ i) (fun i => ν i))).measure_preimage hbox.nullMeasurableSet, Measure.pi_pi]
  exact Finset.prod_coe_sort s fun i => ((μ i).prod (ν i)) (t i)

lemma infinitePi_unzip {ι A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ι → Measure A) (ν : ι → Measure B) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi fun i => (μ i).prod (ν i)).map
        (fun x => (fun i => (x i).1, fun i => (x i).2))
      = (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  rw [← infinitePi_zip μ ν, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

lemma coin_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (coin p) := by
  constructor
  simp only [coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  norm_num

/-! ## The laws -/

variable {d : ℕ}

/-- All the parts of the marks have laws of mass one. -/
structure Probs (d : ℕ) (lam : ℝ) (sc : Scale) : Prop where
  coinR : IsProbabilityMeasure (coin (rOf lam))
  coinS : IsProbabilityMeasure (coin (sOf lam))
  catP : ∀ n, IsProbabilityMeasure (catLaw d sc (n + 1))
  vP : ∀ n, IsProbabilityMeasure (vLaw d sc (n + 1))
  resP : ∀ n w, IsProbabilityMeasure (resLaw d sc (n + 1) w)
  zP : ∀ n, IsProbabilityMeasure (zLaw d sc (n + 1))
  dP : ∀ n, IsProbabilityMeasure (dLaw d sc n)

variable {lam : ℝ} {sc : Scale}

lemma Probs.level (h : Probs d lam sc) (n : ℕ) (x : Site d) :
    IsProbabilityMeasure (levelLaw d sc (n + 1) x) := by
  have := h.catP n
  have := h.vP n
  have := h.resP n (offset d sc (n + 1) x)
  have := h.zP n
  unfold levelLaw
  infer_instance

lemma Probs.jump (h : Probs d lam sc) (x : Site d) :
    IsProbabilityMeasure (jumpLaw d lam sc x) := by
  have := h.coinS
  have := fun n => h.level n x
  have := h.dP
  unfold jumpLaw
  infer_instance

/-- The marks have a probability law. -/
lemma Probs.marks (h : Probs d lam sc) : IsProbabilityMeasure (marksLaw d lam sc) := by
  have := h.coinR
  have := h.jump
  unfold marksLaw
  infer_instance

/-! ## What the standing hypotheses and `SplitPiece` give -/

lemma sOf_nonneg {lam : ℝ} (h : 0 < lam) : 0 ≤ sOf lam := div_nonneg h.le (by linarith)

lemma sOf_lt_one {lam : ℝ} (h : 0 < lam) : sOf lam < 1 :=
  (div_lt_one (by linarith)).2 (by linarith)

lemma rOf_mem {lam : ℝ} (h : 0 < lam) : 0 ≤ rOf lam ∧ rOf lam ≤ 1 := by
  have h0 := sOf_nonneg h
  have h1 := sOf_lt_one h
  unfold rOf
  exact ⟨by linarith, by linarith⟩

lemma probs_of_split (hS : SplitPiece) {lam c₀ C₀ α : ℝ} (h : Setting d lam c₀ C₀ α) :
    Probs d lam (scaleOf d lam c₀ α) := by
  have hlam : 0 < lam := h.2.1
  have H := fun n (hn : 1 ≤ n) => hS d lam c₀ C₀ α h n hn
  exact
    { coinR := coin_prob (rOf_mem hlam).1 (rOf_mem hlam).2
      coinS := coin_prob (sOf_nonneg hlam) (sOf_lt_one hlam).le
      catP := fun n => (H (n + 1) n.succ_pos).2.2.2.2.1
      vP := fun n => (H (n + 1) n.succ_pos).2.2.1
      resP := fun n => (H (n + 1) n.succ_pos).2.2.2.2.2.1
      zP := fun n => (H (n + 1) n.succ_pos).2.2.2.1
      dP := fun n => (H (n + 1) n.succ_pos).1 }

end MarkLaws
end Short
end ArwLongrange
