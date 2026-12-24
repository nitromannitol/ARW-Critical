/-
A connected multigraph without bridges has a summable majorant for exponents near `0`
(lines 324-328 of the text).
-/
import LongRange.StageBTaylor
import LongRange.WalkShells
import LongRange.WalkMassPiece

open MeasureTheory ArwMonotonicity ArwLongrange.WalkShells
open scoped ENNReal

namespace ArwLongrange
namespace StageB

variable {d n : ℕ}

/-- The displacement along the edge `e`, with vertex `0` at the origin. -/
def edgeStep (x : Fin n → Site d) (e : Fin (n + 1) × Fin (n + 1)) : Site d :=
  Fin.cons (α := fun _ => Site d) 0 x e.2 - Fin.cons (α := fun _ => Site d) 0 x e.1

/-- A sum over tuples of a product with one factor for each coordinate. -/
lemma tsum_fin_prod {S : Type*} : ∀ (k : ℕ) (f : Fin k → S → ℝ≥0∞),
    ∑' y : Fin k → S, ∏ j, f j (y j) = ∏ j, ∑' z, f j z
  | 0, f => by simp
  | k + 1, f => by
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => S)).tsum_eq, ENNReal.tsum_prod',
      Fin.prod_univ_succ (fun j => ∑' z, f j z), ← tsum_fin_prod k (fun j => f j.succ),
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- The same for an arbitrary finite set of coordinates. -/
lemma tsum_pi_prod {ι S : Type*} [Fintype ι] (f : ι → S → ℝ≥0∞) :
    ∑' y : ι → S, ∏ j, f j (y j) = ∏ j, ∑' z, f j z := by
  let e := (Fintype.equivFin ι).symm
  rw [← Equiv.prod_comp e (fun j => ∑' z, f j z), ← tsum_fin_prod _ (fun j => f (e j)),
    ← (Equiv.arrowCongr e (Equiv.refl S)).tsum_eq]
  refine tsum_congr fun y => ?_
  rw [← Equiv.prod_comp e]
  simp [Equiv.arrowCongr]

/-- If the edges `ends j` join every vertex to `0`, then the positions are determined by the
displacements along them. So the sum of a product over these edges is at most the product of the
sums. -/
lemma tsum_connected_le {ι : Type*} [Fintype ι] (ends : ι → Fin (n + 1) × Fin (n + 1))
    (hc : ∀ v, Relation.ReflTransGen (fun a b => ∃ j, ends j = (a, b) ∨ ends j = (b, a)) 0 v)
    (g : ι → Site d → ℝ≥0∞) :
    ∑' x : Fin n → Site d, ∏ j, g j (edgeStep x (ends j)) ≤ ∏ j, ∑' y, g j y := by
  have hinj : Function.Injective fun (x : Fin n → Site d) (j : ι) => edgeStep x (ends j) := by
    intro x x' h
    have key : ∀ v, Fin.cons (α := fun _ => Site d) 0 x v
        = Fin.cons (α := fun _ => Site d) 0 x' v := by
      intro v
      induction hc v with
      | refl => simp
      | tail _ hbc ih =>
        obtain ⟨j, hj | hj⟩ := hbc
        · have e := congrFun h j
          simp only [edgeStep, hj] at e
          rw [ih] at e
          exact sub_left_inj.1 e
        · have e := congrFun h j
          simp only [edgeStep, hj] at e
          rw [ih] at e
          exact sub_right_inj.1 e
    funext i
    simpa using key i.succ
  rw [← tsum_pi_prod]
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj (fun y => ∏ j, g j (y j))

/-- A connected multigraph with more than one vertex has an edge. -/
lemma Conn.ne_nil {E : List (Fin (n + 1) × Fin (n + 1))} (h : Conn E) (hn : 0 < n) :
    E ≠ [] := by
  rintro rfl
  rcases Relation.ReflTransGen.cases_head (h (Fin.last n)) with h0 | ⟨c, hc, -⟩
  · have := congrArg Fin.val h0
    simp at this
    omega
  · simp at hc

/-- The product of the products which omit one factor each, to the power `1 / (m - 1)`. -/
lemma prod_erase_rpow {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℝ≥0∞) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, a j ^ ((m : ℝ) / (m - 1))) ^ (1 / (m : ℝ)) = ∏ j, a j := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    intro h
    linarith
  have e1 : ∀ i : Fin m, (∏ j ∈ Finset.univ.erase i, a j ^ ((m : ℝ) / (m - 1))) ^ (1 / (m : ℝ))
      = ∏ j ∈ Finset.univ.erase i, a j ^ (1 / ((m : ℝ) - 1)) := by
    intro i
    rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  simp_rw [e1]
  rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.erase j)
    (by simp [ne_comm])]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_sub (by omega),
    Nat.cast_one, one_div_mul_cancel hm1, ENNReal.rpow_one]

/-- A power of the weight is the weight with another exponent. -/
lemma weight_rpow {α β q : ℝ} (hq : 0 < q) (h : ((d : ℝ) + α) * q = d + β) (x : Site d) :
    weight α x ^ q = weight β x := by
  by_cases hx : x = 0
  · simp [weight, hx, Real.zero_rpow hq.ne']
  · have h0 : (0 : ℝ) ≤ euclNorm x := le_trans zero_le_one (one_le_euclNorm hx)
    rw [weight_of_ne hx, weight_of_ne hx, ← Real.rpow_mul h0]
    congr 1
    linear_combination -h

/-- **E2. A connected multigraph without bridges has a summable majorant for exponents near `0`.**

The argument is not the one of the text, which takes the spanning trees and the probabilities that
an edge lies in a uniformly chosen one. Here Hölder's inequality is applied to the `m` sets of edges
obtained by omitting one of the `m` edges: each of them is connected since there is no bridge, and
`α₀ = d / (2 m)` will do. -/
theorem BridgelessPiece_holds : BridgelessPiece := by
  intro d hd n E hE hbr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, Summable.of_finite⟩
  have hm : 2 ≤ E.length := by
    have h0 : 0 < E.length := List.length_pos_iff.2 (hE.ne_nil hn)
    have h1 := (hbr 0 h0).ne_nil hn
    have h2 : 0 < (E.eraseIdx 0).length := List.length_pos_iff.2 h1
    rw [List.length_eraseIdx_of_lt h0] at h2
    omega
  set m := E.length with hmdef
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set α₀ : ℝ := d / (2 * m) with hα₀
  set q : ℝ := m / (m - 1) with hq
  have hq0 : 0 < q := div_pos (by linarith) hm1
  refine ⟨α₀, by positivity, ?_⟩
  set G : Site d → ℝ≥0∞ := fun y => ENNReal.ofReal (weight (-α₀) y) with hG
  set F : Fin m → (Fin n → Site d) → ℝ≥0∞ :=
    fun i x => ∏ j ∈ Finset.univ.erase i, G (edgeStep x E[j.1]) ^ q with hF
  have hsum : ∑' y : Site d, G y ^ q ≠ ∞ := by
    set β : ℝ := d / (2 * (m - 1)) with hβ
    have hβ0 : 0 < β := div_pos (by linarith) (by linarith)
    have e : ∀ y : Site d, G y ^ q = ENNReal.ofReal (weight β y) := by
      intro y
      rw [hG]
      dsimp only
      rw [ENNReal.ofReal_rpow_of_nonneg (weight_nonneg _ _) hq0.le, weight_rpow (β := β) hq0]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hm1' : (m : ℝ) - 1 ≠ 0 := hm1.ne'
      rw [hα₀, hq, hβ]
      field_simp
      ring
    simp_rw [e]
    exact ((WalkMassPiece_holds d hd).1 β hβ0).tsum_ofReal_ne_top
  have hFi : ∀ i, ∑' x, F i x ≠ ∞ := by
    intro i
    have hcon : ∀ v, Relation.ReflTransGen (fun a b => ∃ j : ↥(Finset.univ.erase i),
        E[j.1.1] = (a, b) ∨ E[j.1.1] = (b, a)) 0 v := by
      intro v
      have key : ∀ e, e ∈ E.eraseIdx i.1 → ∃ j : ↥(Finset.univ.erase i), E[j.1.1] = e := by
        intro e he
        obtain ⟨k, hk, hne, hke⟩ := List.mem_eraseIdx_iff_getElem.1 he
        exact ⟨⟨⟨k, hk⟩, Finset.mem_erase.2 ⟨fun h => hne (congrArg Fin.val h),
          Finset.mem_univ _⟩⟩, hke⟩
      refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ (hbr i.1 i.2 v)
      rcases hab with hab | hab
      · obtain ⟨j, hj⟩ := key _ hab
        exact ⟨j, Or.inl hj⟩
      · obtain ⟨j, hj⟩ := key _ hab
        exact ⟨j, Or.inr hj⟩
    have hle := tsum_connected_le (d := d)
      (fun j : ↥(Finset.univ.erase i) => E[j.1.1]) hcon (fun _ y => G y ^ q)
    have e : ∀ x : Fin n → Site d, F i x
        = ∏ j : ↥(Finset.univ.erase i), G (edgeStep x E[j.1.1]) ^ q := fun x =>
      (Finset.prod_coe_sort (Finset.univ.erase i) (fun j => G (edgeStep x E[j.1]) ^ q)).symm
    simp_rw [e]
    exact ne_top_of_le_ne_top (ENNReal.prod_ne_top fun _ _ => hsum) hle
  have hH : ∑' x, ∏ j : Fin m, G (edgeStep x E[j.1]) ≠ ∞ := by
    have hp : ∑ _i : Fin m, (1 / (m : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h := ENNReal.lintegral_prod_norm_pow_le (μ := Measure.count) Finset.univ (f := F)
      (fun i _ => (measurable_of_countable _).aemeasurable) hp (fun _ _ => by positivity)
    simp only [lintegral_count] at h
    have e : ∀ x : Fin n → Site d, ∏ j : Fin m, G (edgeStep x E[j.1])
        = ∏ i, F i x ^ (1 / (m : ℝ)) := fun x => (prod_erase_rpow hm _).symm
    simp_rw [e]
    exact ne_top_of_le_ne_top
      (ENNReal.prod_ne_top fun i _ => ENNReal.rpow_ne_top_of_nonneg (by positivity) (hFi i)) h
  refine (ENNReal.summable_toReal hH).congr fun x => ?_
  rw [ENNReal.toReal_prod]
  simp only [hG, ENNReal.toReal_ofReal (weight_nonneg _ _)]
  exact Fin.prod_univ_fun_getElem E fun e => weight (-α₀) (edgeStep x e)

end StageB
end ArwLongrange
