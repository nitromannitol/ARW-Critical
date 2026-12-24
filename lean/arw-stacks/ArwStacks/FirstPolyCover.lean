/-
Boundedly many functions approximate `q - g` for all polynomials `q` of degree at most two which are
within `A` of `g` (l.591).
-/
import ArwStacks.FirstCut

open MeasureTheory Filter Matrix Metric
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Fi

variable {d : ℕ}

/-- The monomial with exponents `e`, on `S`. -/
private def mono (S : Finset (Site d)) (e : Fin d → Fin 3) : S → ℝ :=
  fun x => ∏ i, (x.1 i : ℝ) ^ (e i : ℕ)

private lemma ev_mem_span (S : Finset (Site d)) (q : MvPolynomial (Fin d) ℝ)
    (hq : q.totalDegree ≤ 2) :
    (fun x : S => ev d q x.1) ∈ Submodule.span ℝ (Set.range (mono S)) := by
  have e : (fun x : S => ev d q x.1)
      = ∑ m ∈ q.support, q.coeff m • fun x : S => ∏ i, (x.1 i : ℝ) ^ m i := by
    funext x
    simp [ev, MvPolynomial.eval_eq', Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hm2 : ∀ i, m i < 3 := fun i => by
    have h1 := MvPolynomial.le_totalDegree hm
    have h2 : m i ≤ m.sum fun _ n => n := by
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
      · simp [Finsupp.notMem_support_iff.1 hi]
    omega
  exact ⟨fun i => ⟨m i, hm2 i⟩, rfl⟩

/-- Points of a ball of radius `r` which are pairwise more than `η` apart are few. -/
private lemma card_le_of_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : Finset E) (a : E) (r η : ℝ) (hr : 0 ≤ r) (hη : 0 < η)
    (hT : ∀ t ∈ T, ‖t - a‖ ≤ r) (hfar : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → η < ‖s - t‖) :
    (T.card : ℝ) ≤ (1 + 2 * r / η) ^ Module.finrank ℝ E := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar with hμ
  have hη2 : (0 : ℝ) < η / 2 := by linarith
  have hdis : (T : Set E).PairwiseDisjoint fun t => ball t (η / 2) := by
    intro s hs t ht hst
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]
    linarith [hfar s hs t ht hst]
  have hsub : (⋃ t ∈ T, ball t (η / 2)) ⊆ ball a (r + η / 2) := by
    refine Set.iUnion₂_subset fun t ht => ball_subset_ball' ?_
    rw [dist_eq_norm]
    linarith [hT t ht]
  have h := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdis fun _ _ => measurableSet_ball] at h
  simp only [Measure.addHaar_ball_of_pos μ _ hη2,
    Measure.addHaar_ball_of_pos μ a (show 0 < r + η / 2 by linarith), Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc] at h
  have h0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have htop : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.mul_le_mul_iff_left h0 htop, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have e : r + η / 2 = (1 + 2 * r / η) * (η / 2) := by
    field_simp
    ring
  rw [e, mul_pow] at h
  exact le_of_mul_le_mul_right h (pow_pos hη2 _)

/-- A largest set of points of `K` pairwise more than `η` apart comes within `η` of all of `K`. -/
private lemma exists_net {E : Type*} [NormedAddCommGroup E] (K : Set E) (η : ℝ) (hη : 0 ≤ η) (N : ℕ)
    (hN : ∀ T : Finset E, ↑T ⊆ K → (∀ s ∈ T, ∀ t ∈ T, s ≠ t → η < ‖s - t‖) → T.card ≤ N) :
    ∃ T : Finset E, ↑T ⊆ K ∧ (∀ s ∈ T, ∀ t ∈ T, s ≠ t → η < ‖s - t‖) ∧
      ∀ w ∈ K, ∃ t ∈ T, ‖w - t‖ ≤ η := by
  let P : ℕ → Prop := fun n => ∃ T : Finset E, ↑T ⊆ K ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → η < ‖s - t‖) ∧ T.card = n
  have h0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨T, hK, hfar, hc⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) h0
  refine ⟨T, hK, hfar, fun w hw => ?_⟩
  by_contra hcon
  push Not at hcon
  have hwT : w ∉ T := fun h => by
    have := hcon w h
    rw [sub_self, norm_zero] at this
    linarith
  have hK' : ↑(insert w T) ⊆ K := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hw hK
  have hfar' : ∀ s ∈ insert w T, ∀ t ∈ insert w T, s ≠ t → η < ‖s - t‖ := by
    simp only [Finset.mem_insert]
    rintro s (rfl | hs) t (rfl | ht) hst
    · exact absurd rfl hst
    · exact hcon t ht
    · rw [norm_sub_rev]
      exact hcon s hs
    · exact hfar s hs t ht hst
  have h1 := Nat.le_findGreatest (P := P) (hN _ hK' hfar') ⟨_, hK', hfar', rfl⟩
  rw [Finset.card_insert_of_notMem hwT, ← hc] at h1
  omega

theorem PolyCover_of : PolyCover := by
  intro d
  refine ⟨2 * 3 ^ d, fun S g A η hA hη => ?_⟩
  set W := Submodule.span ℝ (Set.range (mono S)) with hW
  set K : Set W := {w | ∀ x : S, |(w : S → ℝ) x - g x.1| ≤ A}
  have hdist : ∀ w0 ∈ K, ∀ w ∈ K, ‖w - w0‖ ≤ 2 * A := fun w0 h0 w hw => by
    change ‖(w : S → ℝ) - (w0 : S → ℝ)‖ ≤ 2 * A
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun x => ?_
    have h1 := abs_le.1 (hw x)
    have h2 := abs_le.1 (h0 x)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hfin : Module.finrank ℝ W ≤ 3 ^ d := (finrank_range_le_card (mono S)).trans (by simp)
  have hbase : (1 + 2 * (2 * A) / η) ^ (3 ^ d) ≤ (1 + 2 * A / η) ^ (2 * 3 ^ d) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h0 : 0 ≤ A / η := by positivity
    rw [show 2 * (2 * A) / η = 4 * (A / η) by ring, show 2 * A / η = 2 * (A / η) by ring]
    nlinarith
  have hcard : ∀ T : Finset W, ↑T ⊆ K → (∀ s ∈ T, ∀ t ∈ T, s ≠ t → η < ‖s - t‖) →
      (T.card : ℝ) ≤ (1 + 2 * A / η) ^ (2 * 3 ^ d) := fun T hK hfar => by
    rcases T.eq_empty_or_nonempty with rfl | ⟨w0, h0⟩
    · rw [Finset.card_empty, Nat.cast_zero]
      positivity
    refine (card_le_of_far T w0 (2 * A) η (by linarith) hη
      (fun t ht => hdist w0 (hK h0) t (hK ht)) hfar).trans ((pow_le_pow_right₀ ?_ hfin).trans hbase)
    have : 0 ≤ 2 * (2 * A) / η := by positivity
    linarith
  obtain ⟨T, hK, hfar, hnet⟩ := exists_net K η hη.le ⌊(1 + 2 * A / η) ^ (2 * 3 ^ d)⌋₊
    fun T h1 h2 => Nat.le_floor (hcard T h1 h2)
  refine ⟨T.image fun (w : W) x => if h : x ∈ S then (w : S → ℝ) ⟨x, h⟩ - g x else 0,
    (Nat.cast_le.2 Finset.card_image_le).trans (hcard T hK hfar), fun q hq hA' => ?_⟩
  obtain ⟨t, ht, hle⟩ := hnet ⟨fun x => ev d q x.1, ev_mem_span S q hq⟩ fun x => hA' x.1 x.2
  refine ⟨_, Finset.mem_image_of_mem _ ht, fun x hx => ?_⟩
  have h1 := (norm_le_pi_norm ((fun x : S => ev d q x.1) - (t : S → ℝ)) ⟨x, hx⟩).trans hle
  rw [Pi.sub_apply, Real.norm_eq_abs] at h1
  simp only [dite_eq_left hx]
  rwa [show ev d q x - g x - ((t : S → ℝ) ⟨x, hx⟩ - g x) = ev d q x - (t : S → ℝ) ⟨x, hx⟩ by ring]

end Fi

end ArwStacks
