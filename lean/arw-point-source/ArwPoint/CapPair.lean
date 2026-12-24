/-
Two neighbouring sites of the truncated stabilization. If one of them is used and both end empty,
then at some time the pair held one particle which was to be used; a sleep at that time keeps the
particle there. So the chance that a site of the pair jumps is bounded by the chance that the pair
ends nonempty.
-/
import ArwPoint.CapSteps

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwPoint

variable {d : ℕ} {V : Finset (Site d)} {K : ℕ} {rk : Site d → ℕ}

/-- An order of the sites of `V` in which `x` and `y` come last. -/
private lemma exists_rank (V : Finset (Site d)) (x y : Site d) :
    ∃ rk : Site d → ℕ, Set.InjOn rk V ∧
      ∀ a ∈ V, ¬ (a = x ∨ a = y) → ∀ z, (z = x ∨ z = y) → rk a < rk z := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Site d)
  have hM : ∀ a ∈ V, f a < V.sup f + 1 := fun a ha => Nat.lt_succ_of_le (Finset.le_sup ha)
  refine ⟨fun a => (if a = x ∨ a = y then V.sup f + 1 else 0) + f a, fun a ha b hb hab => ?_,
    fun a ha hna z hz => ?_⟩
  · have h1 := hM a (Finset.mem_coe.1 ha)
    have h2 := hM b (Finset.mem_coe.1 hb)
    simp only at hab
    exact hf (by split_ifs at hab <;> omega)
  · have := hM a ha
    simp only [hna, hz, ite_true, ite_false]
    omega

/-! ### The retained particles -/

private lemma capRet_eq {h : Site d → ℕ} {ins : Site d → ℕ → Instr d} {w : List (Site d)}
    (hc : ∀ a, capCount d V K (h, ins) a = (w.count a : ℕ∞)) (z : Site d) :
    capRet d V K (h, ins) z = partCount d (h, ins) (fun a => w.count a) z := by
  unfold capRet
  simp only [hc, ENat.toNat_natCast]

private lemma measurable_capRet (h : Site d → ℕ) (x : Site d) :
    Measurable fun i : Site d → ℕ → Instr d => capRet d V K (h, i) x := by
  have hTm : ∀ y, Measurable fun i : Site d → ℕ → Instr d =>
      jumpsTo d (h, i) y x (capCount d V K (h, i) y).toNat := fun y => by
    have h2 : Measurable fun q : ℕ × (Site d → ℕ → Instr d) => jumpsTo d (h, q.2) y x q.1 :=
      measurable_from_prod_countable_right fun n => measurable_jumpsTo h y x n
    exact h2.comp (((measurable_of_countable ENat.toNat).comp
      (measurable_capCount V K h y)).prodMk measurable_id)
  unfold capRet partCount
  exact (measurable_const.add (Finset.measurable_fun_sum _ fun y _ => hTm y)).sub
    (measurable_capJumps V K h x)

private lemma capRet_le {h : Site d → ℕ} {ins : Site d → ℕ → Instr d} {x : Site d}
    (hK : ∀ y, capJumps d V K (h, ins) y ≤ K) :
    capRet d V K (h, ins) x ≤ h x + ∑ _y ∈ Finset.univ.image (nbr x), K := by
  unfold capRet partCount
  refine (Nat.sub_le _ _).trans (Nat.add_le_add_left (Finset.sum_le_sum fun y _ => ?_) _)
  refine le_trans ?_ (hK y)
  unfold capJumps jumpsTo jumpsOut
  refine Finset.card_le_card fun j hj => ?_
  rw [Finset.mem_filter] at hj ⊢
  obtain ⟨p, hp, -⟩ := hj.2
  exact ⟨hj.1, by rw [hp]; exact Option.some_ne_none p⟩

/-! ### The piece -/

theorem CapPair_holds : CapPair := by
  intro hstab d _ hd2 lam hlam V K hK h x e _ _
  have hd : 1 ≤ d := by omega
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  set μ := instrMeasure d lam with hμ
  set y := nbr x e with hy
  have hxy : x ≠ y := (nbr_ne x e).symm
  set c : ℝ := lam / (1 + lam) with hcdef
  have hc : 0 < c := div_pos hlam (by linarith)
  have hc1 : c ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  obtain ⟨rk, hrk, hlast⟩ := exists_rank V x y
  have hjK : ∀ᵐ ins ∂μ, ∀ z, capJumps d V K (h, ins) z ≤ K := by
    filter_upwards [ae_infinite_jumps hd hlam] with ins hins z
    exact ((hstab d V K h ins hins).1 z).2
  set J : Set (Site d → ℕ → Instr d) := {ins | 1 ≤ capJumps d V K (h, ins) x} with hJ
  set N : Set (Site d → ℕ → Instr d) :=
    {ins | 1 ≤ capRet d V K (h, ins) x + capRet d V K (h, ins) y} with hN
  have hJm : MeasurableSet J := measurableSet_le measurable_const (measurable_capJumps V K h x)
  -- the first times
  set E : List (Site d) × Site d → Set (Site d → ℕ → Instr d) :=
    fun q => {ins | FirstAt V K rk h x y q.1 q.2 ins} with hE
  set F : List (Site d) × Site d → Set (Site d → ℕ → Instr d) :=
    fun q => E q ∩ {ins | ins q.2 (q.1.count q.2) ∈ ({none} : Set (Instr d))} with hF
  have hEm : ∀ q, MeasurableSet (E q) := fun q => measurableSet_firstAt h x y q.1 q.2
  have hFm : ∀ q, MeasurableSet (F q) := fun q => by
    have hev : Measurable fun ins : Site d → ℕ → Instr d => ins q.2 (q.1.count q.2) :=
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    exact (hEm q).inter (hev (measurableSet_singleton none))
  have hEd : Pairwise (Function.onFun Disjoint E) := fun q q' hqq =>
    Set.disjoint_left.2 fun ins h1 h2 => by
      obtain ⟨e1, e2⟩ := FirstAt.unique hrk h1 h2
      exact hqq (Prod.ext e1 e2)
  have hFd : Pairwise (Function.onFun Disjoint F) := fun q q' hqq =>
    (hEd hqq).mono Set.inter_subset_left Set.inter_subset_left
  have hFE : (⋃ q, F q) ⊆ ⋃ q, E q := Set.iUnion_mono fun q => Set.inter_subset_left
  have hprod : μ (⋃ q, F q) = μ (⋃ q, E q) * ENNReal.ofReal c := by
    rw [measure_iUnion hFd hFm, measure_iUnion hEd hEm, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun q => ?_
    rw [← instrLaw_none (d := d) lam]
    exact instr_indep hd hlam q.2 (q.1.count q.2) (hEm q)
      (fun i i' hii hi => FirstAt.congr hii hi) {none}
  have hFN : μ (⋃ q, F q) ≤ μ N := by
    refine measure_mono_ae (Filter.Eventually.of_forall fun ins hins => ?_)
    obtain ⟨q, hq, hs⟩ := Set.mem_iUnion.1 hins
    obtain ⟨hw, hz, hzp, h1, -⟩ := hq
    obtain ⟨hw', hmax, hp⟩ := sleep_stops hxy hlast hw hz hzp h1 hs
    have hcount := capCount_of_maximal hw' hmax
    show 1 ≤ capRet d V K (h, ins) x + capRet d V K (h, ins) y
    rw [capRet_eq hcount, capRet_eq hcount]
    exact hp.ge
  have hJN : J ≤ᵐ[μ] (N ∪ ((⋃ q, E q) \ ⋃ q, F q) : Set (Site d → ℕ → Instr d)) := by
    filter_upwards [ae_infinite_jumps hd hlam] with ins hins hj
    by_cases hn : ins ∈ N
    · exact Or.inl hn
    refine Or.inr ⟨?_, fun hS => ?_⟩
    swap
    · obtain ⟨q, hq, hs⟩ := Set.mem_iUnion.1 hS
      obtain ⟨hw, hz, hzp, h1, -⟩ := hq
      obtain ⟨hw', hmax, hp⟩ := sleep_stops hxy hlast hw hz hzp h1 hs
      have hcount := capCount_of_maximal hw' hmax
      refine hn ?_
      show 1 ≤ capRet d V K (h, ins) x + capRet d V K (h, ins) y
      rw [capRet_eq hcount, capRet_eq hcount]
      exact hp.ge
    obtain ⟨w, hw, hmax⟩ := exists_maximal (V := V) (K := K) (rk := rk) (h := h) hins
    have hcount := capCount_of_maximal hw hmax
    have hux : 0 < w.count x := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have : 1 ≤ capJumps d V K (h, ins) x := hj
      unfold capJumps at this
      rw [hcount, ENat.toNat_natCast, h0] at this
      simp [jumpsOut] at this
    have h0 : pairCount (h, ins) w x y = 0 := by
      have : ¬ 1 ≤ capRet d V K (h, ins) x + capRet d V K (h, ins) y := hn
      rw [capRet_eq hcount, capRet_eq hcount] at this
      unfold pairCount
      omega
    classical
    have hex : ∃ k, k < w.length ∧ Hit V K rk (h, ins) x y (w.take k) :=
      exists_hit hxy hw (Or.inl hux) h0
    obtain ⟨hk, h1, z, hzp, hz⟩ := Nat.find_spec hex
    refine Set.mem_iUnion.2 ⟨(w.take (Nat.find hex), z), hw.take _, hz, hzp, h1,
      fun j hj' hh => ?_⟩
    change j < (w.take (Nat.find hex)).length at hj'
    change Hit V K rk (h, ins) x y ((w.take (Nat.find hex)).take j) at hh
    rw [List.length_take] at hj'
    rw [List.take_take, min_eq_left (by omega)] at hh
    exact Nat.find_min hex (show j < Nat.find hex by omega) ⟨by omega, hh⟩
  -- the chance of a jump against the chance of a nonempty pair
  have hcJ : c * μ.real J ≤ μ.real N := by
    have h1 : μ.real (⋃ q, F q) = μ.real (⋃ q, E q) * c := by
      unfold Measure.real
      rw [hprod, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
    have h2 : μ.real (⋃ q, F q) ≤ μ.real N := ENNReal.toReal_mono (measure_ne_top _ _) hFN
    have h3 : μ.real J ≤ μ.real N + (μ.real (⋃ q, E q) - μ.real (⋃ q, F q)) := by
      rw [← measureReal_sdiff hFE (MeasurableSet.iUnion hFm)]
      refine le_trans ?_ (measureReal_union_le _ _)
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hJN)
    have h4 := mul_le_mul_of_nonneg_left h3 hc.le
    have h5 := mul_le_mul_of_nonneg_left (h1 ▸ h2) (sub_nonneg.2 hc1)
    rw [h1] at h4
    linear_combination h4 + h5
  have hm : capM d lam V K h x ≤ K * μ.real J := by
    have hint : Integrable (J.indicator fun _ => (K : ℝ)) μ :=
      (integrable_const _).indicator hJm
    have hle : (fun ins => (capJumps d V K (h, ins) x : ℝ)) ≤ᵐ[μ] J.indicator fun _ => (K : ℝ) := by
      filter_upwards [hjK] with ins hins
      by_cases hj : ins ∈ J
      · rw [Set.indicator_of_mem hj]
        exact_mod_cast hins x
      · rw [Set.indicator_of_notMem hj]
        have : capJumps d V K (h, ins) x = 0 := by
          have : ¬ 1 ≤ capJumps d V K (h, ins) x := hj
          omega
        simp [this]
    have := integral_mono_of_nonneg (ae_of_all _ fun ins => Nat.cast_nonneg _) hint hle
    rwa [integral_indicator_const _ hJm, smul_eq_mul, mul_comm] at this
  have hint : ∀ z, Integrable (fun ins => (capRet d V K (h, ins) z : ℝ)) μ := fun z => by
    refine Integrable.of_bound ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_capRet h z)).aestronglyMeasurable
      ((h z + ∑ _y ∈ Finset.univ.image (nbr z), K : ℕ) : ℝ) ?_
    filter_upwards [hjK] with ins hins
    rw [Real.norm_natCast]
    exact_mod_cast capRet_le hins
  have hr : μ.real N ≤ capR d lam V K h x + capR d lam V K h y := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun ins => add_nonneg (Nat.cast_nonneg (capRet d V K (h, ins) x))
        (Nat.cast_nonneg (capRet d V K (h, ins) y))) ((hint x).add (hint y)) 1
    rw [one_mul, integral_add (hint x) (hint y)] at hmarkov
    have hset : N = {ins | (1 : ℝ) ≤ (capRet d V K (h, ins) x : ℝ)
        + (capRet d V K (h, ins) y : ℝ)} := by
      ext ins
      show _ ↔ (1 : ℝ) ≤ _
      rw [← Nat.cast_add, Nat.one_le_cast]
      rfl
    rw [hset]
    exact hmarkov
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  calc c / K * capM d lam V K h x ≤ c / K * (K * μ.real J) :=
        mul_le_mul_of_nonneg_left hm (div_nonneg hc.le hKpos.le)
    _ = c * μ.real J := by field_simp
    _ ≤ μ.real N := hcJ
    _ ≤ _ := hr

end ArwPoint
