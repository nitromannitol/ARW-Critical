/-
The arrival probability of the avalanche decays polynomially in the distance.

A block of length `m` costs at most `2/(c m)`, plus the probability that the block is bad, plus
`m^A` times the decrease of the arrival probability across the block. Disjoint blocks are then
averaged and `m` is taken to be a small power of the distance.
-/
import PairedD1.Avalanche.Statements

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired

open Av

private instance : IsProbabilityMeasure fair := by
  unfold fair
  infer_instance

/-! ### Measurability -/

private lemma meas_count (y : ℤ) (b : Bool) (k : ℕ) :
    Measurable fun l : Lists => ((Finset.range k).filter fun j => l y j = b).card := by
  simp only [Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  have h : Measurable fun l : Lists => l y j :=
    (measurable_pi_apply j).comp (measurable_pi_apply y)
  exact h (measurableSet_singleton b)

private lemma meas_stab {n : ℕ} (η : Fin n → Bool) (u : ℤ → ℕ) :
    Measurable fun l : Lists => Stab n η l u := by
  have hin : ∀ y : ℤ, Measurable fun l : Lists => inflow n l u y := by
    intro y
    unfold inflow rights lefts
    refine Measurable.add ?_ ?_ <;> split_ifs
    exacts [meas_count _ true _, measurable_const, meas_count _ false _, measurable_const]
  have hfin : ∀ y : ℤ, Measurable fun l : Lists => final n η l u y := by
    intro y
    unfold final
    exact ((measurable_const.add
      ((measurable_of_countable (fun k : ℕ => (k : ℤ))).comp (hin y))).sub measurable_const)
  unfold Stab
  refine measurable_const.and (measurable_const.and (Measurable.forall fun y =>
    Measurable.imp measurable_const (Measurable.imp measurable_const ?_)))
  exact measurableSet_setOfPred.1 (measurableSet_le (hfin y) measurable_const)

private lemma meas_av {n : ℕ} (η : Fin n → Bool) (x : ℤ) :
    Measurable fun l : Lists => av n η l x := by
  set vec : (Fin n → ℕ) → ℤ → ℕ := fun v y =>
    if h : 1 ≤ y ∧ y ≤ (n : ℤ) then v ⟨(y - 1).toNat, by omega⟩ else 0 with hvec
  have hP : ∀ k : ℕ, Measurable fun l : Lists => ∃ u, Stab n η l u ∧ u x = k := by
    intro k
    have e : (fun l : Lists => ∃ u, Stab n η l u ∧ u x = k)
        = fun l => ∃ v, Stab n η l (vec v) ∧ vec v x = k := by
      funext l
      refine propext ⟨?_, fun ⟨v, hv⟩ => ⟨vec v, hv⟩⟩
      rintro ⟨u, hu, hk⟩
      have huv : vec (fun i => u ((i.1 : ℤ) + 1)) = u := by
        funext y
        by_cases h : 1 ≤ y ∧ y ≤ (n : ℤ)
        · simp only [hvec, dite_eq_left h]
          congr 1
          omega
        · simp only [hvec, dite_eq_right h]
          exact (hu.1 y h).symm
      exact ⟨fun i => u ((i.1 : ℤ) + 1), by rwa [huv], by rwa [huv]⟩
    rw [e]
    exact Measurable.exists fun v => (meas_stab η _).and measurable_const
  refine measurable_of_Iic fun k => ?_
  have e : (fun l => av n η l x) ⁻¹' Set.Iic k
      = {l | (∃ j, j ≤ k ∧ ∃ u, Stab n η l u ∧ u x = j)
          ∨ ∀ j, ¬ ∃ u, Stab n η l u ∧ u x = j} := by
    ext l
    set S : Set ℕ := {j | ∃ u, Stab n η l u ∧ u x = j}
    change sInf S ≤ k ↔ (∃ j, j ≤ k ∧ j ∈ S) ∨ ∀ j, j ∉ S
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    · refine ⟨fun hk => Or.inl ⟨_, hk, Nat.sInf_mem h⟩, fun h' => h'.elim ?_ ?_⟩
      · rintro ⟨j, hj, hjS⟩
        exact (Nat.sInf_le hjS).trans hj
      · exact fun h' => absurd (Nat.sInf_mem h) (h' _)
  rw [e]
  exact measurableSet_setOfPred.2 (Measurable.or
    (Measurable.exists fun j => measurable_const.and (hP j))
    (Measurable.forall fun j => (hP j).not))

private lemma meas_arr {n : ℕ} (η : Fin n → Bool) (x : ℤ) :
    Measurable fun l : Lists => Arr n η l x := by
  have h2 : ∀ (y : ℤ) (b : Bool), Measurable fun l : Lists =>
      ((Finset.range (av n η l y)).filter fun j => l y j = b).card := by
    intro y b
    have : Measurable fun p : Lists × ℕ =>
        ((Finset.range p.2).filter fun j => p.1 y j = b).card :=
      measurable_from_prod_countable_left fun k => meas_count y b k
    exact this.comp (measurable_id.prodMk (meas_av η y))
  have h3 : Measurable fun l : Lists => inflow n l (av n η l) x := by
    unfold inflow rights lefts
    refine Measurable.add ?_ ?_ <;> split_ifs
    exacts [h2 _ true, measurable_const, h2 _ false, measurable_const]
  unfold Arr
  exact measurableSet_setOfPred.1
    (measurableSet_le measurable_const (measurable_const.add h3))

private lemma meas_arr_set (n : ℕ) (x : ℤ) :
    MeasurableSet {p : (Fin n → Bool) × Lists | Arr n p.1 p.2 x} :=
  measurableSet_setOfPred.2 (measurable_from_prod_countable_right fun η => meas_arr η x)

/-! ### Lists glued at a site -/

private lemma splice_mp (a : ℤ) :
    MeasurePreserving (fun p : Lists × Lists => Av.splice a p.1 p.2) (fair.prod fair) fair := by
  have hm : Measurable fun p : Lists × Lists => Av.splice a p.1 p.2 := by
    refine measurable_pi_iff.2 fun y => ?_
    unfold Av.splice
    split_ifs
    exacts [(measurable_pi_apply y).comp measurable_fst,
      (measurable_pi_apply y).comp measurable_snd]
  refine ⟨hm, ?_⟩
  conv_rhs => unfold fair
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have e : (fun p : Lists × Lists => Av.splice a p.1 p.2) ⁻¹' Set.pi ↑s t
      = Set.pi ↑(s.filter fun y => y < a) t ×ˢ Set.pi ↑(s.filter fun y => ¬ y < a) t := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_filter,
      Set.mem_ofPred_eq, Finset.mem_coe]
    unfold Av.splice
    constructor
    · intro h
      exact ⟨fun y hy => by simpa [hy.2] using h y hy.1,
        fun y hy => by simpa [hy.2] using h y hy.1⟩
    · intro h y hy
      split_ifs with hya
      exacts [h.1 y ⟨hy, hya⟩, h.2 y ⟨hy, hya⟩]
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i), e,
    Measure.prod_prod]
  unfold fair
  rw [Measure.infinitePi_pi _ fun i _ => ht i,
    Measure.infinitePi_pi _ fun i _ => ht i,
    Finset.prod_filter_mul_prod_filter_not]

private lemma glue_mp (n : ℕ) [IsProbabilityMeasure (pile n)] (a : ℤ) :
    MeasurePreserving
      (fun w : ((Fin n → Bool) × Lists) × Lists => (w.1.1, Av.splice a w.1.2 w.2))
      (((pile n).prod fair).prod fair) ((pile n).prod fair) :=
  ((MeasurePreserving.id (pile n)).prod (splice_mp a)).comp
    (measurePreserving_prodAssoc (pile n) fair fair)

/-- The probability of an arrival at `x` given the lists left of `a` and the configuration. -/
private noncomputable def given (n : ℕ) (a x : ℤ) (z : (Fin n → Bool) × Lists) : ℝ :=
  fair.real {r | Arr n z.1 (Av.splice a z.2 r) x}

private lemma meas_given (n : ℕ) [IsProbabilityMeasure (pile n)] (a x : ℤ) :
    Measurable (given n a x) :=
  (measurable_measure_prodMk_left
    ((glue_mp n a).measurable (meas_arr_set n x))).ennreal_toReal

private lemma int_given (n : ℕ) [IsProbabilityMeasure (pile n)] (a x : ℤ) :
    Integrable (given n a x) ((pile n).prod fair) := by
  refine Integrable.of_bound (meas_given n a x).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => ?_)
  unfold given
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private lemma q_eq (n : ℕ) [IsProbabilityMeasure (pile n)] (a x : ℤ) :
    q n x = ∫ z, given n a x z ∂(pile n).prod fair := by
  have hS := (glue_mp n a).measurable (meas_arr_set n x)
  unfold q given Measure.real
  rw [← (glue_mp n a).measure_preimage (meas_arr_set n x).nullMeasurableSet,
    Measure.prod_apply hS]
  exact (integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)).symm

/-! ### Arrivals are ordered -/

private lemma order (hAB : AvalancheBasics) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ l ∂fair, ∀ (η : Fin n → Bool) (x y : ℤ), 1 ≤ x → x ≤ y → y ≤ n →
      Arr n η l y → Arr n η l x := by
  obtain ⟨-, -, h3, -⟩ := hAB n hn
  filter_upwards [ae_all_iff.2 h3] with l hl η x y hx hxy
  induction y, hxy using Int.leInduction with
  | base => exact fun _ h => h
  | succ y hxy ih =>
    intro hyn h
    exact ih (by omega) (hl η y (by omega) (by omega) h)

private lemma q_anti (hAB : AvalancheBasics) {n : ℕ} {x y : ℤ} (hn : 1 ≤ n) (hx : 1 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ n) : q n y ≤ q n x := by
  have := (hAB n hn).1
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have h := (Measure.quasiMeasurePreserving_snd (μ := pile n) (ν := fair)).ae (order hAB hn)
  exact h.mono fun p hp hpy => hp p.1 x y hx hxy hy hpy

/-! ### One block -/

private lemma block {n m g : ℕ} {a : ℤ} {c A : ℝ} (hAB : AvalancheBasics) (hm : 1 ≤ m)
    (ha : 2 ≤ a) (ham : a + m ≤ n + 1) (hc : 0 < c)
    (hE : ∀ η : Fin n → Bool, Good m a g η → ∀ᵐ L ∂fair,
      1 - (m : ℝ) ^ (-A) ≤ pb n m a η L →
        ENNReal.ofReal (c * (m : ℝ) ^ 2)
          ≤ ∫⁻ r, ∑ y ∈ Finset.Ico a (a + m), (av n η (Av.splice a L r) y : ℝ≥0∞) ∂fair) :
    q n a ≤ (pile n).real {η | ¬ Good m a g η} + 2 / (c * m)
      + (m : ℝ) ^ A * (q n a - q n (a + m - 1)) := by
  have hn : 1 ≤ n := by omega
  have han : a ≤ n := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hpile, -, -, h4, h5⟩ := hAB n hn
  obtain ⟨P, hP⟩ : ∃ P, P = (pile n).prod fair := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ f, f = given n a a := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ f, f = given n a (a + m - 1) := ⟨_, rfl⟩
  have h01 : ∀ᵐ L ∂fair, ∀ η : Fin n → Bool, α (η, L) = 0 ∨ α (η, L) = 1 := by
    refine ae_all_iff.2 fun η => (h4 η a ha han).mono fun L hL => ?_
    by_cases h : fair {r | Arr n η (Av.splice a L r) a} = 0
    · left
      simp [hα, given, Measure.real, h]
    · right
      obtain ⟨r, hr, hr'⟩ :=
        Measure.exists_mem_of_measure_ne_zero_of_ae h (ae_restrict_of_ae hL)
      have : {r | Arr n η (Av.splice a L r) a} =ᵐ[fair] (Set.univ : Set Lists) :=
        hr'.mono fun r' h => propext ⟨fun _ => trivial, fun _ => h.1 hr⟩
      rw [hα]
      change fair.real {r | Arr n η (Av.splice a L r) a} = 1
      rw [Measure.real, measure_congr this, measure_univ, ENNReal.toReal_one]
  have hle : ∀ᵐ L ∂fair, ∀ η : Fin n → Bool, p (η, L) ≤ α (η, L) := by
    have h := (splice_mp a).quasiMeasurePreserving.ae (order hAB hn)
    filter_upwards [Measure.ae_ae_of_ae_prod h] with L hL η
    rw [hα, hp]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    exact hL.mono fun r hr hb => hr η a (a + m - 1) (by omega) (by omega) (by omega) hb
  obtain ⟨B, hB⟩ : ∃ B : Set ((Fin n → Bool) × Lists),
    B = {η | ¬ Good m a g η} ×ˢ Set.univ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Set ((Fin n → Bool) × Lists),
    S = {z | Good m a g z.1 ∧ 1 - (m : ℝ) ^ (-A) ≤ p z} := ⟨_, rfl⟩
  have hBm : MeasurableSet B := by
    rw [hB]
    exact (Set.toFinite _).measurableSet.prod MeasurableSet.univ
  have hSm : MeasurableSet S := by
    rw [hS, hp]
    have h1 : MeasurableSet {z : (Fin n → Bool) × Lists | Good m a g z.1} :=
      measurable_fst (Set.toFinite {η : Fin n → Bool | Good m a g η}).measurableSet
    exact h1.inter (measurableSet_le measurable_const (meas_given n a _))
  obtain ⟨one, hone⟩ : ∃ f : (Fin n → Bool) × Lists → ℝ, f = 1 := ⟨_, rfl⟩
  have hpt : ∀ᵐ z ∂P, α z ≤ B.indicator one z + S.indicator one z
      + (m : ℝ) ^ A * (α z - p z) := by
    rw [hP]
    have h := (Measure.quasiMeasurePreserving_snd (μ := pile n) (ν := fair)).ae (h01.and hle)
    refine h.mono fun z hz => ?_
    have h1 : α z = 0 ∨ α z = 1 := hz.1 z.1
    have h2 : p z ≤ α z := hz.2 z.1
    have hmA : (0 : ℝ) < (m : ℝ) ^ A := Real.rpow_pos_of_pos hm0 _
    have h3 : 0 ≤ (m : ℝ) ^ A * (α z - p z) := mul_nonneg hmA.le (by linarith)
    have h0 : ∀ w, 0 ≤ one w := fun w => by rw [hone]; exact zero_le_one
    have hBn : 0 ≤ B.indicator one z := Set.indicator_nonneg (fun w _ => h0 w) _
    have hSn : 0 ≤ S.indicator one z := Set.indicator_nonneg (fun w _ => h0 w) _
    have hα1 : α z ≤ 1 := by rcases h1 with h | h <;> rw [h]; exact zero_le_one
    by_cases hg : Good m a g z.1
    · by_cases hpz : 1 - (m : ℝ) ^ (-A) ≤ p z
      · have e : S.indicator one z = 1 := by
          rw [Set.indicator_of_mem (show z ∈ S by rw [hS]; exact ⟨hg, hpz⟩), hone]
          rfl
        linarith
      · rcases h1 with h | h
        · linarith
        · have h6 : (m : ℝ) ^ (-A) ≤ α z - p z := by
            rw [h]
            linarith [not_le.1 hpz]
          have h7 := mul_le_mul_of_nonneg_left h6 hmA.le
          rw [Real.rpow_neg hm0.le, mul_inv_cancel₀ hmA.ne'] at h7
          linarith
    · have e : B.indicator one z = 1 := by
        rw [Set.indicator_of_mem (show z ∈ B by rw [hB]; exact ⟨hg, Set.mem_univ _⟩), hone]
        rfl
      linarith
  have hSb : P.real S ≤ 2 / (c * m) := by
    obtain ⟨H, hH⟩ : ∃ H : (Fin n → Bool) × Lists → ℝ≥0∞,
      H = fun w => ∑ y ∈ Finset.Ico a (a + m), (av n w.1 w.2 y : ℝ≥0∞) := ⟨_, rfl⟩
    have hav : ∀ y : ℤ, Measurable fun w : (Fin n → Bool) × Lists => (av n w.1 w.2 y : ℝ≥0∞) :=
      fun y => (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
        (measurable_from_prod_countable_right fun η => meas_av η y)
    have hHm : Measurable H := by
      rw [hH]
      exact Finset.measurable_sum _ fun y _ => hav y
    obtain ⟨G, hG⟩ : ∃ G : (Fin n → Bool) × Lists → ℝ≥0∞,
      G = fun z => ∫⁻ r, H (z.1, Av.splice a z.2 r) ∂fair := ⟨_, rfl⟩
    have hcomp : Measurable fun w : ((Fin n → Bool) × Lists) × Lists =>
        H (w.1.1, Av.splice a w.1.2 w.2) := hHm.comp (glue_mp n a).measurable
    have hGm : Measurable G := by
      rw [hG]
      exact hcomp.lintegral_prod_right'
    have hint : ∫⁻ z, G z ∂P = ∫⁻ w, H w ∂P := by
      rw [hP, hG, ← (glue_mp n a).lintegral_comp hHm]
      exact (lintegral_prod _ hcomp.aemeasurable).symm
    have hHb : ∫⁻ w, H w ∂P ≤ ENNReal.ofReal (2 * m) := by
      rw [hH, lintegral_finsetSum _ fun y _ => hav y]
      refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal 2) fun y hy => ?_).trans_eq ?_
      · rw [Finset.mem_Ico] at hy
        have hy1 : 1 ≤ y := by omega
        have hyn : y ≤ n := by omega
        obtain ⟨hi, he⟩ := h5 y hy1 hyn
        have e : ∫⁻ w, (av n w.1 w.2 y : ℝ≥0∞) ∂P
            = ENNReal.ofReal (∫ w, (av n w.1 w.2 y : ℝ) ∂P) := by
          rw [hP, ofReal_integral_eq_lintegral_ofReal hi
            (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)]
          simp only [ENNReal.ofReal_natCast]
        rw [e, hP, he]
        refine ENNReal.ofReal_le_ofReal ?_
        have hy1' : (1 : ℝ) ≤ y := by exact_mod_cast hy1
        rw [div_le_iff₀ (by positivity)]
        linarith
      · rw [Finset.sum_const, Int.card_Ico, show (a + m - a).toNat = m by omega, nsmul_eq_mul,
          mul_comm (2 : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hmk : ENNReal.ofReal (c * (m : ℝ) ^ 2) * P S ≤ ENNReal.ofReal (2 * m) := by
      have hsub : P S ≤ P {z | ENNReal.ofReal (c * (m : ℝ) ^ 2) ≤ G z} := by
        have h : ∀ᵐ L ∂fair, ∀ η : Fin n → Bool, Good m a g η →
            1 - (m : ℝ) ^ (-A) ≤ pb n m a η L → ENNReal.ofReal (c * (m : ℝ) ^ 2) ≤ G (η, L) :=
          ae_all_iff.2 fun η => Filter.eventually_imp_distrib_left.2 fun hη => by
            rw [hG, hH]
            exact hE η hη
        rw [hP]
        refine measure_mono_ae
          (((Measure.quasiMeasurePreserving_snd (μ := pile n) (ν := fair)).ae h).mono
            fun z hz hzS => by
              have h' : z ∈ S := hzS
              rw [hS, hp] at h'
              exact hz z.1 h'.1 h'.2)
      calc ENNReal.ofReal (c * (m : ℝ) ^ 2) * P S
          ≤ ENNReal.ofReal (c * (m : ℝ) ^ 2)
              * P {z | ENNReal.ofReal (c * (m : ℝ) ^ 2) ≤ G z} := mul_le_mul' le_rfl hsub
        _ ≤ ∫⁻ z, G z ∂P := mul_meas_ge_le_lintegral hGm _
        _ ≤ ENNReal.ofReal (2 * m) := hint.le.trans hHb
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmk
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h
    change c * (m : ℝ) ^ 2 * P.real S ≤ 2 * m at h
    rw [le_div_iff₀ (mul_pos hc hm0)]
    refine le_of_mul_le_mul_right ?_ hm0
    linear_combination h
  have hPprob : IsProbabilityMeasure P := by
    rw [hP]
    infer_instance
  have hαi : Integrable α P := by
    rw [hα, hP]
    exact int_given n a a
  have hpi : Integrable p P := by
    rw [hp, hP]
    exact int_given n a _
  have h1i : Integrable one P := by
    rw [hone]
    exact integrable_const (1 : ℝ)
  have hBi : Integrable (B.indicator one) P := h1i.indicator hBm
  have hSi : Integrable (S.indicator one) P := h1i.indicator hSm
  have hBS : Integrable (fun z => B.indicator one z + S.indicator one z) P := hBi.add hSi
  have hd : Integrable (fun z => (m : ℝ) ^ A * (α z - p z)) P := (hαi.sub hpi).const_mul _
  have h := integral_mono_ae hαi (hBS.add hd) hpt
  simp only [Pi.add_apply] at h
  rw [integral_add hBS hd, integral_add hBi hSi, integral_const_mul,
    integral_sub hαi hpi, hone, integral_indicator_one hBm,
    integral_indicator_one hSm] at h
  have hqa : ∫ z, α z ∂P = q n a := by
    rw [hα, hP]
    exact (q_eq n a a).symm
  have hqb : ∫ z, p z ∂P = q n (a + m - 1) := by
    rw [hp, hP]
    exact (q_eq n a _).symm
  rw [hqa, hqb] at h
  have hBv : P.real B = (pile n).real {η | ¬ Good m a g η} := by
    rw [hP, hB, measureReal_prod_prod, probReal_univ, mul_one]
  rw [hBv] at h
  linarith

/-! ### The block moved to the first site -/

private lemma good_shift {n m : ℕ} {a : ℤ} (g : ℕ) (η : Fin n → Bool) (hm : 1 ≤ m)
    (ha : 2 ≤ a) (ham : a + m ≤ n + 1) :
    Good m a g η ↔ Good m 1 g (part (a - 1).toNat m η) := by
  have hocc : ∀ x : ℤ, 1 ≤ x → x ≤ m →
      occ (part (a - 1).toNat m η) x = occ η (x + (a - 1)) := by
    intro x h1 h2
    have h3 : (a - 1).toNat + (x - 1).toNat < n := by omega
    have h4 : 1 ≤ x + (a - 1) ∧ x + (a - 1) ≤ n := by omega
    unfold occ part
    rw [dite_eq_left ⟨h1, h2⟩, dite_eq_left h4, dite_eq_left h3]
    congr 3
    change (a - 1).toNat + (x - 1).toNat = (x + (a - 1) - 1).toNat
    omega
  have hlen : (middle m a η).length = (middle m 1 (part (a - 1).toNat m η)).length := by
    unfold middle
    simp only [List.length_reverse, Finset.length_sort]
    have e : ((Finset.Icc a (a + m)).filter fun x =>
          (m : ℤ) ≤ 2 * (x - a) ∧ 4 * (x - a) ≤ 3 * m ∧ occ η x = 1)
        = ((Finset.Icc 1 (1 + (m : ℤ))).filter fun x =>
          (m : ℤ) ≤ 2 * (x - 1) ∧ 4 * (x - 1) ≤ 3 * m
            ∧ occ (part (a - 1).toNat m η) x = 1).map (addRightEmbedding (a - 1)) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_Icc, addRightEmbedding_apply]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨x - (a - 1), ⟨by omega, by omega, by omega, ?_⟩, by omega⟩
        rw [hocc _ (by omega) (by omega), sub_add_cancel]
        exact h4
      · rintro ⟨y, ⟨h1, h2, h3, h4⟩, rfl⟩
        refine ⟨by omega, by omega, by omega, ?_⟩
        rwa [hocc y (by omega) (by omega)] at h4
    rw [e, Finset.card_map]
  unfold Good
  rw [hlen]
  refine and_congr_right fun _ => ⟨fun h y hy hyg => ?_, fun h y hy hyg => ?_⟩
  · obtain ⟨z, h1, h2, h3⟩ := h (y + (a - 1)) (by omega) (by omega)
    refine ⟨z - (a - 1), by omega, by omega, ?_⟩
    rw [hocc _ (by omega) (by omega), sub_add_cancel]
    exact h3
  · obtain ⟨z, h1, h2, h3⟩ := h (y - (a - 1)) (by omega) (by omega)
    refine ⟨z + (a - 1), by omega, by omega, ?_⟩
    rwa [hocc z (by omega) (by omega)] at h3

/-! ### The average over disjoint blocks -/

theorem EndPiece_holds : EndPiece := by
  intro hAB hE hF hB
  obtain ⟨C0, C1, hC0, hC1, hbad⟩ := hB
  obtain ⟨c, A, m0, hc, hA, hearly⟩ := hE C0 hC0
  obtain ⟨Cf, hCf, hfreq⟩ := hF
  set γ : ℝ := 1 / (A + 2) with hγdef
  have hγ : 0 < γ := by positivity
  have hγA : γ * (A + 2) = 1 := by
    rw [hγdef]
    field_simp
  have hγ2 : γ * 2 ≤ 1 := by nlinarith
  set ε : ℝ := γ * A with hεdef
  have hε : 0 < ε := mul_pos hγ hA
  have hε1 : ε ≤ 1 := by nlinarith
  set M : ℕ := max m0 1 with hM
  set K : ℝ := 4 / c + 2 * Cf * Real.sqrt C1 + 8 * Cf / ε + 4 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨γ, K + (M + 3), hγ, by positivity, fun n R hR hRn => ?_⟩
  have hn : 1 ≤ n := by omega
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  set s : ℝ := (R : ℝ) ^ γ with hsdef
  have hs : 0 < s := Real.rpow_pos_of_pos hR0 _
  rw [Real.rpow_neg hR0.le, ← hsdef, ← div_eq_mul_inv, le_div_iff₀ hs]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  by_cases hsB : s < M + 3
  · have := (hAB n hn).1
    have h1 : q n R ≤ 1 := measureReal_le_one
    have h2 : q n R * s ≤ 1 * (M + 3) := mul_le_mul h1 hsB.le hs.le zero_le_one
    linarith
  rw [not_lt] at hsB
  suffices h : q n R ≤ K / s by
    rw [le_div_iff₀ hs] at h
    linarith
  set m : ℕ := ⌊s⌋₊ with hmdef
  have hMm : M ≤ m := Nat.le_floor (by linarith)
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hMm
  have hm0m : m0 ≤ m := (le_max_left _ _).trans hMm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hms : (m : ℝ) ≤ s := Nat.floor_le hs.le
  have hsm : s ≤ 2 * m := by
    have : s < m + 1 := Nat.lt_floor_add_one s
    linarith
  have hs2 : s ^ 2 ≤ R := by
    rw [← Real.rpow_natCast s 2, hsdef, ← Real.rpow_mul hR0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hR1 hγ2).trans_eq (Real.rpow_one _)
  have hmR : m + 1 ≤ R := by
    have h1 : (m : ℝ) + 1 ≤ R := by nlinarith
    exact_mod_cast h1
  set T : ℕ := (R - 1) / m with hTdef
  have hT : 1 ≤ T := (Nat.one_le_div_iff hm1).2 (by omega)
  have hTm : T * m ≤ R - 1 := Nat.div_mul_le_self _ _
  have hRT : R ≤ 4 * (m * T) := by
    have h1 : R - 1 < m * (T + 1) := Nat.lt_mul_div_succ (R - 1) hm1
    have h2 : m ≤ m * T := Nat.le_mul_of_pos_right m hT
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set E : Set (Fin m → Bool) := {x | ¬ Good m 1 (gap C0 m) x} with hEdef
  set f : ℕ → ℝ := fun j => q n ((1 + j * m : ℕ) : ℤ) with hf
  have hj : ∀ j ∈ Finset.range T, q n R ≤ 2 / (c * m) + pat n (1 + j * m) m E
      + (m : ℝ) ^ A * (f j - f (j + 1)) := by
    intro j hj
    have hjm : j * m + m ≤ T * m := by
      have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (Finset.mem_range.1 hj))
      rwa [Nat.succ_mul] at this
    set a : ℤ := ((2 + j * m : ℕ) : ℤ) with hadef
    have ha : 2 ≤ a := by omega
    have ham : a + m ≤ n + 1 := by omega
    have hb := block (g := gap C0 m) (c := c) (A := A) hAB hm1 ha ham hc
      fun η hη => hearly n m a η hm0m ha ham hη
    have h1 : q n R ≤ q n a := q_anti hAB hn (by omega) (by omega) (by omega)
    have h2 : q n a ≤ f j := q_anti hAB hn (by omega) (by omega) (by omega)
    have e : q n (a + m - 1) = f (j + 1) := by
      simp only [hf]
      congr 1
      rw [hadef]
      push_cast
      ring
    have e2 : (pile n).real {η | ¬ Good m a (gap C0 m) η} = pat n (1 + j * m) m E := by
      unfold pat pile
      congr 1
      ext η
      change ¬ Good m a (gap C0 m) η ↔ ¬ Good m 1 (gap C0 m) (part (1 + j * m) m η)
      rw [good_shift (gap C0 m) η hm1 ha ham, show (a - 1).toNat = 1 + j * m by omega]
    rw [e, e2] at hb
    have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 (f (j + 1)))
      (Real.rpow_nonneg hm0.le A)
    linarith
  have hsum := Finset.sum_le_sum hj
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    ← Finset.mul_sum, Finset.sum_range_sub' f T, Finset.card_range, nsmul_eq_mul,
    nsmul_eq_mul] at hsum
  have htel : f 0 - f T ≤ 1 := by
    have := (hAB n hn).1
    have h1 : f 0 ≤ 1 := measureReal_le_one
    have h2 : 0 ≤ f T := measureReal_nonneg
    linarith
  set Sp : ℝ := ∑ j ∈ Finset.range T, pat n (1 + j * m) m E with hSp
  have havg : q n R ≤ 2 / (c * m) + Sp / T + (m : ℝ) ^ A / T := by
    have h1 := mul_le_mul_of_nonneg_left htel (Real.rpow_nonneg hm0.le A)
    have h2 : q n R * T ≤ (2 / (c * m) + Sp / T + (m : ℝ) ^ A / T) * T := by
      rw [add_mul, add_mul, div_mul_cancel₀ _ hT0.ne', div_mul_cancel₀ _ hT0.ne']
      linarith
    exact le_of_mul_le_mul_right h2 hT0
  have hfq : Sp / T ≤ Cf * m * Real.sqrt (pat m 0 m E) + Cf * Real.log (2 * R) / T :=
    hfreq n m T 1 R hm1 hT (by omega) hRn E
  have hpat0 : pat m 0 m E = (pile m).real E := by
    unfold pat pile
    congr 1
    ext y
    have : part 0 m y = y := by
      funext j
      simp [part]
    rw [Set.mem_ofPred_eq, this]
  have hsq : Real.sqrt (pat m 0 m E) ≤ Real.sqrt C1 * ((m : ℝ) ^ 3)⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [hpat0, mul_pow, Real.sq_sqrt hC1.le]
    refine (hbad m hm1).trans_eq ?_
    rw [Real.rpow_neg hm0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      inv_pow, ← pow_mul]
  have hinv : (m : ℝ)⁻¹ ≤ 2 / s := by
    rw [inv_eq_one_div, div_le_div_iff₀ hm0 hs]
    linarith
  have t1 : 2 / (c * m) ≤ 4 / c / s := by
    calc 2 / (c * m) = 2 / c * (m : ℝ)⁻¹ := by field_simp
      _ ≤ 2 / c * (2 / s) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 4 / c / s := by ring
  have t2 : Cf * m * Real.sqrt (pat m 0 m E) ≤ 2 * Cf * Real.sqrt C1 / s := by
    calc Cf * m * Real.sqrt (pat m 0 m E)
        ≤ Cf * m * (Real.sqrt C1 * ((m : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Cf * Real.sqrt C1 * ((m : ℝ) ^ 2)⁻¹ := by field_simp
      _ ≤ Cf * Real.sqrt C1 * (m : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hm0 (le_self_pow₀ hm1' two_ne_zero))
            (by positivity)
      _ ≤ Cf * Real.sqrt C1 * (2 / s) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * Cf * Real.sqrt C1 / s := by ring
  set u : ℝ := s ^ A with hudef
  have hu : 0 < u := Real.rpow_pos_of_pos hs _
  have hRu : (R : ℝ) = u * s ^ 2 := by
    have h1 : s ^ (A + 2) = R := by
      rw [hsdef, ← Real.rpow_mul hR0.le, hγA, Real.rpow_one]
    rw [← h1, Real.rpow_add hs, hudef]
    norm_num
  have hTinv : (T : ℝ)⁻¹ ≤ 4 / (u * s) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hT0 (mul_pos hu hs), one_mul]
    have h1 : (R : ℝ) ≤ 4 * (m * T) := by exact_mod_cast hRT
    have h2 : (R : ℝ) ≤ 4 * (s * T) :=
      h1.trans (by linarith [mul_le_mul_of_nonneg_right hms hT0.le])
    refine le_of_mul_le_mul_right ?_ hs
    calc u * s * s = R := by rw [hRu]; ring
      _ ≤ 4 * (s * T) := h2
      _ = 4 * T * s := by ring
  have hmu : (m : ℝ) ^ A ≤ u := Real.rpow_le_rpow hm0.le hms hA.le
  have t4 : (m : ℝ) ^ A / T ≤ 4 / s := by
    calc (m : ℝ) ^ A / T = (m : ℝ) ^ A * (T : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ u * (4 / (u * s)) := mul_le_mul hmu hTinv (by positivity) hu.le
      _ = 4 / s := by field_simp
  have hlog : Real.log (2 * R) ≤ 2 * u / ε := by
    refine (Real.log_le_rpow_div (by positivity) hε).trans ?_
    have h1 : (2 * (R : ℝ)) ^ ε = 2 ^ ε * u := by
      rw [Real.mul_rpow (by norm_num) hR0.le, hudef, hsdef, ← Real.rpow_mul hR0.le]
    have h2 : (2 : ℝ) ^ ε ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hε1).trans_eq (Real.rpow_one _)
    rw [h1]
    gcongr
  have t3 : Cf * Real.log (2 * R) / T ≤ 8 * Cf / ε / s := by
    have hl0 : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
    calc Cf * Real.log (2 * R) / T = Cf * (Real.log (2 * R) * (T : ℝ)⁻¹) := by ring
      _ ≤ Cf * (2 * u / ε * (4 / (u * s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hlog hTinv (by positivity) (by positivity))
            hCf.le
      _ = 8 * Cf / ε / s := by
          field_simp
          ring
  have eK : K / s = 4 / c / s + 2 * Cf * Real.sqrt C1 / s + 8 * Cf / ε / s + 4 / s := by
    rw [hK]
    ring
  linarith

end ArwPaired
