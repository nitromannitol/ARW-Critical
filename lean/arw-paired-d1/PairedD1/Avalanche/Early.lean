/-
`EarlyPiece`: on a good block where an arrival at the far end is very likely, the avalanche makes
many departures in the block. The artificial walkers are long with a fixed probability, and off a
rare set their departures stay below the true ones.
-/
import PairedD1.Avalanche.Statements
import PairedD1.Avalanche.ExcShared

open Filter MeasureTheory ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired

open Av

/-! ### The size of the gap -/

private lemma early_gap (C0 : ℝ) (hC0 : 0 < C0) :
    ∀ᶠ m : ℕ in atTop, 8 * gap C0 m < m ∧ 1 ≤ gap C0 m := by
  have h := Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / (32 * C0) by positivity)
  have h2 : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  filter_upwards [h2.eventually h, eventually_ge_atTop 17] with m hm h17
  have h17' : (17 : ℝ) ≤ m := by exact_mod_cast h17
  have hlog : 0 < Real.log (2 * m) := Real.log_pos (by linarith)
  simp only [id, Real.norm_eq_abs] at hm
  rw [abs_of_pos hlog, abs_of_pos (by linarith : (0 : ℝ) < 2 * m)] at hm
  have h3 : C0 * Real.log (2 * m) ≤ m / 16 := by
    have := mul_le_mul_of_nonneg_left hm hC0.le
    have e : C0 * (1 / (32 * C0) * (2 * (m : ℝ))) = m / 16 := by
      field_simp
      ring
    linarith
  have h4 : (gap C0 m : ℝ) < C0 * Real.log (2 * m) + 1 :=
    Nat.ceil_lt_add_one (mul_pos hC0 hlog).le
  have h5 : 0 < gap C0 m := Nat.ceil_pos.2 (mul_pos hC0 hlog)
  refine ⟨?_, h5⟩
  have : (8 : ℝ) * gap C0 m < m := by linarith
  exact_mod_cast this

private lemma early_pow (C0 : ℝ) (hC0 : 0 < C0) (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℝ) ^ (gap C0 m + 2)
      ≤ 8 * (2 : ℝ) ^ (C0 * Real.log 2) * (m : ℝ) ^ (C0 * Real.log 2) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  have h4 : (gap C0 m : ℝ) ≤ C0 * Real.log (2 * m) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hC0.le hlog)).le
  have h5 : (2 : ℝ) ^ (C0 * Real.log (2 * m)) = (2 * (m : ℝ)) ^ (C0 * Real.log 2) := by
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h5
  have h6 : (2 : ℝ) ^ (gap C0 m + 2) ≤ (2 : ℝ) ^ (C0 * Real.log (2 * m) + 3) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    push_cast
    linarith
  refine h6.trans_eq ?_
  rw [Real.rpow_add two_pos, h5]
  norm_num
  ring

/-! ### Measurability of the avalanche -/

private lemma early_meas_av {n : ℕ} (η : Fin n → Bool) (y : ℤ) :
    Measurable fun l => av n η l y := by
  unfold av
  refine Xc.meas_sInf _ fun k => ?_
  have e : {l : Lists | k ∈ {k | ∃ u, Stab n η l u ∧ u y = k}}
      = ⋃ u ∈ {w : ℤ → ℕ | ∀ z ∉ Finset.Icc 1 (n : ℤ), w z = 0},
          {l | Stab n η l u ∧ u y = k} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hu, hk⟩
      exact ⟨u, fun z hz => hu.1 z (by simpa only [Finset.mem_Icc] using hz), hu, hk⟩
    · rintro ⟨u, -, hu⟩
      exact ⟨u, hu⟩
  rw [e]
  refine MeasurableSet.biUnion (Xc.countable_supp _) fun u _ => ?_
  by_cases h : (∀ x, ¬ (1 ≤ x ∧ x ≤ (n : ℤ)) → u x = 0) ∧ (∀ x, Even (u x)) ∧ u y = k
  · have e2 : {l : Lists | Stab n η l u ∧ u y = k}
        = ⋂ x : ℤ, ⋂ _ : 1 ≤ x, ⋂ _ : x ≤ (n : ℤ), {l | final n η l u x ≤ 1} := by
      ext l
      simp only [Stab, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h' => h'.1.2.2, fun h' => ⟨⟨h.1, h.2.1, h'⟩, h.2.2⟩⟩
    rw [e2]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      Xc.meas_final (n : ℤ) x η u measurableSet_Iic
  · have e2 : {l : Lists | Stab n η l u ∧ u y = k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun l h' => h ⟨h'.1.1, h'.1.2.1, h'.2⟩
    rw [e2]
    exact MeasurableSet.empty

/-! ### The artificial procedure -/

private lemma early_mid {n m : ℕ} {a : ℤ} {η : Fin n → Bool} {x : ℤ} (hx : x ∈ middle m a η) :
    (m : ℤ) ≤ 2 * (x - a) ∧ 4 * (x - a) ≤ 3 * m := by
  unfold middle at hx
  rw [List.mem_reverse, Finset.mem_sort, Finset.mem_filter] at hx
  exact ⟨hx.2.1, hx.2.2.1⟩

private lemma early_inv (a : ℤ) (l : Lists) (m : ℕ) (xs : List ℤ)
    (hxs : ∀ x ∈ xs, 4 * (x - a) ≤ 3 * m) (k : ℕ) :
    (∀ x ∈ (art a l xs k).1, x ∈ xs) ∧
      ∀ y, (art a l xs k).2.2 y ≠ 0 → a ≤ y ∧ 4 * (y - a) ≤ 3 * m := by
  induction k with
  | zero => exact ⟨fun x h => h, fun y h => absurd rfl h⟩
  | succ k ih =>
    rw [show art a l xs (k + 1) = artStep a l (art a l xs k) from
      Function.iterate_succ_apply' _ _ _]
    generalize art a l xs k = s at ih ⊢
    obtain ⟨w, p, d⟩ := s
    cases w with
    | nil => exact ih
    | cons x rest =>
      simp only [artStep]
      split_ifs with h1 h2
      · refine ⟨ih.1, fun y hy => ?_⟩
        by_cases hyp : y = p
        · subst hyp
          have := hxs x (ih.1 x List.mem_cons_self)
          exact ⟨h1.1, by omega⟩
        · exact ih.2 y (by simpa only [Function.update_of_ne hyp] using hy)
      · exact ⟨fun z hz => ih.1 z (List.mem_cons_of_mem _ hz), ih.2⟩
      · exact ih

private lemma early_sum_step (a : ℤ) (l : Lists) (s : List ℤ × ℤ × (ℤ → ℕ)) (I : Finset ℤ) :
    ∑ y ∈ I, (artStep a l s).2.2 y ≤ ∑ y ∈ I, s.2.2 y + 1 := by
  obtain ⟨w, p, d⟩ := s
  cases w with
  | nil => exact Nat.le_succ _
  | cons x rest =>
    simp only [artStep]
    split_ifs
    · have e : ∀ y, Function.update d p (d p + 1) y = d y + if y = p then 1 else 0 := by
        intro y
        by_cases h : y = p
        · subst h
          simp
        · simp [h]
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq']
      split_ifs <;> omega
    · exact Nat.le_succ _
    · exact Nat.le_succ _

/-- While the artificial departures are few and there is no exception, they stay below the true
ones. -/
private lemma early_dom {n m : ℕ} {a : ℤ} {η : Fin n → Bool} {l : Lists}
    (h3 : ArtificialStep) (ha : 2 ≤ a) (ham : a + m ≤ n + 1)
    (hu : Stab n η l (av n η l)) (T : ℝ) (hT : T ≤ (m : ℝ) ^ 2)
    (h0 : ∀ v, a ≤ v → 4 * (v - a) ≤ 3 * m → rights l (av n η l) (v - 1) ≠ 0)
    (hE : ∀ v, a < v → 4 * (v - a) ≤ 3 * m → ∀ t ∈ Finset.Icc 1 (m ^ 2), ¬ Exc n a v t η l)
    (k : ℕ) (hk : ∀ j < k,
      ((∑ y ∈ Finset.Ico a (a + m), (art a l (middle m a η) j).2.2 y : ℕ) : ℝ) < T) :
    (art a l (middle m a η) k).2.2 ≤ av n η l := by
  induction k with
  | zero => exact fun y => Nat.zero_le _
  | succ k ih =>
    replace ih := ih fun j hj => hk j (by omega)
    have htot := hk k (Nat.lt_succ_self k)
    have hinv := early_inv a l m (middle m a η) (fun x hx => (early_mid hx).2) k
    have hmv := (h3 n m a η l ha ham).1 k
    rw [show art a l (middle m a η) (k + 1) = artStep a l (art a l (middle m a η) k) from
      Function.iterate_succ_apply' _ _ _]
    generalize art a l (middle m a η) k = s at ih htot hinv hmv ⊢
    obtain ⟨w, p, d⟩ := s
    dsimp only at ih htot hinv hmv
    cases w with
    | nil => exact ih
    | cons x rest =>
      simp only [artStep]
      split_ifs with h1 h2
      · have hx := (early_mid (hinv.1 x List.mem_cons_self)).2
        have hp : 4 * (p - a) ≤ 3 * m := by omega
        obtain ⟨hA, hB⟩ := hmv x rest rfl h1.1 h1.2
        have hleft : ¬ a ≤ p - 1 → rights l d (p - 1) = 0 := by
          intro h
          have h0d : d (p - 1) = 0 := by
            by_contra hc
            exact h (hinv.2 _ hc).1
          simp [rights, h0d]
        have key : d p + 1 ≤ av n η l p := by
          have htd : rights l d (p - 1) ≤ ∑ y ∈ Finset.Ico a (a + m), d y := by
            by_cases h : a ≤ p - 1
            · refine le_trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _)) ?_
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_Ico.2 ⟨h, by omega⟩)
            · rw [hleft h]
              exact Nat.zero_le _
          have htm : rights l d (p - 1) ≤ m ^ 2 := by
            have : ((rights l d (p - 1) : ℕ) : ℝ) < (m : ℝ) ^ 2 :=
              lt_of_le_of_lt (Nat.cast_le.2 htd) (lt_of_lt_of_le htot hT)
            exact_mod_cast this.le
          by_cases hr : rights l d (p - 1) + 1 ≤ rights l (av n η l) (p - 1)
          · exact hA _ hu.2.2 ih hr
          · exfalso
            have hle : rights l (av n η l) (p - 1) ≤ rights l d (p - 1) := by omega
            rcases Nat.eq_zero_or_pos (rights l d (p - 1)) with ht | ht
            · exact h0 p h1.1 hp (by omega)
            · have hap : a < p := by
                by_contra h
                have := hleft (by omega)
                omega
              obtain ⟨hr1, hr2, hr3, hr4⟩ := hB
              refine hE p hap hp _ (Finset.mem_Icc.2 ⟨ht, htm⟩)
                ⟨hr1, fun y => ?_, hr4.trans ?_, hle⟩
              · rcases lt_or_ge y p with hy | hy
                · rw [hr2 y hy]
                  exact ih y
                · rw [hr3 y hy]
                  exact Nat.zero_le _
              · exact Finset.card_le_card
                  (Finset.filter_subset_filter _ (Finset.range_mono (ih p)))
        intro y
        by_cases h : y = p
        · subst h
          simpa using key
        · simpa [Function.update_of_ne h] using ih y
      · exact ih
      · exact ih

/-! ### The proof -/

private lemma early_walks (a : ℤ) (L r : Lists) (ws : List (ℤ × ℤ)) (c : ℤ → ℕ) :
    walks (a - 1) (splice a L r) ws c = walks (a - 1) r ws c :=
  Xc.walks_congr ws (fun _ _ y hy _ => by
    unfold splice
    rw [ite_eq_right (show ¬ y < a by omega)]) c

theorem EarlyPiece_holds : EarlyPiece := by
  intro h1 _ h3 h4 h5 h6 h7 C0 hC0
  obtain ⟨C1, K, hC1, hK, hpar⟩ := h7
  obtain ⟨c1, c', m1, hc1, hc', hc'1, hmany⟩ := h6
  set B := C0 * Real.log 2 with hB
  have hB0 : 0 < B := mul_pos hC0 (Real.log_pos one_lt_two)
  set D := 8 * (2 : ℝ) ^ B with hD
  have hD0 : 0 < D := by positivity
  have hev : ∀ᶠ m : ℕ in atTop, m1 ≤ m ∧ 2 ≤ m ∧ 4 * (1 + C1 * D) / c1 ≤ (m : ℝ) ∧
      8 * gap C0 m < m ∧ 1 ≤ gap C0 m := by
    filter_upwards [eventually_ge_atTop m1, eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * (1 + C1 * D) / c1),
      early_gap C0 hC0] with m e1 e2 e3 e4
    exact ⟨e1, e2, e3, e4⟩
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 hev
  refine ⟨c' * c1 / 2, K + B + 4, m0, by positivity, by positivity,
    fun n m a η hm ha ham hgood => ?_⟩
  obtain ⟨hm1, hm2, hmC, h8g, hg1⟩ := hm0 m hm
  have hn : 1 ≤ n := by omega
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmp : (0 : ℝ) < m := by linarith
  obtain ⟨-, hav, -⟩ := h1 n hn
  have hL1 : ∀ᵐ L ∂fair, ∀ v t, a < v → 4 * (v - a) ≤ 3 * m → 1 ≤ t →
      fair.real {r | Exc n a v t η (splice a L r)}
        ≤ ∑ σ, Lam a v t σ * eProb a v η L σ := by
    refine ae_all_iff.2 fun v => ae_all_iff.2 fun t => ?_
    by_cases h : a < v ∧ 4 * (v - a) ≤ 3 * m ∧ 1 ≤ t
    · filter_upwards [h4 n m a v t η ha ham h.1 h.2.1 h.2.2] with L hL _ _ _
      exact hL
    · exact ae_of_all _ fun L x y z => absurd ⟨x, y, z⟩ h
  have hL2 := h5 n m (gap C0 m) a η ha ham hgood hg1 h8g
  have hL3 := Xc.ae_splice a (fun l => Stab n η l (av n η l)) ((hav η).mono fun l h => h.1)
  filter_upwards [hL1, hL2, hL3] with L hE hBk hS hp
  -- the exceptional set
  set ε := 1 - pb n m a η L with hε
  have hε0 : 0 ≤ ε := by
    have : pb n m a η L ≤ 1 := measureReal_le_one
    linarith
  have hεm : ε ≤ (m : ℝ) ^ (-(K + B + 4)) := by linarith
  set V := (Finset.Icc a (a + m)).filter (fun v => 4 * (v - a) ≤ 3 * m) with hV
  set E : ℤ → Set Lists := fun v =>
    {r | rights (splice a L r) (av n η (splice a L r)) (v - 1) = 0}
      ∪ ⋃ t ∈ Finset.Icc 1 (m ^ 2), {r | a < v ∧ Exc n a v t η (splice a L r)} with hEdef
  have hvb : ∀ v ∈ V, fair.real (E v)
      ≤ (1 + (m : ℝ) ^ 2 * (C1 * (m : ℝ) ^ K * (D * (m : ℝ) ^ B))) * ε := by
    intro v hv
    obtain ⟨hvI, hv4⟩ := Finset.mem_filter.1 hv
    have hva : a ≤ v := (Finset.mem_Icc.1 hvI).1
    have hb := hBk v hva hv4
    have hX : 0 ≤ C1 * (m : ℝ) ^ K * (D * (m : ℝ) ^ B) := by positivity
    have ht : ∀ t ∈ Finset.Icc 1 (m ^ 2),
        fair.real {r | a < v ∧ Exc n a v t η (splice a L r)}
          ≤ C1 * (m : ℝ) ^ K * (D * (m : ℝ) ^ B) * ε := by
      intro t ht
      by_cases hav' : a < v
      swap
      · have : {r : Lists | a < v ∧ Exc n a v t η (splice a L r)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun r h => hav' h.1
        rw [this, measureReal_empty]
        exact mul_nonneg hX hε0
      have ht1 := (Finset.mem_Icc.1 ht).1
      set k := if Odd t then 1 else 2 with hk
      have hk12 : k = 1 ∨ k = 2 := by
        rw [hk]
        split_ifs <;> simp
      have hvam : (v : ℝ) - a ≤ m := by
        have : v - a ≤ (m : ℤ) := by omega
        exact_mod_cast this
      have hva0 : 0 ≤ (v : ℝ) - a := by
        have : (a : ℝ) ≤ v := by exact_mod_cast hva
        linarith
      calc fair.real {r | a < v ∧ Exc n a v t η (splice a L r)}
          ≤ fair.real {r | Exc n a v t η (splice a L r)} := measureReal_mono fun r h => h.2
        _ ≤ ∑ σ, Lam a v t σ * eProb a v η L σ := hE v t hav' hv4 ht1
        _ ≤ ∑ σ, C1 * (m : ℝ) ^ K * (Lam a v k σ * eProb a v η L σ) := by
            refine Finset.sum_le_sum fun σ _ => ?_
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ((hpar a v t σ hav' ht1).trans ?_)
              measureReal_nonneg
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hva0 hvam hK.le) hC1.le)
              measureReal_nonneg
        _ = C1 * (m : ℝ) ^ K * ∑ σ, Lam a v k σ * eProb a v η L σ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C1 * (m : ℝ) ^ K * (2 ^ (gap C0 m + 2) * ε) :=
            mul_le_mul_of_nonneg_left (hb.2 hav' k hk12) (by positivity)
        _ ≤ C1 * (m : ℝ) ^ K * (D * (m : ℝ) ^ B * ε) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (early_pow C0 hC0 m (by omega)) hε0) (by positivity)
        _ = C1 * (m : ℝ) ^ K * (D * (m : ℝ) ^ B) * ε := by ring
    calc fair.real (E v)
        ≤ fair.real {r | rights (splice a L r) (av n η (splice a L r)) (v - 1) = 0}
          + fair.real (⋃ t ∈ Finset.Icc 1 (m ^ 2),
              {r | a < v ∧ Exc n a v t η (splice a L r)}) := measureReal_union_le _ _
      _ ≤ ε + ∑ _t ∈ Finset.Icc 1 (m ^ 2), C1 * (m : ℝ) ^ K * (D * (m : ℝ) ^ B) * ε :=
          add_le_add hb.1 ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum ht))
      _ = _ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          push_cast
          ring
  set P : ℝ := (m : ℝ) ^ K * (m : ℝ) ^ B * (m : ℝ) ^ 2 with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hmr hK.le) (Real.one_le_rpow hmr hB0.le))
    (one_le_pow₀ hmr)
  have hA : (m : ℝ) ^ (-(K + B + 4)) = (P * (m : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hmp.le, Real.rpow_add hmp, Real.rpow_add hmp, hP]
    norm_num
    ring
  have hBad : fair.real (⋃ v ∈ V, E v) ≤ c1 / 2 := by
    have e1 : fair.real (⋃ v ∈ V, E v) ≤ ((m : ℝ) + 1) * ((1 + C1 * D * P) * ε) := by
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hvb).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul,
        show 1 + (m : ℝ) ^ 2 * (C1 * (m : ℝ) ^ K * (D * (m : ℝ) ^ B)) = 1 + C1 * D * P by
          rw [hP]; ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : V.card ≤ m + 1 := (Finset.card_filter_le _ _).trans (by rw [Int.card_Icc]; omega)
      exact_mod_cast this
    have e2 : ((m : ℝ) + 1) * ((1 + C1 * D * P) * ε)
        ≤ (2 * m) * (((1 + C1 * D) * P) * (P * (m : ℝ) ^ 2)⁻¹) := by
      refine mul_le_mul (by linarith) (mul_le_mul ?_ (hA ▸ hεm) hε0 (by positivity))
        (by positivity) (by positivity)
      nlinarith
    have e3 : (2 * (m : ℝ)) * (((1 + C1 * D) * P) * (P * (m : ℝ) ^ 2)⁻¹)
        = 2 * (1 + C1 * D) / m := by
      have : P ≠ 0 := by positivity
      field_simp
    have e4 : 2 * (1 + C1 * D) / (m : ℝ) ≤ c1 / 2 := by
      rw [div_le_iff₀ hmp]
      rw [div_le_iff₀ hc1] at hmC
      linarith
    linarith
  -- the artificial walkers
  have hlen : (middle m a η).length ≤ m := by
    unfold middle
    rw [List.length_reverse, Finset.length_sort]
    refine (Finset.card_le_card (t := Finset.Ico a (a + m)) fun x hx => ?_).trans
      (by rw [Int.card_Ico]; omega)
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    rw [Finset.mem_Ico]
    omega
  have hG := hmany m a (middle m a η) hm1 (fun x hx => early_mid hx) hgood.1 hlen
  set T : ℝ := c' * (m : ℝ) ^ 2 with hT
  have hTm : T ≤ (m : ℝ) ^ 2 := mul_le_of_le_one_left (by positivity) hc'1.le
  set f : Lists → ℝ≥0∞ := fun r =>
    ∑ y ∈ Finset.Ico a (a + m), (av n η (splice a L r) y : ℝ≥0∞) with hf
  have hfm : Measurable f := Finset.measurable_sum _ fun y _ =>
    (measurable_of_countable fun k : ℕ => (k : ℝ≥0∞)).comp
      ((early_meas_av η y).comp ((Xc.splice_meas a).comp measurable_prodMk_left))
  have hS0 : fair.real {r | ¬ Stab n η (splice a L r) (av n η (splice a L r))} = 0 := by
    rw [measureReal_def, ae_iff.1 hS, ENNReal.toReal_zero]
  have hprob : c1 / 2 ≤ fair.real {r | ENNReal.ofReal T ≤ f r} := by
    have hsub : {l | let r := walks (a - 1) l ((middle m a η).map fun x => (x, x + 1)) fun _ => 0
          r.1.map Prod.fst = ((middle m a η).map fun x => x + 1) ∧
            c' * (m : ℝ) ^ 2 ≤ ∑ y ∈ Finset.Icc a (a + m), (r.2 y : ℝ)}
        ⊆ ({r | ENNReal.ofReal T ≤ f r} ∪ ⋃ v ∈ V, E v)
          ∪ {r | ¬ Stab n η (splice a L r) (av n η (splice a L r))} := by
      intro r hr
      by_cases hst : Stab n η (splice a L r) (av n η (splice a L r))
      swap
      · exact Or.inr hst
      left
      by_cases hbad : r ∈ ⋃ v ∈ V, E v
      · exact Or.inr hbad
      left
      have hV' : ∀ v, a ≤ v → 4 * (v - a) ≤ 3 * m → v ∈ V := fun v hv hv4 =>
        Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hv, by omega⟩, hv4⟩
      have h0 : ∀ v, a ≤ v → 4 * (v - a) ≤ 3 * m →
          rights (splice a L r) (av n η (splice a L r)) (v - 1) ≠ 0 := fun v hv hv4 h =>
        hbad (Set.mem_biUnion (hV' v hv hv4) (Or.inl h))
      have hE' : ∀ v, a < v → 4 * (v - a) ≤ 3 * m → ∀ t ∈ Finset.Icc 1 (m ^ 2),
          ¬ Exc n a v t η (splice a L r) := fun v hv hv4 t ht h =>
        hbad (Set.mem_biUnion (hV' v hv.le hv4) (Or.inr (Set.mem_biUnion ht ⟨hv, h⟩)))
      have hK := (h3 n m a η (splice a L r) ha ham).2
      dsimp only at hK
      rw [early_walks] at hK
      obtain ⟨K0, hK0⟩ := hK (by simpa [List.map_map, Function.comp_def] using hr.1)
      have hex : ∃ k, T ≤ ((∑ y ∈ Finset.Ico a (a + m),
          (art a (splice a L r) (middle m a η) k).2.2 y : ℕ) : ℝ) := by
        refine ⟨K0, ?_⟩
        have hinv := early_inv a (splice a L r) m (middle m a η)
          (fun x hx => (early_mid hx).2) K0
        rw [(hK0 K0 le_rfl).2] at hinv ⊢
        rw [Nat.cast_sum]
        refine le_trans hr.2 (Finset.sum_subset Finset.Ico_subset_Icc_self fun y hy hny => ?_).ge
        rw [Nat.cast_eq_zero]
        by_contra hc
        have h' := hinv.2 y hc
        rw [Finset.mem_Ico] at hny
        omega
      have hdom := early_dom h3 ha ham hst T hTm h0 hE' (Nat.find hex)
        (fun j hj => not_le.1 (Nat.find_min hex hj))
      show ENNReal.ofReal T
        ≤ ∑ y ∈ Finset.Ico a (a + m), (av n η (splice a L r) y : ℝ≥0∞)
      rw [← Nat.cast_sum, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (le_trans (Nat.find_spec hex)
        (Nat.cast_le.2 (Finset.sum_le_sum fun y _ => hdom y)))
    have := hG.trans ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl)))
    linarith
  have hM := mul_meas_ge_le_lintegral₀ (μ := fair) hfm.aemeasurable (ENNReal.ofReal T)
  refine le_trans ?_ hM
  rw [show c' * c1 / 2 * (m : ℝ) ^ 2 = T * (c1 / 2) by rw [hT]; ring,
    ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hprob

end ArwPaired
