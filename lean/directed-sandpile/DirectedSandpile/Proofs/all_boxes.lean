/-
Step 4 of Lemma ergodic: from the boxes with rational corners to all boxes.
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.Shared.BoxCount

open Filter Topology

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem all_boxes (C γ : ℝ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (_hγC : γ ≤ C) (m : Finset (Pt d) → ℝ)
    (_h0 : ∀ A, 0 ≤ m A) (hle : ∀ A, m A ≤ C * A.card)
    (hun : ∀ A B, m (A ∪ B) ≤ m A + m B)
    (hrat : ∀ W : Box d, W.IsRat →
      Tendsto (fun R : ℝ => m (W.lattice R) / ((W.lattice R).card : ℝ)) atTop (𝓝 γ)) :
    ∀ W : Box d, Tendsto (fun R : ℝ => m (W.lattice R) / ((W.lattice R).card : ℝ)) atTop (𝓝 γ) := by
  intro W
  have hV : 0 < W.vol := box_vol_pos W
  rw [Metric.tendsto_nhds]
  intro ε hε
  set vin : ℝ → ℝ := fun e => (W.t1 - W.t0 - 2 * e) * ∏ i, (W.hi i - W.lo i - 2 * e) with hvin
  set vout : ℝ → ℝ := fun e => (W.t1 - W.t0 + 2 * e) * ∏ i, (W.hi i - W.lo i + 2 * e) with hvout
  have hin : Tendsto (fun e => C * (1 - vin e / W.vol)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun e => C * (1 - vin e / W.vol) := by simp only [hvin]; fun_prop
    have h := hc.tendsto 0
    have e0 : vin 0 = W.vol := by simp [hvin, Box.vol]
    rwa [e0, div_self hV.ne', sub_self, mul_zero] at h
  have hout : Tendsto (fun e => C * (vout e / W.vol - 1)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun e => C * (vout e / W.vol - 1) := by simp only [hvout]; fun_prop
    have h := hc.tendsto 0
    have e0 : vout 0 = W.vol := by simp [hvout, Box.vol]
    rwa [e0, div_self hV.ne', sub_self, mul_zero] at h
  have hsmall : ∀ a : ℝ, 0 < a → ∀ᶠ e in 𝓝 (0 : ℝ), 2 * e < a := fun a ha => by
    filter_upwards [eventually_lt_nhds (half_pos ha)] with e he
    linarith
  have ev : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ C * (1 - vin e / W.vol) < ε / 2 ∧
      C * (vout e / W.vol - 1) < ε / 2 ∧ 2 * e < W.t1 - W.t0 ∧ ∀ i, 2 * e < W.hi i - W.lo i := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hin.eventually_lt_const (half_pos hε)),
      nhdsWithin_le_nhds (hout.eventually_lt_const (half_pos hε)),
      nhdsWithin_le_nhds (hsmall _ (sub_pos.2 W.t_lt)),
      nhdsWithin_le_nhds (eventually_all.2 fun i => hsmall _ (sub_pos.2 (W.lt i)))]
      with e h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨e, he, hein, heout, het, hex⟩ := ev.exists
  -- the rational boxes inside and outside
  obtain ⟨q0, hq0, hq0'⟩ := exists_rat_btwn (show W.t0 < W.t0 + e by linarith)
  obtain ⟨q1, hq1, hq1'⟩ := exists_rat_btwn (show W.t1 - e < W.t1 by linarith)
  obtain ⟨p0, hp0, hp0'⟩ := exists_rat_btwn (show W.t0 - e < W.t0 by linarith)
  obtain ⟨p1, hp1, hp1'⟩ := exists_rat_btwn (show W.t1 < W.t1 + e by linarith)
  choose a ha ha' using fun i => exists_rat_btwn (show W.lo i < W.lo i + e by linarith)
  choose b hb hb' using fun i => exists_rat_btwn (show W.hi i - e < W.hi i by linarith)
  choose u hu hu' using fun i => exists_rat_btwn (show W.lo i - e < W.lo i by linarith)
  choose v hv hv' using fun i => exists_rat_btwn (show W.hi i < W.hi i + e by linarith)
  let W1 : Box d := ⟨q0, q1, fun i => a i, fun i => b i, by linarith,
    fun i => by linarith [hex i, ha' i, hb i]⟩
  let W2 : Box d := ⟨p0, p1, fun i => u i, fun i => v i, by linarith [W.t_lt],
    fun i => by linarith [W.lt i, hu' i, hv i]⟩
  have hW1 : W1.IsRat := ⟨⟨q0, rfl⟩, ⟨q1, rfl⟩, fun i => ⟨a i, rfl⟩, fun i => ⟨b i, rfl⟩⟩
  have hW2 : W2.IsRat := ⟨⟨p0, rfl⟩, ⟨p1, rfl⟩, fun i => ⟨u i, rfl⟩, fun i => ⟨v i, rfl⟩⟩
  have s1 : W1.Sub W := ⟨hq0.le, hq1'.le, fun i => ⟨(ha i).le, (hb' i).le⟩⟩
  have s2 : W.Sub W2 := ⟨hp0'.le, hp1.le, fun i => ⟨(hu' i).le, (hv i).le⟩⟩
  -- the volumes
  have v1 : vin e ≤ W1.vol := by
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun i _ => by linarith [hex i]) fun i _ => ?_)
      (Finset.prod_nonneg fun i _ => by linarith [hex i]) ?_
    · change W.t1 - W.t0 - 2 * e ≤ (q1 : ℝ) - q0
      linarith
    · change W.hi i - W.lo i - 2 * e ≤ (b i : ℝ) - a i
      linarith [ha' i, hb i]
    · change (0 : ℝ) ≤ (q1 : ℝ) - q0
      linarith
  have v1' : W1.vol ≤ W.vol := by
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_)
      (Finset.prod_nonneg fun i _ => ?_) (sub_pos.2 W.t_lt).le
    · change (q1 : ℝ) - q0 ≤ W.t1 - W.t0
      linarith
    · change (0 : ℝ) ≤ (b i : ℝ) - a i
      linarith [hex i, ha' i, hb i]
    · change (b i : ℝ) - a i ≤ W.hi i - W.lo i
      linarith [ha i, hb' i]
    · change (0 : ℝ) ≤ (b i : ℝ) - a i
      linarith [hex i, ha' i, hb i]
  have v2 : W2.vol ≤ vout e := by
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_)
      (Finset.prod_nonneg fun i _ => ?_) (by linarith [W.t_lt])
    · change (p1 : ℝ) - p0 ≤ W.t1 - W.t0 + 2 * e
      linarith
    · change (0 : ℝ) ≤ (v i : ℝ) - u i
      linarith [W.lt i, hu' i, hv i]
    · change (v i : ℝ) - u i ≤ W.hi i - W.lo i + 2 * e
      linarith [hu i, hv' i]
    · change (0 : ℝ) ≤ (v i : ℝ) - u i
      linarith [W.lt i, hu' i, hv i]
  have v2' : W.vol ≤ W2.vol := by
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun i _ => (sub_pos.2 (W.lt i)).le) fun i _ => ?_)
      (Finset.prod_nonneg fun i _ => (sub_pos.2 (W.lt i)).le) ?_
    · change W.t1 - W.t0 ≤ (p1 : ℝ) - p0
      linarith
    · change W.hi i - W.lo i ≤ (v i : ℝ) - u i
      linarith [hu' i, hv i]
    · change (0 : ℝ) ≤ (p1 : ℝ) - p0
      linarith [W.t_lt]
  -- the ratios of the numbers of points
  have hrc : ∀ V : Box d, Tendsto
      (fun R : ℝ => ((V.lattice R).card : ℝ) / ((W.lattice R).card : ℝ)) atTop
      (𝓝 (V.vol / W.vol)) := fun V => by
    refine ((box_card_tendsto V).div (box_card_tendsto W) hV.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact div_div_div_cancel_right₀ (pow_pos hR _).ne' _ _
  set r := W1.vol / W.vol with hr
  set s := W2.vol / W.vol with hs
  have hr1 : r ≤ 1 := (div_le_one hV).2 v1'
  have hr2 : vin e / W.vol ≤ r := div_le_div_of_nonneg_right v1 hV.le
  have hs1 : 1 ≤ s := (one_le_div hV).2 v2'
  have hs2 : s ≤ vout e / W.vol := div_le_div_of_nonneg_right v2 hV.le
  have hup : Tendsto (fun R : ℝ =>
      m (W1.lattice R) / ((W1.lattice R).card : ℝ) *
          (((W1.lattice R).card : ℝ) / ((W.lattice R).card : ℝ)) +
        C * (1 - ((W1.lattice R).card : ℝ) / ((W.lattice R).card : ℝ))) atTop
      (𝓝 (γ * r + C * (1 - r))) :=
    ((hrat W1 hW1).mul (hrc W1)).add (((hrc W1).const_sub 1).const_mul C)
  have hlo : Tendsto (fun R : ℝ =>
      m (W2.lattice R) / ((W2.lattice R).card : ℝ) *
          (((W2.lattice R).card : ℝ) / ((W.lattice R).card : ℝ)) -
        C * (((W2.lattice R).card : ℝ) / ((W.lattice R).card : ℝ) - 1)) atTop
      (𝓝 (γ * s - C * (s - 1))) :=
    ((hrat W2 hW2).mul (hrc W2)).sub (((hrc W2).sub_const 1).const_mul C)
  have hupl : γ * r + C * (1 - r) < γ + ε := by
    have h1 : γ * r ≤ γ := mul_le_of_le_one_right hγ hr1
    have h2 : C * (1 - r) ≤ C * (1 - vin e / W.vol) := mul_le_mul_of_nonneg_left (by linarith) hC
    linarith
  have hlol : γ - ε < γ * s - C * (s - 1) := by
    have h1 : γ ≤ γ * s := le_mul_of_one_le_right hγ hs1
    have h2 : C * (s - 1) ≤ C * (vout e / W.vol - 1) := mul_le_mul_of_nonneg_left (by linarith) hC
    linarith
  filter_upwards [hup.eventually_lt_const hupl, hlo.eventually_const_lt hlol,
    box_card_pos W, box_card_pos W1, box_card_pos W2, eventually_ge_atTop 0]
    with R h1 h2 hn hn1 hn2 hR
  have sub1 := box_lattice_mono s1 hR
  have sub2 := box_lattice_mono s2 hR
  have key : ∀ A B : Finset (Pt d), A ⊆ B → m B ≤ m A + C * ((B.card : ℝ) - A.card) := by
    intro A B hAB
    have h3 := hun A (B \ A)
    rw [Finset.union_sdiff_of_subset hAB] at h3
    have h4 := hle (B \ A)
    have h5 : (((B \ A).card : ℝ)) + A.card = B.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hAB
    have h6 : (((B \ A).card : ℝ)) = B.card - A.card := by linarith
    rw [h6] at h4
    linarith
  have k1 := key _ _ sub1
  have k2 := key _ _ sub2
  set n := ((W.lattice R).card : ℝ) with hndef
  have e1 : m (W1.lattice R) / ((W1.lattice R).card : ℝ) * (((W1.lattice R).card : ℝ) / n) +
        C * (1 - ((W1.lattice R).card : ℝ) / n) =
      (m (W1.lattice R) + C * (n - (W1.lattice R).card)) / n := by
    have := hn1.ne'
    have := hn.ne'
    field_simp
  have e2 : m (W2.lattice R) / ((W2.lattice R).card : ℝ) * (((W2.lattice R).card : ℝ) / n) -
        C * (((W2.lattice R).card : ℝ) / n - 1) =
      (m (W2.lattice R) - C * ((W2.lattice R).card - n)) / n := by
    have := hn2.ne'
    have := hn.ne'
    field_simp
  rw [e1] at h1
  rw [e2] at h2
  have u1 : m (W.lattice R) / n < γ + ε :=
    (div_le_div_of_nonneg_right k1 hn.le).trans_lt h1
  have u2 : γ - ε < m (W.lattice R) / n :=
    h2.trans_le (div_le_div_of_nonneg_right (by linarith) hn.le)
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end DirectedSandpile
