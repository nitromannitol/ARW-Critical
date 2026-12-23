import OdometerGrowth.InteriorRecurrent

/-!
A layer of deterministic thickness `o(n)`, from the recurrence of the interior.
-/

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped Pointwise ENNReal Classical

noncomputable section

namespace OdometerGrowth

variable {d : ℕ}

private lemma finite_boxZ (r : ℝ) : (boxZ r : Set (Site d)).Finite := by
  refine (Set.Finite.pi' fun _ : Fin d => Set.finite_Icc (-⌈r⌉) ⌈r⌉).subset fun x hx i => ?_
  have h := abs_le.1 ((hx i).trans (Int.le_ceil r))
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private lemma measurableSet_of_eqOn_finite {A : Set (Site d)} (hA : A.Finite)
    {S : Set (Config d)} (hS : ∀ η η' : Config d, (∀ x ∈ A, η x = η' x) → η ∈ S → η' ∈ S) :
    MeasurableSet S := by
  have : Finite A := hA.to_subtype
  let r : Config d → (A → ℤ) := fun η a => η a
  have hr : Measurable r := Measurable.of_eval fun a => measurable_pi_apply (a : Site d)
  have h : S = r ⁻¹' (r '' S) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro η ⟨η', hη', he⟩
    exact hS η' η (fun x hx => congrFun he ⟨x, hx⟩) hη'
  rw [h]
  exact hr (Set.to_countable _).measurableSet

private lemma burnTest_mono {s : Site d → ℤ} {A B : Set (Site d)} (h : A ⊆ B)
    (hB : BurnTest s B) : BurnTest s A :=
  fun D hD hDA => hB D hD fun y hy => h (hDA y hy)

private lemma burnTest_congr {s s' : Site d → ℤ} {A : Set (Site d)} (h : ∀ x ∈ A, s x = s' x)
    (hs : BurnTest s A) : BurnTest s' A := by
  intro D hD hDA
  obtain ⟨x, hx, hle⟩ := hs D hD hDA
  exact ⟨x, hx, h x (hDA x hx) ▸ hle⟩

private lemma wSink_congr {η η' : Config d} {A : Set (Site d)} (h : ∀ x ∈ A, η x = η' x) :
    wSink η A = wSink η' A := by
  have : stabilizingSink η A = stabilizingSink η' A := by
    ext v
    have hv : v ∈ stabilizing η A ↔ v ∈ stabilizing η' A :=
      and_congr_right fun _ => forall₂_congr fun x hx => by rw [h x hx]
    exact and_congr_left fun _ => hv
  rw [wSink, wSink, this]

/-- Both boundary conditions at once, on the part of `A` at distance `t` from the complement. -/
private def Good (η : Config d) (A : Set (Site d)) (t : ℝ) : Prop :=
  BurnTest (sSink η A) (deep A t) ∧ BurnTest (sOpen η A) (deep A t)

private lemma good_congr {η η' : Config d} {A : Set (Site d)} {t : ℝ}
    (h : ∀ x ∈ A, η x = η' x) (hg : Good η A t) : Good η' A t := by
  have hi : A.indicator η = A.indicator η' := Set.indicator_congr h
  refine ⟨burnTest_congr (fun x hx => ?_) hg.1, burnTest_congr (fun x _ => ?_) hg.2⟩
  · simp only [sSink, wSink_congr h, h x hx.1]
  · simp only [sOpen, vOpen, hi]

theorem trimming_of (h13 : InteriorRecurrent) : Trimming := by
  intro d hd P hP c hc hQ
  set G : ℕ → ℕ → Set (Config d) := fun j N =>
    {η | ∀ n : ℕ, N ≤ n → ∀ A : Set (Site d), A ⊆ boxZ (((j : ℝ) + 1) * n) →
      Good η A (1 / ((j : ℝ) + 2) * n)} with hG
  have hGmono : ∀ j, Monotone (G j) := fun j N N' h η hη n hn => hη n (h.trans hn)
  have hGmeas : ∀ j N, MeasurableSet (G j N) := by
    intro j N
    have : G j N = ⋂ n : ℕ, ⋂ _ : N ≤ n,
        ⋂ A ∈ {A : Set (Site d) | A ⊆ boxZ (((j : ℝ) + 1) * n)},
          {η | Good η A (1 / ((j : ℝ) + 2) * n)} := by
      ext η
      simp only [hG, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    refine MeasurableSet.biInter (finite_boxZ _).finite_subsets.countable fun A hA => ?_
    exact measurableSet_of_eqOn_finite ((finite_boxZ _).subset hA)
      fun η η' h hg => good_congr h hg
  have hfull : ∀ j : ℕ, P (⋂ N, (G j N)ᶜ) = 0 := by
    intro j
    refine measure_mono_null (fun η hη => ?_) (ae_iff.1 hQ)
    intro hq
    have h := (h13 d hd η c hc hq).2.2 ((j : ℝ) + 1) (1 / ((j : ℝ) + 2))
      (by positivity) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact Set.mem_iInter.1 hη N hN
  have hN : ∀ j : ℕ, ∃ N, P (G j N)ᶜ ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    intro j
    have ht := tendsto_measure_iInter_atTop (μ := P) (s := fun N => (G j N)ᶜ)
      (fun N => (hGmeas j N).compl.nullMeasurableSet)
      (fun N N' h => Set.compl_subset_compl.2 (hGmono j h)) ⟨0, measure_ne_top _ _⟩
    rw [hfull j] at ht
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ j :=
      pos_iff_ne_zero.2 (pow_ne_zero _ (by simp))
    obtain ⟨N, hN⟩ := (ht.eventually_lt_const hpos).exists
    exact ⟨N, hN.le⟩
  choose N hN using hN
  -- increasing starting points
  set M : ℕ → ℕ := fun j => ∑ i ∈ Finset.range (j + 1), (N i + 1) with hM
  have hNM : ∀ j, N j ≤ M j := by
    intro j
    have := Finset.single_le_sum (f := fun i => N i + 1) (fun _ _ => Nat.zero_le _)
      (Finset.self_mem_range_succ j)
    simp only [hM]
    omega
  have hjM : ∀ j, j ≤ M j := by
    intro j
    have : ∑ _i ∈ Finset.range (j + 1), 1 ≤ M j :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 (N i)
    simp at this
    omega
  set J : ℕ → ℕ := fun n => Nat.findGreatest (fun j => M j ≤ n) n with hJ
  have hJge : ∀ j n, M j ≤ n → j ≤ J n ∧ M (J n) ≤ n := by
    intro j n h
    have hj : j ≤ n := (hjM j).trans h
    exact ⟨Nat.le_findGreatest hj h, Nat.findGreatest_spec (P := fun j => M j ≤ n) hj h⟩
  set k : ℕ → ℕ := fun n => ⌈(n : ℝ) / ((J n : ℝ) + 2)⌉₊ with hk
  refine ⟨k, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 / ε)
    refine ⟨max (M j) n₁, fun n hn => ?_⟩
    have h2 : (0 : ℝ) < 2 / ε := by positivity
    have hn₁n : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have hn0 : (0 : ℝ) < n := h2.trans (hn₁.trans_le hn₁n)
    have hJn : (j : ℝ) ≤ J n := by
      exact_mod_cast (hJge j n ((le_max_left _ _).trans hn)).1
    have hJ2 : (0 : ℝ) < (J n : ℝ) + 2 := by positivity
    have hceil : (k n : ℝ) < n / ((J n : ℝ) + 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have ha : (n : ℝ) / ((J n : ℝ) + 2) < ε / 2 * n := by
      rw [div_lt_iff₀ hJ2]
      have : 2 < ((J n : ℝ) + 2) * ε := (div_lt_iff₀ hε).1 (by linarith)
      nlinarith
    have hb : 1 < ε / 2 * n := by
      have : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).1 (hn₁.trans_le hn₁n)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn0]
    linarith
  · have hsum : ∑' j, P (G j (M j))ᶜ ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j =>
        (measure_mono (Set.compl_subset_compl.2 (hGmono j (hNM j)))).trans (hN j))
      rw [ENNReal.tsum_geometric]
      simp [ENNReal.one_sub_inv_two]
    filter_upwards [ae_eventually_notMem hsum] with η hη
    intro L _
    obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 hη
    obtain ⟨j₂, hj₂⟩ := exists_nat_ge L
    refine eventually_atTop.2 ⟨M (max j₁ j₂), fun n hn A hA => ?_⟩
    obtain ⟨hge, hMn⟩ := hJge _ n hn
    have hgood : η ∈ G (J n) (M (J n)) := by
      simpa using hj₁ (J n) ((le_max_left _ _).trans hge)
    have hLJ : L ≤ (J n : ℝ) + 1 := by
      have : (j₂ : ℝ) ≤ J n := by exact_mod_cast (le_max_right _ _).trans hge
      linarith
    have h := hgood n hMn A fun x hx i =>
      (hA hx i).trans (mul_le_mul_of_nonneg_right hLJ (Nat.cast_nonneg n))
    have hsub : {z | z ∈ A ∧ ∀ y, y ∉ A → (k n : ℝ) < dist z y} ⊆
        deep A (1 / ((J n : ℝ) + 2) * n) := by
      refine fun z hz => ⟨hz.1, fun y hy => ?_⟩
      rw [one_div_mul_eq_div]
      exact (Nat.le_ceil _).trans (hz.2 y hy).le
    exact ⟨burnTest_mono hsub h.1, burnTest_mono hsub h.2⟩

theorem trimming : Trimming := trimming_of interiorRecurrent

end OdometerGrowth

#print axioms OdometerGrowth.trimming_of
#print axioms OdometerGrowth.trimming
