/-
Stabilization with a threshold `θ i ≥ 1` at each site: order independence, the limit and its
properties. For threshold one this is the theory of `ArwMonotonicity.Abelian`, whose arguments are
followed here. That the stabilization ends is taken from threshold one.
-/
import LongRange.StageBStepOne

open Filter ArwMonotonicity
open scoped Topology

namespace ArwLongrange.StepOne

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {θ : V → ℕ} {W : Finset V}
  {η : Conf V}

/-! ## The chosen order -/

/-- An instruction at another site does not make an eligible site ineligible. -/
lemma eligible_move (hθ : ∀ i, 1 ≤ θ i) {i c : V} (h : i ≠ c) (hi : θ i ≤ actives (η i))
    (m : Move V) : θ i ≤ actives (move c m η i) := by
  have h0 : site c (localMap m) η i = η i := site_apply_ne h _ _
  rw [move_eq]
  cases target m with
  | none =>
    change θ i ≤ actives (site c (localMap m) η i)
    rwa [h0]
  | some l =>
    change θ i ≤ actives (site l arrive (site c (localMap m) η) i)
    by_cases hil : i = l
    · subst hil
      rw [site, Function.update_self, h0]
      have h1 := hθ i
      cases hk : η i with
      | none =>
        rw [hk] at hi
        change θ i ≤ 0 at hi
        omega
      | some k =>
        rw [hk] at hi
        change θ i ≤ k at hi
        change θ i ≤ k + 1
        omega
    · rwa [site_apply_ne hil, h0]

omit [Fintype V] [DecidableEq V] in
lemma exists_of_not_stableAt (h : ¬ StableAt θ W η) : ∃ i, i ∈ W ∧ θ i ≤ actives (η i) := by
  unfold StableAt at h
  push Not at h
  exact h

omit [Fintype V] [DecidableEq V] in
lemma not_stableAt_of {i : V} (hi : i ∈ W) (ha : θ i ≤ actives (η i)) : ¬ StableAt θ W η :=
  fun h => absurd (h i hi) (not_lt.2 ha)

lemma ostepAt_of_stable (h : StableAt θ W η) (f : Conf V → ℝ) : ostepAt N θ W f η = f η := by
  unfold ostepAt
  rw [dite_eq_right]
  rintro ⟨i, hi, ha⟩
  exact not_stableAt_of hi ha h

lemma ostepAt_choice (h : ¬ StableAt θ W η) :
    ∃ c, c ∈ W ∧ θ c ≤ actives (η c) ∧ ∀ f : Conf V → ℝ, ostepAt N θ W f η = topple N c f η := by
  have hex := exists_of_not_stableAt h
  refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, fun f => ?_⟩
  unfold ostepAt
  rw [dite_eq_left hex]

lemma onStableAt_of_stable (h : StableAt θ W η) (f : Conf V → ℝ) : onStableAt θ W f η = f η :=
  ite_eq_left h

lemma onStableAt_of_unstable (h : ¬ StableAt θ W η) (f : Conf V → ℝ) : onStableAt θ W f η = 0 :=
  ite_eq_right h

/-- **Order independence.** After `n + 1` steps any eligible site of `W` may be used first. -/
lemma diamondAt (hθ : ∀ i, 1 ≤ θ i) (f : Conf V → ℝ) (n : ℕ) :
    ∀ η : Conf V, ∀ i ∈ W, θ i ≤ actives (η i) →
    (ostepAt N θ W)^[n + 1] (onStableAt θ W f) η =
      topple N i ((ostepAt N θ W)^[n] (onStableAt θ W f)) η := by
  have pos : ∀ (η : Conf V) (i : V), θ i ≤ actives (η i) → 0 < actives (η i) :=
    fun _ i h => (hθ i).trans h
  induction n with
  | zero =>
    intro η i hi ha
    obtain ⟨c, hc, hca, e⟩ := ostepAt_choice (N := N) (not_stableAt_of hi ha)
    change ostepAt N θ W (onStableAt θ W f) η = topple N i (onStableAt θ W f) η
    rw [e]
    by_cases hci : c = i
    · rw [hci]
    have zero : ∀ a b : V, a ∈ W → a ≠ b → θ a ≤ actives (η a) →
        topple N b (onStableAt θ W f) η = 0 := by
      intro a b haW hab haa
      rw [topple_congr_move (g := fun _ => (0 : ℝ)) fun m =>
        onStableAt_of_unstable (not_stableAt_of haW (eligible_move hθ hab haa m)) f]
      exact topple_const b 0 η
    rw [zero i c hi (Ne.symm hci) ha, zero c i hc hci hca]
  | succ n ih =>
    intro η i hi ha
    obtain ⟨c, hc, hca, e⟩ := ostepAt_choice (N := N) (not_stableAt_of hi ha)
    rw [Function.iterate_succ_apply' (ostepAt N θ W) (n + 1), e]
    by_cases hci : c = i
    · rw [hci]
    calc topple N c ((ostepAt N θ W)^[n + 1] (onStableAt θ W f)) η
        = topple N c (topple N i ((ostepAt N θ W)^[n] (onStableAt θ W f))) η :=
          topple_congr_move fun m => ih _ i hi (eligible_move hθ (Ne.symm hci) ha m)
      _ = topple N i (topple N c ((ostepAt N θ W)^[n] (onStableAt θ W f))) η :=
          topple_comm hci (pos _ _ hca) (pos _ _ ha)
      _ = topple N i ((ostepAt N θ W)^[n + 1] (onStableAt θ W f)) η :=
          topple_congr_move fun m => (ih _ c hc (eligible_move hθ hci hca m)).symm

lemma iterate_onStableAt_of_stable (h : StableAt θ W η) (f : Conf V → ℝ) (n : ℕ) :
    (ostepAt N θ W)^[n] (onStableAt θ W f) η = f η := by
  induction n with
  | zero => exact onStableAt_of_stable h f
  | succ n ih => rw [Function.iterate_succ_apply', ostepAt_of_stable h, ih]

/-! ## Bounds and linearity -/

lemma ostepAt_mono_on (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) {m : ℕ} {f g : Conf V → ℝ}
    (h : ∀ ζ, mass ζ ≤ m → f ζ ≤ g ζ) (hη : mass η ≤ m) :
    ostepAt N θ W f η ≤ ostepAt N θ W g η := by
  by_cases hs : StableAt θ W η
  · rw [ostepAt_of_stable hs, ostepAt_of_stable hs]; exact h η hη
  obtain ⟨c, _, hca, e⟩ := ostepAt_choice (N := N) hs
  rw [e, e]
  have hm : ∀ mv : Move V, f (move c mv η) ≤ g (move c mv η) :=
    fun mv => h _ ((mass_move_le ((hθ c).trans hca) mv).trans hη)
  exact topple_mono_of hN c (hm none) (fun j => hm (some (some j))) (hm (some none))

lemma iterate_ostepAt_mono_on (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) {m : ℕ}
    {f g : Conf V → ℝ} (h : ∀ ζ, mass ζ ≤ m → f ζ ≤ g ζ) (n : ℕ) :
    ∀ η, mass η ≤ m → (ostepAt N θ W)^[n] f η ≤ (ostepAt N θ W)^[n] g η := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro η hη
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ostepAt_mono_on hN hθ ih hη

lemma iterate_ostepAt_const (c : ℝ) (n : ℕ) :
    (ostepAt N θ W)^[n] (fun _ => c) = fun _ => c := by
  refine Function.iterate_fixed ?_ n
  funext η
  by_cases hs : StableAt θ W η
  · rw [ostepAt_of_stable hs]
  obtain ⟨d, _, _, e⟩ := ostepAt_choice (N := N) hs
  rw [e, topple_const]

lemma iterate_ostepAt_add (f g : Conf V → ℝ) (n : ℕ) :
    (ostepAt N θ W)^[n] (fun ζ => f ζ + g ζ) =
      fun η => (ostepAt N θ W)^[n] f η + (ostepAt N θ W)^[n] g η := by
  have h1 : ∀ f g : Conf V → ℝ, ostepAt N θ W (fun ζ => f ζ + g ζ) =
      fun η => ostepAt N θ W f η + ostepAt N θ W g η := fun f g => by
    funext η
    by_cases hs : StableAt θ W η
    · simp only [ostepAt_of_stable hs]
    obtain ⟨c, _, _, e⟩ := ostepAt_choice (N := N) hs
    simp only [e, topple_add]
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, h1, ih]

lemma iterate_ostepAt_smul (a : ℝ) (f : Conf V → ℝ) (n : ℕ) :
    (ostepAt N θ W)^[n] (fun ζ => a * f ζ) = fun η => a * (ostepAt N θ W)^[n] f η := by
  have h1 : ∀ f : Conf V → ℝ, ostepAt N θ W (fun ζ => a * f ζ) =
      fun η => a * ostepAt N θ W f η := fun f => by
    funext η
    by_cases hs : StableAt θ W η
    · simp only [ostepAt_of_stable hs]
    obtain ⟨c, _, _, e⟩ := ostepAt_choice (N := N) hs
    simp only [e, topple_smul]
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, h1, ih]

/-! ## The limit -/

lemma tendsto_stabAt_of_nonneg (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) {f : Conf V → ℝ}
    (h0 : ∀ ζ, 0 ≤ f ζ) (η : Conf V) :
    ∃ L, Tendsto (fun n => (ostepAt N θ W)^[n] (onStableAt θ W f) η) atTop (𝓝 L) := by
  have g0 : ∀ ζ, 0 ≤ onStableAt θ W f ζ := fun ζ => by
    unfold onStableAt; split
    · exact h0 ζ
    · exact le_rfl
  have g1 : ∀ ζ, onStableAt θ W f ζ ≤ ostepAt N θ W (onStableAt θ W f) ζ := by
    intro ζ
    by_cases hs : StableAt θ W ζ
    · rw [ostepAt_of_stable hs]
    rw [onStableAt_of_unstable hs]
    have := ostepAt_mono_on (W := W) hN hθ (η := ζ) (m := mass ζ) (f := fun _ => 0)
      (g := onStableAt θ W f) (fun ξ _ => g0 ξ) le_rfl
    have z := congrFun (iterate_ostepAt_const (N := N) (θ := θ) (W := W) 0 1) ζ
    simp only [Function.iterate_one] at z
    rwa [z] at this
  have mono : Monotone fun n => (ostepAt N θ W)^[n] (onStableAt θ W f) η := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply]
    exact iterate_ostepAt_mono_on hN hθ (m := mass η) (fun ζ _ => g1 ζ) n η le_rfl
  obtain ⟨C, _, hC⟩ := exists_bound (onStableAt θ W f) (mass η)
  have bdd : BddAbove (Set.range fun n => (ostepAt N θ W)^[n] (onStableAt θ W f) η) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := iterate_ostepAt_mono_on (W := W) hN hθ (m := mass η) (f := onStableAt θ W f)
      (g := fun _ => C) (fun ζ hζ => (le_abs_self _).trans (hC ζ hζ)) n η le_rfl
    rwa [iterate_ostepAt_const] at this
  exact ⟨_, tendsto_atTop_ciSup mono bdd⟩

lemma tendsto_stabAt (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) (f : Conf V → ℝ) (η : Conf V) :
    Tendsto (fun n => (ostepAt N θ W)^[n] (onStableAt θ W f) η) atTop
      (𝓝 (stabAt N θ W f η)) := by
  obtain ⟨L1, h1⟩ := tendsto_stabAt_of_nonneg (W := W) hN hθ (f := fun ζ => max (f ζ) 0)
    (fun _ => le_max_right _ _) η
  obtain ⟨L2, h2⟩ := tendsto_stabAt_of_nonneg (W := W) hN hθ (f := fun ζ => max (-f ζ) 0)
    (fun _ => le_max_right _ _) η
  have split : onStableAt θ W f = fun ζ => onStableAt θ W (fun ξ => max (f ξ) 0) ζ +
      (-1) * onStableAt θ W (fun ξ => max (-f ξ) 0) ζ := by
    funext ζ
    unfold onStableAt
    split
    · change f ζ = max (f ζ) 0 + (-1) * max (-f ζ) 0
      rcases le_total 0 (f ζ) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · ring
  have : Tendsto (fun n => (ostepAt N θ W)^[n] (onStableAt θ W f) η) atTop
      (𝓝 (L1 + (-1) * L2)) := by
    rw [split]
    simp only [iterate_ostepAt_add, iterate_ostepAt_smul]
    exact h1.add (h2.const_mul _)
  unfold stabAt
  rwa [this.limUnder_eq]

lemma stabAt_of_stable (h : StableAt θ W η) (f : Conf V → ℝ) : stabAt N θ W f η = f η := by
  unfold stabAt
  simp only [iterate_onStableAt_of_stable h]
  exact tendsto_const_nhds.limUnder_eq

lemma harmonic_stabAt (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) (f : Conf V → ℝ) :
    HarmonicAt N θ W (stabAt N θ W f) := by
  intro η i hi ha
  have h1 := tendsto_topple (N := N) (F := fun n => (ostepAt N θ W)^[n] (onStableAt θ W f))
    (fun ζ => tendsto_stabAt hN hθ f ζ) i η
  have h2 : Tendsto (fun n => topple N i ((ostepAt N θ W)^[n] (onStableAt θ W f)) η) atTop
      (𝓝 (stabAt N θ W f η)) := by
    have := (tendsto_stabAt (W := W) hN hθ f η).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    exact diamondAt hθ f n η i hi ha
  exact tendsto_nhds_unique h1 h2

/-! ## The stabilization ends -/

/-- Threshold one does not finish before threshold `θ`. -/
lemma iterate_one_le (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) (n : ℕ) :
    ∀ η : Conf V, (ostep N W)^[n] (onStable W fun _ => 1) η ≤
      (ostepAt N θ W)^[n] (onStableAt θ W fun _ => 1) η := by
  induction n with
  | zero =>
    intro η
    change onStable W (fun _ => (1 : ℝ)) η ≤ onStableAt θ W (fun _ => 1) η
    by_cases hs : StableOn W η
    · have : StableAt θ W η := fun i hi => by rw [hs i hi]; exact hθ i
      rw [onStable_of_stable hs, onStableAt_of_stable this]
    · rw [onStable_of_unstable hs]
      unfold onStableAt
      split <;> norm_num
  | succ n ih =>
    intro η
    by_cases hs : StableAt θ W η
    · rw [iterate_onStableAt_of_stable hs]
      have := iterate_ostep_mono_on (W := W) hN (m := mass η) (f := onStable W fun _ => 1)
        (g := fun _ => 1) (fun ζ _ => by unfold onStable; split <;> norm_num) (n + 1) η le_rfl
      rwa [iterate_ostep_const] at this
    obtain ⟨c, hc, hca, e⟩ := ostepAt_choice (N := N) hs
    rw [diamond _ n η c hc ((hθ c).trans hca), Function.iterate_succ_apply' (ostepAt N θ W), e]
    exact topple_mono hN c ih η

lemma stabAt_const_one (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) (η : Conf V) :
    stabAt N θ W (fun _ => 1) η = 1 := by
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto' (tendsto_stabAt (W := W) hN hθ (fun _ => 1) η) fun n => ?_
    have := iterate_ostepAt_mono_on (W := W) hN hθ (m := mass η) (f := onStableAt θ W fun _ => 1)
      (g := fun _ => 1) (fun ζ _ => by unfold onStableAt; split <;> norm_num) n η le_rfl
    rwa [iterate_ostepAt_const] at this
  · have h := le_of_tendsto_of_tendsto' (tendsto_stab (W := W) hN (fun _ => (1 : ℝ)) η)
      (tendsto_stabAt (W := W) hN hθ (fun _ => 1) η) fun n => iterate_one_le hN hθ n η
    rwa [stab_one hN W η] at h

/-! ## Harmonic functions are determined by their stable values -/

lemma eq_stabAt_of_harmonic (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) {H f : Conf V → ℝ}
    (hH : HarmonicAt N θ W H) (hf : ∀ η, StableAt θ W η → H η = f η) : H = stabAt N θ W f := by
  funext η
  have fix : ∀ n, (ostepAt N θ W)^[n] H = H := fun n => by
    refine Function.iterate_fixed ?_ n
    funext ζ
    by_cases hs : StableAt θ W ζ
    · rw [ostepAt_of_stable hs]
    obtain ⟨c, hc, hca, e⟩ := ostepAt_choice (N := N) hs
    rw [e, hH ζ c hc hca]
  obtain ⟨C, C0, hC⟩ := exists_bound H (mass η)
  have bound : ∀ n, |H η - (ostepAt N θ W)^[n] (onStableAt θ W f) η| ≤
      C - C * (ostepAt N θ W)^[n] (onStableAt θ W fun _ => 1) η := by
    intro n
    have e1 : (ostepAt N θ W)^[n] (fun ζ => H ζ + (-1) * onStableAt θ W f ζ) η =
        H η - (ostepAt N θ W)^[n] (onStableAt θ W f) η := by
      rw [iterate_ostepAt_add, iterate_ostepAt_smul, fix n]; ring
    have e2 : (ostepAt N θ W)^[n] (fun ζ => C + (-C) * onStableAt θ W (fun _ => 1) ζ) η =
        C - C * (ostepAt N θ W)^[n] (onStableAt θ W fun _ => 1) η := by
      rw [iterate_ostepAt_add, iterate_ostepAt_smul, iterate_ostepAt_const]; ring
    have e3 : (ostepAt N θ W)^[n]
          (fun ζ => (-1) * (C + (-C) * onStableAt θ W (fun _ => 1) ζ)) η =
        -(C - C * (ostepAt N θ W)^[n] (onStableAt θ W fun _ => 1) η) := by
      rw [iterate_ostepAt_smul, ← e2]; ring
    have pt : ∀ ζ : Conf V, mass ζ ≤ mass η →
        |H ζ + (-1) * onStableAt θ W f ζ| ≤ C + (-C) * onStableAt θ W (fun _ => 1) ζ := by
      intro ζ hζ
      by_cases hs : StableAt θ W ζ
      · simp [onStableAt_of_stable hs, hf ζ hs]
      · simpa [onStableAt_of_unstable hs] using hC ζ hζ
    rw [abs_le, ← e3, ← e1, ← e2]
    constructor
    · exact iterate_ostepAt_mono_on hN hθ (m := mass η)
        (fun ζ hζ => by have := (abs_le.mp (pt ζ hζ)).1; linarith) n η le_rfl
    · exact iterate_ostepAt_mono_on hN hθ (m := mass η)
        (fun ζ hζ => (abs_le.mp (pt ζ hζ)).2) n η le_rfl
  have lim1 : Tendsto (fun n => C - C * (ostepAt N θ W)^[n] (onStableAt θ W fun _ => 1) η) atTop
      (𝓝 (C - C * 1)) := by
    have := tendsto_stabAt (W := W) hN hθ (fun _ => (1 : ℝ)) η
    rw [stabAt_const_one hN hθ η] at this
    exact tendsto_const_nhds.sub (this.const_mul C)
  rw [mul_one, sub_self] at lim1
  have lim2 : Tendsto (fun n => (ostepAt N θ W)^[n] (onStableAt θ W f) η) atTop (𝓝 (H η)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim1
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact bound n
  exact tendsto_nhds_unique lim2 (tendsto_stabAt hN hθ f η)

end ArwLongrange.StepOne
