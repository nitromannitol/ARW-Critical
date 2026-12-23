import ArwDensity.LossPieces
/-
More particles at the start give more instructions at a site.

Also: a function which is harmonic on the states of an invariant set is its own stabilization
there.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V} {W : Finset V}

/-- If `I` is preserved by the instructions used at active sites of `W`, and `H` is harmonic on
`I`, then stabilizing `W` does not change the value of `H` at a state of `I`. -/
lemma stab_eq_of_harmonic_on (hN : Admissible N) (I : Conf V → Prop)
    (hI : ∀ ζ, I ζ → ∀ i ∈ W, 0 < actives (ζ i) → ∀ m : Move V, I (move i m ζ))
    (H : Conf V → ℝ) (hH : ∀ ζ, I ζ → ∀ i ∈ W, 0 < actives (ζ i) → topple N i H ζ = H ζ)
    {η : Conf V} (hη : I η) : stab N W H η = H η := by
  have fix : ∀ n ζ, I ζ → (ostep N W)^[n] H ζ = H ζ := by
    intro n
    induction n with
    | zero => intro ζ _; rfl
    | succ n ih =>
      intro ζ hζ
      rw [Function.iterate_succ_apply']
      by_cases hs : StableOn W ζ
      · rw [ostep_of_stable hs, ih ζ hζ]
      obtain ⟨c, hc, hca, e⟩ := ostep_choice (N := N) hs
      rw [e, ← hH ζ hζ c hc hca]
      exact topple_congr_move fun m => ih _ (hI ζ hζ c hc hca m)
  obtain ⟨C, C0, hC⟩ := exists_bound H (mass η)
  have bound : ∀ n, |H η - (ostep N W)^[n] (onStable W H) η| ≤
      C - C * (ostep N W)^[n] (onStable W fun _ => 1) η := by
    intro n
    have e1 : (ostep N W)^[n] (fun ζ => H ζ + (-1) * onStable W H ζ) η =
        H η - (ostep N W)^[n] (onStable W H) η := by
      rw [iterate_ostep_add, iterate_ostep_smul]
      simp only [fix n η hη]
      ring
    have e2 : (ostep N W)^[n] (fun ζ => C + (-C) * onStable W (fun _ => 1) ζ) η =
        C - C * (ostep N W)^[n] (onStable W fun _ => 1) η := by
      rw [iterate_ostep_add, iterate_ostep_smul, iterate_ostep_const]; ring
    have e3 : (ostep N W)^[n] (fun ζ => (-1) * (C + (-C) * onStable W (fun _ => 1) ζ)) η =
        -(C - C * (ostep N W)^[n] (onStable W fun _ => 1) η) := by
      rw [iterate_ostep_smul, ← e2]; ring
    have pt : ∀ ζ : Conf V, mass ζ ≤ mass η →
        |H ζ + (-1) * onStable W H ζ| ≤ C + (-C) * onStable W (fun _ => 1) ζ := by
      intro ζ hζ
      by_cases hs : StableOn W ζ
      · simp [onStable_of_stable hs]
      · simpa [onStable_of_unstable hs] using hC ζ hζ
    rw [abs_le, ← e3, ← e1, ← e2]
    constructor
    · exact iterate_ostep_mono_on hN (m := mass η)
        (fun ζ hζ => by have := (abs_le.mp (pt ζ hζ)).1; linarith) n η le_rfl
    · exact iterate_ostep_mono_on hN (m := mass η)
        (fun ζ hζ => (abs_le.mp (pt ζ hζ)).2) n η le_rfl
  have lim1 : Tendsto (fun n => C - C * (ostep N W)^[n] (onStable W fun _ => 1) η) atTop
      (𝓝 (C - C * 1)) := by
    have := tendsto_stab (W := W) hN (fun _ => (1 : ℝ)) η
    rw [stab_one hN W η] at this
    exact tendsto_const_nhds.sub (this.const_mul C)
  rw [mul_one, sub_self] at lim1
  have lim2 : Tendsto (fun n => (ostep N W)^[n] (onStable W H) η) atTop (𝓝 (H η)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim1
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact bound n
  exact tendsto_nhds_unique (tendsto_stab hN H η) lim2

/-! ### The number of instructions at `x` -/

lemma harmonicOn_reachX (hN : Admissible N) (x : V) (U : Finset V) (k : ℕ) :
    HarmonicOn N U (reachX N x U k) := by
  cases k with
  | zero => exact fun η i _ _ => topple_const i 1 η
  | succ k => exact harmonic_stab hN _

lemma reachX_nonneg (hN : Admissible N) (x : V) (U : Finset V) (k : ℕ) (η : Conf V) :
    0 ≤ reachX N x U k η := by
  induction k generalizing η with
  | zero => exact zero_le_one
  | succ k ih =>
    refine stab_nonneg hN (fun ζ _ => ?_) η
    split
    · have h := topple_mono_of hN x (f := fun _ => 0) (g := reachX N x U k) (η := ζ)
        (ih _) (fun _ => ih _) (ih _)
      rwa [topple_const] at h
    · exact le_rfl

/-- One more particle, anywhere, gives at least as many instructions at `x`. -/
lemma reachX_le_add (hN : Admissible N) (x : V) (k : ℕ) (η : Conf V) (j : V) :
    reachX N x (Finset.univ.erase x) k η
      ≤ reachX N x (Finset.univ.erase x) k (addParticle η j) := by
  set U := Finset.univ.erase x with hU
  induction k generalizing η j with
  | zero => exact le_rfl
  | succ k ih =>
    set F : Conf V → ℝ := fun ζ =>
      if 0 < actives (ζ x) then topple N x (reachX N x U k) ζ else 0 with hF
    change stab N U F η ≤ stab N U F (addParticle η j)
    have F0 : ∀ ζ, 0 ≤ F ζ := by
      intro ζ
      simp only [hF]
      split
      · have h := topple_mono_of hN x (f := fun _ => 0) (g := reachX N x U k) (η := ζ)
          (reachX_nonneg hN x U k _) (fun _ => reachX_nonneg hN x U k _)
          (reachX_nonneg hN x U k _)
        rwa [topple_const] at h
      · exact le_rfl
    rw [show stab N U F (addParticle η j) = stab N U (fun ζ => stab N U F (addParticle ζ j)) η
      from congrFun (stab_addParticle hN j F) η]
    refine stab_mono hN (fun ζ hs => ?_) η
    by_cases ha : 0 < actives (ζ x)
    swap
    · rw [show F ζ = 0 from ite_eq_right ha]
      exact stab_nonneg hN (fun _ _ => F0 _) _
    set H : Conf V → ℝ := topple N x (reachX N x U k) with hH
    have hinv : ∀ ξ : Conf V, 0 < actives (ξ x) → ∀ i ∈ U, 0 < actives (ξ i) →
        ∀ m : Move V, 0 < actives (move i m ξ x) := fun ξ hξ i hi _ m =>
      active_move (Finset.ne_of_mem_erase hi).symm hξ m
    have hharm : ∀ ξ : Conf V, 0 < actives (ξ x) → ∀ i ∈ U, 0 < actives (ξ i) →
        topple N i H ξ = H ξ := by
      intro ξ hξ i hi hia
      have hix : i ≠ x := Finset.ne_of_mem_erase hi
      rw [hH, topple_comm hix hia hξ]
      exact topple_congr_move fun m =>
        harmonicOn_reachX hN x U k _ i hi (active_move hix hia m)
    have h1 : H ζ ≤ H (addParticle ζ j) := by
      have h2 : H ζ ≤ topple N x (fun ξ => reachX N x U k (addParticle ξ j)) ζ :=
        topple_mono_of hN x (ih _ j) (fun _ => ih _ j) (ih _ j)
      refine h2.trans (le_of_eq ?_)
      have hm : ∀ m : Move V, move x m (addParticle ζ j) = addParticle (move x m ζ) j :=
        fun m => move_addParticle x j ha m
      have e1 : attempt (addParticle ζ j) x = addParticle (attempt ζ x) j := hm none
      have e2 : leave (addParticle ζ j) x = addParticle (leave ζ x) j := hm (some none)
      have e3 : ∀ l, jump (addParticle ζ j) x l = addParticle (jump ζ x l) j :=
        fun l => hm (some (some l))
      simp only [hH, topple, e1, e2, e3]
    have ha' : 0 < actives (addParticle ζ j x) := active_addParticle ha j
    have h3 : stab N U F (addParticle ζ j) = H (addParticle ζ j) := by
      rw [← stab_eq_of_harmonic_on hN (fun ξ => 0 < actives (ξ x)) hinv H hharm ha']
      exact stab_congr_on (fun ξ => 0 < actives (ξ x)) hinv
        (fun ξ hξ _ => ite_eq_left hξ) ha'
    rw [h3, show F ζ = H ζ from ite_eq_left ha]
    exact h1

theorem reachMono_holds : ReachMono := by
  intro V _ _ N hN x K h h' hh
  have key : ∀ (n : ℕ) (h : V → ℕ), (∀ v, h v ≤ h' v) → ∑ v, (h' v - h v) = n →
      reachX N x (Finset.univ.erase x) K (fun v => some (h v))
        ≤ reachX N x (Finset.univ.erase x) K (fun v => some (h' v)) := by
    intro n
    induction n with
    | zero =>
      intro h hle h0
      have : h = h' := funext fun v => by
        have := Finset.sum_eq_zero_iff.mp h0 v (Finset.mem_univ v)
        have := hle v
        omega
      rw [this]
    | succ n ih =>
      intro h hle hsum
      obtain ⟨j, hj⟩ : ∃ j, h j < h' j := by
        by_contra hc
        push Not at hc
        have : ∑ v, (h' v - h v) = 0 :=
          Finset.sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (hc v)
        omega
      set h₁ := Function.update h j (h j + 1) with hh₁
      have e : addParticle (fun v => some (h v)) j = fun v => some (h₁ v) := by
        funext v
        unfold addParticle
        rw [hh₁, Function.update_apply, Function.update_apply]
        split <;> rfl
      have hle₁ : ∀ v, h₁ v ≤ h' v := fun v => by
        rw [hh₁, Function.update_apply]
        split
        · next hv => subst hv; omega
        · exact hle v
      have hsum₁ : ∑ v, (h' v - h₁ v) = n := by
        have h2 : ∀ v, h' v - h v = (h' v - h₁ v) + if v = j then 1 else 0 := by
          intro v
          rw [hh₁, Function.update_apply]
          split
          · next hv => subst hv; omega
          · omega
        rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ j] at hsum
        simpa using hsum
      refine le_trans ?_ (ih h₁ hle₁ hsum₁)
      rw [← e]
      exact reachX_le_add hN x K _ j
  exact key _ h hh rfl

end ArwDensity
