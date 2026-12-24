/-
`Nearby`: the visit probabilities of the neighbors of `j`, averaged by the walk, are at most a
constant times the visit probability of `j`.

The difference of the two sides can fail to be harmonic only where an active particle sits at a
site `x ≠ j`, and there the jump from `x` to `j` pays for the defect. So its negative part is
subharmonic and vanishes on the final states.
-/
import LongRange.StepOne.VisHyp

set_option autoImplicit false

open Filter ArwMonotonicity
open scoped Topology

namespace ArwLongrange.StepOne

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V}

/-- A bounded subharmonic function which is not positive on the stable states is not positive. -/
private lemma nonpos_of_subharmonic (hN : Admissible N) (W : Finset V) (U : Conf V → ℝ)
    (hsub : ∀ ζ, ∀ i ∈ W, 0 < actives (ζ i) → U ζ ≤ topple N i U ζ)
    (hle : ∀ ζ, U ζ ≤ 1) (h0 : ∀ ζ, StableOn W ζ → U ζ ≤ 0) (η : Conf V) : U η ≤ 0 := by
  have step : ∀ ζ, U ζ ≤ ostep N W U ζ := by
    intro ζ
    by_cases hs : StableOn W ζ
    · rw [ostep_of_stable hs]
    obtain ⟨c, hc, hca, e⟩ := ostep_choice (N := N) hs
    rw [e]
    exact hsub ζ c hc hca
  have up : ∀ n, U η ≤ (ostep N W)^[n] U η := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      refine ih.trans ?_
      rw [Function.iterate_succ_apply]
      exact iterate_ostep_mono_on hN (m := mass η) (fun ζ _ => step ζ) n η le_rfl
  have top : ∀ n, (ostep N W)^[n] U η ≤ 1 - (ostep N W)^[n] (onStable W fun _ => 1) η := by
    intro n
    have h := iterate_ostep_mono_on (W := W) hN (m := mass η) (f := U)
      (g := fun ζ => 1 + (-1) * onStable W (fun _ => 1) ζ) (fun ζ _ => by
        unfold onStable
        split
        · linarith [h0 ζ ‹_›]
        · linarith [hle ζ]) n η le_rfl
    rw [iterate_ostep_add, iterate_ostep_smul, iterate_ostep_const] at h
    linarith
  have lim : Tendsto (fun n => 1 - (ostep N W)^[n] (onStable W fun _ => 1) η) atTop
      (𝓝 (1 - stab N W (fun _ => 1) η)) := (tendsto_stab hN _ η).const_sub _
  rw [stab_one hN, sub_self] at lim
  exact ge_of_tendsto' lim fun n => (up n).trans (top n)

private lemma vis_le_one (hN : Admissible N) (x : V) (η : Conf V) :
    stab N (Finset.univ.erase x) (visOcc x) η ≤ 1 := by
  rw [← stab_one hN (Finset.univ.erase x) η]
  exact stab_mono_stable hN _ (fun ζ _ => by unfold visOcc; split_ifs <;> norm_num) η

private lemma vis_ge_zero (hN : Admissible N) (x : V) (η : Conf V) :
    0 ≤ stab N (Finset.univ.erase x) (visOcc x) η := by
  have h0 : stab N (Finset.univ.erase x) (fun _ => 0) η = 0 := by
    have e : onStable (Finset.univ.erase x) (fun _ => (0 : ℝ)) = fun _ => 0 := by
      funext ζ
      exact ite_self _
    unfold stab
    simp only [e, iterate_ostep_const]
    exact tendsto_const_nhds.limUnder_eq
  rw [← h0]
  exact stab_mono_stable hN _ (fun ζ _ => by unfold visOcc; split_ifs <;> norm_num) η

private lemma topple_linear (i : V) (s : Finset V) (c : ℝ) (a : V → ℝ) (f : Conf V → ℝ)
    (g : V → Conf V → ℝ) (η : Conf V) :
    topple N i (fun ζ => c * f ζ - ∑ z ∈ s, a z * g z ζ) η
      = c * topple N i f η - ∑ z ∈ s, a z * topple N i (g z) η := by
  have e : ∀ h : Conf V → ℝ, topple N i h η = ∑ m : Move V, moveWt (sleepProb N)
      (fun k => 1 - sleepProb N k) N.P (fun k => 1 - ∑ l, N.P k l) i m * h (move i m η) :=
    fun h => toppleW_eq_sum (sleepProb N) (fun k => 1 - sleepProb N k) N.P
      (fun k => 1 - ∑ l, N.P k l) i h η
  simp only [e, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun m _ => by ring

/-- A function which is not negative gets at least the weight of one jump. -/
private lemma jump_le_topple (hN : Admissible N) (i j : V) (hi : ∑ k, N.P i k ≤ 1)
    {g : Conf V → ℝ} (hg : ∀ ζ, 0 ≤ g ζ) (η : Conf V) :
    (1 - sleepProb N i) * (N.P i j * g (jump η i j)) ≤ topple N i g η := by
  have hs : 0 ≤ sleepProb N i := (sleepProb_pos hN i).le
  have hu : 0 ≤ 1 - sleepProb N i := by
    have := hN.lam_pos i
    have : sleepProb N i < 1 := by
      unfold sleepProb
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have h1 : N.P i j * g (jump η i j) ≤ ∑ k, N.P i k * g (jump η i k) :=
    Finset.single_le_sum (f := fun k => N.P i k * g (jump η i k))
      (fun k _ => mul_nonneg (hN.nonneg _ _) (hg _)) (Finset.mem_univ j)
  have h2 : 0 ≤ (1 - ∑ k, N.P i k) * g (leave η i) := mul_nonneg (by linarith) (hg _)
  unfold topple
  have h3 := mul_nonneg hs (hg (attempt η i))
  have h4 := mul_le_mul_of_nonneg_left
    (show N.P i j * g (jump η i j) ≤ ∑ k, N.P i k * g (jump η i k)
      + (1 - ∑ k, N.P i k) * g (leave η i) by linarith) hu
  linarith

theorem Nearby_holds : Nearby.{u} := by
  intro V _ _ P p lam j hP h1 hsymm hp hp1 hl hN η
  set N := chain P p lam with hNdef
  set u := 1 - lam / (1 + lam) with hu
  have hu0 : 0 < u := by
    have : lam / (1 + lam) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  set c := 1 + 1 / (u * p) with hc
  set v : V → Conf V → ℝ := fun x => stab N (Finset.univ.erase x) (visOcc x) with hv
  have hvis : ∀ x, visAt N (fun _ => 1) x η = v x η := fun x =>
    congrFun (stabAt_one_eq N (Finset.univ.erase x) (visOcc x)) η
  simp only [hvis]
  set F : Conf V → ℝ := fun ζ => c * v j ζ - ∑ z ∈ Finset.univ.erase j, P j z * v z ζ with hF
  have hsum : ∀ ζ, ∑ z ∈ Finset.univ.erase j, P j z * v z ζ ≤ 1 := by
    intro ζ
    calc ∑ z ∈ Finset.univ.erase j, P j z * v z ζ
        ≤ ∑ z ∈ Finset.univ.erase j, P j z := Finset.sum_le_sum fun z _ =>
          mul_le_of_le_one_right (hP _ _) (vis_le_one hN z ζ)
      _ ≤ ∑ z, P j z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun z _ _ => hP _ _
      _ = 1 := h1 j
  have hc0 : 0 ≤ c := by positivity
  have hocc : ∀ ζ : Conf V, 0 < actives (ζ j) → 1 / (u * p) ≤ F ζ := by
    intro ζ h
    have e : v j ζ = 1 := vis_occupied hN j h
    have := hsum ζ
    simp only [hF, e, hc]
    linarith
  have key : ∀ ζ, max (-F ζ) 0 ≤ 0 := by
    refine nonpos_of_subharmonic hN (Finset.univ.erase j) _ (fun ζ x hx ha => ?_)
      (fun ζ => ?_) (fun ζ hs => ?_)
    · have hxj : x ≠ j := Finset.ne_of_mem_erase hx
      have hrow : ∑ k, N.P x k = p := by
        change ∑ k, p * P x k = p
        rw [← Finset.mul_sum, h1, mul_one]
      have hW0 : 0 ≤ topple N x (fun ζ => max (-F ζ) 0) ζ := by
        have := jump_le_topple hN x j (hrow.le.trans hp1.le)
          (g := fun ζ => max (-F ζ) 0) (fun _ => le_max_right _ _) ζ
        refine le_trans (mul_nonneg ?_ (mul_nonneg (hN.nonneg _ _) (le_max_right _ _))) this
        exact hu0.le
      refine max_le ?_ hW0
      -- the defect of harmonicity of `F` at `x`
      have hdef : topple N x F ζ - F ζ = P j x * (1 - topple N x (v x) ζ) := by
        have hj : topple N x (v j) ζ = v j ζ := harmonic_stab hN (visOcc j) ζ x hx ha
        have ex : v x ζ = 1 := vis_occupied hN x ha
        rw [hF, topple_linear x _ c (P j) (v j) v ζ, hj]
        have : ∑ z ∈ Finset.univ.erase j, P j z * (v z ζ - topple N x (v z) ζ)
            = P j x * (1 - topple N x (v x) ζ) := by
          rw [Finset.sum_eq_single x, ex]
          · intro z _ hzx
            have hz : topple N x (v z) ζ = v z ζ := harmonic_stab hN (visOcc z) ζ x
              (Finset.mem_erase.mpr ⟨hzx.symm, Finset.mem_univ x⟩) ha
            rw [hz, sub_self, mul_zero]
          · exact fun h => absurd (Finset.mem_erase.mpr ⟨hxj, Finset.mem_univ x⟩) h
        rw [← this]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      have hT : 0 ≤ topple N x (v x) ζ := by
        have := jump_le_topple hN x j (hrow.le.trans hp1.le) (g := v x) (vis_ge_zero hN x) ζ
        exact le_trans (mul_nonneg hu0.le (mul_nonneg (hN.nonneg _ _) (vis_ge_zero hN x _))) this
      -- the jump to `j` pays for it
      have hpay : P j x ≤ topple N x (fun ζ => max (F ζ) 0) ζ := by
        have hg := jump_le_topple hN x j (hrow.le.trans hp1.le)
          (g := fun ζ => max (F ζ) 0) (fun _ => le_max_right _ _) ζ
        refine le_trans ?_ hg
        have hjump : 1 / (u * p) ≤ F (jump ζ x j) := by
          refine hocc _ ?_
          change 0 < actives (addParticle (leave ζ x) j j)
          unfold addParticle
          rw [Function.update_self]
          exact actives_arrive_pos _
        have hPx : N.P x j = p * P j x := by
          change p * P x j = p * P j x
          rw [hsymm]
        change P j x ≤ u * (N.P x j * max (F (jump ζ x j)) 0)
        rw [hPx]
        calc P j x = u * (p * P j x * (1 / (u * p))) := by field_simp
          _ ≤ u * (p * P j x * max (F (jump ζ x j)) 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hjump.trans (le_max_left _ _))
              (mul_nonneg hp.le (hP _ _))) hu0.le
      have hsplit : topple N x (fun ζ => max (F ζ) 0) ζ
          = topple N x F ζ + topple N x (fun ζ => max (-F ζ) 0) ζ := by
        rw [← topple_add]
        congr 1
        funext ξ
        rcases le_total 0 (F ξ) with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), add_neg_cancel]
      have hle : P j x * (1 - topple N x (v x) ζ) ≤ P j x :=
        mul_le_of_le_one_right (hP _ _) (by linarith)
      linarith
    · refine max_le ?_ zero_le_one
      have := hsum ζ
      have := mul_nonneg hc0 (vis_ge_zero hN j ζ)
      simp only [hF, hv] at *
      linarith
    · refine max_le ?_ le_rfl
      rw [neg_nonpos]
      by_cases hj : 0 < actives (ζ j)
      · exact le_trans (by positivity) (hocc ζ hj)
      have hall : ∀ i, actives (ζ i) = 0 := by
        intro i
        rcases eq_or_ne i j with rfl | h
        · omega
        · exact hs i (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)
      have hz : ∀ x, v x ζ = 0 := by
        intro x
        change stab N (Finset.univ.erase x) (visOcc x) ζ = 0
        rw [stab_of_stable (fun i _ => hall i)]
        exact ite_eq_right (by rw [hall x]; exact lt_irrefl 0)
      simp [hF, hz]
  have h := (le_max_left _ _).trans (key η)
  simp only [hF] at h
  linarith

end ArwLongrange.StepOne
