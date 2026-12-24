/-
A visit next to `v`, with the sleep instructions there deleted, gives a visit to `v` with
probability at least `u / 2d`.

Let `N` consist of `v` and its neighbours in `K`, and stabilize `K \ N`: the sites of `N` are
frozen. This run reads no instruction at a site of `N`. A site of `N` must be active at its end if
`v` is visited after the sleeps at `N` are deleted. If the first such site is not `v`, its next
instruction is fresh and sends the particle to `v` with probability `u / 2d`.
-/
import Threshold.NearVisitFrozen

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

open Weak NearVisit

variable {d : ℕ}

theorem NearVisitPiece_holds : NearVisitPiece := by
  intro hM hLA hBS hG hF _ d lam ρ hd hlam hρ K v hv W hW
  classical
  have := (hM d lam ρ hd hlam hρ).1
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Site d)
  set N : Finset (Site d) := insert v (nbrsK K v) with hN
  have hvN : v ∈ N := Finset.mem_insert_self _ _
  have hNK : N ⊆ K := Finset.insert_subset hv (Finset.filter_subset _ _)
  have hWN : W ⊆ N := hW.trans (Finset.subset_insert _ _)
  have hdir : ∀ w ∈ N, w ≠ v → ∃ p, nbr w p = v := by
    intro w hw hwv
    rcases Finset.mem_insert.1 hw with h | h
    · exact absurd h hwv
    · obtain ⟨-, -, p, rfl⟩ := Finset.mem_filter.1 h
      exact ⟨(p.1, !p.2), nbr_nbr_not v p⟩
  set B : Multiset (Site d) × N → Set (Env d) := fun i => Chosen K N e i.1 i.2 with hB
  set D : Multiset (Site d) × N → Set (Env d) := fun i =>
    B i ∩ {ω | (i.2 : Site d) = v ∨ ∃ p, ω.2 i.2 (i.1.count (i.2 : Site d)) = some p ∧
      nbr (i.2 : Site d) p = v} with hD
  have hBm : ∀ i, MeasurableSet (B i) := fun i => measurableSet_chosen hM hd _ _ _ _ _
  have hDm : ∀ i, MeasurableSet (D i) := by
    intro i
    refine (hBm i).inter ?_
    have h : Measurable fun ω : Env d => ω.2 i.2 (i.1.count (i.2 : Site d)) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
    exact h (Set.to_countable
      {a : Instr d | (i.2 : Site d) = v ∨ ∃ p, a = some p ∧ nbr (i.2 : Site d) p = v}).measurableSet
  have hDdis : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => hij ?_
    have h := chosen_unique hLA he i.2.2 j.2.2 hi.1 hj.1
    exact Prod.ext h.1 (Subtype.ext h.2)
  -- the visited sets
  have hDE : (⋃ i, D i) ⊆ {ω | v ∈ visK K ω} := by
    refine Set.iUnion_subset fun i ω h => ?_
    obtain ⟨⟨l, hlc, hl, _, hfirst⟩, hlet⟩ := h
    have hwK : (i.2 : Site d) ∈ K := hNK i.2.2
    rcases hlet with h | ⟨p, hp, hpv⟩
    · refine Finset.mem_filter.2 ⟨hv, l, legalFor_mono (thr_le_frozen K N) hl, ?_⟩
      rw [← h]
      exact hfirst.1
    · rw [← hlc, Multiset.coe_count] at hp
      have := then_visited hl hwK hfirst.1 hp (hpv ▸ hv)
      rwa [hpv] at this
  have hE' : {ω | v ∈ visK K (noSleep W ω)} ≤ᵐ[law d lam ρ] ⋃ i, B i := by
    filter_upwards [hG d lam ρ hd hlam hρ] with ω hg h
    obtain ⟨l, hl, hs⟩ := hBS d hd (K \ N) ∅ ω hg
    obtain ⟨w, hw, hpos⟩ := exists_active hLA hWN hl hs hvN h
    obtain ⟨w₀, hw₀, hmin⟩ := Finset.exists_min_image
      (N.filter fun x => 0 < actives ((runList ω l).1 x)) e
      ⟨w, Finset.mem_filter.2 ⟨hw, hpos⟩⟩
    rw [Finset.mem_filter] at hw₀
    refine Set.mem_iUnion.2 ⟨((l : Multiset (Site d)), ⟨w₀, hw₀.1⟩), l, rfl, hl, hs, hw₀.2,
      fun w' hw' hlt => ?_⟩
    by_contra h0
    exact absurd (hmin w' (Finset.mem_filter.2 ⟨hw', Nat.pos_of_ne_zero h0⟩)) (not_le.2 hlt)
  have hu0 : 0 ≤ uOf lam := by
    have : sOf lam ≤ 1 := by
      unfold sOf
      rw [div_le_one (by linarith)]
      linarith
    unfold uOf
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu1 : uOf lam / (2 * d) ≤ 1 := by
    have : 0 ≤ sOf lam := div_nonneg hlam.le (by linarith)
    have : uOf lam ≤ 1 := by
      unfold uOf
      linarith
    rw [div_le_one (by positivity)]
    linarith
  have hstep : ∀ i, ENNReal.ofReal (uOf lam / (2 * d)) * law d lam ρ (B i)
      ≤ law d lam ρ (D i) := by
    intro i
    by_cases hiv : (i.2 : Site d) = v
    · have h : D i = B i := Set.inter_eq_left.2 fun _ _ => Or.inl hiv
      rw [h]
      exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hu1)
    · obtain ⟨p, hp⟩ := hdir i.2 i.2.2 hiv
      set A : Set (Site d → ℕ → Instr d) := {σ | σ i.2 0 = some p} with hA
      have hAm : MeasurableSet A :=
        (show Measurable fun σ : Site d → ℕ → Instr d => σ i.2 0 from
          (measurable_pi_apply _).comp (measurable_pi_apply _))
          (MeasurableSet.singleton (some p))
      have hfresh := hF d lam ρ hd hlam hρ (fun x => i.1.count x) (B i) A (hBm i) hAm
        fun ω ω' h1 h2 => ⟨chosen_congr h1 h2, chosen_congr h1.symm fun x j hj => (h2 x j hj).symm⟩
      have hsub : B i ∩ {ω | (fun x j => ω.2 x (i.1.count x + j)) ∈ A} ⊆ D i := by
        rintro ω ⟨h1, h2⟩
        exact ⟨h1, Or.inr ⟨p, by simpa [hA] using h2, hp⟩⟩
      have := isProbabilityMeasure_instrLaw d lam hd hlam
      have : IsProbabilityMeasure (stacksLaw d lam) := by
        unfold stacksLaw
        infer_instance
      have hprod : law d lam ρ (B i ∩ {ω | (fun x j => ω.2 x (i.1.count x + j)) ∈ A})
          = law d lam ρ (B i) * stacksLaw d lam A := by
        refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
          (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 ?_
        rw [ENNReal.toReal_mul]
        exact hfresh
      rw [mul_comm, ← stacks_jump hd hlam i.2 p, ← hprod]
      exact measure_mono hsub
  have hmain : ENNReal.ofReal (uOf lam / (2 * d))
      * law d lam ρ {ω | v ∈ visK K (noSleep W ω)} ≤ law d lam ρ {ω | v ∈ visK K ω} :=
    calc _ ≤ ENNReal.ofReal (uOf lam / (2 * d)) * ∑' i, law d lam ρ (B i) := by
          gcongr
          exact (measure_mono_ae hE').trans (measure_iUnion_le _)
      _ ≤ ∑' i, law d lam ρ (D i) := by
          rw [← ENNReal.tsum_mul_left]
          exact ENNReal.tsum_le_tsum hstep
      _ = law d lam ρ (⋃ i, D i) := (measure_iUnion hDdis hDm).symm
      _ ≤ _ := measure_mono hDE
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hu0 (by positivity)),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  unfold Pr
  rw [measureReal_def, measureReal_def, mul_comm (2 * (d : ℝ))]
  exact h

end ArwThreshold
