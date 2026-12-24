import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.Common.LeastExistence

/-
Lines 323 and 405: under `P^L` the arrows at index zero point left, and at every site every signed
number of left jumps is reached at a left jump. The second claim holds because there are left jumps
beyond every index on both sides.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Some arrow in every far enough finite window points left, almost surely. -/
lemma P1_Pinned.ae_window (I : ℕ → ℕ → Finset ℤ) (N : ℕ) (hI : ∀ j, (I N j).card = j) :
    ∀ᵐ s ∂LeastAE.fairSite, ∃ j : ℕ, ∃ k ∈ I N j, s k = false := by
  rw [ae_iff]
  have hb : ∀ j : ℕ, LeastAE.fairSite {s | ¬ ∃ j : ℕ, ∃ k ∈ I N j, s k = false}
      ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    intro j
    have hsub : {s : ℤ → Bool | ¬ ∃ j : ℕ, ∃ k ∈ I N j, s k = false}
        ⊆ ((I N j : Finset ℤ) : Set ℤ).pi fun _ => {true} := by
      intro s hs k hk
      cases h : s k
      · exact absurd ⟨j, k, hk, h⟩ hs
      · rfl
    refine (measure_mono hsub).trans_eq ?_
    have h12 : (coin (1 / 2)).toMeasure {true} = (2⁻¹ : ℝ≥0∞) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by simp)).1 ?_
      rw [LeastAE.coin_half]
      simp
    unfold LeastAE.fairSite
    rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _,
      Finset.prod_const, h12, hI]
  refine le_antisymm ?_ bot_le
  exact ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) hb

/-- A counter which goes up by one at the times in `P`, infinitely often, takes every value just
before such a time. -/
lemma P1_Pinned.hit (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℤ) (h0 : f 0 = 0)
    (hs : ∀ n, f (n + 1) = f n + if P n then 1 else 0) (hP : ∀ N : ℕ, ∃ k, N ≤ k ∧ P k)
    (j : ℕ) : ∃ q, P q ∧ f q = j := by
  have hmono : Monotone f := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [hs n]
    split_ifs <;> omega
  have hunb : ∀ M : ℕ, ∃ n, (M : ℤ) ≤ f n := by
    intro M
    induction M with
    | zero => exact ⟨0, by simp [h0]⟩
    | succ M ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk, hPk⟩ := hP n
      refine ⟨k + 1, ?_⟩
      have h1 := hmono hk
      have h2 := hs k
      rw [ite_eq_left hPk] at h2
      push_cast
      omega
  have hex : ∃ n, (j : ℤ) + 1 ≤ f n := by
    obtain ⟨n, hn⟩ := hunb (j + 1)
    exact ⟨n, by exact_mod_cast hn⟩
  classical
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, h0] at this
    omega
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have h1 : (j : ℤ) + 1 ≤ f (q + 1) := by
    have := Nat.find_spec hex
    rwa [hq] at this
  have h2 : ¬ (j : ℤ) + 1 ≤ f q := Nat.find_min hex (by omega)
  have h3 := hs q
  by_cases h : P q
  · rw [ite_eq_left h] at h3
    exact ⟨q, h, by omega⟩
  · rw [ite_eq_right h] at h3
    omega

/-- The deterministic part: left jumps on both sides and at zero. -/
lemma P1_Pinned.reach (s : ℤ → Bool) (h0 : s 0 = false)
    (hr : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ s (k + 1) = false)
    (hl : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ s (-(k : ℤ)) = false) (δ : ℤ) :
    ∃ q : ℤ, s q = false ∧ count s {false} q = δ := by
  classical
  have hpos : ∀ n : ℕ, count s {false} (n : ℤ)
      = ∑ k ∈ Finset.Ioc (0 : ℤ) n, if s k = false then (1 : ℤ) else 0 := by
    intro n
    unfold count
    rw [Finset.Ioc_eq_empty (by omega : ¬ (n : ℤ) < 0), Finset.sum_empty, sub_zero]
    exact Finset.sum_congr rfl fun k _ => by simp
  have hneg : ∀ n : ℕ, count s {false} (-(n : ℤ))
      = -∑ k ∈ Finset.Ioc (-(n : ℤ)) 0, if s k = false then (1 : ℤ) else 0 := by
    intro n
    unfold count
    rw [Finset.Ioc_eq_empty (by omega : ¬ (0 : ℤ) < -(n : ℤ)), Finset.sum_empty, zero_sub]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by simp)
  rcases lt_trichotomy δ 0 with hδ | hδ | hδ
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, δ = -(j : ℤ) := ⟨(-δ).toNat, by omega⟩
    have hstep : ∀ n : ℕ,
        (∑ k ∈ Finset.Ioc (-((n + 1 : ℕ) : ℤ)) 0, if s k = false then (1 : ℤ) else 0)
          = (∑ k ∈ Finset.Ioc (-(n : ℤ)) 0, if s k = false then (1 : ℤ) else 0)
            + if s (-(n : ℤ)) = false then 1 else 0 := by
      intro n
      have e : Finset.Ioc (-((n + 1 : ℕ) : ℤ)) 0
          = insert (-(n : ℤ)) (Finset.Ioc (-(n : ℤ)) 0) := by
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      rw [e, Finset.sum_insert (by simp), add_comm]
    obtain ⟨q, hq, hf⟩ := P1_Pinned.hit (fun n => s (-(n : ℤ)) = false)
      (fun n => ∑ k ∈ Finset.Ioc (-(n : ℤ)) 0, if s k = false then (1 : ℤ) else 0)
      (by simp) hstep hl j
    refine ⟨-(q : ℤ), hq, ?_⟩
    rw [hneg, hf, hj]
  · exact ⟨0, h0, by rw [hδ]; simp [count]⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, δ = (j : ℤ) + 1 := ⟨(δ - 1).toNat, by omega⟩
    have hstep : ∀ n : ℕ, count s {false} ((n + 1 : ℕ) : ℤ)
        = count s {false} (n : ℤ) + if s (n + 1) = false then 1 else 0 := by
      intro n
      have e : Finset.Ioc (0 : ℤ) ((n + 1 : ℕ) : ℤ)
          = insert ((n : ℤ) + 1) (Finset.Ioc (0 : ℤ) n) := by
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      rw [hpos, hpos, e, Finset.sum_insert (by simp), add_comm]
    obtain ⟨q, hq, hf⟩ := P1_Pinned.hit (fun n : ℕ => s (n + 1) = false)
      (fun n => count s {false} (n : ℤ)) (by simp [count]) hstep hr j
    refine ⟨((q + 1 : ℕ) : ℤ), by exact_mod_cast hq, ?_⟩
    rw [hstep q, ite_eq_left hq, hf, hj]

lemma P1_Pinned.ae_site :
    ∀ᵐ s ∂LeastAE.pinSite, s 0 = false ∧
      ∀ δ : ℤ, ∃ q : ℤ, s q = false ∧ count s {false} q = δ := by
  have h0 : ∀ᵐ s ∂LeastAE.pinSite, s 0 = false := by
    have hE : MeasurableSet LeastAE.leftAtZero :=
      measurable_pi_apply (X := fun _ : ℤ => Bool) 0 (measurableSet_singleton false)
    rw [LeastAE.pinSite_eq]
    exact Measure.ae_smul_measure (ae_restrict_mem hE) _
  have hac : LeastAE.pinSite ≪ LeastAE.fairSite := by
    rw [LeastAE.pinSite_eq]
    exact Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have hr : ∀ᵐ s ∂LeastAE.fairSite, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ s (k + 1) = false := by
    refine ae_all_iff.2 fun N => ?_
    have := P1_Pinned.ae_window (fun N j => Finset.Ioc (N : ℤ) (N + j)) N (fun j => by simp)
    filter_upwards [this] with s ⟨j, k, hk, hs⟩
    rw [Finset.mem_Ioc] at hk
    refine ⟨(k - 1).toNat, by omega, ?_⟩
    have e : ((k - 1).toNat : ℤ) + 1 = k := by omega
    rw [e]; exact hs
  have hl : ∀ᵐ s ∂LeastAE.fairSite, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ s (-(k : ℤ)) = false := by
    refine ae_all_iff.2 fun N => ?_
    have := P1_Pinned.ae_window (fun N j => Finset.Ico (-(N : ℤ) - j) (-N)) N (fun j => by simp)
    filter_upwards [this] with s ⟨j, k, hk, hs⟩
    rw [Finset.mem_Ico] at hk
    refine ⟨(-k).toNat, by omega, ?_⟩
    have e : -(((-k).toNat : ℤ)) = k := by omega
    rw [e]; exact hs
  filter_upwards [h0, hac.ae_le hr, hac.ae_le hl] with s hs0 hsr hsl
  exact ⟨hs0, P1_Pinned.reach s hs0 hsr hsl⟩

theorem P1_Pinned_holds (𝓜 : Set Model) : P1_Pinned 𝓜 := by
  intro lam _
  have h : ∀ᵐ e ∂(Measure.infinitePi fun _ : ℤ => LeastAE.pinSite), ∀ x : ℤ, e x 0 = false ∧
      ∀ δ : ℤ, ∃ q : ℤ, e x q = false ∧ count (e x) {false} q = δ :=
    ae_all_iff.2 fun x => (measurePreserving_eval_infinitePi (fun _ : ℤ => LeastAE.pinSite) x
      ).quasiMeasurePreserving.ae P1_Pinned.ae_site
  have : IsProbabilityMeasure (lam.all ℤ) := inferInstance
  have h' : ∀ᵐ ω ∂lawLeft lam, ∀ x : ℤ, ω.1 x 0 = false ∧
      ∀ δ : ℤ, ∃ q : ℤ, ω.1 x q = false ∧ count (ω.1 x) {false} q = δ :=
    measurePreserving_fst.quasiMeasurePreserving.ae h
  filter_upwards [h'] with ω hω
  exact ⟨fun x => (hω x).1, fun x δ => (hω x).2 δ⟩

end ArwHyper

#print axioms ArwHyper.P1_Pinned_holds
