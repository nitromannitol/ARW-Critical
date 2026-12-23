/-
Parallel toppling: it stays bounded exactly when the configuration stabilizes, and it is a legal
toppling procedure.
-/
import ConeSandpile.Root

open Filter Topology

namespace ConeSandpile

namespace Parallel

private lemma step (s : Site → ℝ) (n : ℕ) (x : Site) :
    par s (n + 1) x = par s n x + max (s x + lap (par s n) x - 1) 0 / 4 := rfl

private lemma par_mono (s : Site → ℝ) (x : Site) : Monotone fun n => par s n x := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [step]
  have : 0 ≤ max (s x + lap (par s n) x - 1) 0 := le_max_right _ _
  linarith

/-- Parallel toppling stays below every supersolution. -/
private lemma par_le {s u : Site → ℝ} (hu : Supersolution s u) (n : ℕ) (x : Site) :
    par s n x ≤ u x := by
  induction n generalizing x with
  | zero => exact hu.1 x
  | succ n ih =>
    rw [step]
    have h1 := hu.2 x
    have h2 := ih x
    unfold lap at h1 ⊢
    rcases le_total (s x + ((par s n (x.1 + 1, x.2) - par s n x)
        + (par s n (x.1 - 1, x.2) - par s n x) + (par s n (x.1, x.2 + 1) - par s n x)
        + (par s n (x.1, x.2 - 1) - par s n x)) - 1) 0 with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith [ih (x.1 + 1, x.2), ih (x.1 - 1, x.2), ih (x.1, x.2 + 1), ih (x.1, x.2 - 1)]

private lemma finite_of_super {s u : Site → ℝ} (hu : Supersolution s u) : ParallelFinite s :=
  fun x => ⟨u x, by
    rintro _ ⟨n, rfl⟩
    exact par_le hu n x⟩

/-- The limit of parallel toppling is a supersolution. -/
private lemma super_of_finite {s : Site → ℝ} (h : ParallelFinite s) :
    Supersolution s fun x => ⨆ n, par s n x := by
  have hlim : ∀ x, Tendsto (fun n => par s n x) atTop (𝓝 (⨆ n, par s n x)) := fun x =>
    tendsto_atTop_ciSup (par_mono s x) (h x)
  refine ⟨fun x => le_ciSup (h x) 0, fun x => ?_⟩
  set v : Site → ℝ := fun x => ⨆ n, par s n x with hv
  have hlap : Tendsto (fun n => lap (par s n) x) atTop (𝓝 (lap v x)) :=
    ((((hlim _).sub (hlim x)).add ((hlim _).sub (hlim x))).add ((hlim _).sub (hlim x))).add
      ((hlim _).sub (hlim x))
  have h1 : Tendsto (fun n => max (s x + lap (par s n) x - 1) 0 / 4) atTop
      (𝓝 (max (s x + lap v x - 1) 0 / 4)) :=
    (((hlap.const_add (s x)).sub_const 1).max tendsto_const_nhds).div_const 4
  have h2 : Tendsto (fun n => max (s x + lap (par s n) x - 1) 0 / 4) atTop (𝓝 0) := by
    have h3 := ((hlim x).comp (tendsto_add_atTop_nat 1)).sub (hlim x)
    rw [sub_self] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, step, add_sub_cancel_left]
  have h4 := tendsto_nhds_unique h1 h2
  have h5 := le_max_left (s x + lap v x - 1) 0
  linarith

/-- Parallel toppling as a toppling procedure: round `n` happens at time `n`. -/
noncomputable def rounds (s : Site → ℝ) : TopplingProcedure where
  times := Set.range (Nat.cast : ℕ → ℝ)
  times_nonneg := by
    rintro _ ⟨n, rfl⟩
    exact Set.mem_Ici.2 (Nat.cast_nonneg n)
  times_wf := by
    rw [← Set.image_univ]
    exact ((Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone
      Nat.mono_cast).isWF
  times_closed := Nat.isClosedEmbedding_coe_real.isClosed_range
  zero_mem := ⟨0, Nat.cast_zero⟩
  u t x := par s ⌊t⌋₊ x
  u_zero x := by
    rw [Nat.floor_zero]
    rfl
  mono x := fun _ _ _ _ hab => par_mono s x (Nat.floor_le_floor hab)
  leftCont x t l ht _ hl hlim := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.1 hlim 1 one_pos] with n hn
    have h : t n = l := by
      obtain ⟨i, hi⟩ := ht n
      obtain ⟨j, hj⟩ := hl
      rw [← hi, ← hj, Nat.dist_cast_real] at hn
      have hij : i = j := by
        by_contra h'
        exact (not_le.2 hn) (Nat.pairwise_one_le_dist h')
      rw [← hi, ← hj, hij]
    rw [h]

private lemma rounds_image (s : Site → ℝ) (x : Site) :
    (fun t => (rounds s).u t x) '' (rounds s).times = Set.range fun n => par s n x := by
  show (fun t : ℝ => par s ⌊t⌋₊ x) '' Set.range (Nat.cast : ℕ → ℝ) = _
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun n => by simp only [Function.comp_apply, Nat.floor_natCast])

private lemma rounds_before (s : Site → ℝ) (n : ℕ) :
    (rounds s).before ((n + 1 : ℕ) : ℝ) = par s n := by
  funext x
  refine IsGreatest.csSup_eq ⟨⟨(n : ℝ), ⟨⟨n, rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · exact Set.mem_Iio.2 (Nat.cast_lt.2 n.lt_succ_self)
  · show par s ⌊(n : ℝ)⌋₊ x = par s n x
    rw [Nat.floor_natCast]
  · rintro _ ⟨_, ⟨⟨k, rfl⟩, hk⟩, rfl⟩
    show par s ⌊(k : ℝ)⌋₊ x ≤ par s n x
    rw [Nat.floor_natCast]
    exact par_mono s x (Nat.lt_succ_iff.1 (Nat.cast_lt.1 (Set.mem_Iio.1 hk)))

private lemma rounds_legal (s : Site → ℝ) : (rounds s).Legal s := by
  rintro _ ⟨k, rfl⟩ hk x
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.cast_pos.1 hk).ne'
  rw [rounds_before]
  show par s ⌊((n + 1 : ℕ) : ℝ)⌋₊ x - par s n x ≤ _
  rw [Nat.floor_natCast, step, add_sub_cancel_left]

private lemma rounds_stabilizing {s : Site → ℝ} (h : ParallelFinite s) :
    (rounds s).Stabilizing s := by
  have hfinal : (rounds s).final = fun x => ⨆ n, par s n x := by
    funext x
    rw [TopplingProcedure.final, rounds_image, sSup_range]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [rounds_image]
    exact h x
  · rw [hfinal]
    exact (super_of_finite h).2 x

end Parallel

open Parallel in
theorem parallelPiece : ParallelPiece := by
  intro hcrit
  have h1 : ParallelCriterion := by
    intro s
    rw [hcrit s]
    exact ⟨fun ⟨u, hu⟩ => finite_of_super hu, fun h => ⟨_, super_of_finite h⟩⟩
  refine ⟨h1, fun s => ⟨fun h => ?_, fun ⟨P, _, hP⟩ => ⟨P, hP⟩⟩⟩
  exact ⟨rounds s, rounds_legal s, rounds_stabilizing ((h1 s).1 h)⟩

end ConeSandpile
