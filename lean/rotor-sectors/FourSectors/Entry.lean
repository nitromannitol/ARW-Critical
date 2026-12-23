import FourSectors.Steps
import AlignedRotor.Deviation

/-! # The first entry of a site

Releasing the particles one at a time, each site other than the origin is the end of the walk of exactly one particle.
The last move of that walk gives the direction of the first entry, and the aggregates just before and just after it
give the data with a single visit. -/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter

namespace EntryProofs

/-- The site where the particle released after `n` others settles. -/
noncomputable def endsAt (n : ℕ) : Z2 := (newWalk (released n) (stopTime (released n))).2

/-- The sites occupied after `n` particles. -/
def occ (n : ℕ) : Set Z2 := {x | (released n).σ x = 1}

lemma occ_spec (n : ℕ) : (released n).σ = (occ n).indicator 1 ∧
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) (occ n) (released n).used := by
  obtain ⟨A, hσ, hA⟩ := alignedRelease_holds.2 n
  have : occ n = A := by
    ext x
    simp only [occ, Set.mem_setOf_eq, hσ]
    by_cases h : x ∈ A <;> simp [h]
  rw [this]
  exact ⟨hσ, hA⟩

/-- The aggregate after `n` particles. -/
noncomputable def agg (n : ℕ) (hn : 1 ≤ n) : Agg := ⟨n, hn, occ n, (released n).used, (occ_spec n).2⟩

lemma sigma_endsAt (n : ℕ) : (released n).σ (endsAt n) = 0 := Nat.sInf_mem (alignedRelease_holds.1 n)

lemma sigma_before {n i : ℕ} (hi : i < stopTime (released n)) : (released n).σ (newWalk (released n) i).2 ≠ 0 :=
  Nat.notMem_of_lt_sInf hi

lemma sigma_succ (n : ℕ) : (released (n + 1)).σ = (released n).σ + Pi.single (endsAt n) 1 :=
  stackWalk_σ alignedStack (s := ⟨(released n).σ + Pi.single 0 1, (released n).used⟩) (z := 0)
    (η := (released n).σ) rfl _

lemma used_walk (n t : ℕ) (x : Z2) : (newWalk (released n) t).1.used x = (released n).used x
    + odometer (stackPath alignedStack ⟨(released n).σ + Pi.single 0 1, (released n).used⟩ 0 t) x := by
  unfold newWalk
  rw [stackWalk_fst, moveList_used]

lemma sigma_mono (x : Z2) : Monotone fun n => (released n).σ x := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [sigma_succ, Pi.add_apply, Pi.single_apply]
  split_ifs <;> omega

lemma exists_endsAt_of_mem {n : ℕ} {x : Z2} (hx : (released n).σ x = 1) : ∃ m, endsAt m = x := by
  induction n with
  | zero => exact absurd hx (show (0 : ℤ) ≠ 1 by norm_num)
  | succ n ih =>
    by_cases h : x = endsAt n
    · exact ⟨n, h.symm⟩
    · rw [sigma_succ, Pi.add_apply, Pi.single_eq_of_ne h, add_zero] at hx
      exact ih hx

lemma endsAt_zero : endsAt 0 = 0 := by
  have h : stopTime (released 0) = 0 := Nat.sInf_eq_zero.2 (Or.inl (show (0 : ℤ) = 0 from rfl))
  unfold endsAt
  rw [h]
  rfl

/-- The inner bound of the shape theorem: every site is eventually occupied. -/
lemma exists_mem (x : Z2) : ∃ n, (released n).σ x = 1 := by
  obtain ⟨C, r₀, h⟩ := Book.t_rotor_shape 2 le_rfl
  have hlog : ∀ᶠ r : ℝ in atTop, zdNorm x < r - C * Real.log r ∧ r₀ ≤ r := by
    have h1 := Real.isLittleO_log_id_atTop.bound (c := 1 / (2 * (|C| + 1))) (by positivity)
    filter_upwards [h1, eventually_ge_atTop r₀, eventually_ge_atTop (1 : ℝ),
      eventually_gt_atTop (2 * zdNorm x)] with r hr hr0 hr1 hrx
    refine ⟨?_, hr0⟩
    rw [Real.norm_of_nonneg (Real.log_nonneg hr1), id, Real.norm_of_nonneg (by linarith)] at hr
    have h2 : (|C| + 1) * Real.log r ≤ (|C| + 1) * (1 / (2 * (|C| + 1)) * r) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    have h3 : (|C| + 1) * (1 / (2 * (|C| + 1)) * r) = r / 2 := by field_simp
    have h4 : C * Real.log r ≤ (|C| + 1) * Real.log r :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.log_nonneg hr1)
    linarith
  have hr : Tendsto (fun n : ℕ => Real.sqrt (n / Real.pi)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const Real.pi_pos)
  obtain ⟨n, ⟨hx, hr0⟩, hn⟩ := ((hr.eventually hlog).and (eventually_ge_atTop 1)).exists
  have hsqrt : Real.sqrt (n / Real.pi) = ((n : ℝ) / unitBallVolume 2) ^ (1 / ((2 : ℕ) : ℝ)) := by
    rw [Continuum.BallPotential.unitBallVolume_two, Real.sqrt_eq_rpow]
    norm_num
  exact ⟨n, (((h n hn _ hsqrt hr0 alignedStack alignedStack_isRotorStack_holds).2 _ _ (occ_spec n).2).1 hx :)⟩

end EntryProofs

open EntryProofs StepProofs in
theorem entry_holds : Entry := by
  intro z hz
  obtain ⟨n, hn⟩ : ∃ n, endsAt n = z := by
    obtain ⟨m, hm⟩ := exists_mem z
    exact exists_endsAt_of_mem hm
  have hfull : (released (n + 1)).σ z = 1 := by
    rw [sigma_succ, Pi.add_apply, ← hn, Pi.single_eq_same, sigma_endsAt, zero_add]
  have hempty : (released n).σ z = 0 := hn ▸ sigma_endsAt n
  have huniq : ∀ m, endsAt m = z → m = n := by
    intro m hm
    have hme : (released m).σ z = 0 := hm ▸ sigma_endsAt m
    have hmf : (released (m + 1)).σ z = 1 := by
      rw [sigma_succ, Pi.add_apply, ← hm, Pi.single_eq_same, sigma_endsAt, zero_add]
    rcases lt_trichotomy m n with h | h | h
    · have : (released (m + 1)).σ z ≤ (released n).σ z := sigma_mono z h
      omega
    · exact h
    · have : (released (n + 1)).σ z ≤ (released m).σ z := sigma_mono z h
      omega
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (hn.symm.trans endsAt_zero) hz
    · exact h
  -- the last move of the walk
  obtain ⟨t, ht⟩ : ∃ t, stopTime (released n) = t + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => hz ?_
    rw [← hn]
    unfold endsAt
    rw [h]
    rfl
  set p : Z2 := (newWalk (released n) t).2 with hp
  set k : ℕ := (newWalk (released n) t).1.used p with hk
  have hstep : z = p + step (departureDir k) := by
    rw [← hn]
    unfold endsAt
    rw [ht]
    exact head_alignedStack _ _
  have hfirst : FirstEntry z (departureDir k) := by
    refine ⟨n, hn1, hn, ?_⟩
    rw [ht, Nat.add_sub_cancel, ← hp]
    exact eq_sub_of_add_eq hstep.symm
  have hdir : ∀ d, FirstEntry z d → d = departureDir k := by
    rintro d ⟨m, -, hm, hmp⟩
    obtain rfl := huniq m hm
    rw [ht, Nat.add_sub_cancel, ← hp] at hmp
    refine step_injective (add_left_cancel (a := p) ?_)
    rw [← hstep, hmp, sub_add_cancel]
  refine ⟨⟨_, hfirst, hdir⟩, fun d hd => ?_⟩
  obtain rfl := hdir d hd
  refine ⟨agg (n + 1) (by omega), agg n hn1, rfl, ?_, fun h => ?_⟩
  swap
  · have h' : (released n).σ z = 1 := h
    omega
  have hused : (released n).used z = 0 := by
    by_contra h
    have h' : (released n).σ z = 1 := Deviation.mem_of_pos (agg n hn1) z (Nat.pos_of_ne_zero h)
    omega
  have hvz : (agg (n + 1) (by omega)).v z = 0 := by
    change (newWalk (released n) (stopTime (released n))).1.used z = 0
    rw [used_walk, hused, zero_add]
    refine List.count_eq_zero.2 fun h => ?_
    obtain ⟨i, hi, hiz⟩ := List.mem_map.1 h
    exact sigma_before (List.mem_range.1 hi) (show (released n).σ (newWalk (released n) i).2 = 0 from hiz ▸ hempty)
  have hvp : (agg (n + 1) (by omega)).v p = k + 1 := by
    change (newWalk (released n) (stopTime (released n))).1.used p = k + 1
    rw [ht, hk, hp]
    unfold newWalk
    rw [stackWalk_succ]
    simp [move]
  refine ⟨hz, hfull, hvz, ?_⟩
  have hzp : z - step (departureDir k) = p := (eq_sub_of_add_eq hstep.symm).symm
  have hsum := visits_eq_sum (agg (n + 1) (by omega)) hz
  have h1 : visits (agg (n + 1) (by omega)) z = 1 := by
    unfold visits
    rw [hvz, Set.indicator_of_mem (show z ∈ (agg (n + 1) (by omega)).A from hfull)]
  have hge : 1 ≤ dep (departureDir k) ((agg (n + 1) (by omega)).v (z - step (departureDir k))) := by
    rw [hzp, hvp, dep_succ, if_pos rfl]
    have := dep_nonneg (departureDir k) k
    omega
  rw [h1, Nat.cast_one] at hsum
  have h0 := dep_nonneg 0 ((agg (n + 1) (by omega)).v (z - step 0))
  have h1' := dep_nonneg 1 ((agg (n + 1) (by omega)).v (z - step 1))
  have h2 := dep_nonneg 2 ((agg (n + 1) (by omega)).v (z - step 2))
  have h3 := dep_nonneg 3 ((agg (n + 1) (by omega)).v (z - step 3))
  generalize departureDir k = e at hge ⊢
  fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hge ⊢ <;> omega

end AlignedRotor.FourSectors
