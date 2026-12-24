import StoredChips.Claims.UniqueStationaryLaw
import StoredChips.InvariantProbability

/-!
The state with all heights `B` is reached from every state by additions without
jumps, so the driven chain has at most one stationary law.

One particle at a site of height `h < B` raises the height to `h + 1` and releases nothing with
probability `K(h, h+1) > 0`. If `p` and `q` are stationary and `r = p - q`, then `|r|` is invariant
too, because the chain does not create mass, and so are `|r| + r` and `|r| - r`. Each of the two is
positive at the state with all heights `B` if it is positive somewhere. Termination of the
stabilization is not used: it is enough that every row of the matrix has mass at most one.
-/

open Filter
open scoped ENNReal Topology

namespace HeightStacks

open StoredChips (Rule State Heights receive step run ends driven IsStationary Site)

section

variable {R : Rule} {d : ℕ} {V : Finset (Site d)} [NeZero d]

private lemma step_done (y : Heights R V) : step ((y, 0) : State R V) = PMF.pure (y, 0) := by
  unfold step
  rw [dite_eq_right]
  simp

/-- A state in which no particle waits does not change, so its probability increases in time. -/
private lemma run_le_succ (y : Heights R V) (t : ℕ) (s : State R V) :
    run t s (y, 0) ≤ run (t + 1) s (y, 0) := by
  induction t generalizing s with
  | zero =>
    classical
    change (PMF.pure s) (y, 0) ≤ ((step s).bind (run 0)) (y, 0)
    rw [PMF.pure_apply]
    split_ifs with h
    · subst h
      rw [step_done, PMF.pure_bind]
      change _ ≤ (PMF.pure ((y, 0) : State R V)) (y, 0)
      rw [PMF.pure_apply_self]
    · exact zero_le
  | succ t ih =>
    change ((step s).bind (run t)) (y, 0) ≤ ((step s).bind (run (t + 1))) (y, 0)
    rw [PMF.bind_apply, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun w => mul_le_mul' le_rfl (ih w)

private lemma bdd_run (s : State R V) (y : Heights R V) :
    BddAbove (Set.range fun t => (run t s (y, 0)).toReal) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)

private lemma tendsto_ends (s : State R V) (y : Heights R V) :
    Tendsto (fun t => (run t s (y, 0)).toReal) atTop (𝓝 (ends s y)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t =>
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) (run_le_succ y t s)) (bdd_run s y)

private lemma sum_ends_le (s : State R V) : ∑ y, ends s y ≤ 1 := by
  refine le_of_tendsto' (tendsto_finsetSum _ fun y _ => tendsto_ends s y) fun t => ?_
  rw [← ENNReal.toReal_sum fun y _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  refine (ENNReal.sum_le_tsum (f := fun y : Heights R V => run t s (y, 0)) Finset.univ).trans ?_
  exact (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun y : Heights R V => ((y, 0) : State R V)) (fun a b h => (Prod.mk.inj h).1)
      (run t s)).trans_eq (PMF.tsum_coe _)

/-- One particle at a site of height below `B` can raise the height and release nothing. -/
private lemma ends_up_pos (x : Heights R V) (i : V) (k : Fin (R.B + 1)) (hk : (k : ℕ) = x i + 1) :
    0 < ends ((x, Pi.single i 1) : State R V) (Function.update x i k) := by
  classical
  set s : State R V := (x, Pi.single i 1) with hs
  have hstep : (Function.update x i k, (0 : V → ℕ)) ∈ (step s).support := by
    have h : ∃ j, 1 ≤ s.2 j := ⟨i, by simp [hs]⟩
    have hj : h.choose = i := by
      by_contra hne
      have := h.choose_spec
      simp [hs, hne] at this
    unfold step
    rw [dite_eq_left h]
    suffices ∀ j : V, j = i → (Function.update x i k, (0 : V → ℕ)) ∈
        ((R.K (s.1 j)).bind fun k' =>
          (PMF.uniformOfFintype (Fin ((s.1 j : ℕ) + 1 - k') → Fin d × Bool)).map
            fun e => receive s j k' e).support from this h.choose hj
    intro j hj
    subst j
    refine (PMF.mem_support_bind_iff _ _ _).2
      ⟨k, (PMF.mem_support_iff _ _).2 (up_ne_zero R (x i) k hk), ?_⟩
    refine (PMF.mem_support_map_iff _ _ _).2
      ⟨fun _ => (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true), PMF.mem_support_uniformOfFintype _, ?_⟩
    have : IsEmpty (Fin ((s.1 i : ℕ) + 1 - k)) := by
      have h0 : (s.1 i : ℕ) + 1 - k = 0 := by simp only [hs]; omega
      rw [h0]
      infer_instance
    refine Prod.ext rfl (funext fun z => ?_)
    simp only [receive, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero,
      hs, Pi.single_eq_same, Nat.sub_self, Pi.zero_apply]
    rw [Function.update_apply]
    split_ifs with hz
    · rfl
    · exact Pi.single_eq_of_ne hz _
  have h1 : run 1 s (Function.update x i k, 0) ≠ 0 := by
    have e : (step s).bind (run 0) = step s := PMF.bind_pure _
    change ((step s).bind (run 0)) _ ≠ 0
    rw [e]
    exact (PMF.mem_support_iff _ _).1 hstep
  exact (ENNReal.toReal_pos h1 (PMF.apply_ne_top _ _)).trans_le (le_ciSup (bdd_run s _) 1)

omit [NeZero d] in
/-- An invariant weight that is positive somewhere is positive at the state with all heights `B`. -/
private lemma pos_top (M : Heights R V → Heights R V → ℝ) (f : Heights R V → ℝ)
    (hM : ∀ x y, 0 ≤ M x y) (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ y, f y = ∑ x, f x * M x y)
    (hup : ∀ (x : Heights R V) (i : V) (k : Fin (R.B + 1)), (k : ℕ) = x i + 1 →
      0 < M x (Function.update x i k))
    (x : Heights R V) (hx : 0 < f x) : 0 < f fun _ => Fin.last R.B := by
  induction h : ∑ i, (R.B - (x i : ℕ)) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases htop : ∀ i, (x i : ℕ) = R.B
    · have e : x = fun _ => Fin.last R.B := funext fun i => Fin.ext (htop i)
      rwa [← e]
    obtain ⟨i, hi⟩ := not_forall.1 htop
    have hlt : (x i : ℕ) + 1 < R.B + 1 := by have := (x i).isLt; omega
    set k : Fin (R.B + 1) := ⟨x i + 1, hlt⟩ with hk
    have hy : 0 < f (Function.update x i k) := by
      rw [hf]
      exact Finset.sum_pos' (fun z _ => mul_nonneg (hf0 z) (hM z _))
        ⟨x, Finset.mem_univ _, mul_pos hx (hup x i k rfl)⟩
    refine ih _ ?_ _ hy rfl
    subst h
    have hki : (k : ℕ) = x i + 1 := rfl
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; omega
      · rw [Function.update_of_ne hj]
    · rw [Function.update_self]; omega

end

/-- Proof of `SP6`. -/
theorem SP6_holds : SP6 := by
  intro R d _ V hV p q hp hq
  set M : Heights R V → Heights R V → ℝ :=
    fun x y => (∑ i : V, ends (x, Pi.single i 1) y) / (V.card : ℝ) with hMdef
  have hcard : (0 : ℝ) < V.card := Nat.cast_pos.2 hV.card_pos
  have hends : ∀ (s : State R V) y, 0 ≤ ends s y := fun s y =>
    ge_of_tendsto' (tendsto_ends s y) fun _ => ENNReal.toReal_nonneg
  have hM0 : ∀ x y, 0 ≤ M x y := fun x y =>
    div_nonneg (Finset.sum_nonneg fun _ _ => hends _ _) hcard.le
  have hMr : ∀ x, ∑ y, M x y ≤ 1 := fun x => by
    simp only [hMdef, ← Finset.sum_div]
    rw [Finset.sum_comm, div_le_one hcard]
    exact (Finset.sum_le_sum fun i _ => sum_ends_le _).trans (le_of_eq (by simp))
  have hup : ∀ (x : Heights R V) (i : V) (k : Fin (R.B + 1)), (k : ℕ) = x i + 1 →
      0 < M x (Function.update x i k) := fun x i k hk =>
    div_pos (Finset.sum_pos' (fun _ _ => hends _ _)
      ⟨i, Finset.mem_univ _, ends_up_pos x i k hk⟩) hcard
  have hdr : ∀ (r : Heights R V → ℝ) y, driven r y = ∑ x, r x * M x y := fun r y => by
    unfold driven
    rw [Finset.sum_comm]
    simp only [hMdef, mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]
  set r : Heights R V → ℝ := fun x => p x - q x with hrdef
  have hr : ∀ y, r y = ∑ x, r x * M x y := fun y => by
    simp only [hrdef, sub_mul, Finset.sum_sub_distrib]
    rw [← hdr p, ← hdr q, hp.2.2, hq.2.2]
  have hle : ∀ y, |r y| ≤ ∑ x, |r x| * M x y := fun y =>
    calc |r y| = |∑ x, r x * M x y| := by rw [← hr y]
      _ ≤ ∑ x, |r x * M x y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, |r x| * M x y :=
        Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hM0 x y)]
  have habs : ∀ y, |r y| = ∑ x, |r x| * M x y := by
    have htot : ∑ y, ∑ x, |r x| * M x y ≤ ∑ y, |r y| := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (abs_nonneg _) (hMr x)
    have h := (Finset.sum_eq_sum_iff_of_le fun y _ => hle y).1
      (le_antisymm (Finset.sum_le_sum fun y _ => hle y) htot)
    exact fun y => h y (Finset.mem_univ y)
  have key : ∀ c : ℝ, |c| = 1 → ∀ x, 0 < c * r x → 0 < c * r fun _ => Fin.last R.B := by
    intro c hc x hx
    have habsc : ∀ z, |c * r z| = |r z| := fun z => by rw [abs_mul, hc, one_mul]
    have hf0 : ∀ z, 0 ≤ |r z| + c * r z := fun z => by
      have := neg_abs_le (c * r z)
      rw [habsc] at this
      linarith
    have h := pos_top M (fun z => |r z| + c * r z) hM0 hf0
      (fun y => by
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← habs, ← hr])
      hup x (by have := abs_nonneg (r x); linarith)
    by_contra hn
    rw [← habsc, abs_of_nonpos (not_lt.1 hn), neg_add_cancel] at h
    exact lt_irrefl _ h
  have h0 : ∑ x, r x = 0 := by
    simp only [hrdef, Finset.sum_sub_distrib, hp.2.1, hq.2.1, sub_self]
  funext z
  by_contra hne
  have hz : r z ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨x, -, hx⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero r h0
    ⟨z, Finset.mem_univ _, hz⟩
  obtain ⟨x', -, hx'⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (fun x => -r x)
    (by rw [Finset.sum_neg_distrib, h0, neg_zero])
    ⟨z, Finset.mem_univ _, neg_ne_zero.2 hz⟩
  have h1 := key 1 abs_one x (by rwa [one_mul])
  have h2 := key (-1) (by rw [abs_neg, abs_one]) x' (by rwa [neg_one_mul])
  linarith

end HeightStacks
