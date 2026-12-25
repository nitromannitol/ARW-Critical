import StoredChipsGroups.Claims

/-!
Uniqueness of the stationary law of the driven chain of the groups.

One chip at a site with fewer than `q a - 1` chips causes no toppling. So the state with
`q a - 1` chips at every site is reached from every state. If `p` and `p'` are stationary and
`r = p - p'`, then `|r|` is invariant too, because the chain does not create mass, and so are
`|r| + r` and `|r| - r`. Each of the two is positive at the full state if it is positive somewhere.
Termination of the stabilization is not used: it is enough that every row has mass at most one.
The two hypotheses are not used.
-/

open Filter
open scoped ENNReal Topology

namespace StoredChips.Groups

/-! ### Weights on a finite set that are invariant under a matrix -/

/-- Two invariant weights of the same mass are equal, if the rows have mass at most one and every
nonnegative invariant weight that is positive somewhere is positive at `top`. -/
private lemma eq_of_invariant {α : Type*} [Fintype α] (M : α → α → ℝ) (top : α)
    (hM0 : ∀ x y, 0 ≤ M x y) (hMr : ∀ x, ∑ y, M x y ≤ 1)
    (htop : ∀ f : α → ℝ, (∀ x, 0 ≤ f x) → (∀ y, f y = ∑ x, f x * M x y) →
      ∀ x, 0 < f x → 0 < f top)
    (p p' : α → ℝ) (hp : ∀ y, p y = ∑ x, p x * M x y) (hp' : ∀ y, p' y = ∑ x, p' x * M x y)
    (hmass : ∑ x, p x = ∑ x, p' x) : p = p' := by
  set r : α → ℝ := fun x => p x - p' x with hrdef
  have hr : ∀ y, r y = ∑ x, r x * M x y := fun y => by
    simp only [hrdef, sub_mul, Finset.sum_sub_distrib]
    rw [← hp, ← hp']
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
  have key : ∀ c : ℝ, |c| = 1 → ∀ x, 0 < c * r x → 0 < c * r top := by
    intro c hc x hx
    have habsc : ∀ z, |c * r z| = |r z| := fun z => by rw [abs_mul, hc, one_mul]
    have hf0 : ∀ z, 0 ≤ |r z| + c * r z := fun z => by
      have := neg_abs_le (c * r z)
      rw [habsc] at this
      linarith
    have h := htop (fun z => |r z| + c * r z) hf0
      (fun y => by
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← habs, ← hr])
      x (by have := abs_nonneg (r x); linarith)
    by_contra hn
    rw [← habsc, abs_of_nonpos (not_lt.1 hn), neg_add_cancel] at h
    exact lt_irrefl _ h
  have h0 : ∑ x, r x = 0 := by
    simp only [hrdef, Finset.sum_sub_distrib, hmass, sub_self]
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

/-- An invariant weight that is positive somewhere is positive at the full state, if every height
below the largest one can be raised by one. -/
private lemma pos_top {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : Fin n)
    (hT : (T : ℕ) + 1 = n) (M : (ι → Fin n) → (ι → Fin n) → ℝ) (hM : ∀ x y, 0 ≤ M x y)
    (hup : ∀ (x : ι → Fin n) (i : ι) (k : Fin n), (k : ℕ) = x i + 1 →
      0 < M x (Function.update x i k))
    (f : (ι → Fin n) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ y, f y = ∑ x, f x * M x y)
    (x : ι → Fin n) (hx : 0 < f x) : 0 < f fun _ => T := by
  induction h : ∑ i, (n - (x i : ℕ)) using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    by_cases htop : ∀ i, x i = T
    · have e : x = fun _ => T := funext htop
      rwa [← e]
    obtain ⟨i, hi⟩ := not_forall.1 htop
    have hlt : (x i : ℕ) + 1 < n := by
      have h1 := (x i).isLt
      have h2 : (x i : ℕ) ≠ T := fun h => hi (Fin.ext h)
      omega
    set k : Fin n := ⟨x i + 1, hlt⟩ with hk
    have hki : (k : ℕ) = x i + 1 := rfl
    have hy : 0 < f (Function.update x i k) := by
      rw [hf]
      exact Finset.sum_pos' (fun z _ => mul_nonneg (hf0 z) (hM z _))
        ⟨x, Finset.mem_univ _, mul_pos hx (hup x i k hki)⟩
    refine ih _ ?_ _ hy rfl
    subst h
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; omega
      · rw [Function.update_of_ne hj]
    · rw [Function.update_self]; omega

/-! ### The end law of the groups -/

section

variable {d : ℕ} [NeZero d] {q a : ℕ} {V : Finset (Site d)}

private lemma step_stable (y : Stable q a V) : step q a (val y) = PMF.pure (val y) := by
  unfold step
  rw [dite_eq_right]
  rintro ⟨i, hi⟩
  exact absurd (y i).isLt (not_lt.2 hi)

/-- A stable configuration does not change, so its probability increases in time. -/
private lemma run_le_succ (y : Stable q a V) (t : ℕ) (m : V → ℕ) :
    run q a t m (val y) ≤ run q a (t + 1) m (val y) := by
  induction t generalizing m with
  | zero =>
    classical
    change (PMF.pure m) (val y) ≤ ((step q a m).bind (run q a 0)) (val y)
    rw [PMF.pure_apply]
    split_ifs with h
    · subst h
      rw [step_stable, PMF.pure_bind]
      change _ ≤ (PMF.pure (val y)) (val y)
      rw [PMF.pure_apply_self]
    · exact zero_le
  | succ t ih =>
    change ((step q a m).bind (run q a t)) (val y)
      ≤ ((step q a m).bind (run q a (t + 1))) (val y)
    rw [PMF.bind_apply, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun w => mul_le_mul' le_rfl (ih w)

private lemma bdd_run (m y : V → ℕ) : BddAbove (Set.range fun t => (run q a t m y).toReal) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)

private lemma tendsto_ends (m : V → ℕ) (y : Stable q a V) :
    Tendsto (fun t => (run q a t m (val y)).toReal) atTop (𝓝 (ends q a m (val y))) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t =>
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) (run_le_succ y t m)) (bdd_run m (val y))

private lemma sum_ends_le (m : V → ℕ) : ∑ y : Stable q a V, ends q a m (val y) ≤ 1 := by
  refine le_of_tendsto' (tendsto_finsetSum _ fun y _ => tendsto_ends m y) fun t => ?_
  rw [← ENNReal.toReal_sum fun y _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  refine (ENNReal.sum_le_tsum (f := fun y : Stable q a V => run q a t m (val y))
    Finset.univ).trans ?_
  exact (ENNReal.tsum_comp_le_tsum_of_injective (f := fun y : Stable q a V => val y)
    (fun x y h => funext fun i => Fin.ext (congrFun h i)) (run q a t m)).trans_eq (PMF.tsum_coe _)

/-- One chip at a site with fewer than `q a - 1` chips stays there. -/
private lemma ends_up_pos (x : Stable q a V) (i : V) (k : Fin (q * a)) (hk : (k : ℕ) = x i + 1) :
    0 < ends q a (val x + Pi.single i 1) (val (Function.update x i k)) := by
  have e : val x + Pi.single i 1 = val (Function.update x i k) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [val, hk]
    · simp [val, hj]
  rw [e]
  refine lt_of_lt_of_le ?_ (le_ciSup (bdd_run (q := q) (a := a) _ _) 0)
  change 0 < ((PMF.pure (val (Function.update x i k))) (val (Function.update x i k))).toReal
  rw [PMF.pure_apply_self, ENNReal.toReal_one]
  exact one_pos

end

/-- On a nonempty set the driven chain of the groups has at most one stationary law. -/
theorem atMostOneStationary : EndLaws → OneChipAdded → AtMostOneStationary := by
  intro _ _ q a ha d _ hq V hV p p' hp hp'
  set M : Stable q a V → Stable q a V → ℝ :=
    fun x y => (∑ i : V, ends q a (val x + Pi.single i 1) (val y)) / (V.card : ℝ) with hMdef
  have hcard : (0 : ℝ) < V.card := Nat.cast_pos.2 hV.card_pos
  have hends : ∀ (m : V → ℕ) (y : Stable q a V), 0 ≤ ends q a m (val y) := fun m y =>
    ge_of_tendsto' (tendsto_ends m y) fun _ => ENNReal.toReal_nonneg
  have hM0 : ∀ x y, 0 ≤ M x y := fun x y =>
    div_nonneg (Finset.sum_nonneg fun _ _ => hends _ _) hcard.le
  have hMr : ∀ x, ∑ y, M x y ≤ 1 := fun x => by
    simp only [hMdef, ← Finset.sum_div]
    rw [Finset.sum_comm, div_le_one hcard]
    exact (Finset.sum_le_sum fun i _ => sum_ends_le _).trans (le_of_eq (by simp))
  have hup : ∀ (x : Stable q a V) (i : V) (k : Fin (q * a)), (k : ℕ) = x i + 1 →
      0 < M x (Function.update x i k) := fun x i k hk =>
    div_pos (Finset.sum_pos' (fun _ _ => hends _ _)
      ⟨i, Finset.mem_univ _, ends_up_pos x i k hk⟩) hcard
  have hdr : ∀ (r : Stable q a V → ℝ) y, driven r y = ∑ x, r x * M x y := fun r y => by
    unfold driven
    rw [Finset.sum_comm]
    simp only [hMdef, mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]
  have hpos : 0 < q * a := Nat.mul_pos hq (by omega)
  exact eq_of_invariant M (fun _ => ⟨q * a - 1, Nat.sub_lt hpos one_pos⟩) hM0 hMr
    (pos_top _ (Nat.sub_add_cancel hpos) M hM0 hup) p p'
    (fun y => by rw [← hdr p, hp.2.2]) (fun y => by rw [← hdr p', hp'.2.2])
    (by rw [hp.2.1, hp'.2.1])

end StoredChips.Groups
