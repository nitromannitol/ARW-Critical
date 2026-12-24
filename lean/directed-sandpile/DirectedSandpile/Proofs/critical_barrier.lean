-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
`critical_barrier` (l.163-170): the solution of slope `1/2` goes down.

`g` is the solution with `g 0 x = ⌊x/2⌋` for `Y = 0`.  Its increments in `x` stay in `{0, 1}`,
in one period of the background its sum over one spatial period falls by at least `32`, there
are finitely many profiles up to constants, and so `g` goes down by a constant `D` in a
multiple of the period.  Translation gives the same slope for every value of `Y`.

-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

/-- `η₀` at the time `t` and the point `x`. -/
private def critical_barrier_eta (t x : ℤ) : ℤ := eta0 (t, fun _ => x)

/-- The solution with `g 0 x = ⌊x/2⌋`. -/
private def critical_barrier_g : ℕ → ℤ → ℤ
  | 0, x => x / 2
  | t + 1, x => (critical_barrier_eta ((t : ℤ) + 1) x + critical_barrier_g t x +
      (critical_barrier_g t (x + 1) + critical_barrier_g t (x - 1))) / 3

private lemma critical_barrier_eta_eq (t x : ℤ) : critical_barrier_eta t x =
    if t % 132 < 48 ∧ (8 : ℤ) ∣ x + t % 132 then 2
    else if 48 ≤ t % 132 ∧ t % 132 < 96 ∧ (8 : ℤ) ∣ x - t % 132 then 2
    else if t % 132 < 96 then 1 else 0 := rfl

private lemma critical_barrier_eta_phase (t : ℤ) :
    (t % 132 < 96 ∧ ∀ x, 1 ≤ critical_barrier_eta t x ∧ critical_barrier_eta t x ≤ 2) ∨
      (96 ≤ t % 132 ∧ ∀ x, critical_barrier_eta t x = 0) := by
  rcases lt_or_ge (t % 132) 96 with h | h
  · refine Or.inl ⟨h, fun x => ?_⟩
    rw [critical_barrier_eta_eq]
    split_ifs <;> omega
  · refine Or.inr ⟨h, fun x => ?_⟩
    rw [critical_barrier_eta_eq]
    split_ifs <;> omega

private lemma critical_barrier_eta_space (t x : ℤ) :
    critical_barrier_eta t (x + 8) = critical_barrier_eta t x := by
  have h1 : ((8 : ℤ) ∣ x + 8 + t % 132) ↔ (8 : ℤ) ∣ x + t % 132 := by omega
  have h2 : ((8 : ℤ) ∣ x + 8 - t % 132) ↔ (8 : ℤ) ∣ x - t % 132 := by omega
  simp only [critical_barrier_eta_eq, h1, h2]

private lemma critical_barrier_eta_time (t : ℤ) (k : ℕ) (x : ℤ) :
    critical_barrier_eta (t + 132 * (k : ℤ)) x = critical_barrier_eta t x := by
  have h : (t + 132 * (k : ℤ)) % 132 = t % 132 := by omega
  simp only [critical_barrier_eta_eq, h]

private lemma critical_barrier_g_space (t : ℕ) (x : ℤ) :
    critical_barrier_g t (x + 8) = critical_barrier_g t x + 4 := by
  induction t generalizing x with
  | zero =>
    simp only [critical_barrier_g]
    omega
  | succ t ih =>
    have e1 : x + 8 + 1 = x + 1 + 8 := by ring
    have e2 : x + 8 - 1 = x - 1 + 8 := by ring
    simp only [critical_barrier_g, e1, e2, ih, critical_barrier_eta_space]
    omega

/-- The increments stay in `{0, 1}`. -/
private lemma critical_barrier_g_step (t : ℕ) (x : ℤ) :
    0 ≤ critical_barrier_g t (x + 1) - critical_barrier_g t x ∧
      critical_barrier_g t (x + 1) - critical_barrier_g t x ≤ 1 := by
  induction t generalizing x with
  | zero =>
    simp only [critical_barrier_g]
    omega
  | succ t ih =>
    have h1 := ih (x - 1)
    have h2 := ih x
    have h3 := ih (x + 1)
    rw [sub_add_cancel] at h1
    have e : x + 1 - 1 = x := by ring
    simp only [critical_barrier_g, e]
    rcases critical_barrier_eta_phase ((t : ℤ) + 1) with ⟨-, h⟩ | ⟨-, h⟩
    · have ha := h x
      have hb := h (x + 1)
      omega
    · rw [h x, h (x + 1)]
      omega

/-! ### One period -/

private def critical_barrier_S (t : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 8, critical_barrier_g t (i : ℤ)

private def critical_barrier_M (t : ℕ) : ℤ :=
  (Finset.range 8).sup' (Finset.nonempty_range_add_one (n := 7))
    fun i => 2 * critical_barrier_g t (i : ℤ) - (i : ℤ)

/-- In the first two parts of a period the sum increases by at most `1`. -/
private lemma critical_barrier_S_up (t : ℕ) (ht : ((t : ℤ) + 1) % 132 < 96) :
    critical_barrier_S (t + 1) ≤ critical_barrier_S t + 1 := by
  have key : ∀ x : ℤ, critical_barrier_g (t + 1) x ≤ critical_barrier_g t x +
      if critical_barrier_eta ((t : ℤ) + 1) x = 2 then 1 else 0 := by
    intro x
    have h1 := critical_barrier_g_step t (x - 1)
    have h2 := critical_barrier_g_step t x
    rw [sub_add_cancel] at h1
    simp only [critical_barrier_g]
    rcases critical_barrier_eta_phase ((t : ℤ) + 1) with ⟨-, h⟩ | ⟨h', -⟩
    · have ha := h x
      split_ifs <;> omega
    · omega
  have one : ∑ i ∈ Finset.range 8,
      (if critical_barrier_eta ((t : ℤ) + 1) (i : ℤ) = 2 then (1 : ℤ) else 0) ≤ 1 := by
    have hm : (((t : ℤ) + 1) % 132) % 8 = (((t + 1) % 132 % 8 : ℕ) : ℤ) := by
      push_cast
      ring
    have eta2 : ∀ x : ℤ, critical_barrier_eta ((t : ℤ) + 1) x = 2 →
        (((t : ℤ) + 1) % 132 < 48 ∧ (8 : ℤ) ∣ x + ((t : ℤ) + 1) % 132) ∨
          (48 ≤ ((t : ℤ) + 1) % 132 ∧ (8 : ℤ) ∣ x - ((t : ℤ) + 1) % 132) := by
      intro x hx
      rw [critical_barrier_eta_eq] at hx
      split_ifs at hx with h1 h2
      · exact Or.inl h1
      · exact Or.inr ⟨h2.1, h2.2.2⟩
      all_goals omega
    rw [Finset.sum_boole]
    norm_cast
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hi hj
    have h1 := eta2 _ hi.2
    have h2 := eta2 _ hj.2
    omega
  unfold critical_barrier_S
  refine (Finset.sum_le_sum (s := Finset.range 8) fun (i : ℕ) _ => key (i : ℤ)).trans ?_
  rw [Finset.sum_add_distrib]
  linarith

/-- In the third part the maximum falls, and the sum does not increase. -/
private lemma critical_barrier_M_down (t : ℕ) (ht : 96 ≤ ((t : ℤ) + 1) % 132) :
    critical_barrier_M (t + 1) ≤ critical_barrier_M t - 1 := by
  have h0 : ∀ x, critical_barrier_eta ((t : ℤ) + 1) x = 0 := by
    rcases critical_barrier_eta_phase ((t : ℤ) + 1) with ⟨h', -⟩ | ⟨-, h⟩
    · omega
    · exact h
  have hle : ∀ x : ℤ, 2 * critical_barrier_g t x - x ≤ critical_barrier_M t := by
    have small : ∀ i : ℕ, i < 8 →
        2 * critical_barrier_g t (i : ℤ) - (i : ℤ) ≤ critical_barrier_M t := fun i hi =>
      Finset.le_sup' (fun i : ℕ => 2 * critical_barrier_g t (i : ℤ) - (i : ℤ))
        (Finset.mem_range.2 hi)
    have per : Function.Periodic (fun x : ℤ => 2 * critical_barrier_g t x - x) 8 := by
      intro x
      simp only [critical_barrier_g_space]
      ring
    intro x
    obtain ⟨y, hy, e⟩ := per.exists_mem_Ico₀ (by norm_num) x
    have h := small y.toNat (by have := hy.1; have := hy.2; omega)
    rw [Int.toNat_of_nonneg hy.1] at h
    exact e.trans_le h
  refine Finset.sup'_le _ _ fun i _ => ?_
  have h1 := critical_barrier_g_step t ((i : ℤ) - 1)
  have h2 := critical_barrier_g_step t (i : ℤ)
  rw [sub_add_cancel] at h1
  have a := hle (i : ℤ)
  have b := hle ((i : ℤ) + 1)
  have c := hle ((i : ℤ) - 1)
  simp only [critical_barrier_g, h0]
  omega

private lemma critical_barrier_S_down (t : ℕ) (ht : 96 ≤ ((t : ℤ) + 1) % 132) :
    critical_barrier_S (t + 1) ≤ critical_barrier_S t := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := critical_barrier_g_step t ((i : ℤ) - 1)
  have h2 := critical_barrier_g_step t (i : ℤ)
  rw [sub_add_cancel] at h1
  have h0 : ∀ x, critical_barrier_eta ((t : ℤ) + 1) x = 0 := by
    rcases critical_barrier_eta_phase ((t : ℤ) + 1) with ⟨h', -⟩ | ⟨-, h⟩
    · omega
    · exact h
  simp only [critical_barrier_g, h0]
  omega

/-- `b - 2 ≤ a ≤ b` for the maximum and the mean of `g(t, x) - x/2`. -/
private lemma critical_barrier_S_M (t : ℕ) :
    8 * critical_barrier_M t - 32 ≤ 2 * critical_barrier_S t - 28 ∧
      2 * critical_barrier_S t - 28 ≤ 8 * critical_barrier_M t := by
  have esum : ∑ i ∈ Finset.range 8, (2 * critical_barrier_g t (i : ℤ) - (i : ℤ)) =
      2 * critical_barrier_S t - 28 := by
    unfold critical_barrier_S
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
  rw [← esum]
  constructor
  · obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := 7))
      fun i => 2 * critical_barrier_g t (i : ℤ) - (i : ℤ)
    have e' : critical_barrier_M t = 2 * critical_barrier_g t (j : ℤ) - (j : ℤ) := e
    rw [e']
    have s0 := critical_barrier_g_step t 0
    have s1 := critical_barrier_g_step t 1
    have s2 := critical_barrier_g_step t 2
    have s3 := critical_barrier_g_step t 3
    have s4 := critical_barrier_g_step t 4
    have s5 := critical_barrier_g_step t 5
    have s6 := critical_barrier_g_step t 6
    have s7 := critical_barrier_g_step t 7
    have per := critical_barrier_g_space t 0
    norm_num at s0 s1 s2 s3 s4 s5 s6 s7 per
    rw [Finset.mem_range] at hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    interval_cases j <;> push_cast <;> omega
  · have h := Finset.sum_le_card_nsmul (Finset.range 8)
      (fun i => 2 * critical_barrier_g t (i : ℤ) - (i : ℤ)) (critical_barrier_M t)
      fun i hi => Finset.le_sup' (fun i : ℕ => 2 * critical_barrier_g t (i : ℤ) - (i : ℤ)) hi
    simpa using h

private lemma critical_barrier_period (k : ℕ) :
    critical_barrier_S (132 * (k + 1)) ≤ critical_barrier_S (132 * k) - 32 := by
  have up : ∀ n ≤ 95, critical_barrier_S (132 * k + n) ≤ critical_barrier_S (132 * k) + n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := critical_barrier_S_up (132 * k + n) (by omega)
      rw [add_assoc] at h2
      push_cast
      omega
  have down : ∀ n ≤ 36, critical_barrier_M (132 * k + 95 + n) ≤
      critical_barrier_M (132 * k + 95) - n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := critical_barrier_M_down (132 * k + 95 + n) (by omega)
      rw [add_assoc (132 * k + 95)] at h2
      push_cast
      omega
  have hM := down 36 le_rfl
  have h95 := up 95 le_rfl
  have a := (critical_barrier_S_M (132 * k + 95)).1
  have b := (critical_barrier_S_M (132 * k + 95 + 36)).2
  have last := critical_barrier_S_up (132 * k + 95 + 36) (by omega)
  have e : 132 * (k + 1) = 132 * k + 95 + 36 + 1 := by ring
  rw [e]
  push_cast at hM h95
  omega

/-! ### The slope -/

private lemma critical_barrier_drop :
    ∃ (T0 P : ℕ) (D : ℤ), 0 < P ∧ 0 < D ∧
      ∀ s x, critical_barrier_g (T0 + s + P) x = critical_barrier_g (T0 + s) x - D := by
  set prof : ℕ → Fin 8 → Set.Icc (0 : ℤ) 7 := fun k i =>
    ⟨max 0 (min (critical_barrier_g (132 * k) (i : ℕ) - critical_barrier_g (132 * k) 0) 7),
      le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩ with hprof
  have hbound : ∀ t : ℕ, ∀ i : ℕ, i < 8 →
      0 ≤ critical_barrier_g t (i : ℤ) - critical_barrier_g t 0 ∧
        critical_barrier_g t (i : ℤ) - critical_barrier_g t 0 ≤ (i : ℤ) := by
    intro t i hi
    clear hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h := critical_barrier_g_step t (i : ℤ)
      push_cast
      omega
  obtain ⟨i, j, hij, he⟩ : ∃ i j : ℕ, i < j ∧ prof i = prof j := by
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite prof
    rcases lt_or_gt_of_ne hab with h' | h'
    exacts [⟨a, b, h', h⟩, ⟨b, a, h', h.symm⟩]
  set D : ℤ := critical_barrier_g (132 * i) 0 - critical_barrier_g (132 * j) 0 with hD
  have hsame : ∀ n : ℕ, n < 8 →
      critical_barrier_g (132 * j) (n : ℤ) = critical_barrier_g (132 * i) (n : ℤ) - D := by
    intro n hn
    have h := congrArg Subtype.val (congrFun he ⟨n, hn⟩)
    simp only [hprof] at h
    have a := hbound (132 * i) n hn
    have b := hbound (132 * j) n hn
    omega
  have hall : ∀ x, critical_barrier_g (132 * j) x = critical_barrier_g (132 * i) x - D := by
    have per : Function.Periodic
        (fun x => critical_barrier_g (132 * j) x - critical_barrier_g (132 * i) x) 8 := by
      intro x
      simp only [critical_barrier_g_space]
      ring
    intro x
    obtain ⟨y, hy, e⟩ := per.exists_mem_Ico₀ (by norm_num) x
    have h := hsame y.toNat (by have := hy.1; have := hy.2; omega)
    rw [Int.toNat_of_nonneg hy.1] at h
    omega
  have hfall : ∀ m : ℕ, critical_barrier_S (132 * (i + m)) ≤
      critical_barrier_S (132 * i) - 32 * (m : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := critical_barrier_period (i + m)
      rw [← add_assoc]
      push_cast
      omega
  have hDpos : 0 < D := by
    have h := hfall (j - i)
    rw [show i + (j - i) = j by omega] at h
    have e : critical_barrier_S (132 * j) = critical_barrier_S (132 * i) - 8 * D := by
      unfold critical_barrier_S
      rw [Finset.sum_congr rfl fun n hn => hsame n (Finset.mem_range.1 hn),
        Finset.sum_sub_distrib]
      simp
    have h' : (0 : ℤ) < ((j - i : ℕ) : ℤ) := by omega
    omega
  refine ⟨132 * i, 132 * (j - i), D, by omega, hDpos, fun s => ?_⟩
  induction s with
  | zero =>
    intro x
    rw [add_zero, show 132 * i + 132 * (j - i) = 132 * j by omega]
    exact hall x
  | succ s ih =>
    intro x
    have e : 132 * i + (s + 1) + 132 * (j - i) = (132 * i + s + 132 * (j - i)) + 1 := by ring
    have eη : critical_barrier_eta (((132 * i + s + 132 * (j - i) : ℕ) : ℤ) + 1) x =
        critical_barrier_eta (((132 * i + s : ℕ) : ℤ) + 1) x := by
      have e' : (((132 * i + s + 132 * (j - i) : ℕ) : ℤ) + 1) =
          (((132 * i + s : ℕ) : ℤ) + 1) + 132 * ((j - i : ℕ) : ℤ) := by
        push_cast
        ring
      rw [e', critical_barrier_eta_time]
    rw [e, ← add_assoc (132 * i)]
    simp only [critical_barrier_g, ih, eη]
    omega

private lemma critical_barrier_bounded :
    ∃ κ : ℝ, 0 < κ ∧ ∃ K : ℝ, ∀ (t : ℕ) (x : ℤ),
      |(critical_barrier_g t x : ℝ) - (x : ℝ) / 2 + κ * (t : ℝ)| ≤ K := by
  obtain ⟨T0, P, D, hP, hD, hper⟩ := critical_barrier_drop
  have hP' : (0 : ℝ) < P := Nat.cast_pos.2 hP
  set κ : ℝ := (D : ℝ) / P with hκ
  set G : ℕ → ℤ → ℝ := fun t x => (critical_barrier_g t x : ℝ) - (x : ℝ) / 2 + κ * (t : ℝ)
    with hG
  refine ⟨κ, div_pos (Int.cast_pos.2 hD) hP',
    ∑ t ∈ Finset.range (T0 + P), ∑ i ∈ Finset.range 8, |G t (i : ℤ)|, fun t x => ?_⟩
  have hx : ∀ t, Function.Periodic (G t) 8 := by
    intro t x
    simp only [hG, critical_barrier_g_space]
    push_cast
    ring
  have ht : ∀ s y, G (T0 + s + P) y = G (T0 + s) y := by
    intro s y
    have e : κ * (P : ℝ) = D := div_mul_cancel₀ _ hP'.ne'
    simp only [hG, hper]
    push_cast
    linear_combination e
  have small : ∀ t < T0 + P, ∀ y, |G t y| ≤
      ∑ t ∈ Finset.range (T0 + P), ∑ i ∈ Finset.range 8, |G t (i : ℤ)| := by
    intro t htl y
    obtain ⟨z, hz, e⟩ := (hx t).exists_mem_Ico₀ (by norm_num) y
    have hzm : z.toNat ∈ Finset.range 8 := Finset.mem_range.2 (by
      have := hz.1; have := hz.2; omega)
    have h1 := Finset.single_le_sum (f := fun i : ℕ => |G t (i : ℤ)|)
      (fun _ _ => abs_nonneg _) hzm
    rw [Int.toNat_of_nonneg hz.1] at h1
    rw [e]
    exact h1.trans (Finset.single_le_sum
      (f := fun t => ∑ i ∈ Finset.range 8, |G t (i : ℤ)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 htl))
  change |G t x| ≤ _
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases lt_or_ge t (T0 + P) with h | h
    · exact small t h x
    · have e : t = T0 + (t - T0 - P) + P := by omega
      rw [e, ht]
      exact ih _ (by omega)

/-- The solution of slope `1/2` goes down: a supersolution with `f - x/2 + κt` bounded. -/
theorem critical_barrier :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ η ∂lawCritical, ∃ (p : Rd 1) (f : Pt 1 → ℤ),
      (∀ z : Pt 1, 0 < z.1 → T f z + η z ≤ 2) ∧
        ∃ K : ℝ, ∀ z : Pt 1, 0 ≤ z.1 →
          |(f z : ℝ) - quadQ (zeroS 1) (-κ) z - inner ℝ p (toRd z.2)| ≤ K := by
  obtain ⟨κ, hκ, K, hK⟩ := critical_barrier_bounded
  refine ⟨κ, hκ, ?_⟩
  have hsupp : ∀ᵐ η ∂lawCritical, ∃ Y : ℕ × ℕ,
      η = shift ((Y.1 : ℤ), fun _ => (Y.2 : ℤ)) eta0 := by
    rw [ae_iff, lawCritical, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun Y _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem, smul_zero]
    exact fun h => h ⟨Y, rfl⟩
  filter_upwards [hsupp] with η hη
  obtain ⟨Y, rfl⟩ := hη
  set p : Rd 1 := WithLp.toLp 2 fun _ => (1 : ℝ) / 2 with hp
  set f : Pt 1 → ℤ := fun z =>
    critical_barrier_g (z.1 + (Y.1 : ℤ)).toNat (z.2 0 + (Y.2 : ℤ)) with hf
  refine ⟨p, f, fun z hz => ?_, K + κ * (Y.1 : ℝ) + (Y.2 : ℝ) / 2, fun z hz => ?_⟩
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, z.1 + (Y.1 : ℤ) = (t : ℤ) + 1 :=
      ⟨(z.1 + (Y.1 : ℤ) - 1).toNat, by omega⟩
    have e1 : (z.1 + (Y.1 : ℤ)).toNat = t + 1 := by omega
    have e0 : (z.1 - 1 + (Y.1 : ℤ)).toNat = t := by omega
    have hη : shift ((Y.1 : ℤ), fun _ => (Y.2 : ℤ)) eta0 z =
        critical_barrier_eta ((t : ℤ) + 1) (z.2 0 + (Y.2 : ℤ)) := by
      unfold shift critical_barrier_eta
      rw [← ht]
      refine congrArg eta0 (Prod.ext rfl (funext fun i => ?_))
      rw [Subsingleton.elim i 0]
      rfl
    have hu : (unit (0 : Fin 1) : Site 1) 0 = 1 := by
      simp [unit]
    rw [hη]
    unfold T nbr
    simp only [hf, Fin.sum_univ_one, Pi.add_apply, Pi.sub_apply, hu, e0, e1,
      critical_barrier_g]
    have a : z.2 0 + 1 + (Y.2 : ℤ) = z.2 0 + (Y.2 : ℤ) + 1 := by ring
    have b : z.2 0 - 1 + (Y.2 : ℤ) = z.2 0 + (Y.2 : ℤ) - 1 := by ring
    rw [a, b]
    push_cast
    omega
  · have hq : quadQ (zeroS 1) (-κ) z = -κ * (z.1 : ℝ) := by
      simp [quadQ, zeroS]
    have hi : inner ℝ p (toRd z.2) = (z.2 0 : ℝ) / 2 := by
      simp [hp, toRd, PiLp.inner_apply]
      ring
    have h := hK (z.1 + (Y.1 : ℤ)).toNat (z.2 0 + (Y.2 : ℤ))
    have et : (((z.1 + (Y.1 : ℤ)).toNat : ℕ) : ℝ) = (z.1 : ℝ) + (Y.1 : ℝ) := by
      have e : (((z.1 + (Y.1 : ℤ)).toNat : ℕ) : ℤ) = z.1 + (Y.1 : ℤ) := by omega
      exact_mod_cast e
    rw [et] at h
    push_cast at h
    rw [hq, hi]
    change |((critical_barrier_g (z.1 + (Y.1 : ℤ)).toNat (z.2 0 + (Y.2 : ℤ)) : ℤ) : ℝ) -
      -κ * (z.1 : ℝ) - (z.2 0 : ℝ) / 2| ≤ _
    have h1 : 0 ≤ κ * (Y.1 : ℝ) := mul_nonneg hκ.le (Nat.cast_nonneg _)
    have h2 : (0 : ℝ) ≤ (Y.2 : ℝ) := Nat.cast_nonneg _
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]

end DirectedSandpile
