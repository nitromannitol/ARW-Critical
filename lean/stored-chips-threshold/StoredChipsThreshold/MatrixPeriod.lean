import StoredChips.Statements

/-!
The period of the matrix of a rule.

A transition rises by at most one, so irreducibility forces `K h (h+1) ≠ 0` for every `h < B`.
Hence the heights modulo the period `p` are the cyclic classes: a transition advances the class by
one, and an invariant probability gives every class the mass `1/p`.
-/

open scoped ENNReal Classical

namespace StoredChips.MatrixPeriod

variable (R : Rule)

/-! ### Walks with positive probability -/

/-- A walk of `n` steps each of which has positive probability. -/
inductive Walk : ℕ → Fin (R.B + 1) → Fin (R.B + 1) → Prop
  | nil (h) : Walk 0 h h
  | cons {n h k l} : R.K h k ≠ 0 → Walk n k l → Walk (n + 1) h l

variable {R}

theorem Walk.single {h k : Fin (R.B + 1)} (hk : R.K h k ≠ 0) : Walk R 1 h k := .cons hk (.nil k)

theorem Walk.append {n m : ℕ} {a b c : Fin (R.B + 1)} (u : Walk R n a b) (v : Walk R m b c) :
    Walk R (n + m) a c := by
  induction u with
  | nil => simpa using v
  | cons h _ ih =>
    rw [Nat.add_right_comm]
    exact .cons h (ih v)

theorem exists_walk (h k : Fin (R.B + 1)) : ∃ n, Walk R n h k := by
  induction R.irreducible h k using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .nil _⟩
  | head hstep _ ih =>
    obtain ⟨n, w⟩ := ih
    exact ⟨n + 1, .cons hstep w⟩

/-- A walk from a height at most `h` to a height above `h` makes the step from `h` to `h + 1`. -/
theorem Walk.crosses {n : ℕ} {a c : Fin (R.B + 1)} (w : Walk R n a c) (h h' : Fin (R.B + 1))
    (hh' : (h' : ℕ) = h + 1) (ha : (a : ℕ) ≤ h) (hc : (h : ℕ) < c) : R.K h h' ≠ 0 := by
  induction w with
  | nil => omega
  | @cons n a k l hk _ ih =>
    by_cases hkh : (k : ℕ) ≤ h
    · exact ih hkh hc
    · have hj := R.jump _ _ hk
      have h1 : a = h := Fin.ext (by omega)
      have h2 : k = h' := Fin.ext (by omega)
      rwa [h1, h2] at hk

theorem up_ne_zero (h h' : Fin (R.B + 1)) (hh' : (h' : ℕ) = h + 1) : R.K h h' ≠ 0 := by
  have hlt := h'.isLt
  obtain ⟨n, w⟩ := exists_walk (R := R) h (Fin.last R.B)
  exact w.crosses h h' hh' le_rfl (by rw [Fin.val_last]; omega)

theorem walk_up (a b : Fin (R.B + 1)) (hab : (a : ℕ) ≤ b) : Walk R ((b : ℕ) - a) a b := by
  obtain ⟨n, hn⟩ : ∃ n, (b : ℕ) = a + n := ⟨b - a, by omega⟩
  rw [hn, Nat.add_sub_cancel_left]
  induction n generalizing a with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this
    exact .nil _
  | succ n ih =>
    have hb := b.isLt
    have ha : (a : ℕ) + 1 < R.B + 1 := by omega
    exact .cons (up_ne_zero a ⟨a + 1, ha⟩ rfl)
      (ih ⟨a + 1, ha⟩ (by show (a : ℕ) + 1 ≤ b; omega) (by show (b : ℕ) = a + 1 + n; omega))

/-! ### The period -/

variable (R) in
/-- `d` divides the length of every closed walk. -/
def DividesLoops (d : ℕ) : Prop := ∀ n h, Walk R n h h → d ∣ n

variable (R) in
/-- The period of the matrix: the largest number that divides the lengths of all closed walks. -/
noncomputable def period : ℕ := Nat.findGreatest (DividesLoops R) (R.B + 1)

theorem DividesLoops.le {d : ℕ} (hd : DividesLoops R d) : d ≤ R.B + 1 := by
  obtain ⟨k, hk⟩ := (R.K (Fin.last R.B)).support_nonempty
  rw [PMF.mem_support_iff] at hk
  have hkB := k.isLt
  have w := (walk_up (R := R) k (Fin.last R.B) (by rw [Fin.val_last]; omega)).append (.single hk)
  have h := Nat.le_of_dvd (by omega) (hd _ _ w)
  rw [Fin.val_last] at h
  omega

private theorem dividesLoops_one : DividesLoops R 1 := fun _ _ _ => one_dvd _

theorem period_pos : 0 < period R :=
  Nat.le_findGreatest (Nat.succ_le_succ (Nat.zero_le _)) dividesLoops_one

theorem period_dividesLoops : DividesLoops R (period R) :=
  Nat.findGreatest_spec (P := DividesLoops R) (m := 1) (Nat.succ_le_succ (Nat.zero_le _))
    dividesLoops_one

theorem period_le : period R ≤ R.B + 1 := Nat.findGreatest_le _

theorem DividesLoops.dvd_period {d : ℕ} (hd : DividesLoops R d) : d ∣ period R := by
  have hl : DividesLoops R (Nat.lcm d (period R)) := fun n h w =>
    Nat.lcm_dvd (hd n h w) (period_dividesLoops n h w)
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    have := period_pos (R := R)
    obtain ⟨k, hk⟩ := (R.K 0).support_nonempty
    rw [PMF.mem_support_iff] at hk
    obtain ⟨n, w⟩ := exists_walk (R := R) k 0
    have := hd _ _ (Walk.cons hk w)
    rw [h0, zero_dvd_iff] at this
    omega
  have hpos : 0 < Nat.lcm d (period R) := Nat.lcm_pos hd0 period_pos
  have h1 : Nat.lcm d (period R) ≤ period R := Nat.le_findGreatest hl.le hl
  have h2 : period R ≤ Nat.lcm d (period R) := Nat.le_of_dvd hpos (Nat.dvd_lcm_right _ _)
  have h3 := Nat.dvd_lcm_left d (period R)
  rwa [le_antisymm h1 h2] at h3

/-! ### The cyclic classes -/

/-- A transition advances the height by one modulo the period. -/
theorem mod_period_of_ne_zero {h k : Fin (R.B + 1)} (hk : R.K h k ≠ 0) :
    (k : ℕ) % period R = ((h : ℕ) + 1) % period R := by
  obtain ⟨L, w⟩ := exists_walk (R := R) k 0
  have uh := walk_up (R := R) 0 h (Nat.zero_le _)
  have uk := walk_up (R := R) 0 k (Nat.zero_le _)
  simp only [Fin.val_zero, Nat.sub_zero] at uh uk
  have h1 := period_dividesLoops _ _ (uk.append w)
  have h2 := period_dividesLoops _ _ ((uh.append (.single hk)).append w)
  exact Nat.ModEq.add_right_cancel' L
    ((Nat.modEq_zero_iff_dvd.2 h1).trans (Nat.modEq_zero_iff_dvd.2 h2).symm)

theorem Walk.mod_period {n : ℕ} {h k : Fin (R.B + 1)} (w : Walk R n h k) :
    (k : ℕ) % period R = ((h : ℕ) + n) % period R := by
  induction w with
  | nil => rfl
  | @cons n h k l hk _ ih =>
    have h1 : Nat.ModEq (period R) k (h + 1) := mod_period_of_ne_zero hk
    rw [ih, Nat.add_comm n, ← Nat.add_assoc]
    exact h1.add_right n

/-! ### The mass of a class -/

variable (R) in
/-- The mass of the class `r` under `mu`. -/
noncomputable def classMass (mu : PMF (Fin (R.B + 1))) (r : ℕ) : ℝ≥0∞ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin (R.B + 1) => (h : ℕ) % period R = r), mu h

private theorem sum_row (h : Fin (R.B + 1)) {r : ℕ} (hr : r < period R) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (R.B + 1) => (k : ℕ) % period R = (r + 1) % period R),
      R.K h k = if (h : ℕ) % period R = r then 1 else 0 := by
  split_ifs with hh
  · have h1 : ∑ k, R.K h k = 1 := by
      have := (R.K h).tsum_coe
      rwa [tsum_fintype] at this
    rw [← h1]
    refine Finset.sum_filter_of_ne fun k _ hk => ?_
    rw [mod_period_of_ne_zero hk, Nat.add_mod, hh, Nat.add_mod_mod]
  · refine Finset.sum_eq_zero fun k hk => ?_
    by_contra h0
    rw [Finset.mem_filter] at hk
    have h1 : Nat.ModEq (period R) ((h : ℕ) + 1) (r + 1) :=
      (mod_period_of_ne_zero h0).symm.trans hk.2
    exact hh (Eq.trans (Nat.ModEq.add_right_cancel' 1 h1) (Nat.mod_eq_of_lt hr))

private theorem classMass_succ {mu : PMF (Fin (R.B + 1))} (hmu : mu.bind R.K = mu) {r : ℕ}
    (hr : r < period R) : classMass R mu ((r + 1) % period R) = classMass R mu r := by
  have hb : ∀ k, mu k = ∑ h, mu h * R.K h k := fun k => by
    conv_lhs => rw [← hmu]
    rw [PMF.bind_apply, tsum_fintype]
  unfold classMass
  rw [Finset.sum_congr rfl fun k _ => hb k, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_row _ hr, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter]

/-- Under an invariant probability every class has the mass `1 / p`. -/
theorem classMass_eq {mu : PMF (Fin (R.B + 1))} (hmu : mu.bind R.K = mu) {r : ℕ}
    (hr : r < period R) : classMass R mu r = (period R : ℝ≥0∞)⁻¹ := by
  have hc : ∀ s < period R, classMass R mu s = classMass R mu 0 := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      have h := classMass_succ hmu (Nat.lt_of_succ_lt hs)
      rw [Nat.mod_eq_of_lt hs] at h
      rw [h, ih (Nat.lt_of_succ_lt hs)]
  have hs : ∑ s ∈ Finset.range (period R), classMass R mu s = 1 := by
    unfold classMass
    rw [Finset.sum_fiberwise_of_maps_to
      (fun h _ => Finset.mem_range.2 (Nat.mod_lt _ period_pos))]
    have := mu.tsum_coe
    rwa [tsum_fintype] at this
  rw [Finset.sum_congr rfl fun s hs => hc s (Finset.mem_range.1 hs), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_comm] at hs
  rw [hc r hr]
  exact ENNReal.eq_inv_of_mul_eq_one_left hs

/-! ### The claim -/

/-- A period `p` of the matrix: the heights modulo `p` are the cyclic classes, and an invariant
probability gives each of them the mass `1/p`. -/
theorem matrixPeriod_holds (R : Rule) : ∃ p : ℕ, 0 < p ∧ p ≤ R.B + 1 ∧
    (∀ h h' : Fin (R.B + 1), (h' : ℕ) = h + 1 → R.K h h' ≠ 0) ∧
    (∀ h k, R.K h k ≠ 0 → (k : ℕ) % p = ((h : ℕ) + 1) % p) ∧
    (∀ mu : PMF (Fin (R.B + 1)), mu.bind R.K = mu → ∀ r < p,
      ∑ h ∈ Finset.univ.filter (fun h : Fin (R.B + 1) => (h : ℕ) % p = r), mu h = (p : ℝ≥0∞)⁻¹) :=
  ⟨period R, period_pos, period_le, up_ne_zero, fun _ _ => mod_period_of_ne_zero,
    fun _ hmu _ hr => classMass_eq hmu hr⟩

end StoredChips.MatrixPeriod
