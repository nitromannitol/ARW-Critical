import StoredChipsShape.Claims
import StoredChipsThreshold.JumpCountFacts

/-!
`VisitedInsideBall` (S l.420): every visited site is reached from the source along a path of
emitting sites, for every outcome, infinite counts included. So an annulus without emissions is
never crossed, and the visited sites of the process in the killing box lie in a ball.

The first part uses that the jump counts are the least solution of their inequality: set to `0` off
the sites that are reached, they still satisfy it.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d B : ℕ}

/-! ### Visited sites -/

/-- A site is visited if and only if it has a particle at the start or a jump leads to it. -/
theorem mem_visited {t : Site d → ℕ} {e : DirSt d} {u : Site d → ℕ∞} {x : Site d} :
    x ∈ visited t e u ↔ 0 < t x ∨ ∃ (y : Site d) (k : ℕ), (k : ℕ∞) < u y ∧ nbr y (e y k) = x := by
  change 0 < (t x : ℕ∞)
    + {p : Site d × ℕ | (p.2 : ℕ∞) < u p.1 ∧ nbr p.1 (e p.1 p.2) = x}.encard ↔ _
  rw [add_pos_iff]
  refine or_congr Nat.cast_pos ?_
  rw [pos_iff_ne_zero, Set.encard_ne_zero]
  exact ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩, fun ⟨y, k, h⟩ => ⟨(y, k), h⟩⟩

/-- If no jump from `y` leads to `x`, then `y` sends nothing to `x`. -/
theorem upto_sentTo_eq_zero {e : DirSt d} {y x : Site d} {m : ℕ∞}
    (h : ∀ k : ℕ, (k : ℕ∞) < m → nbr y (e y k) ≠ x) : upto (sentTo e y x) m = 0 := by
  refine le_antisymm (upto_le fun n hn => ?_) zero_le
  have h0 : sentTo e y x n = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k hk => ?_)
    have hkn : (k : ℕ∞) < n := by exact_mod_cast Finset.mem_range.1 hk
    exact h k (hkn.trans_le hn)
  simp [h0]

/-- No jump is required of a site to which nothing comes. -/
theorem required_eq_zero {V : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} {u : Site d → ℕ∞} {x : Site d} (ht : t x = 0)
    (h : ∀ y ∈ V, ∀ k : ℕ, (k : ℕ∞) < u y → nbr y (e y k) ≠ x) : required V t e b u x = 0 := by
  unfold required
  split_ifs
  · have hs : ∑ y ∈ V, upto (sentTo e y x) (u y) = 0 :=
      Finset.sum_eq_zero fun y hy => upto_sentTo_eq_zero (h y hy)
    rw [ht, hs, add_zero, upto_natCast (needed_mono (b x))]
    simp [needed]
  · rfl

/-! ### Paths of emitting sites -/

/-- The site `x` is reached from a site with a particle by a path whose sites before the last one
emit. -/
def Reached (t : Site d → ℕ) (u : Site d → ℕ∞) (x : Site d) : Prop :=
  ∃ (m : ℕ) (p : ℕ → Site d), 0 < t (p 0) ∧ p m = x ∧
    ∀ l < m, p l ∈ emitting u ∧ ∃ a : Fin d × Bool, nbr (p l) a = p (l + 1)

theorem Reached.start {t : Site d → ℕ} {u : Site d → ℕ∞} {x : Site d} (h : 0 < t x) :
    Reached t u x :=
  ⟨0, fun _ => x, h, rfl, fun l hl => absurd hl (Nat.not_lt_zero l)⟩

theorem Reached.step {t : Site d → ℕ} {u : Site d → ℕ∞} {x y : Site d} {a : Fin d × Bool}
    (h : Reached t u y) (hy : 0 < u y) (ha : nbr y a = x) : Reached t u x := by
  obtain ⟨m, p, h0, hm, hp⟩ := h
  have hlast : (if m + 1 ≤ m then p (m + 1) else x) = x := ite_eq_right (by omega)
  have hfirst : (if 0 ≤ m then p 0 else x) = p 0 := ite_eq_left (Nat.zero_le m)
  refine ⟨m + 1, fun l => if l ≤ m then p l else x, ?_, hlast, fun l hl => ?_⟩
  · change 0 < t (if 0 ≤ m then p 0 else x)
    rw [hfirst]
    exact h0
  · have hlm : l ≤ m := Nat.lt_succ_iff.1 hl
    have h1 : (if l ≤ m then p l else x) = p l := ite_eq_left hlm
    change (if l ≤ m then p l else x) ∈ emitting u ∧
      ∃ a : Fin d × Bool, nbr (if l ≤ m then p l else x) a = if l + 1 ≤ m then p (l + 1) else x
    rw [h1]
    rcases hlm.lt_or_eq with h2 | h2
    · have h3 : (if l + 1 ≤ m then p (l + 1) else x) = p (l + 1) := ite_eq_left h2
      rw [h3]
      exact hp l h2
    · have h3 : (if l + 1 ≤ m then p (l + 1) else x) = x := ite_eq_right (by omega)
      have h4 : p l = y := by rw [h2, hm]
      rw [h3, h4]
      exact ⟨hy, a, ha⟩

/-- Every visited site is reached by a path of emitting sites. -/
theorem reached_of_visited (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) {x : Site d} (hx : x ∈ visited t e (jumps V t e b)) :
    Reached t (jumps V t e b) x := by
  obtain ⟨U, hU⟩ : ∃ U : Site d → ℕ∞, U = jumps V t e b := ⟨_, rfl⟩
  have hfix : required V t e b U = U := by
    rw [hU]
    exact required_jumps V t e b
  have hleast : ∀ w : Site d → ℕ∞, required V t e b w ≤ w → U ≤ w := by
    intro w hw
    rw [hU]
    exact jumps_le V t e b hw
  rw [← hU] at hx ⊢
  obtain ⟨w, hw⟩ : ∃ w : Site d → ℕ∞, w = fun y => if Reached t U y then U y else 0 := ⟨_, rfl⟩
  have hon : ∀ y, Reached t U y → w y = U y := fun y hy => by
    rw [hw]
    exact ite_eq_left hy
  have hoff : ∀ y, ¬ Reached t U y → w y = 0 := fun y hy => by
    rw [hw]
    exact ite_eq_right hy
  have hwU : w ≤ U := fun y => by
    by_cases hy : Reached t U y
    · exact (hon y hy).le
    · rw [hoff y hy]
      exact zero_le
  have hreq : required V t e b w ≤ w := fun y => by
    by_cases hy : Reached t U y
    · rw [hon y hy]
      exact (required_mono V t e b hwU y).trans (congrFun hfix y).le
    · have h0 : required V t e b w y = 0 := by
        refine required_eq_zero ?_ fun z _ k hk hz => ?_
        · by_contra h2
          exact hy (Reached.start (Nat.pos_of_ne_zero h2))
        · by_cases hr : Reached t U z
          · exact hy (hr.step (zero_le.trans_lt (hk.trans_le (hwU z))) hz)
          · rw [hoff z hr] at hk
            exact not_lt_zero hk
      rw [h0]
      exact zero_le
  have hUw : U ≤ w := hleast w hreq
  rcases mem_visited.1 hx with h | ⟨y, k, hk, hy⟩
  · exact Reached.start h
  · have hr : Reached t U y := by
      by_contra hr
      have h3 : U y ≤ 0 := (hUw y).trans (hoff y hr).le
      exact not_lt_zero (hk.trans_le h3)
    exact hr.step (zero_le.trans_lt hk) hy

/-! ### Distances and scales -/

/-- One step changes the Euclidean norm by at most `1`. -/
theorem norm_toPt_nbr (x : Site d) (a : Fin d × Bool) : ‖toPt (nbr x a)‖ ≤ ‖toPt x‖ + 1 := by
  have h : toPt (nbr x a) = toPt x + PiLp.single 2 a.1 (if a.2 then (1 : ℝ) else -1) := by
    ext i
    change ((Function.update x a.1 (x a.1 + if a.2 then 1 else -1) i : ℤ) : ℝ)
      = (x i : ℝ) + (Pi.single a.1 (if a.2 then (1 : ℝ) else -1) : Fin d → ℝ) i
    by_cases hi : i = a.1
    · rw [hi, Function.update_self, Pi.single_eq_same]
      split_ifs <;> push_cast <;> rfl
    · rw [Function.update_of_ne hi, Pi.single_eq_of_ne hi, add_zero]
  have h1 : ‖(PiLp.single 2 a.1 (if a.2 then (1 : ℝ) else -1) : Pt d)‖ = 1 := by
    rw [PiLp.norm_single]
    split_ifs <;> simp
  rw [h]
  exact (norm_add_le _ _).trans (by rw [h1])

theorem norm_toPt_zero : ‖toPt (0 : Site d)‖ = 0 := by
  have h : toPt (0 : Site d) = 0 := by
    ext i
    simp [toPt]
  rw [h, norm_zero]

/-- Only the origin has a particle at the start. -/
theorem eq_zero_of_source_pos {n : ℕ} {y : Site d} (h : 0 < source d n y) : y = 0 := by
  by_contra hy
  have h0 : source d n y = 0 := by rw [source]; exact Pi.single_eq_of_ne (M := fun _ => ℕ) hy n
  omega

theorem tendsto_scale (d : ℕ) [NeZero d] : Tendsto (fun n : ℕ => scale d n) atTop atTop := by
  have hd : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.pos_of_neZero d)
  exact (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop

/-- A sequence with steps at most `1` that starts below `A` and ends at `D` or higher takes a value
between `A` and `C` before its end. -/
theorem exists_between_levels {f : ℕ → ℝ} {m : ℕ} {A C D : ℝ} (h0 : f 0 < A) (hm : D ≤ f m)
    (hAC : A + 1 ≤ C) (hCD : C < D) (hs : ∀ l < m, f (l + 1) ≤ f l + 1) :
    ∃ l < m, A ≤ f l ∧ f l ≤ C := by
  have hex : ∃ l, A ≤ f l := ⟨m, by linarith⟩
  obtain ⟨i, hi, hmin⟩ : ∃ i, A ≤ f i ∧ ∀ j < i, ¬ A ≤ f j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have him : i ≤ m := by
    by_contra h
    exact hmin m (by omega) (by linarith)
  cases i with
  | zero => exact absurd hi (not_le.2 h0)
  | succ j =>
    have hj : f j < A := not_le.1 (hmin j (Nat.lt_succ_self j))
    have h1 : f (j + 1) ≤ f j + 1 := hs j (by omega)
    have h2 : j + 1 ≠ m := fun h => by
      rw [h] at h1
      linarith
    exact ⟨j + 1, by omega, hi, by linarith⟩

/-! ### The proof -/

/-- **`VisitedInsideBall`.** -/
theorem visitedInsideBall_holds : AnnulusSilent → VisitedInsideBall := by
  intro h16 R d _
  refine ⟨fun V t e b x hx => reached_of_visited V t e b hx, fun ρ J hS ε h0 h1 => ?_⟩
  have hr : 0 < radius d ρ := h0.trans (h1.trans_le (min_le_right _ _))
  have hev : ∀ᶠ n : ℕ in atTop, 6 / ε ≤ scale d n := (tendsto_scale d).eventually_ge_atTop _
  filter_upwards [h16 R d ρ J hS ε h0 h1] with ω hω
  filter_upwards [hω, hev] with n hn hs x hx
  change ‖toPt x‖ < (radius d ρ + ε) * scale d n
  by_contra hlt
  obtain ⟨m, p, hp0, hpm, hp⟩ :=
    reached_of_visited (killBox d J n) (source d n) ω.1 ω.2 (x := x) hx
  have hz : p 0 = 0 := eq_zero_of_source_pos hp0
  have hsR : 6 ≤ scale d n * ε := (div_le_iff₀ h0).1 hs
  have hR : 0 < scale d n := (by positivity : (0 : ℝ) < 6 / ε).trans_le hs
  have hrR : 0 < radius d ρ * scale d n := mul_pos hr hR
  have hstart : ‖toPt (p 0)‖ < (radius d ρ + 5 * ε / 12) * scale d n := by
    rw [hz, norm_toPt_zero]
    positivity
  have hend : (radius d ρ + ε) * scale d n ≤ ‖toPt (p m)‖ := by
    rw [hpm]
    exact not_lt.1 hlt
  have hstep : ∀ l < m, ‖toPt (p (l + 1))‖ ≤ ‖toPt (p l)‖ + 1 := fun l hl => by
    obtain ⟨a, ha⟩ := (hp l hl).2
    rw [← ha]
    exact norm_toPt_nbr (p l) a
  obtain ⟨l, hl, hA, hC⟩ := exists_between_levels (f := fun l => ‖toPt (p l)‖) (m := m)
    (A := (radius d ρ + 5 * ε / 12) * scale d n) (C := (radius d ρ + 7 * ε / 12) * scale d n)
    (D := (radius d ρ + ε) * scale d n) hstart hend (by nlinarith) (by nlinarith) hstep
  have h2 : boxJumps J n ω (p l) = 0 := hn (p l) ⟨hA, hC⟩
  have h3 : 0 < boxJumps J n ω (p l) := (hp l hl).1
  exact h3.ne' h2

end HeightStacks.Shape
