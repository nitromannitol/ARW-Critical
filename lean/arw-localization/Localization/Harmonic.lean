/-
`l:green_basic` and `l:harm_diff` as used in l.578-581: an almost harmonic function bounded by one
has small differences in the middle half. The function is a harmonic function plus the killed
potential of its defect; the first is differenced along a lattice path, the second is small by the
bound for the total mass of the Green function of a cube.
-/
import Localization.Pieces
import ArwStacks.HarmFirst
import ArwStacks.Restriction
import ArwStacks.GreenOrder
import ArwStacks.GreenBasic

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped NNReal ENNReal Classical Topology

namespace ArwLocalization

variable {d : ℕ}

private lemma mem_ballAt_iff (z x : Site d) (L : ℕ) :
    x ∈ ballAt d z L ↔ ∀ k, |x k - z k| ≤ (L : ℤ) := by
  unfold ballAt ArwDensity.shift box
  rw [Finset.mem_map_equiv, Fintype.mem_piFinset]
  refine forall_congr' fun k => ?_
  rw [Finset.mem_Icc, abs_le]
  exact Iff.rfl

private lemma nbr_mem_ballAt {z x : Site d} {L : ℕ} (hx : x ∈ ballAt d z L) (p : Fin d × Bool) :
    nbr x p ∈ ballAt d z (L + 1) := by
  rw [mem_ballAt_iff] at hx ⊢
  intro k
  have h := abs_le.1 (hx k)
  rw [abs_le, nbr, Function.update_apply]
  push_cast
  split_ifs with hk hp
  all_goals subst_vars; omega

/-- The step equation of the killed Green function. -/
private lemma greenAt_step (hd : 1 ≤ d) (V : Finset (Site d)) (y x : Site d) (hx : x ∈ V) :
    greenAt d V x y = (if x = y then 1 else 0) + nbrAvg (fun z => greenAt d V z y) x := by
  have : NeZero d := ⟨by omega⟩
  have hout : ∀ z ∉ V, greenAt d V z y = 0 := fun z hz =>
    dite_eq_right fun h => hz h.1
  by_cases hy : y ∈ V
  · have hcol : (fun j : V => greenAt d V j y) = pot d V (Pi.single ⟨y, hy⟩ 1) := by
      funext j
      rw [← GreenBound.greenMat_eq_pot]
      exact dite_eq_left ⟨j.2, hy⟩
    have h1 := Restrict.pot_eq V (Pi.single (⟨y, hy⟩ : V) (1 : ℝ)) ⟨x, hx⟩
    rw [← hcol, Restrict.walk_mulVec V (fun z => greenAt d V z y) hout] at h1
    have h2 : (Pi.single (⟨y, hy⟩ : V) (1 : ℝ) : V → ℝ) ⟨x, hx⟩ = if x = y then 1 else 0 := by
      simp only [Pi.single_apply, Subtype.mk.injEq]
    rw [h2] at h1
    change greenAt d V x y - _ = _ at h1
    linarith
  · have h0 : ∀ z, greenAt d V z y = 0 := fun z => dite_eq_right fun h => hy h.2
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    simp [h0, hxy, nbrAvg]

/-- The killed potential of `δ` solves `w - P w = δ` on `V`. -/
private lemma potential_step (hd : 1 ≤ d) (V : Finset (Site d)) (δ : Site d → ℝ) (x : Site d)
    (hx : x ∈ V) :
    ∑ y ∈ V, greenAt d V x y * δ y
      = δ x + nbrAvg (fun u => ∑ y ∈ V, greenAt d V u y * δ y) x := by
  have h1 : ∀ y ∈ V, greenAt d V x y * δ y
      = (if x = y then δ y else 0) + nbrAvg (fun u => greenAt d V u y) x * δ y := by
    intro y _
    rw [greenAt_step hd V y x hx, add_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hx]
  congr 1
  unfold nbrAvg
  simp only [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- The killed potential of a bounded function on a set inside a cube. -/
private lemma potential_bound (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Site d) (L : ℕ) (δ : Site d → ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ y ∈ ballAt d z L, |δ y| ≤ ε) → ∀ x,
        |∑ y ∈ ballAt d z L, greenAt d (ballAt d z L) x y * δ y|
          ≤ ε * (C * ((2 * L + 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨C, hC, hG⟩ := ArwStacks.GreenBasicAll_holds d hd
  refine ⟨C, hC, fun z L δ ε hε hδ x => ?_⟩
  set V := ballAt d z L with hV
  have hsub : V ⊆ ArwDensity.shift d (fun k => z k - (L : ℤ)) (cube d (2 * L + 1)) := by
    intro u hu
    rw [hV, mem_ballAt_iff] at hu
    unfold ArwDensity.shift cube
    rw [Finset.mem_map_equiv, Fintype.mem_piFinset]
    intro k
    have h := abs_le.1 (hu k)
    rw [Finset.mem_Ico]
    change 0 ≤ u k - (z k - (L : ℤ)) ∧ u k - (z k - (L : ℤ)) < ((2 * L + 1 : ℕ) : ℤ)
    omega
  have h := hG (2 * L + 1) (by omega) _ V hsub
  by_cases hx : x ∈ V
  · have h0 : ∀ y ∈ V, 0 ≤ greenAt d V x y := fun y hy => by
      rw [greenAt, dite_eq_left ⟨hx, hy⟩]
      exact (h.2 _ _).1
    have hmass : ∑ y ∈ V, greenAt d V x y ≤ C * ((2 * L + 1 : ℕ) : ℝ) ^ 2 := by
      refine le_of_eq_of_le ?_ (h.1 ⟨x, hx⟩)
      rw [← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [greenAt, dite_eq_left ⟨hx, y.2⟩, mul_one]
    calc |∑ y ∈ V, greenAt d V x y * δ y|
        ≤ ∑ y ∈ V, |greenAt d V x y * δ y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ V, greenAt d V x y * ε := Finset.sum_le_sum fun y hy => by
          rw [abs_mul, abs_of_nonneg (h0 y hy)]
          exact mul_le_mul_of_nonneg_left (hδ y hy) (h0 y hy)
      _ ≤ ε * (C * ((2 * L + 1 : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hmass hε
  · have h0 : ∀ y ∈ V, greenAt d V x y * δ y = 0 := fun y _ => by
      rw [greenAt, dite_eq_right (fun h => hx h.1), zero_mul]
    rw [Finset.sum_eq_zero h0, abs_zero]
    positivity

/-- Steps of size at most `A` in a cube give differences at most `A` times the lattice distance. -/
private lemma path_bound (z : Site d) (M : ℕ) (f : Site d → ℝ) (A : ℝ)
    (hstep : ∀ u : Site d, u ∈ ballAt d z M → ∀ k, u + Pi.single k 1 ∈ ballAt d z M →
      |f (u + Pi.single k 1) - f u| ≤ A) :
    ∀ (n : ℕ) (x y : Site d), x ∈ ballAt d z M → y ∈ ballAt d z M →
      ∑ k, (x k - y k).natAbs = n → |f x - f y| ≤ A * n := by
  intro n
  induction n with
  | zero =>
    intro x y _ _ h
    have : x = y := funext fun k => by
      have := (Finset.sum_eq_zero_iff.1 h) k (Finset.mem_univ k)
      omega
    simp [this]
  | succ n ih =>
    intro x y hx hy h
    obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, (x k - y k).natAbs ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    have hxm := (mem_ballAt_iff _ _ _).1 hx
    have hym := (mem_ballAt_iff _ _ _).1 hy
    set s : ℤ := if x k < y k then 1 else -1 with hs
    set x' : Site d := x + Pi.single k s with hx'
    have hx'k : x' k = x k + s := by simp [hx']
    have hx'l : ∀ l, l ≠ k → x' l = x l := fun l hl => by simp [hx', hl]
    have hmem : x' ∈ ballAt d z M := by
      rw [mem_ballAt_iff]
      intro l
      by_cases hl : l = k
      · subst hl
        have h1 := abs_le.1 (hxm l)
        have h2 := abs_le.1 (hym l)
        rw [hx'k, abs_le, hs]
        split_ifs <;> omega
      · rw [hx'l l hl]
        exact hxm l
    have hdist : ∑ l, (x' l - y l).natAbs = n := by
      have h1 : ∑ l, (x' l - y l).natAbs + 1 = ∑ l, (x l - y l).natAbs := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ (fun l => (x l - y l).natAbs) (Finset.mem_univ k),
          Finset.sum_congr rfl fun l hl => by rw [hx'l l (Finset.ne_of_mem_erase hl)]]
        have : (x' k - y k).natAbs + 1 = (x k - y k).natAbs := by
          rw [hx'k, hs]
          split_ifs <;> omega
        omega
      omega
    have h1 : |f x - f x'| ≤ A := by
      by_cases hlt : x k < y k
      · have e : x' = x + Pi.single k 1 := by rw [hx', hs, ite_eq_left hlt]
        rw [abs_sub_comm, e]
        exact hstep x hx k (e ▸ hmem)
      · have e : x = x' + Pi.single k 1 := by
          rw [hx', hs, ite_eq_right hlt, add_assoc, ← Pi.single_add]
          simp
        have h2 := hstep x' hmem k (e ▸ hx)
        rwa [← e] at h2
    calc |f x - f y| ≤ |f x - f x'| + |f x' - f y| := abs_sub_le _ _ _
      _ ≤ A + A * n := add_le_add h1 (ih x' y hmem hy hdist)
      _ = A * (n + 1 : ℕ) := by push_cast; ring

theorem Harmonic_holds : Harmonic := by
  intro d hd
  obtain ⟨C1, hC1, hfirst⟩ := Harm.first_diff (d := d) (by omega)
  obtain ⟨C, hC, hpot⟩ := potential_bound hd
  refine ⟨2 * C1 + 18 * C * C1 + 18 * C, by positivity,
    fun z L hL g ε hε hg hdef x hx y hy => ?_⟩
  set V := ballAt d z L with hV
  set δ : Site d → ℝ := fun u => g u - nbrAvg g u with hδ
  set w : Site d → ℝ := fun u => ∑ v ∈ V, greenAt d V u v * δ v with hw
  have hwb : ∀ u, |w u| ≤ 9 * C * (L : ℝ) ^ 2 * ε := fun u => by
    refine (hpot z L δ ε hε (fun v hv => hdef v hv) u).trans ?_
    have h1 : ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * (L : ℝ) := by
      exact_mod_cast (show 2 * L + 1 ≤ 3 * L by omega)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2)
      (mul_nonneg hε hC.le)
    nlinarith
  set h : Site d → ℝ := fun u => g u - w u with hh
  set H : ℝ := 1 + 9 * C * (L : ℝ) ^ 2 * ε with hH
  have hharm : ∀ u ∈ V, h u = nbrAvg h u := by
    intro u hu
    have h1 : w u = δ u + nbrAvg w u := potential_step (by omega) V δ u hu
    have h2 : nbrAvg h u = nbrAvg g u - nbrAvg w u := by
      simp only [hh, nbrAvg, Finset.sum_sub_distrib, sub_div]
    rw [h2]
    simp only [hh, h1, hδ]
    ring
  have hhb : ∀ u ∈ ballAt d z (L + 1), |h u| ≤ H := fun u hu =>
    (abs_sub _ _).trans (add_le_add (hg u hu) (hwb u))
  set n : ℕ := L - L / 2 with hn
  have hnL : (L : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show L ≤ 2 * n by omega)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hstep : ∀ u : Site d, u ∈ ballAt d z (L / 2) → ∀ k, u + Pi.single k 1 ∈ ballAt d z (L / 2) →
      |h (u + Pi.single k 1) - h u| ≤ 2 * C1 * H / L := by
    intro u hu k _
    have h1 := hfirst n (by omega) h u H (fun v hv => by
      have hvV : v ∈ V := by
        rw [hV, mem_ballAt_iff]
        intro l
        have h2 := abs_le.1 (hv l)
        have h3 := abs_le.1 ((mem_ballAt_iff _ _ _).1 hu l)
        rw [abs_le]
        omega
      refine ⟨hharm v hvV, hhb v ?_, fun p => hhb _ (nbr_mem_ballAt hvV p)⟩
      rw [mem_ballAt_iff]
      intro l
      have := (mem_ballAt_iff _ _ _).1 hvV l
      push_cast
      omega) k
    refine h1.trans ?_
    have hn0 : (0 : ℝ) < n := by linarith
    have hHpos : 0 ≤ C1 * H := by positivity
    rw [div_le_div_iff₀ hn0 hL0]
    nlinarith [mul_le_mul_of_nonneg_left hnL hHpos]
  set S : ℕ := ∑ k, (x k - y k).natAbs with hS
  have hSR : ∑ k, |((x k - y k : ℤ) : ℝ)| = (S : ℝ) := by
    rw [hS, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ => (Nat.cast_natAbs (α := ℝ) (x k - y k)).symm ▸
      (Int.cast_abs (R := ℝ)).symm
  have hpath := path_bound z (L / 2) h (2 * C1 * H / L) hstep S x y hx hy hS.symm
  have hlog : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ L by omega))
  have hxy : |g x - g y| ≤ 2 * C1 * H / L * S + 18 * C * (L : ℝ) ^ 2 * ε := by
    have e : g x - g y = (h x - h y) + (w x - w y) := by simp only [hh]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add hpath ?_)
    refine (abs_sub _ _).trans ((add_le_add (hwb x) (hwb y)).trans_eq ?_)
    ring
  rw [hSR]
  refine hxy.trans ?_
  set t : ℝ := Real.log L / L with ht
  set q : ℝ := (L : ℝ) ^ 2 * ε with hq
  have hq0 : 0 ≤ q := by positivity
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hL0.le
  have hinv : 1 / (L : ℝ) ≤ t := by
    rw [ht]
    gcongr
  have hLq : (L : ℝ) * ε ≤ q := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    rw [hq, pow_two, mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hL0.le hε) h1
  have hA : 2 * C1 * H / L ≤ 2 * C1 * t + 18 * C * C1 * q := by
    have e : 2 * C1 * H / L = 2 * C1 * (1 / L) + 18 * C * C1 * ((L : ℝ) * ε) := by
      rw [hH]
      field_simp
      ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left hinv (by positivity))
      (mul_le_mul_of_nonneg_left hLq (by positivity))
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have e18 : 18 * C * (L : ℝ) ^ 2 * ε = 18 * C * q := by rw [hq]; ring
  rw [e18]
  refine (add_le_add (mul_le_mul_of_nonneg_right hA hS0) le_rfl).trans ?_
  have h1 : 0 ≤ 2 * C1 * t := mul_nonneg (by positivity) ht0
  have h2 : 0 ≤ 18 * C * C1 * q := mul_nonneg (by positivity) hq0
  have h3 : 0 ≤ 18 * C * q := mul_nonneg (by positivity) hq0
  have h4 : 0 ≤ 18 * C * C1 * t := mul_nonneg (by positivity) ht0
  have h5 : 0 ≤ 2 * C1 * q := mul_nonneg (by positivity) hq0
  have h6 : 0 ≤ 18 * C * t := mul_nonneg (by positivity) ht0
  nlinarith [mul_nonneg h3 hS0, mul_nonneg h4 hS0, mul_nonneg h5 hS0, mul_nonneg h6 hS0]

end ArwLocalization
