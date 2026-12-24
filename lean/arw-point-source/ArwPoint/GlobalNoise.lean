/-
The direction noise of the point source: stabilizing one jump at a time the centred increments of a
test function form a martingale with steps of order `1 / R`, and there are at most of order
`R ^ (d + 2)` jumps.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-- A sum over the first `m` instructions of a list, of a function which vanishes on sleep, is the
sum over the jumps among them. -/
lemma sum_instr_eq_sum_jumps [NeZero d] (f : Instr d → ℝ) (hf : f none = 0)
    (ins : ℕ → Instr d) (m : ℕ) :
    ∑ j ∈ Finset.range m, f (ins j)
      = ∑ k ∈ Finset.range ((Finset.range m).filter fun j => ins j ≠ none).card,
          f (some ((ins (Nat.nth (fun j => ins j ≠ none) k)).getD (0, true))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : ins m = none
    · rw [ite_eq_right (not_not.2 h), h, hf, add_zero]
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), Finset.sum_range_succ]
      have hn : Nat.nth (fun j => ins j ≠ none)
          ((Finset.range m).filter fun j => ins j ≠ none).card = m := by
        rw [← Nat.count_eq_card_filter_range]
        exact Nat.nth_count (p := fun j => ins j ≠ none) h
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 h
      rw [hn, he, Option.getD_some]

private lemma sum_disc_mul (a : Site d → ℕ → Fin d × Bool) (y : Site d) (D : Fin d × Bool → ℝ)
    (l : ℕ) :
    ∑ e : Fin d × Bool, disc a y e l * D e
      = ∑ k ∈ Finset.range l, (D (a y k) - (∑ e : Fin d × Bool, D e) / (2 * d)) := by
  have h : ∑ e : Fin d × Bool, (((Finset.range l).filter fun k => a y k = e).card : ℝ) * D e
      = ∑ k ∈ Finset.range l, D (a y k) := by
    simp only [← Finset.sum_boole, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by simp
  simp only [disc, sub_mul, Finset.sum_sub_distrib]
  rw [h, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private lemma dist_scaled_step (R : ℕ) (y : Site d) (e : Fin d × Bool) :
    dist (scaled R (nbr y e)) (scaled R y) = 1 / (R : ℝ) := by
  have h : scaled R (nbr y e) - scaled R y
      = EuclideanSpace.single e.1 ((if e.2 then 1 else -1) / (R : ℝ)) := by
    ext i
    by_cases hi : i = e.1
    · subst hi
      cases h2 : e.2 <;> simp [scaled, nbr, h2] <;> ring
    · simp [scaled, nbr, hi]
  rw [dist_eq_norm, h, PiLp.norm_single, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  split_ifs <;> simp

/-- The tail of the noise for one number of particles. -/
private lemma noise_tail [NeZero d] (hAz : ReadAzuma) (hStab : ReadStab) (hFin : BoxFiniteC)
    (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) (φ : E d → ℝ) {L : ℝ≥0} (hL : LipschitzWith L φ)
    (V : Finset (Site d)) (h : Site d → ℕ) {R : ℕ} (hR : 1 ≤ R) {B ε : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hBN : B ≤ N) (hε : 0 < ε) :
    instrMeasure d lam {ins |
        let u := fun x => ((arwModel d lam).jumps V h ins x).toNat
        (∑ x ∈ V, (u x : ℝ)) ≤ B ∧
          ε * (R : ℝ) ^ d < |∑ x ∈ V, ∑ e : Fin d × Bool,
            disc ((arwModel d lam).arrow ins) x e (u x)
            * (φ (scaled R (nbr x e)) - φ (scaled R x))|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(ε * (R : ℝ) ^ d) ^ 2
          / (2 * (2 * ((L : ℝ) + 1) / R) ^ 2 * N))) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set D : Site d → Fin d × Bool → ℝ := fun x e => φ (scaled R (nbr x e)) - φ (scaled R x) with hD
  have hDb : ∀ x e, |D x e| ≤ ((L : ℝ) + 1) / R := by
    intro x e
    have h1 := hL.dist_le_mul (scaled R (nbr x e)) (scaled R x)
    rw [Real.dist_eq, dist_scaled_step, mul_one_div] at h1
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) hR0.le)
  have hmean : ∀ x, |(∑ e : Fin d × Bool, D x e) / (2 * d)| ≤ ((L : ℝ) + 1) / R := by
    intro x
    have h2d : (0 : ℝ) < 2 * d := by
      have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      linarith
    rw [abs_div, abs_of_pos h2d, div_le_iff₀ h2d]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun e _ => hDb x e).trans (le_of_eq ?_))
    simp [Finset.sum_const, Fintype.card_prod]
    ring
  set g : Site d → Instr d → ℝ := fun x i =>
    if x ∈ V then i.elim 0 fun e => D x e - (∑ e' : Fin d × Bool, D x e') / (2 * d) else 0 with hg
  have hg0 : ∀ x, g x none = 0 := fun x => by simp [hg]
  have hgV : ∀ x ∉ V, ∀ v, g x v = 0 := fun x hx v => ite_eq_right hx
  have hgsum : ∀ x, ∑ e : Fin d × Bool, g x (some e) = 0 := by
    intro x
    by_cases hx : x ∈ V
    · simp only [hg, ite_eq_left hx, Option.elim_some, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast
      field_simp
      ring
    · simp [hg, hx]
  have hb : 0 < 2 * ((L : ℝ) + 1) / R := div_pos (by positivity) hR0
  have hgb : ∀ x v, |g x v| ≤ 2 * ((L : ℝ) + 1) / R := by
    intro x v
    by_cases hx : x ∈ V
    · cases v with
      | none => rw [hg0, abs_zero]; exact hb.le
      | some e =>
        simp only [hg, ite_eq_left hx, Option.elim_some]
        refine (abs_sub _ _).trans ((add_le_add (hDb x e) (hmean x)).trans (le_of_eq ?_))
        ring
    · rw [hgV x hx, abs_zero]; exact hb.le
  obtain ⟨next, hnext, hsum⟩ := hStab d V h
  set t := ε * (R : ℝ) ^ d with ht
  have ht0 : 0 < t := mul_pos hε (pow_pos hR0 d)
  set A : ℕ → Set (Site d → ℕ → Instr d) := fun n => {ω |
    t ≤ |∑ i ∈ Finset.range n, g (next ω i).1 (ω (next ω i).1 (next ω i).2)| ∧
    ((Finset.range n).filter fun i =>
      (next ω i).1 ∈ V ∧ ω (next ω i).1 (next ω i).2 ≠ none).card ≤ N} with hA
  have hmono : Monotone fun m => ⋂ n ≥ m, A n := fun a b hab =>
    Set.biInter_mono (fun n (hn : b ≤ n) => le_trans hab hn) fun _ _ => subset_rfl
  have hlim : instrMeasure d lam (⋃ m, ⋂ n ≥ m, A n)
      ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (2 * ((L : ℝ) + 1) / R) ^ 2 * N))) := by
    rw [hmono.measure_iUnion]
    exact iSup_le fun m => (measure_mono (Set.biInter_subset_of_mem (le_refl m))).trans
      (hAz d lam hlam next hnext V g hg0 hgsum _ hb hgb hgV m N t ht0 hN)
  refine (measure_mono_ae ?_).trans hlim
  filter_upwards [hFin d (by omega) lam hlam V h] with ω hω hmem
  obtain ⟨hB, hbig⟩ := hmem
  set u : Site d → ℕ := fun x => ((arwModel d lam).jumps V h ω x).toNat with hu
  have huc : ∀ x, u x = ((Finset.range (odoV d V (h, ω) x).toNat).filter fun j =>
      ω x j ≠ none).card := by
    intro x
    simp only [hu, arwModel]
    rw [ite_eq_right (hω.2 x), ENat.toNat_natCast]
    rfl
  have hred : ∀ f : Site d → Instr d → ℝ, (∀ x, f x none = 0) → ∀ x,
      ∑ j ∈ Finset.range (odoV d V (h, ω) x).toNat, f x (ω x j)
        = ∑ k ∈ Finset.range (u x), f x (some ((arwModel d lam).arrow ω x k)) := by
    intro f hf x
    rw [huc x]
    exact sum_instr_eq_sum_jumps (f x) (hf x) (ω x) _
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hsum ω hω.2)
  refine Set.mem_iUnion.2 ⟨m, Set.mem_iInter₂.2 fun n hnm => ?_⟩
  have hn := hm n hnm
  refine ⟨?_, ?_⟩
  · have e1 : ∑ i ∈ Finset.range n, g (next ω i).1 (ω (next ω i).1 (next ω i).2)
        = ∑ x ∈ V, ∑ e : Fin d × Bool, disc ((arwModel d lam).arrow ω) x e (u x) * D x e := by
      rw [hn g hg0 hgV]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hred g hg0 x, sum_disc_mul]
      simp only [hg, ite_eq_left hx, Option.elim_some]
    rw [e1]
    exact hbig.le
  · set c : Site d → Instr d → ℝ := fun x i => if x ∈ V ∧ i ≠ none then 1 else 0 with hc
    have hc0 : ∀ x, c x none = 0 := fun x => by simp [hc]
    have e2 := hn c hc0 fun x hx v => by simp [hc, hx]
    have e3 : ∑ x ∈ V, ∑ j ∈ Finset.range (odoV d V (h, ω) x).toNat, c x (ω x j)
        = ∑ x ∈ V, (u x : ℝ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hred c hc0 x]
      simp [hc, hx]
    have e4 : ∑ i ∈ Finset.range n, c (next ω i).1 (ω (next ω i).1 (next ω i).2)
        = (((Finset.range n).filter fun i =>
          (next ω i).1 ∈ V ∧ ω (next ω i).1 (next ω i).2 ≠ none).card : ℝ) := by
      simp only [hc, Finset.sum_boole]
    have e5 := (e4.symm.trans (e2.trans e3)).trans_le (hB.trans hBN)
    exact_mod_cast e5

theorem GlobalNoise_holds : GlobalNoise := by
  intro hAz hStab hFin d _ hd lam hlam K _ φ hφ hφc C0 ε hε
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by simp)
  set C2 : ℝ := |C0| + 2 with hC2
  have hC20 : 0 < C2 := by positivity
  set c : ℝ := ε ^ 2 / (8 * ((L : ℝ) + 1) ^ 2 * C2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c / 2, half_pos hc0, 2 ^ d * 2 * (2 / c), fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le one_pos hR1
  set N : ℕ := ⌈C0 * (R : ℝ) ^ (d + 2)⌉₊ + 1 with hN
  have hBN : C0 * (R : ℝ) ^ (d + 2) ≤ N := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (C0 * (R : ℝ) ^ (d + 2))]
  have hNle : (N : ℝ) ≤ C2 * (R : ℝ) ^ (d + 2) := by
    have h1 : (1 : ℝ) ≤ (R : ℝ) ^ (d + 2) := one_le_pow₀ hR1
    have h2 : (⌈C0 * (R : ℝ) ^ (d + 2)⌉₊ : ℝ) ≤ |C0| * (R : ℝ) ^ (d + 2) + 1 := by
      have h3 : C0 * (R : ℝ) ^ (d + 2) ≤ |C0| * (R : ℝ) ^ (d + 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C0) (by positivity)
      refine (Nat.cast_le.2 (Nat.ceil_mono h3)).trans (Nat.ceil_lt_add_one (by positivity)).le
    rw [hN, hC2]
    push_cast
    nlinarith
  have hone : ∀ n : ℕ, instrMeasure d lam {ins |
      let u := fun x =>
        ((arwModel d lam).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins x).toNat
      (∑ x ∈ nbox (0 : Site d) (K * R), (u x : ℝ)) ≤ C0 * (R : ℝ) ^ (d + 2) ∧
        ε < |stepSum ((arwModel d lam).arrow ins) (K * R) R u φ|}
      ≤ ENNReal.ofReal (2 * Real.exp (-c * (R : ℝ) ^ d)) := by
    intro n
    refine (measure_mono ?_).trans ((noise_tail hAz hStab hFin hd hlam φ hL
      (nbox (0 : Site d) (K * R)) (Pi.single 0 n) hR (N := N) (by omega) hBN hε).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)))
    · intro ins hins
      refine ⟨hins.1, ?_⟩
      have h := hins.2
      rwa [stepSum, abs_div, abs_of_pos (pow_pos hR0 d), lt_div_iff₀ (pow_pos hR0 d)] at h
    · have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have h1 : 2 * (2 * ((L : ℝ) + 1) / R) ^ 2 * N
          ≤ 8 * ((L : ℝ) + 1) ^ 2 * C2 * (R : ℝ) ^ d := by
        refine (mul_le_mul_of_nonneg_left hNle (by positivity)).trans (le_of_eq ?_)
        rw [pow_add]
        field_simp
        ring
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
      rw [hc]
      field_simp
  have hsub : {ins | ∃ n : ℕ, n < (R + 1) ^ d ∧
      let u := fun x =>
        ((arwModel d lam).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins x).toNat
      (∑ x ∈ nbox (0 : Site d) (K * R), (u x : ℝ)) ≤ C0 * (R : ℝ) ^ (d + 2) ∧
        ε < |stepSum ((arwModel d lam).arrow ins) (K * R) R u φ|}
      ⊆ ⋃ n ∈ Finset.range ((R + 1) ^ d), {ins |
        let u := fun x =>
          ((arwModel d lam).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins x).toNat
        (∑ x ∈ nbox (0 : Site d) (K * R), (u x : ℝ)) ≤ C0 * (R : ℝ) ^ (d + 2) ∧
          ε < |stepSum ((arwModel d lam).arrow ins) (K * R) R u φ|} := by
    rintro ins ⟨n, hn, h⟩
    exact Set.mem_biUnion (Finset.mem_range.2 hn) h
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun n _ => hone n).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x : ℝ := (R : ℝ) ^ d with hx
  have hxR : (R : ℝ) ≤ x := le_self_pow₀ hR1 (by omega)
  have hcard : (((R + 1) ^ d : ℕ) : ℝ) ≤ 2 ^ d * x := by
    rw [hx, ← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hxe : x * Real.exp (-c * x) ≤ 2 / c * Real.exp (-(c / 2) * x) := by
    have h1 : c / 2 * x ≤ Real.exp (c / 2 * x) := by
      linarith [Real.add_one_le_exp (c / 2 * x)]
    have h2 : x ≤ 2 / c * Real.exp (c / 2 * x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      linarith
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hexp : Real.exp (-(c / 2) * x) ≤ Real.exp (-(c / 2) * R) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hxR (half_pos hc0).le
    rw [neg_mul, neg_mul]
    linarith
  calc (((R + 1) ^ d : ℕ) : ℝ) * (2 * Real.exp (-c * x))
      ≤ 2 ^ d * x * (2 * Real.exp (-c * x)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 ^ d * 2 * (x * Real.exp (-c * x)) := by ring
    _ ≤ 2 ^ d * 2 * (2 / c * Real.exp (-(c / 2) * R)) :=
        mul_le_mul_of_nonneg_left (hxe.trans
          (mul_le_mul_of_nonneg_left hexp (by positivity))) (by positivity)
    _ = 2 ^ d * 2 * (2 / c) * Real.exp (-(c / 2) * R) := by ring

end ArwPoint
