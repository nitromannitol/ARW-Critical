/-
Moving input boxes (lines 488-501 of the source): an estimate about the origin at one length gives
the same estimate, with the logarithm of the size in the threshold, about every other box. The box
is covered by boxes of radius `t D_n`, and each of them is moved to the origin by the change of
origins at zero source.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open MeasureTheory

namespace ArwHyper

private lemma P1_MoveBox_meas (meas : OutMeas) (lam : Model) (n : ℕ) (a c : ℤ) :
    Measurable fun ω => errS lam ω 0 n a c := by
  have h := (meas 0 0 n a c).2.2
  unfold errS bigger residS
  simp only [Prod.fst_sub, Prod.snd_sub]
  exact (continuous_abs.measurable.comp ((h.fst.sub_const _).sub_const _)).max
    (continuous_abs.measurable.comp ((h.snd.sub_const _).sub_const _))

private lemma P1_MoveBox_boxMeas (meas : OutMeas) (lam : Model) (n : ℕ) (p : ℝ × ℝ) (r thr : ℝ) :
    MeasurableSet (boxBad lam 0 n p r thr) := by
  have e : boxBad lam 0 n p r thr = ⋃ a : ℤ, ⋃ c : ℤ,
      {ω | |(a : ℝ) - p.1| ≤ r ∧ |(c : ℝ) - p.2| ≤ r ∧ thr < errS lam ω 0 n a c} := by
    ext ω
    simp [boxBad]
  rw [e]
  refine .iUnion fun a => .iUnion fun c => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (P1_MoveBox_meas meas lam n a c)))

/-- Under the change of origins at zero source the error changes by at most the shift of the
right input divided by `n + 1`. -/
private lemma P1_MoveBox_err (shiftId : ShiftId) (lam : Model) (ω : LineEnv) (hω : GoodEnv ω)
    (n : ℕ) (d j a c : ℤ) :
    errS lam ω 0 n (a + d - j) (c + dlt 0 0 0 d j ω n)
      ≤ errS lam (shiftEnv 0 0 0 n d j ω) 0 n a c
        + |(dlt 0 0 0 d j ω n : ℝ) - d - n * j| / (n + 1) := by
  have H := (shiftId ω hω 0 0 0 n d j).2 a c
  have hf : fluxAt 0 0 0 j n = j := by simp [fluxAt]
  rw [hf] at H
  set Δ := dlt 0 0 0 d j ω n with hΔ
  set T := shiftEnv 0 0 0 n d j ω with hT
  have hn : (0 : ℝ) < n + 1 := by positivity
  set e : ℝ := ((Δ : ℝ) - d - n * j) / (n + 1) with he
  have h1 : (residS 0 ω 0 n (a + d - j) (c + Δ)).1 = (residS 0 T 0 n a c).1 + e := by
    simp only [residS, H, Prod.fst_add, he]
    push_cast
    field_simp
    ring
  have h2 : (residS 0 ω 0 n (a + d - j) (c + Δ)).2 = (residS 0 T 0 n a c).2 - e := by
    simp only [residS, H, Prod.snd_add, he]
    push_cast
    field_simp
    ring
  have habs : |(Δ : ℝ) - d - n * j| / (n + 1) = |e| := by
    rw [he, abs_div, abs_of_pos hn]
  rw [habs]
  unfold errS bigger
  simp only [Prod.fst_sub, Prod.snd_sub, h1, h2]
  refine max_le ?_ ?_
  · rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) le_rfl)
  · rw [sub_right_comm]
    exact (abs_sub _ _).trans (add_le_add (le_max_right _ _) le_rfl)

/-- The integers within `B t D` of a real are within `t D` of one of the centres. -/
private lemma P1_MoveBox_pick (x s B : ℝ) (K z : ℤ) (hs : 2 ≤ s) (hK : B + 1 ≤ (K : ℝ))
    (hz : |(z : ℝ) - x| ≤ B * s) :
    ∃ k ∈ Finset.Icc (-K) K, |(z : ℝ) - ⌊x + k * s⌋| ≤ s := by
  have hs0 : 0 < s := by linarith
  set y := ((z : ℝ) - x) / s with hy
  have hyB : |y| ≤ B := by
    rw [hy, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    exact hz
  have hy' := abs_le.1 hyB
  have h1 := Int.floor_le (y + 1 / 2)
  have h2 := Int.lt_floor_add_one (y + 1 / 2)
  refine ⟨⌊y + 1 / 2⌋, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · refine Int.le_floor.2 ?_
    push_cast
    linarith
  · have h : (⌊y + 1 / 2⌋ : ℝ) ≤ K := by linarith
    exact_mod_cast h
  · set k := ⌊y + 1 / 2⌋ with hk
    have h3 := Int.floor_le (x + k * s)
    have h4 := Int.lt_floor_add_one (x + k * s)
    have hz' : (z : ℝ) = x + y * s := by
      rw [hy, div_mul_cancel₀ _ hs0.ne']
      ring
    have h5 : |y * s - k * s| ≤ s / 2 := by
      rw [← sub_mul, abs_mul, abs_of_pos hs0]
      have h6 : |y - k| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      exact (mul_le_mul_of_nonneg_right h6 hs0.le).trans_eq (by ring)
    rw [abs_le] at h5 ⊢
    constructor <;> linarith

/-- The shift tail at a centre of size at most `20 B (n ^ 2 + t D)` is at most `t D / 2`. -/
private lemma P1_MoveBox_small (Cs B L A w t t' V : ℝ) (n : ℕ) (hCs : 0 < Cs) (hB : 1 ≤ B)
    (hL : 1 ≤ L) (hA : 1 ≤ A) (hw : 1 ≤ w) (hw2 : (n : ℝ) ≤ w ^ 2) (ht : 1 ≤ t)
    (ht' : t' ≤ t * L) (_ht'0 : 0 ≤ t') (hV0 : 0 ≤ V)
    (hV : V ≤ 20 * B * ((n : ℝ) ^ 2 + t * (((n : ℝ) + 1) * (A * w))))
    (hsA : 2 * (Cs * (Real.sqrt (40 * B * L) + L)) ≤ Real.sqrt A) :
    Cs * (Real.sqrt (n * t' * V) + n * t') ≤ t * (((n : ℝ) + 1) * (A * w)) / 2 := by
  set D := ((n : ℝ) + 1) * (A * w) with hD
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hA0 : 0 < A := by linarith
  have hsA0 : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
  have hAw : A ≤ A * w := le_mul_of_one_le_right hA0.le hw
  have hD0 : 0 ≤ D := by positivity
  have hnAD : (n : ℝ) * A ≤ D := mul_le_mul (by linarith) hAw hA0.le (by positivity)
  have hn3 : (n : ℝ) ^ 3 * A ≤ D ^ 2 := by
    have h1 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hn0 (by linarith) 2
    have h2 : (n : ℝ) * A ≤ (A * w) ^ 2 := by
      rw [mul_pow, mul_comm (n : ℝ)]
      exact mul_le_mul (le_self_pow₀ hA two_ne_zero) hw2 hn0 (sq_nonneg _)
    calc (n : ℝ) ^ 3 * A = (n : ℝ) ^ 2 * ((n : ℝ) * A) := by ring
      _ ≤ ((n : ℝ) + 1) ^ 2 * (A * w) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
      _ = D ^ 2 := by rw [hD]; ring
  have htD0 : 0 ≤ t * D := mul_nonneg (by linarith) hD0
  have hsq : n * t' * V ≤ (Real.sqrt (40 * B * L) * (t * D) / Real.sqrt A) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hA0.le, le_div_iff₀ hA0]
    have h1 : (n : ℝ) * t' * V ≤ n * (t * L) * (20 * B * ((n : ℝ) ^ 2 + t * D)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht' hn0) hV hV0
        (mul_nonneg hn0 (mul_nonneg (by linarith) (by linarith)))
    have h2 : (n : ℝ) ^ 3 * A * t ≤ t ^ 2 * D ^ 2 := by
      have h3 : t ≤ t ^ 2 := le_self_pow₀ ht two_ne_zero
      calc (n : ℝ) ^ 3 * A * t ≤ D ^ 2 * t ^ 2 :=
            mul_le_mul hn3 h3 (by linarith) (sq_nonneg _)
        _ = t ^ 2 * D ^ 2 := by ring
    have h4 : (n : ℝ) * A * (t ^ 2 * D) ≤ t ^ 2 * D ^ 2 :=
      (mul_le_mul_of_nonneg_right hnAD (mul_nonneg (sq_nonneg _) hD0)).trans_eq (by ring)
    calc (n : ℝ) * t' * V * A
        ≤ n * (t * L) * (20 * B * ((n : ℝ) ^ 2 + t * D)) * A :=
          mul_le_mul_of_nonneg_right h1 hA0.le
      _ = 20 * B * L * ((n : ℝ) ^ 3 * A * t + (n : ℝ) * A * (t ^ 2 * D)) := by ring
      _ ≤ 20 * B * L * (t ^ 2 * D ^ 2 + t ^ 2 * D ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h2 h4)
            (mul_nonneg (by linarith) (by linarith))
      _ = 40 * B * L * (t * D) ^ 2 := by ring
  have h1 : Real.sqrt (n * t' * V) ≤ Real.sqrt (40 * B * L) * (t * D) / Real.sqrt A :=
    (Real.sqrt_le_left (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) htD0) hsA0.le)).2 hsq
  have h2 : (n : ℝ) * t' ≤ L * (t * D) / Real.sqrt A := by
    rw [le_div_iff₀ hsA0]
    have h3 : Real.sqrt A ≤ A := (Real.sqrt_le_left hA0.le).2 (le_self_pow₀ hA two_ne_zero)
    have h4 : (n : ℝ) * Real.sqrt A ≤ D := (mul_le_mul_of_nonneg_left h3 hn0).trans hnAD
    calc (n : ℝ) * t' * Real.sqrt A = t' * (n * Real.sqrt A) := by ring
      _ ≤ (t * L) * D := mul_le_mul ht' h4 (mul_nonneg hn0 hsA0.le)
          (mul_nonneg (by linarith) (by linarith))
      _ = L * (t * D) := by ring
  have h5 : Cs * (Real.sqrt (40 * B * L) + L) * (t * D) / Real.sqrt A ≤ t * D / 2 := by
    rw [div_le_iff₀ hsA0]
    have := mul_le_mul_of_nonneg_right hsA htD0
    linarith
  calc Cs * (Real.sqrt (n * t' * V) + n * t')
      ≤ Cs * (Real.sqrt (40 * B * L) * (t * D) / Real.sqrt A + L * (t * D) / Real.sqrt A) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCs.le
    _ = Cs * (Real.sqrt (40 * B * L) + L) * (t * D) / Real.sqrt A := by ring
    _ ≤ t * D / 2 := h5

private lemma P1_MoveBox_mem (lam : Model) (u : ℤ) (m : ℕ) (p : ℝ × ℝ) (r thr : ℝ) (σ : LineEnv)
    (a c : ℤ) (h1 : |(a : ℝ) - p.1| ≤ r) (h2 : |(c : ℝ) - p.2| ≤ r)
    (h3 : thr < errS lam σ u m a c) : σ ∈ boxBad lam u m p r thr :=
  ⟨a, c, h1, h2, h3⟩

set_option maxHeartbeats 1000000 in
theorem P1_MoveBox_holds (𝓜 : Set Model) : P1_MoveBox 𝓜 := by
  intro solAE pinned meas _ _ shiftId shiftLaw shiftTail
  obtain ⟨Cs, hCs, htail⟩ := shiftTail
  refine ⟨10, by norm_num, fun lam hlam β hβ _ C0 hC0 B hB => ?_⟩
  set Lg := Real.log (2 + B) with hLg
  have hLg0 : 0 ≤ Lg := Real.log_nonneg (by linarith)
  set E := Cs * (Real.sqrt (40 * B * (1 + 5 * Lg)) + (1 + 5 * Lg)) with hE
  refine ⟨max 1 ((2 * E) ^ 2), le_max_left _ _, fun A hA n hn hor t p ht hp1 hp2 => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hsA : 2 * E ≤ Real.sqrt A := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hA)
  set w := (n : ℝ) ^ β with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hn1 (by linarith)
  have hw2 : (n : ℝ) ≤ w ^ 2 := by
    have h : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (β * 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    rwa [Real.rpow_one, Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_two] at h
  have hQ : Qs β A n = A * w := rfl
  have hD : bigD (Qs β A) n = ((n : ℝ) + 1) * (A * w) := rfl
  rw [hD] at hp1 hp2
  rw [hD, hQ]
  set D := ((n : ℝ) + 1) * (A * w) with hDdef
  have hor' : ∀ s : ℝ, 1 ≤ s → lawLeft lam (boxBad lam 0 n 0 (s * D) (C0 * s * (A * w)))
      ≤ ENNReal.ofReal (Real.exp (-s)) := by
    intro s hs
    have h := hor s hs
    rwa [show bigD (Qs β A) n = D from hD, show Qs β A n = A * w from hQ] at h
  have hAw : 1 ≤ A * w := one_le_mul_of_one_le_of_one_le hA1 hw1
  have hnD : (n : ℝ) + 1 ≤ D := le_mul_of_one_le_right (by positivity) hAw
  have hD2 : 2 ≤ D := by linarith
  have htD : D ≤ t * D := le_mul_of_one_le_left (by linarith) ht
  have htD2 : 2 ≤ t * D := hD2.trans htD
  set t' := t + 5 * Lg with ht'def
  have ht' : 1 ≤ t' := by linarith
  have htt' : t ≤ t' := by linarith
  have ht'L : t' ≤ t * (1 + 5 * Lg) := by
    have := le_mul_of_one_le_left hLg0 ht
    linarith
  set K : ℤ := ⌈B⌉ + 1 with hKdef
  have hKB : B + 1 ≤ (K : ℝ) := by
    rw [hKdef]
    push_cast
    linarith [Int.le_ceil B]
  have hKB' : (K : ℝ) ≤ B + 2 := by
    rw [hKdef]
    push_cast
    linarith [Int.ceil_lt_add_one B]
  have hK0 : 0 ≤ K := by
    have h : (0 : ℝ) ≤ K := by linarith
    exact_mod_cast h
  let q1 : ℤ → ℤ := fun k => ⌊p.1 + k * (t * D)⌋
  let q2 : ℤ → ℤ := fun l => ⌊p.2 + l * (t * D)⌋
  let jj : ℤ × ℤ → ℤ := fun kl => ⌊((q2 kl.2 : ℝ) - q1 kl.1) / (n + 1) + 1 / 2⌋
  let dd : ℤ × ℤ → ℤ := fun kl => q1 kl.1 + jj kl
  let V : ℤ × ℤ → ℝ := fun kl => |(dd kl : ℝ)| + n * |(jj kl : ℝ)|
  let T : ℤ × ℤ → LineEnv → LineEnv := fun kl => shiftEnv 0 0 0 n (dd kl) (jj kl)
  let Δ : ℤ × ℤ → LineEnv → ℤ := fun kl ω => dlt 0 0 0 (dd kl) (jj kl) ω n
  let G : ℤ × ℤ → Set LineEnv := fun kl =>
    {ω | Cs * (Real.sqrt (n * t' * V kl) + n * t') < |(Δ kl ω : ℝ) - dd kl - n * jj kl|}
  let S : ℤ × ℤ → Set LineEnv := fun kl =>
    G kl ∪ T kl ⁻¹' boxBad lam 0 n 0 (2 * t' * D) (C0 * (2 * t') * (A * w))
  set I := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K with hI
  -- the size of the centres
  have hq : ∀ x : ℝ, |x| ≤ B * ((n : ℝ) ^ 2 + t * D) → ∀ k ∈ Finset.Icc (-K) K,
      |(⌊x + k * (t * D)⌋ : ℝ)| ≤ 5 * B * ((n : ℝ) ^ 2 + t * D) := by
    intro x hx k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : -(K : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk2 : (k : ℝ) ≤ K := by exact_mod_cast hk.2
    have hk' : |(k : ℝ)| ≤ 3 * B := abs_le.2 ⟨by linarith, by linarith⟩
    have htD0 : 0 ≤ t * D := by linarith
    have h1 := Int.floor_le (x + k * (t * D))
    have h2 := Int.lt_floor_add_one (x + k * (t * D))
    have h3 : |(k : ℝ) * (t * D)| ≤ 3 * B * (t * D) := by
      rw [abs_mul, abs_of_nonneg htD0]
      exact mul_le_mul_of_nonneg_right hk' htD0
    have h4 : 1 ≤ B * (n : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hn1)
    have h5 : 0 ≤ B * (t * D) := mul_nonneg (by linarith) htD0
    rw [abs_le] at hx h3 ⊢
    constructor <;> linarith [hx.1, hx.2, h3.1, h3.2]
  have hcover : boxBad lam 0 n p (B * t * D) (10 * C0 * (t + Lg) * (A * w))
      ≤ᵐ[lawLeft lam] ⋃ kl ∈ I, S kl := by
    filter_upwards [(solAE lam hlam).1, pinned lam hlam] with ω hs hpin
    intro hω
    obtain ⟨a, c, ha, hc, herr⟩ := hω
    have good : GoodEnv ω := ⟨hpin.1, hpin.2, fun h u m a c => hs u m (srcAt h u m a c)⟩
    rw [mul_assoc] at ha hc
    obtain ⟨k, hk, hak⟩ := P1_MoveBox_pick p.1 (t * D) B K a htD2 hKB ha
    obtain ⟨l, hl, hcl⟩ := P1_MoveBox_pick p.2 (t * D) B K c htD2 hKB hc
    change ω ∈ ⋃ kl ∈ I, S kl
    refine Set.mem_biUnion (x := (k, l)) (Finset.mk_mem_product hk hl) ?_
    by_cases hbad : ω ∈ G (k, l)
    · exact Or.inl hbad
    refine Or.inr (Set.mem_preimage.2 ?_)
    have hbad' : |(Δ (k, l) ω : ℝ) - dd (k, l) - n * jj (k, l)|
        ≤ Cs * (Real.sqrt (n * t' * V (k, l)) + n * t') := not_lt.1 hbad
    have hq1 : |(q1 k : ℝ)| ≤ 5 * B * ((n : ℝ) ^ 2 + t * D) := hq _ hp1 k hk
    have hq2 : |(q2 l : ℝ)| ≤ 5 * B * ((n : ℝ) ^ 2 + t * D) := hq _ hp2 l hl
    have hn0' : (0 : ℝ) < n + 1 := by positivity
    have hj : |(dd (k, l) : ℝ) + n * jj (k, l) - q2 l| ≤ ((n : ℝ) + 1) / 2 := by
      set x := ((q2 l : ℝ) - q1 k) / (n + 1) with hx
      have hjx : jj (k, l) = ⌊x + 1 / 2⌋ := rfl
      have h1 := Int.floor_le (x + 1 / 2)
      have h2 := Int.lt_floor_add_one (x + 1 / 2)
      have h3 : |(jj (k, l) : ℝ) - x| ≤ 1 / 2 := by
        rw [hjx]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h4 : (dd (k, l) : ℝ) + n * jj (k, l) - q2 l
          = ((n : ℝ) + 1) * ((jj (k, l) : ℝ) - x) := by
        have h5 : ((n : ℝ) + 1) * x = (q2 l : ℝ) - q1 k := by
          rw [hx, mul_div_cancel₀ _ hn0'.ne']
        have h6 : (dd (k, l) : ℝ) = q1 k + jj (k, l) := by
          simp only [dd, Int.cast_add]
        rw [mul_sub, h5, h6]
        ring
      rw [h4, abs_mul, abs_of_pos hn0']
      exact (mul_le_mul_of_nonneg_left h3 hn0'.le).trans_eq (by ring)
    have hV : V (k, l) ≤ 20 * B * ((n : ℝ) ^ 2 + t * D) := by
      have h1 : (dd (k, l) : ℝ) = q1 k + jj (k, l) := by simp only [dd, Int.cast_add]
      have h2 : |(dd (k, l) : ℝ)| ≤ |(q1 k : ℝ)| + |(jj (k, l) : ℝ)| := by
        rw [h1]
        exact abs_add_le _ _
      have h3 : ((n : ℝ) + 1) * |(jj (k, l) : ℝ)|
          ≤ |(q1 k : ℝ)| + |(q2 l : ℝ)| + n := by
        have h4 : ((n : ℝ) + 1) * (jj (k, l) : ℝ)
            = ((dd (k, l) : ℝ) + n * jj (k, l) - q2 l) + ((q2 l : ℝ) - q1 k) := by
          rw [h1]
          ring
        have h5 : |((n : ℝ) + 1) * (jj (k, l) : ℝ)| ≤ ((n : ℝ) + 1) / 2
            + (|(q2 l : ℝ)| + |(q1 k : ℝ)|) := by
          rw [h4]
          exact (abs_add_le _ _).trans (add_le_add hj (abs_sub _ _))
        rw [abs_mul, abs_of_pos hn0'] at h5
        linarith
      have h6 : (n : ℝ) ≤ B * ((n : ℝ) ^ 2 + t * D) := by
        have h7 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 two_ne_zero
        have h8 : (n : ℝ) ^ 2 + t * D ≤ B * ((n : ℝ) ^ 2 + t * D) :=
          le_mul_of_one_le_left (add_nonneg (sq_nonneg _) (by linarith)) hB
        linarith
      change |(dd (k, l) : ℝ)| + n * |(jj (k, l) : ℝ)| ≤ _
      linarith
    have hV0 : 0 ≤ V (k, l) := by
      change 0 ≤ |(dd (k, l) : ℝ)| + n * |(jj (k, l) : ℝ)|
      positivity
    have hsmall : Cs * (Real.sqrt (n * t' * V (k, l)) + n * t') ≤ t * D / 2 :=
      P1_MoveBox_small Cs B (1 + 5 * Lg) A w t t' (V (k, l)) n hCs hB (by linarith) hA1 hw1
        hw2 ht ht'L (by linarith) hV0 hV hsA
    have hΔ : |(Δ (k, l) ω : ℝ) - dd (k, l) - n * jj (k, l)| ≤ t * D / 2 := hbad'.trans hsmall
    have h2t : 2 * (t * D) ≤ 2 * t' * D := by
      have := mul_le_mul_of_nonneg_right htt' (show (0 : ℝ) ≤ D by linarith)
      linarith
    refine P1_MoveBox_mem _ _ _ _ _ _ _ (a - q1 k) (c - Δ (k, l) ω) ?_ ?_ ?_
    · rw [Prod.fst_zero, sub_zero, Int.cast_sub]
      have h1 : |(a : ℝ) - q1 k| ≤ t * D := hak
      linarith
    · rw [Prod.snd_zero, sub_zero, Int.cast_sub]
      have h1 : |(c : ℝ) - q2 l| ≤ t * D := hcl
      have h2 : (c : ℝ) - Δ (k, l) ω = ((c : ℝ) - q2 l)
          - ((Δ (k, l) ω : ℝ) - dd (k, l) - n * jj (k, l))
          - ((dd (k, l) : ℝ) + n * jj (k, l) - q2 l) := by ring
      rw [h2]
      refine (abs_sub _ _).trans ?_
      have h3 := abs_sub ((c : ℝ) - q2 l)
        ((Δ (k, l) ω : ℝ) - dd (k, l) - n * jj (k, l))
      linarith
    · have H := P1_MoveBox_err shiftId lam ω good n (dd (k, l)) (jj (k, l)) (a - q1 k)
        (c - Δ (k, l) ω)
      have e1 : a - q1 k + dd (k, l) - jj (k, l) = a := by
        simp only [dd]
        ring
      have e2 : c - Δ (k, l) ω + dlt 0 0 0 (dd (k, l)) (jj (k, l)) ω n = c := sub_add_cancel _ _
      rw [e1, e2] at H
      have h1 : |(dlt 0 0 0 (dd (k, l)) (jj (k, l)) ω n : ℝ) - dd (k, l) - n * jj (k, l)|
          / (n + 1) ≤ t * (A * w) / 2 := by
        rw [div_le_iff₀ hn0']
        refine hΔ.trans_eq ?_
        rw [hDdef]
        ring
      have h2 : C0 * (2 * t') * (A * w) + t * (A * w) / 2 ≤ 10 * C0 * (t + Lg) * (A * w) := by
        have h3 : 2 * C0 * t' + t / 2 ≤ 10 * C0 * (t + Lg) := by
          have h4 : t ≤ C0 * t := le_mul_of_one_le_left (by linarith) hC0
          have h5 : 0 ≤ C0 * t := by linarith
          rw [ht'def]
          linarith
        have h6 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ A * w by linarith)
        linarith
      have H' : errS lam ω 0 n a c ≤ errS lam (T (k, l) ω) 0 n (a - q1 k) (c - Δ (k, l) ω)
          + t * (A * w) / 2 := H.trans (add_le_add le_rfl h1)
      linarith
  have hS : ∀ kl ∈ I, lawLeft lam (S kl) ≤ ENNReal.ofReal (3 * Real.exp (-t')) := by
    intro kl _
    have htraj : ∀ i ≤ n, |(traj 0 0 0 (dd kl) (jj kl) i : ℝ)| ≤ V kl := by
      intro i hi
      have e : traj 0 0 0 (dd kl) (jj kl) i = dd kl + i * jj kl := by simp [traj, fluxAt]
      rw [e]
      push_cast
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (abs_nonneg _)
    have hG : lawLeft lam (G kl) ≤ ENNReal.ofReal (2 * Real.exp (-t')) := by
      refine (measure_mono fun ω hω => ?_).trans
        (htail lam hlam 0 0 0 n (dd kl) (jj kl) (V kl) htraj t' ht')
      refine ⟨n, le_rfl, ?_⟩
      have e : traj 0 0 0 (dd kl) (jj kl) n = dd kl + n * jj kl := by simp [traj, fluxAt]
      rw [e]
      push_cast
      rw [← sub_sub]
      exact hω
    have hB' : lawLeft lam (T kl ⁻¹' boxBad lam 0 n 0 (2 * t' * D) (C0 * (2 * t') * (A * w)))
        ≤ ENNReal.ofReal (Real.exp (-t')) := by
      rw [(shiftLaw lam hlam 0 0 0 n (dd kl) (jj kl)).2.measure_preimage
        (P1_MoveBox_boxMeas meas lam n _ _ _).nullMeasurableSet]
      refine (hor' (2 * t') (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact Real.exp_le_exp.2 (by linarith)
    refine (measure_union_le _ _).trans ((add_le_add hG hB').trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc lawLeft lam (boxBad lam 0 n p (B * t * D) (10 * C0 * (t + Lg) * (A * w)))
      ≤ lawLeft lam (⋃ kl ∈ I, S kl) := measure_mono_ae hcover
    _ ≤ ∑ kl ∈ I, lawLeft lam (S kl) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _kl ∈ I, ENNReal.ofReal (3 * Real.exp (-t')) := Finset.sum_le_sum hS
    _ = ENNReal.ofReal (I.card * (3 * Real.exp (-t'))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp (-t)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hc : ((Finset.Icc (-K) K).card : ℝ) ≤ 3 * (2 + B) := by
          have h1 : (((Finset.Icc (-K) K).card : ℕ) : ℤ) = 2 * K + 1 := by
            rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
            ring
          have h2 : ((Finset.Icc (-K) K).card : ℝ) = 2 * K + 1 := by exact_mod_cast h1
          rw [h2]
          linarith
        have hIc : (I.card : ℝ) ≤ (3 * (2 + B)) ^ 2 := by
          rw [hI, Finset.card_product, Nat.cast_mul, sq]
          exact mul_le_mul hc hc (Nat.cast_nonneg _) (by linarith)
        have hexp : Real.exp (-t') = Real.exp (-t) * ((2 + B) ^ 5)⁻¹ := by
          have h1 : Real.exp (5 * Lg) = (2 + B) ^ 5 := by
            have h2 := Real.exp_nat_mul Lg 5
            rw [Nat.cast_ofNat] at h2
            rw [h2, hLg, Real.exp_log (by linarith)]
          rw [ht'def, neg_add, Real.exp_add, Real.exp_neg (5 * Lg), h1]
        have h27 : (27 : ℝ) ≤ (2 + B) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by linarith : (3 : ℝ) ≤ 2 + B) 3
          linarith
        have hb : (0 : ℝ) < 2 + B := by linarith
        calc (I.card : ℝ) * (3 * Real.exp (-t'))
            ≤ (3 * (2 + B)) ^ 2 * (3 * Real.exp (-t')) :=
              mul_le_mul_of_nonneg_right hIc (by positivity)
          _ = Real.exp (-t) * (27 / (2 + B) ^ 3) := by
              rw [hexp]
              field_simp
              ring
          _ ≤ Real.exp (-t) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h27) (Real.exp_nonneg _)
          _ = Real.exp (-t) := mul_one _

end ArwHyper

#print axioms ArwHyper.P1_MoveBox_holds
