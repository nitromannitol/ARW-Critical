/-
The exponential supermartingale of the trials.

A trial at index `j` is decided on the squares of index `j + H`, and no other trial starts before that index.
So the bound can be proved by induction on the number of indices left, on each square of the level of the first
index at which a trial is allowed again.
-/
import FinalRotors.G9d
import FinalRotors.G9bCond

namespace FinalRotors

open AlignedRotor Complex MeasureTheory
open scoped ENNReal

namespace G9dExp

/-- A finer dyadic square determines the coarser one. -/
private theorem dyadOf_mono {k n : ℕ} (hk : k ≤ n) {z w : ℂ} (h : dyadOf n z = dyadOf n w) :
    dyadOf k z = dyadOf k w := by
  have co : ∀ x : ℝ, ⌊(2 : ℝ) ^ k * x⌋ = ⌊(2 : ℝ) ^ n * x⌋ / ((2 ^ (n - k) : ℕ) : ℤ) := by
    intro x
    rw [← Int.floor_div_natCast]
    congr 1
    obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    rw [Nat.add_sub_cancel_left, pow_add]
    push_cast
    field_simp
  have c0 : ⌊(2 : ℝ) ^ n * z.re⌋ = ⌊(2 : ℝ) ^ n * w.re⌋ := congrFun h 0
  have c1 : ⌊(2 : ℝ) ^ n * z.im⌋ = ⌊(2 : ℝ) ^ n * w.im⌋ := congrFun h 1
  unfold dyadOf
  rw [co z.re, co w.re, co z.im, co w.im, c0, c1]

/-- An integral over a dyadic square is the sum of the integrals over the finer squares in it. -/
private theorem split {N M : ℕ} (h : N ≤ M) (b : Z2) :
    ∃ S : Finset Z2, (∀ b' ∈ S, dyad M b' ⊆ dyad N b) ∧
      ∀ f : ℂ → ℝ≥0∞, ∫⁻ x in dyad N b, f x = ∑ b' ∈ S, ∫⁻ x in dyad M b', f x := by
  have fin : (dyadOf M '' dyad N b).Finite := by
    have sub : dyadOf M '' dyad N b ⊆ ↑(Fintype.piFinset fun i : Fin 2 =>
        Finset.Icc (b i * 2 ^ (M - N)) ((b i + 1) * 2 ^ (M - N))) := by
      rintro c ⟨lam, hlam, rfl⟩
      have co : ∀ (x : ℝ) (k : ℤ), ⌊(2 : ℝ) ^ N * x⌋ = k →
          ⌊(2 : ℝ) ^ M * x⌋ ∈ Finset.Icc (k * 2 ^ (M - N)) ((k + 1) * 2 ^ (M - N)) := by
        intro x k e
        obtain ⟨lo, hi⟩ := Int.floor_eq_iff.1 e
        have ex : (2 : ℝ) ^ M * x = 2 ^ N * x * 2 ^ (M - N) := by
          rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' h]
        have p : (0 : ℝ) < 2 ^ (M - N) := by positivity
        rw [Finset.mem_Icc]
        constructor
        · refine Int.le_floor.2 ?_
          push_cast
          rw [ex]
          exact mul_le_mul_of_nonneg_right lo p.le
        · have : ((⌊(2 : ℝ) ^ M * x⌋ : ℤ) : ℝ) ≤ (((k + 1) * 2 ^ (M - N) : ℤ) : ℝ) := by
            refine (Int.floor_le _).trans ?_
            push_cast
            rw [ex]
            exact mul_le_mul_of_nonneg_right hi.le p.le
          exact_mod_cast this
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      exact Fin.forall_fin_two.2 ⟨co _ _ (congrFun hlam 0), co _ _ (congrFun hlam 1)⟩
    exact (Finset.finite_toSet _).subset sub
  have inside : ∀ b' ∈ fin.toFinset, dyad M b' ⊆ dyad N b := by
    intro b' hb' x hx
    obtain ⟨z, hz, e⟩ := fin.mem_toFinset.1 hb'
    exact (dyadOf_mono h (hx.trans e.symm)).trans hz
  have whole : ⋃ b' ∈ fin.toFinset, dyad M b' = dyad N b :=
    Set.Subset.antisymm (Set.iUnion₂_subset inside)
      fun x hx => Set.mem_biUnion (fin.mem_toFinset.2 (Set.mem_image_of_mem _ hx)) rfl
  refine ⟨fin.toFinset, inside, fun f => ?_⟩
  refine (congrArg (fun s => ∫⁻ x in s, f x) whole).symm.trans ?_
  refine lintegral_biUnion_finset ?_ (fun b' _ => G9bCond.measurableSet_dyad _ _) f
  intro c _ c' _ ne
  exact Set.disjoint_left.2 fun x hx hx' => ne (hx.symm.trans hx')

/-- The state after `k` further indices, from index `j` on. -/
private noncomputable def R (A : Trials) (H : ℕ) (lam : ℂ) : ℕ → ℕ → TrialState → TrialState
  | 0, _, st => st
  | k + 1, j, st => R A H lam k (j + 1) (A.step H j st lam)

private theorem run_eq (A : Trials) (H : ℕ) (lam : ℂ) (m : ℕ) : ∀ (j : ℕ) (st : TrialState),
    (List.range m).foldl (fun s k => A.step H (j + k) s lam) st = R A H lam m j st := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro j st
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    have e : (fun s k => A.step H (j + Nat.succ k) s lam) = fun s k => A.step H (j + 1 + k) s lam := by
      funext s k
      rw [show j + Nat.succ k = j + 1 + k by omega]
    rw [e, ih, Nat.add_zero]
    rfl

/-- The weight of a state. -/
private noncomputable def V (c : ℝ) (st : TrialState) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (c * st.trials - st.succ))

private theorem main {A : Trials} {H : ℕ} {p c : ℝ} (fair : A.Fair H p) (hH : 1 ≤ H) (hp : 0 < p)
    (hc : Real.exp c * (1 - p * (1 - Real.exp (-1))) = 1) (k : ℕ) : ∀ (j : ℕ) (st : TrialState) (b : Z2),
    ∫⁻ lam in dyad (A.level (max j st.free)) b, V c (R A H lam k j st)
      ≤ V c st * volume (dyad (A.level (max j st.free)) b) := by
  classical
  induction k with
  | zero =>
    intro j st b
    exact (setLIntegral_const _ _).le
  | succ k ih =>
    intro j st b
    by_cases free : st.free ≤ j
    swap
    · have idle : ∀ lam, A.step H j st lam = st := fun lam => by
        rw [Trials.step, if_neg fun h => free h.1]
      have e : max j st.free = max (j + 1) st.free := by omega
      simp only [R, idle]
      rw [e]
      exact ih (j + 1) st b
    rw [max_eq_left free]
    by_cases had : A.admit j b
    swap
    · have e : max (j + 1) st.free = j + 1 := by omega
      obtain ⟨S, inside, sum⟩ := split (fair.mono (Nat.le_succ j)) b
      have one := sum fun _ => 1
      simp only [setLIntegral_const, one_mul] at one
      rw [sum, one, Finset.mul_sum]
      refine Finset.sum_le_sum fun b' hb' => ?_
      have h := ih (j + 1) st b'
      rw [e] at h
      refine le_trans (le_of_eq ?_) h
      refine setLIntegral_congr_fun (G9bCond.measurableSet_dyad _ _) fun lam hlam => ?_
      have own : dyadOf (A.level j) lam = b := inside b' hb' hlam
      have idle : A.step H j st lam = st := by
        rw [Trials.step, if_neg fun h => had (own ▸ h.2)]
      simp only [R, idle]
    · set W := A.win j b (decide (st.succ % 2 = 0)) with hW
      set D := dyad (A.level j) b with hD
      have dec : ∀ lam z, dyadOf (A.level (j + H)) lam = dyadOf (A.level (j + H)) z → (lam ∈ W ↔ z ∈ W) :=
        fair.decided j b _
      have meas : MeasurableSet W := by
        have m : Measurable (dyadOf (A.level (j + H))) := by
          refine measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
          · exact Int.measurable_floor.comp (Complex.measurable_re.const_mul _)
          · exact Int.measurable_floor.comp (Complex.measurable_im.const_mul _)
        have e : W = dyadOf (A.level (j + H)) ⁻¹' (dyadOf (A.level (j + H)) '' W) := by
          refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
          rintro x ⟨z, hz, same⟩
          exact (dec z x same).1 hz
        rw [e]
        exact m (Set.to_countable _).measurableSet
      set G : ℂ → ℝ≥0∞ := fun lam =>
        V c st * ENNReal.ofReal (Real.exp c) * (if lam ∈ W then ENNReal.ofReal (Real.exp (-1)) else 1) with hG
      obtain ⟨S, inside, sum⟩ := split (fair.mono (Nat.le_add_right j H)) b
      have step : ∫⁻ lam in D, V c (R A H lam (k + 1) j st) ≤ ∫⁻ lam in D, G lam := by
        rw [hD, sum, sum]
        refine Finset.sum_le_sum fun b' hb' => ?_
        set w : ℕ := if ∃ z ∈ dyad (A.level (j + H)) b', z ∈ W then 1 else 0 with hw
        set st' : TrialState := ⟨j + H, st.trials + 1, st.succ + w⟩ with hst'
        have const : ∀ lam ∈ dyad (A.level (j + H)) b',
            (lam ∈ W ↔ ∃ z ∈ dyad (A.level (j + H)) b', z ∈ W) := by
          intro lam hlam
          refine ⟨fun h => ⟨lam, hlam, h⟩, ?_⟩
          rintro ⟨z, hz, h⟩
          exact (dec z lam (hz.trans hlam.symm)).1 h
        have new : ∀ lam ∈ dyad (A.level (j + H)) b', A.step H j st lam = st' := by
          intro lam hlam
          have own : dyadOf (A.level j) lam = b := inside b' hb' hlam
          rw [Trials.step, own, if_pos ⟨free, had⟩, ← hW, hst', hw]
          simp only [const lam hlam]
        have value : ∀ lam ∈ dyad (A.level (j + H)) b', G lam = V c st' := by
          intro lam hlam
          have pos : (0 : ℝ) ≤ Real.exp c := (Real.exp_pos _).le
          simp only [hG, V, hst', hw, const lam hlam]
          split_ifs
          · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
              ← Real.exp_add]
            congr 2
            push_cast
            ring
          · rw [mul_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2
            push_cast
            ring
        have e : max (j + 1) st'.free = j + H := by
          show max (j + 1) (j + H) = j + H
          omega
        have h := ih (j + 1) st' b'
        rw [e] at h
        rw [setLIntegral_congr_fun (G9bCond.measurableSet_dyad _ _)
            (show Set.EqOn (fun lam => V c (R A H lam (k + 1) j st)) (fun lam => V c (R A H lam k (j + 1) st'))
              (dyad (A.level (j + H)) b') from fun lam hlam => by simp only [R, new lam hlam]),
          setLIntegral_congr_fun (G9bCond.measurableSet_dyad _ _)
            (show Set.EqOn G (fun _ => V c st') (dyad (A.level (j + H)) b') from value), setLIntegral_const]
        exact h
      refine step.trans ?_
      have sub : W ⊆ D := fair.sub j b _
      have hi : ∫⁻ lam in D ∩ W, G lam
          = V c st * ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-1)) * volume W := by
        rw [Set.inter_eq_self_of_subset_right sub, setLIntegral_congr_fun meas
          (show Set.EqOn G (fun _ => V c st * ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-1))) W
            from fun lam h => by simp only [hG, if_pos h]), setLIntegral_const]
      have lo : ∫⁻ lam in D \ W, G lam = V c st * ENNReal.ofReal (Real.exp c) * (volume D - volume W) := by
        have md : MeasurableSet D := G9bCond.measurableSet_dyad _ _
        have fin : volume W ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [hD, G9bCond.volume_dyad]; exact ENNReal.ofReal_ne_top) (measure_mono sub)
        rw [setLIntegral_congr_fun (md.diff meas)
          (show Set.EqOn G (fun _ => V c st * ENNReal.ofReal (Real.exp c)) (D \ W)
            from fun lam h => by simp only [hG, if_neg h.2, mul_one]), setLIntegral_const,
          measure_sdiff sub meas.nullMeasurableSet fin]
      rw [← lintegral_inter_add_sdiff G D meas, hi, lo, mul_assoc (V c st * ENNReal.ofReal (Real.exp c)),
        ← mul_add, mul_assoc]
      refine mul_le_mul_right ?_ _
      have large := fair.large j b (decide (st.succ % 2 = 0)) had
      rw [← hW, ← hD] at large
      have le := measure_mono (μ := volume) sub
      have vD : volume D = ENNReal.ofReal ((1 / 2 ^ A.level j) ^ 2) := G9bCond.volume_dyad _ _
      set v : ℝ := (1 / 2 ^ A.level j) ^ 2 with hv
      have v0 : 0 ≤ v := by positivity
      have finW : volume W ≠ ⊤ := ne_top_of_le_ne_top (by rw [vD]; exact ENNReal.ofReal_ne_top) le
      set w := (volume W).toReal with hw
      have vW : volume W = ENNReal.ofReal w := (ENNReal.ofReal_toReal finW).symm
      have w0 : 0 ≤ w := ENNReal.toReal_nonneg
      rw [vD, vW, ← ENNReal.ofReal_mul hp.le, ENNReal.ofReal_le_ofReal_iff w0] at large
      rw [vD, vW, ENNReal.ofReal_le_ofReal_iff v0] at le
      rw [vD, vW, ← ENNReal.ofReal_sub _ w0, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le w0) (sub_nonneg.2 le),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have he : Real.exp (-1) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        norm_num
      have h1 : Real.exp (-1) * w + (v - w) ≤ v * (1 - p * (1 - Real.exp (-1))) := by
        have := mul_le_mul_of_nonneg_right large (sub_nonneg.2 he)
        linarith
      refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos c).le).trans (le_of_eq ?_)
      rw [mul_left_comm, hc, mul_one]

end G9dExp

open G9dExp in
theorem successExp_holds : successExp := by
  intro A H j0 m p hH hp hp1 fair
  set c := -Real.log (1 - p * (1 - Real.exp (-1))) with hcdef
  have hc : Real.exp c * (1 - p * (1 - Real.exp (-1))) = 1 := by
    have he0 := Real.exp_pos (-1)
    have he1 : Real.exp (-1) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      norm_num
    have le : p * (1 - Real.exp (-1)) ≤ 1 - Real.exp (-1) := mul_le_of_le_one_left (by linarith) hp1
    have pos : 0 < 1 - p * (1 - Real.exp (-1)) := by linarith
    rw [hcdef, Real.exp_neg, Real.exp_log pos, inv_mul_cancel₀ pos.ne']
  have e : usq = dyad 0 0 := by
    ext lam
    rw [G9bCond.mem_dyad]
    simp [usq, and_assoc]
  have run : ∀ lam, A.run H j0 m lam = R A H lam m j0 ⟨j0, 0, 0⟩ := fun lam => run_eq A H lam m j0 _
  simp only [run]
  change ∫⁻ lam in usq, V c (R A H lam m j0 ⟨j0, 0, 0⟩) ≤ 1
  obtain ⟨S, _, sum⟩ := split (Nat.zero_le (A.level j0)) 0
  have one := sum fun _ => 1
  simp only [setLIntegral_const, one_mul] at one
  have total : volume (dyad 0 0) = 1 := by
    rw [G9bCond.volume_dyad]
    simp
  rw [e, sum, ← total, one]
  refine Finset.sum_le_sum fun b _ => ?_
  have h := main fair hH hp hc m j0 ⟨j0, 0, 0⟩ b
  have start : V c ⟨j0, 0, 0⟩ = 1 := by simp [V]
  rwa [max_self, start, one_mul] at h

end FinalRotors

#print axioms FinalRotors.successExp_holds
