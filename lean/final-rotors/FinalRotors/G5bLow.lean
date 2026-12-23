/-
The heat average of the gradient at time `|p|²` is bounded.

The text bounds the mean square of `G` and sums the squares of the multipliers, through orthogonality of the
characters of the torus. Here the kernel is bounded directly instead. The mean square bound for `G` gives a
bound for the sum of `|G|` over every square block of side about `|p|`, since the periods `p Z[i]` come within
`|p|` of every point. The kernel at time `|p|²` is at most `|p|⁻²` times a product of exponentials at scale
`|p|`, so its largest values on those blocks add up to at most a constant times `|p|⁻²`.
-/
import FinalRotors.G5b

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace G5bLow

/-! ### The one-dimensional kernel -/

private noncomputable def term (s : ℝ) (n : ℤ) (m : ℕ) : ℝ :=
  s ^ (2 * m + n.natAbs) / (m.factorial * (m + n.natAbs).factorial)

private theorem heat1_eq (s : ℝ) (n : ℤ) : heat1 s n = Real.exp (-2 * s) * ∑' m, term s n m := rfl

private theorem heat1_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℤ) : 0 ≤ heat1 s n := by
  rw [heat1_eq]
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun m => ?_)
  unfold term
  positivity

set_option maxHeartbeats 2000000 in
/-- The exponential moment, for finitely many points. -/
private theorem tilted {s : ℝ} (hs : 0 ≤ s) (l : ℝ) (S : Finset ℤ) :
    ∑ n ∈ S, heat1 s n * Real.exp (l * n) ≤ Real.exp (s * (Real.exp l + Real.exp (-l) - 2)) := by
  set a : ℝ := s * Real.exp l with ha
  set b : ℝ := s * Real.exp (-l) with hb
  have a0 : 0 ≤ a := mul_nonneg hs (Real.exp_pos _).le
  have b0 : 0 ≤ b := mul_nonneg hs (Real.exp_pos _).le
  have pois : ∀ c : ℝ, HasSum (fun k : ℕ => c ^ k / k.factorial) (Real.exp c) := by
    intro c
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp c
  set f : ℕ × ℕ → ℝ := fun p => a ^ p.1 / p.1.factorial * (b ^ p.2 / p.2.factorial) with hf
  have f0 : ∀ p, 0 ≤ f p := fun p => by
    simp only [hf]
    positivity
  have fs : Summable f :=
    Summable.mul_of_nonneg (pois a).summable (pois b).summable (fun k => by positivity) (fun k => by positivity)
  have fsum : HasSum f (Real.exp a * Real.exp b) := (pois a).mul (pois b) fs
  set φ : ↥S × ℕ → ℕ × ℕ := fun q => (q.2 + (q.1 : ℤ).toNat, q.2 + (-(q.1 : ℤ)).toNat) with hφ
  have inj : Function.Injective φ := by
    rintro ⟨⟨n, hn⟩, m⟩ ⟨⟨n', hn'⟩, m'⟩ h
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : n = n' := by omega
    have e2 : m = m' := by omega
    subst e1 e2
    rfl
  have key : ∀ (n : ℤ) (m : ℕ),
      f (m + n.toNat, m + (-n).toNat) = term s n m * Real.exp (l * n) := by
    intro n m
    have e : (m + n.toNat) + (m + (-n).toNat) = 2 * m + n.natAbs := by omega
    have d : ((m + n.toNat : ℕ) : ℝ) - ((m + (-n).toNat : ℕ) : ℝ) = (n : ℝ) := by
      have : ((m + n.toNat : ℕ) : ℤ) - ((m + (-n).toNat : ℕ) : ℤ) = n := by omega
      exact_mod_cast this
    have fac : ((m + n.toNat).factorial : ℝ) * ((m + (-n).toNat).factorial : ℝ)
        = (m.factorial : ℝ) * ((m + n.natAbs).factorial : ℝ) := by
      rcases le_total 0 n with h | h
      · have h1 : n.toNat = n.natAbs := by omega
        have h2 : (-n).toNat = 0 := by omega
        rw [h1, h2, add_zero, mul_comm]
      · have h1 : n.toNat = 0 := by omega
        have h2 : (-n).toNat = n.natAbs := by omega
        rw [h1, h2, add_zero]
    have ex : Real.exp l ^ (m + n.toNat) * Real.exp (-l) ^ (m + (-n).toNat) = Real.exp (l * n) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      rw [← d]
      ring
    simp only [hf, term, ha, hb, mul_pow]
    rw [div_mul_div_comm, fac, ← e, pow_add s, ← ex]
    ring
  have ts : ∀ n : ℤ, Summable (term s n) := by
    intro n
    refine Summable.of_nonneg_of_le (fun m => by unfold term; positivity) (fun m => ?_)
      ((Real.summable_pow_div_factorial (s ^ 2)).mul_left (s ^ n.natAbs))
    unfold term
    rw [pow_add, pow_mul, mul_comm ((s ^ 2) ^ m), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs _)
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
    exact_mod_cast Nat.factorial_pos _
  have gs : Summable (f ∘ φ) := fs.comp_injective inj
  have le : ∑' q, (f ∘ φ) q ≤ ∑' p, f p :=
    Summable.tsum_le_tsum_of_inj φ inj (fun p _ => f0 p) (fun _ => le_rfl) gs fs
  have split : ∑' q, (f ∘ φ) q = ∑ n ∈ S, ∑' m, term s n m * Real.exp (l * n) := by
    rw [gs.tsum_prod, ← Finset.tsum_subtype S fun n => ∑' m, term s n m * Real.exp (l * n)]
    exact tsum_congr fun n => tsum_congr fun m => key n m
  calc ∑ n ∈ S, heat1 s n * Real.exp (l * n)
      = Real.exp (-2 * s) * ∑ n ∈ S, ∑' m, term s n m * Real.exp (l * n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [heat1_eq, (ts n).tsum_mul_right, mul_assoc]
    _ ≤ Real.exp (-2 * s) * (Real.exp a * Real.exp b) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← split, ← fsum.tsum_eq]
        exact le
    _ = Real.exp (s * (Real.exp l + Real.exp (-l) - 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [ha, hb]
        ring

private theorem summable_heat1 {s : ℝ} (hs : 0 ≤ s) : Summable (heat1 s) := by
  refine summable_of_sum_le (c := 1) (fun n => heat1_nonneg hs n) fun S => ?_
  have h := tilted hs 0 S
  simpa [show (1 : ℝ) + 1 - 2 = 0 by norm_num] using h

private theorem tsum_heat1 (hk : heatKernelFacts) {s : ℝ} (hs : 0 ≤ s) : ∑' n, heat1 s n = 1 := by
  have h1 := summable_heat1 hs
  have nn : (0 : ℤ → ℝ) ≤ heat1 s := fun n => heat1_nonneg hs n
  have pr := h1.mul_of_nonneg h1 nn nn
  have both := h1.hasSum.mul h1.hasSum pr
  have h2 : HasSum (heat s) ((∑' n, heat1 s n) * ∑' n, heat1 s n) :=
    ((finTwoArrowEquiv ℤ).hasSum_iff (f := fun q : ℤ × ℤ => heat1 s q.1 * heat1 s q.2)).2 both
  have e := h2.unique (hk.2.2.1 s hs).2
  have m0 : 0 ≤ ∑' n, heat1 s n := tsum_nonneg nn
  nlinarith

/-- The largest value is at most the sum of the first differences. -/
private theorem heat1_sup (hk : heatKernelFacts) (hd : heatDiff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ n : ℤ, heat1 s n ≤ C / Real.sqrt s := by
  obtain ⟨C, hC⟩ := hd
  refine ⟨max C 0, le_max_right _ _, fun s hs n => ?_⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg s))
  obtain ⟨sm, le⟩ := (hC s hs 0).1
  have nn : ∀ m, 0 ≤ heat1 s m := heat1_nonneg hs.le
  have fin : ∀ (M : ℕ) (F : Finset ℤ), (heat1 s n - heat1 s (n + M)) * ∑ m ∈ F, heat1 s m
      ≤ C / Real.sqrt s := by
    intro M F
    set pt : ℕ × ℤ → Z2 := fun q => ![n + q.1, q.2] with hpt
    have inj : Function.Injective pt := by
      rintro ⟨k, m⟩ ⟨k', m'⟩ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [hpt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [Prod.mk.injEq]
      exact ⟨by omega, h1⟩
    have val : ∀ q : ℕ × ℤ, |heat s (pt q + unitStep 0) - heat s (pt q)|
        = |heat1 s (n + (q.1 + 1 : ℕ)) - heat1 s (n + q.1)| * heat1 s q.2 := by
      intro q
      have e0 : (pt q + unitStep 0) 0 = n + (q.1 + 1 : ℕ) := by
        simp [hpt, unitStep, add_assoc]
      have e1 : (pt q + unitStep 0) 1 = q.2 := by
        simp [hpt, unitStep]
      have f0 : pt q 0 = n + q.1 := by simp [hpt]
      have f1 : pt q 1 = q.2 := by simp [hpt]
      unfold heat
      rw [e0, e1, f0, f1, ← sub_mul, abs_mul, abs_of_nonneg (nn q.2)]
    have tele : heat1 s n - heat1 s (n + M)
        ≤ ∑ k ∈ Finset.range M, |heat1 s (n + (k + 1 : ℕ)) - heat1 s (n + k)| := by
      have h := Finset.sum_range_sub' (fun k : ℕ => heat1 s (n + k)) M
      simp only [Nat.cast_zero, add_zero] at h
      rw [← h]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_sub_comm]
      exact le_abs_self _
    calc (heat1 s n - heat1 s (n + M)) * ∑ m ∈ F, heat1 s m
        ≤ (∑ k ∈ Finset.range M, |heat1 s (n + (k + 1 : ℕ)) - heat1 s (n + k)|) * ∑ m ∈ F, heat1 s m :=
          mul_le_mul_of_nonneg_right tele (Finset.sum_nonneg fun m _ => nn m)
      _ = ∑ q ∈ Finset.range M ×ˢ F, |heat s (pt q + unitStep 0) - heat s (pt q)| := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => (val (k, m)).symm
      _ = ∑ x ∈ (Finset.range M ×ˢ F).image pt, |heat s (x + unitStep 0) - heat s x| := by
          rw [Finset.sum_image fun a _ b _ h => inj h]
      _ ≤ ∑' x, |heat s (x + unitStep 0) - heat s x| := sm.sum_le_tsum _ fun _ _ => abs_nonneg _
      _ ≤ C / Real.sqrt s := le
  have mass : ∀ M : ℕ, heat1 s n - heat1 s (n + M) ≤ C / Real.sqrt s := by
    intro M
    have h := ((summable_heat1 hs.le).hasSum.mul_left (heat1 s n - heat1 s (n + M)))
    rw [tsum_heat1 hk hs.le, mul_one] at h
    refine hasSum_le_of_sum_le h fun F => ?_
    rw [← Finset.mul_sum]
    exact fin M F
  have lim : Filter.Tendsto (fun M : ℕ => heat1 s n - heat1 s (n + M)) Filter.atTop
      (nhds (heat1 s n - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have inj : Function.Injective fun M : ℕ => n + (M : ℤ) := fun a b h => by
      simpa using h
    exact ((summable_heat1 hs.le).comp_injective inj).tendsto_atTop_zero
  rw [sub_zero] at lim
  exact le_of_tendsto' lim mass

/-! ### The kernel in the plane -/

private def size (y : Z2) : ℝ := |(y 0 : ℝ)| + |(y 1 : ℝ)|

private theorem tilted_abs {s l : ℝ} (hs : 0 ≤ s) (S : Finset ℤ) :
    ∑ n ∈ S, heat1 s n * Real.exp (l * |(n : ℝ)|)
      ≤ 2 * Real.exp (s * (Real.exp l + Real.exp (-l) - 2)) := by
  have h1 := tilted hs l S
  have h2 := tilted hs (-l) S
  rw [neg_neg, add_comm (Real.exp (-l))] at h2
  have le : ∀ n : ℤ, heat1 s n * Real.exp (l * |(n : ℝ)|)
      ≤ heat1 s n * Real.exp (l * n) + heat1 s n * Real.exp (-l * n) := by
    intro n
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (heat1_nonneg hs n)
    rcases abs_cases (n : ℝ) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [e, show l * -(n : ℝ) = -l * n by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun n _ => le n).trans ?_
  rw [Finset.sum_add_distrib, two_mul]
  exact add_le_add h1 h2

private theorem tilted_plane {s l : ℝ} (hs : 0 ≤ s) (S : Finset Z2) :
    ∑ y ∈ S, heat s y * Real.exp (l * size y)
      ≤ (2 * Real.exp (s * (Real.exp l + Real.exp (-l) - 2))) ^ 2 := by
  set f : ℤ → ℝ := fun n => heat1 s n * Real.exp (l * |(n : ℝ)|) with hf
  have f0 : ∀ n, 0 ≤ f n := fun n => mul_nonneg (heat1_nonneg hs n) (Real.exp_pos _).le
  have val : ∀ y : Z2, heat s y * Real.exp (l * size y) = ∏ i, f (y i) := by
    intro y
    rw [Fin.prod_univ_two]
    simp only [heat, size, hf, mul_add, Real.exp_add]
    ring
  have sub : S ⊆ Fintype.piFinset fun i => S.image fun y => y i := by
    intro y hy
    rw [Fintype.mem_piFinset]
    exact fun i => Finset.mem_image_of_mem _ hy
  rw [Finset.sum_congr rfl fun y _ => val y]
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun y _ _ => Finset.prod_nonneg fun i _ => f0 _).trans ?_
  rw [← Finset.prod_univ_sum (fun i => S.image fun y => y i) fun _ n => f n, Fin.prod_univ_two, sq]
  exact mul_le_mul (tilted_abs hs _) (tilted_abs hs _) (Finset.sum_nonneg fun n _ => f0 n) (by positivity)

/-- The kernel at time `T ≥ 1` is at most `K/T` times exponentials at scale `√T`. -/
private theorem decay (hk : heatKernelFacts) (hd : heatDiff) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 1 ≤ T → ∀ z : Z2,
      heat T z ≤ K / T * Real.exp (-(size z / (4 * Real.sqrt T))) := by
  obtain ⟨C, C0, hC⟩ := heat1_sup hk hd
  refine ⟨16 * Real.exp 1 * C ^ 2, by positivity, fun T hT z => ?_⟩
  set s : ℝ := T / 2 with hs
  have s0 : 0 < s := by rw [hs]; linarith
  have r0 : 0 < Real.sqrt s := Real.sqrt_pos.2 s0
  have rr : Real.sqrt s ^ 2 = s := Real.sq_sqrt s0.le
  set l : ℝ := 1 / (2 * Real.sqrt s) with hl
  have l0 : 0 ≤ l := by rw [hl]; positivity
  have l1 : l ≤ 1 := by
    have h : (1 : ℝ) / 2 ≤ Real.sqrt s := by
      rw [Real.le_sqrt (by norm_num) s0.le, hs]
      nlinarith
    rw [hl, div_le_one (by positivity)]
    linarith
  set E : ℝ := Real.exp (s * (Real.exp l + Real.exp (-l) - 2)) with hE
  have E1 : E ^ 2 ≤ Real.exp 1 := by
    have a := Real.abs_exp_sub_one_sub_id_le (x := l) (by rwa [abs_of_nonneg l0])
    have b := Real.abs_exp_sub_one_sub_id_le (x := -l) (by rwa [abs_neg, abs_of_nonneg l0])
    have c : Real.exp l + Real.exp (-l) - 2 ≤ 2 * l ^ 2 := by
      have a' := (abs_le.1 a).2
      have b' := (abs_le.1 b).2
      nlinarith
    have d : s * l ^ 2 = 1 / 4 := by
      rw [hl, div_pow, mul_pow, rr]
      field_simp
      ring
    rw [hE, sq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left c s0.le
    nlinarith
  set M : ℝ := (C / Real.sqrt s) ^ 2 with hM
  have Mv : M = 2 * C ^ 2 / T := by
    rw [hM, div_pow, rr, hs]
    field_simp
  have sup : ∀ y : Z2, heat s y ≤ M := by
    intro y
    rw [hM, sq]
    exact mul_le_mul (hC s s0 _) (hC s s0 _) (heat1_nonneg s0.le _) (by positivity)
  have nn : ∀ y : Z2, 0 ≤ heat s y := fun y => mul_nonneg (heat1_nonneg s0.le _) (heat1_nonneg s0.le _)
  have semi := hk.2.2.2 s s s0.le s0.le z
  have two : s + s = T := by rw [hs]; ring
  rw [two] at semi
  have main : heat T z ≤ M * (2 * (2 * E) ^ 2) * Real.exp (-(l * size z / 2)) := by
    refine hasSum_le_of_sum_le semi fun S => ?_
    have each : ∀ y : Z2, heat s y * heat s (z - y)
        ≤ M * Real.exp (-(l * size z / 2))
          * (heat s y * Real.exp (l * size y) + heat s (z - y) * Real.exp (l * size (z - y))) := by
      intro y
      have tri : size z ≤ size y + size (z - y) := by
        have h : ∀ i, |(z i : ℝ)| ≤ |(y i : ℝ)| + |((z - y) i : ℝ)| := by
          intro i
          have e : (z i : ℝ) = (y i : ℝ) + ((z - y) i : ℝ) := by
            simp
          rw [e]
          exact abs_add_le _ _
        have h0 := h 0
        have h1 := h 1
        unfold size
        linarith
      have one : ∀ a b : Z2, size z / 2 ≤ size a →
          heat s a * heat s b ≤ M * Real.exp (-(l * size z / 2)) * (heat s a * Real.exp (l * size a)) := by
        intro a b h
        have ge : 1 ≤ Real.exp (-(l * size z / 2)) * Real.exp (l * size a) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have := mul_le_mul_of_nonneg_left h l0
          linarith
        calc heat s a * heat s b ≤ heat s a * M * 1 := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (sup b) (nn a)
          _ ≤ heat s a * M * (Real.exp (-(l * size z / 2)) * Real.exp (l * size a)) :=
              mul_le_mul_of_nonneg_left ge (mul_nonneg (nn a) (sq_nonneg _))
          _ = _ := by ring
      have c0 : 0 ≤ M * Real.exp (-(l * size z / 2)) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      rw [mul_add]
      rcases le_total (size z / 2) (size y) with h | h
      · exact (one y (z - y) h).trans
          (le_add_of_nonneg_right (mul_nonneg c0 (mul_nonneg (nn _) (Real.exp_pos _).le)))
      · rw [mul_comm (heat s y)]
        exact (one (z - y) y (by linarith)).trans
          (le_add_of_nonneg_left (mul_nonneg c0 (mul_nonneg (nn _) (Real.exp_pos _).le)))
    have second : ∑ y ∈ S, heat s (z - y) * Real.exp (l * size (z - y)) ≤ (2 * E) ^ 2 := by
      have h := tilted_plane (l := l) s0.le (S.image fun y => z - y)
      rwa [Finset.sum_image fun a _ b _ h => sub_right_injective h] at h
    refine (Finset.sum_le_sum fun y _ => each y).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add (tilted_plane s0.le S) second)
      (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).trans (le_of_eq ?_)
    rw [← hE]
    ring
  have ex : Real.exp (-(l * size z / 2)) ≤ Real.exp (-(size z / (4 * Real.sqrt T))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have sz : 0 ≤ size z := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have le : Real.sqrt s ≤ Real.sqrt T := Real.sqrt_le_sqrt (by rw [hs]; linarith)
    have e : l * size z / 2 = size z / (4 * Real.sqrt s) := by
      rw [hl]
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_left sz (by positivity) (by linarith)
  refine main.trans (mul_le_mul ?_ ex (Real.exp_pos _).le (div_nonneg (by positivity) (by linarith)))
  rw [Mv]
  have T0 : 0 < T := by linarith
  have e : 2 * C ^ 2 / T * (2 * (2 * E) ^ 2) = 16 * C ^ 2 * E ^ 2 / T := by ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ T0.le
  have := mul_le_mul_of_nonneg_left E1 (show (0 : ℝ) ≤ 16 * C ^ 2 by positivity)
  linarith

/-! ### The mean square of the gradient on a square of periods -/

/-- A square block of side `n` with lower left corner `a`. -/
private noncomputable def block (a : Z2) (n : ℕ) : Finset Z2 := Fintype.piFinset fun i => Finset.Ico (a i) (a i + n)

private theorem mem_block {a x : Z2} {n : ℕ} : x ∈ block a n ↔ ∀ i, a i ≤ x i ∧ x i < a i + n := by
  simp [block, Fintype.mem_piFinset]

private theorem sum_block_add (a v : Z2) (n : ℕ) (f : Z2 → ℝ) :
    ∑ x ∈ block (a + v) n, f x = ∑ x ∈ block a n, f (x + v) := by
  refine Finset.sum_bij' (fun x _ => x - v) (fun x _ => x + v) ?_ ?_ (fun x _ => sub_add_cancel x v)
    (fun x _ => add_sub_cancel_right x v) (fun x _ => by rw [sub_add_cancel])
  · intro x hx
    rw [mem_block] at hx ⊢
    intro i
    have := hx i
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    omega
  · intro x hx
    rw [mem_block] at hx ⊢
    intro i
    have := hx i
    simp only [Pi.add_apply] at this ⊢
    omega

/-- Shifting a function with periods `n Z²` does not change its sum over the square of side `n`. -/
private theorem sum_shift {n : ℕ} (hn : 0 < n) (f : Z2 → ℝ) (per : ∀ x k : Z2, f (x + (n : ℤ) • k) = f x)
    (v : Z2) : ∑ x ∈ block 0 n, f (x + v) = ∑ x ∈ block 0 n, f x := by
  have n0 : (0 : ℤ) < n := by exact_mod_cast hn
  set red : Z2 → Z2 := fun x i => x i % (n : ℤ) with hred
  have mem : ∀ x, red x ∈ block 0 n := by
    intro x
    rw [mem_block]
    intro i
    simp only [hred, Pi.zero_apply, zero_add]
    exact ⟨Int.emod_nonneg _ n0.ne', Int.emod_lt_of_pos _ n0⟩
  have small : ∀ x ∈ block 0 n, red x = x := by
    intro x hx
    rw [mem_block] at hx
    funext i
    have := hx i
    simp only [Pi.zero_apply, zero_add] at this
    exact Int.emod_eq_of_lt this.1 this.2
  have back : ∀ x w : Z2, red (red (x + w) - w) = red x := by
    intro x w
    funext i
    simp only [hred, Pi.sub_apply, Pi.add_apply]
    rw [Int.emod_sub_emod, add_sub_cancel_right]
  have val : ∀ y, f (red y) = f y := by
    intro y
    have e : y = red y + (n : ℤ) • fun i => y i / (n : ℤ) := by
      funext i
      simp only [hred, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (Int.emod_add_mul_ediv (y i) n).symm
    conv_rhs => rw [e, per]
  refine Finset.sum_bij' (fun x _ => red (x + v)) (fun x _ => red (x - v)) (fun x _ => mem _)
    (fun x _ => mem _) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => (val _).symm)
  · rw [back, small x hx]
  · have h := back x (-v)
    rw [← sub_eq_add_neg, sub_neg_eq_add] at h
    rw [h, small x hx]

/-! ### The data -/

private theorem per_square {p : Z2} {f : Z2 → ℝ} (per : ∀ x z, f (x + mulG p z) = f x) {n : ℕ}
    (hn : (n : ℤ) = p 0 ^ 2 + p 1 ^ 2) (x k : Z2) : f (x + (n : ℤ) • k) = f x := by
  have e : (n : ℤ) • k = mulG p (mulG ![p 0, -p 1] k) := by
    funext i
    fin_cases i <;> simp [mulG, hn] <;> ring
  rw [e, per]

private theorem energy {p : Z2} {γ θ : ℂ} {c0 : ℝ} {A : Fin 2 → Z2 → ℝ} {g : Z2 → ℝ}
    (d : HeatData p γ θ c0 A g) {n : ℕ} (n0 : 0 < n) (hn : (n : ℤ) = p 0 ^ 2 + p 1 ^ 2) (i : Fin 2) :
    ∑ x ∈ block 0 n, gradF g i x ^ 2 ≤ (n : ℝ) ^ 2 / 2 := by
  have pg : ∀ x k : Z2, g (x + (n : ℤ) • k) = g x := per_square d.perg hn
  have pA : ∀ (j : Fin 2) (x k : Z2), A j (x + (n : ℤ) • k) = A j x :=
    fun j => per_square (fun x z => d.perA j x z) hn
  have parts : ∀ j : Fin 2, ∑ x ∈ block 0 n, A j x * gradF g j x
      = ∑ x ∈ block 0 n, g x * (A j (x - unitStep j) - A j x) := by
    intro j
    have per : ∀ x k : Z2, A j (x + (n : ℤ) • k - unitStep j) * g (x + (n : ℤ) • k)
        = A j (x - unitStep j) * g x := by
      intro x k
      rw [add_sub_right_comm, pA, pg]
    have h := sum_shift n0 (fun x => A j (x - unitStep j) * g x) per (unitStep j)
    simp only [add_sub_cancel_right] at h
    unfold gradF
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have zero : ∑ j : Fin 2, ∑ x ∈ block 0 n, A j x * gradF g j x = 0 := by
    rw [Finset.sum_congr rfl fun j _ => parts j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.mul_sum]
    have h : ∑ j : Fin 2, (A j (x - unitStep j) - A j x) = -divg A x := by
      unfold divg
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => (neg_sub _ _).symm
    rw [h, d.sol, neg_zero, mul_zero]
  have card : (block 0 n).card = n ^ 2 := by
    rw [block, Fintype.card_piFinset, Fin.prod_univ_two]
    simp [sq]
  have le : ∑ j : Fin 2, ∑ x ∈ block 0 n, gradF g j x ^ 2
      ≤ ∑ j : Fin 2, ∑ x ∈ block 0 n, (-2 * (A j x * gradF g j x) + 1 / 4) := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => ?_
    have h := abs_le.1 (d.small j x)
    unfold xiF at h
    have h2 := sq_le_sq' h.1 h.2
    nlinarith [sq_nonneg (A j x)]
  have rhs : ∑ j : Fin 2, ∑ x ∈ block 0 n, (-2 * (A j x * gradF g j x) + 1 / 4) = (n : ℝ) ^ 2 / 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [zero, Finset.sum_const, Finset.sum_const, card, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  refine le_trans ?_ (le.trans rhs.le)
  exact Finset.single_le_sum (f := fun j => ∑ x ∈ block 0 n, gradF g j x ^ 2)
    (fun j _ => Finset.sum_nonneg fun x _ => sq_nonneg _) (Finset.mem_univ i)

/-- The periods come within `|p|` of every point. -/
private theorem near_period {p : Z2} (hp : p ≠ 0) (u : Z2) {L : ℕ} (hL : ‖toC p‖ ≤ L) :
    ∃ z : Z2, ∀ i, |u i - mulG p z i| ≤ L := by
  have pC : toC p ≠ 0 := by
    intro h
    refine hp ?_
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [toC, Complex.zero_re, Complex.zero_im, Int.cast_eq_zero] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  set w : ℂ := toC u / toC p with hw
  set z : Z2 := ![round w.re, round w.im] with hz
  refine ⟨z, fun i => ?_⟩
  have mul : toC (mulG p z) = toC p * toC z := by
    refine Complex.ext ?_ ?_ <;> simp [toC, mulG]
  have dist : ‖toC (u - mulG p z)‖ ≤ (L : ℝ) := by
    have e : toC (u - mulG p z) = toC p * (w - toC z) := by
      have s : toC (u - mulG p z) = toC u - toC (mulG p z) := by
        refine Complex.ext ?_ ?_ <;> simp [toC]
      rw [s, mul, hw, mul_sub, mul_div_cancel₀ _ pC]
    have one : ‖w - toC z‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have a := abs_sub_round w.re
      have b := abs_sub_round w.im
      have c : (w - toC z).re = w.re - round w.re := by simp [toC, hz]
      have d : (w - toC z).im = w.im - round w.im := by simp [toC, hz]
      rw [c, d]
      linarith
    rw [e, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) one).trans hL
  have coord : |((u - mulG p z) i : ℝ)| ≤ (L : ℝ) := by
    refine le_trans ?_ dist
    fin_cases i
    · exact Complex.abs_re_le_norm (toC (u - mulG p z))
    · exact Complex.abs_im_le_norm (toC (u - mulG p z))
  rw [Pi.sub_apply] at coord
  exact_mod_cast coord

/-- The sum of `|G|` over any block of side `L ≥ |p|` is at most `3 L²`. -/
private theorem block_bound {p : Z2} {γ θ : ℂ} {c0 : ℝ} {A : Fin 2 → Z2 → ℝ} {g : Z2 → ℝ}
    (d : HeatData p γ θ c0 A g) {n L : ℕ} (n0 : 0 < n) (hn : (n : ℤ) = p 0 ^ 2 + p 1 ^ 2)
    (hL : ‖toC p‖ ≤ L) (i : Fin 2) (a : Z2) :
    ∑ x ∈ block a L, |gradF g i x| ≤ 3 * (L : ℝ) ^ 2 := by
  set f : Z2 → ℝ := fun x => gradF g i x ^ 2 with hf
  have f0 : ∀ x, 0 ≤ f x := fun x => sq_nonneg _
  have pG : ∀ x z, gradF g i (x + mulG p z) = gradF g i x := by
    intro x z
    unfold gradF
    rw [add_right_comm, d.perg, d.perg]
  have pf : ∀ x z, f (x + mulG p z) = f x := fun x z => by simp only [hf, pG]
  have fn : ∀ x k : Z2, f (x + (n : ℤ) • k) = f x := per_square pf hn
  set c : Z2 := fun _ => -(L : ℤ) with hc
  have each : ∀ v : Z2, ∑ x ∈ block a L, f x ≤ ∑ x ∈ block c (3 * L), f (x + v) := by
    intro v
    obtain ⟨z, hz⟩ := near_period d.p0 (v - a) hL
    have move : ∑ x ∈ block a L, f x = ∑ x ∈ block (a + mulG p z) L, f x := by
      rw [sum_block_add]
      exact Finset.sum_congr rfl fun x _ => (pf x z).symm
    have sub : block (a + mulG p z) L ⊆ block (c + v) (3 * L) := by
      intro x hx
      rw [mem_block] at hx ⊢
      intro j
      have h1 := hx j
      have h2 := abs_le.1 (hz j)
      simp only [hc, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
      push_cast
      omega
    rw [move, ← sum_block_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub fun x _ _ => f0 x
  have card : ∀ (b : Z2) (m : ℕ), (block b m).card = m ^ 2 := by
    intro b m
    rw [block, Fintype.card_piFinset, Fin.prod_univ_two]
    simp [sq]
  have sum : (n : ℝ) ^ 2 * ∑ x ∈ block a L, f x ≤ 9 * (L : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 2) := by
    have h := Finset.sum_le_sum (s := block 0 n) fun v (_ : v ∈ block 0 n) => each v
    rw [Finset.sum_const, card, nsmul_eq_mul, Finset.sum_comm] at h
    have inner : ∀ x ∈ block c (3 * L), ∑ v ∈ block 0 n, f (x + v) = ∑ v ∈ block 0 n, f v := by
      intro x _
      simp only [add_comm x]
      exact sum_shift n0 f fn x
    rw [Finset.sum_congr rfl inner, Finset.sum_const, card, nsmul_eq_mul] at h
    push_cast at h
    refine h.trans ?_
    have e : (3 * (L : ℝ)) ^ 2 = 9 * (L : ℝ) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (energy d n0 hn i) (by positivity)
  have sq_le : ∑ x ∈ block a L, f x ≤ 9 * (L : ℝ) ^ 2 := by
    have n2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < n := by exact_mod_cast n0
      positivity
    refine le_of_mul_le_mul_left (sum.trans ?_) n2
    have : 0 ≤ (L : ℝ) ^ 2 * (n : ℝ) ^ 2 := by positivity
    nlinarith
  have cs := sq_sum_le_card_mul_sum_sq (s := block a L) (f := fun x => |gradF g i x|)
  simp only [sq_abs] at cs
  rw [card] at cs
  push_cast at cs
  have h9 : (∑ x ∈ block a L, |gradF g i x|) ^ 2 ≤ (3 * (L : ℝ) ^ 2) ^ 2 := by
    refine cs.trans ((mul_le_mul_of_nonneg_left sq_le (by positivity)).trans (le_of_eq (by ring)))
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun x _ => abs_nonneg _) (by positivity) two_ne_zero).1 h9

end G5bLow

open G5bLow in
theorem lowFreq_of (hk : heatKernelFacts) (hd : heatDiff) : lowFreq := by
  obtain ⟨K, K0, hK⟩ := decay hk hd
  set e : ℤ → ℝ := fun n => Real.exp (-(|(n : ℝ)| / 4)) with he
  have e0 : ∀ n, 0 ≤ e n := fun n => (Real.exp_pos _).le
  have es : Summable e := by
    have h : Summable fun m : ℕ => Real.exp ((m : ℝ) * (-(1 / 4))) :=
      Real.summable_exp_nat_mul_iff.2 (by norm_num)
    refine Summable.of_nat_of_neg ?_ ?_
    · refine h.congr fun m => ?_
      simp only [he, Int.cast_natCast, Nat.abs_cast]
      congr 1
      ring
    · refine h.congr fun m => ?_
      simp only [he, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      congr 1
      ring
  set E : ℝ := ∑' n, e n with hE
  have E0 : 0 ≤ E := tsum_nonneg e0
  refine ⟨12 * K * Real.exp (1 / 2) * E ^ 2, fun p γ θ c0 A g d i x => ?_⟩
  set n : ℕ := (p 0 ^ 2 + p 1 ^ 2).toNat with hn'
  have hsq : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
  have hn : (n : ℤ) = p 0 ^ 2 + p 1 ^ 2 := Int.toNat_of_nonneg hsq
  have npos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    refine lt_of_le_of_ne hsq fun h => d.p0 ?_
    have a := sq_nonneg (p 0)
    have b := sq_nonneg (p 1)
    have h0 : p 0 ^ 2 = 0 := by omega
    have h1 : p 1 ^ 2 = 0 := by omega
    funext j
    fin_cases j
    · exact pow_eq_zero_iff two_ne_zero |>.1 h0
    · exact pow_eq_zero_iff two_ne_zero |>.1 h1
  have n0 : 0 < n := by omega
  set T : ℝ := ‖toC p‖ ^ 2 with hT
  have Tn : T = n := by
    have h : (n : ℝ) = (p 0 : ℝ) ^ 2 + (p 1 : ℝ) ^ 2 := by exact_mod_cast hn
    rw [hT, ← Complex.normSq_eq_norm_sq, h, Complex.normSq_apply]
    simp only [toC]
    ring
  have T1 : 1 ≤ T := by
    rw [Tn]
    exact_mod_cast n0
  have T0 : 0 < T := by linarith
  have rT : Real.sqrt T = ‖toC p‖ := by rw [hT, Real.sqrt_sq (norm_nonneg _)]
  have r1 : 1 ≤ ‖toC p‖ := by
    rw [← rT, Real.le_sqrt (by norm_num) T0.le]
    simpa using T1
  set L : ℕ := ⌈‖toC p‖⌉₊ with hL
  have Lge : ‖toC p‖ ≤ L := Nat.le_ceil _
  have L2 : (L : ℝ) ≤ 2 * ‖toC p‖ := by
    have := Nat.ceil_lt_add_one (norm_nonneg (toC p))
    rw [← hL] at this
    linarith
  have L0 : 0 < L := Nat.ceil_pos.2 (by linarith)
  have LZ : (0 : ℤ) < L := by exact_mod_cast L0
  have L4 : (L : ℝ) ^ 2 ≤ 4 * T := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg L) L2 2
    rw [hT]
    nlinarith
  have nn : ∀ z : Z2, 0 ≤ heat T z := fun z => (hk.2.2.1 T T0.le).1 z
  -- the largest value of the kernel on the block `w`
  have big : ∀ (w z : Z2), (∀ j, z j / (L : ℤ) = w j) →
      heat T z ≤ K * Real.exp (1 / 2) / T * (e (w 0) * e (w 1)) := by
    intro w z hw
    refine (hK T T1 z).trans ?_
    have coord : ∀ j, |(w j : ℝ)| - 1 ≤ |(z j : ℝ)| / ‖toC p‖ := by
      intro j
      have h : (|w j| - 1) * (L : ℤ) ≤ |z j| := by
        have a := Int.ediv_mul_le (z j) LZ.ne'
        have b := Int.lt_ediv_add_one_mul_self (z j) LZ
        rw [hw j] at a b
        rcases le_or_gt 0 (w j) with h | h
        · rw [abs_of_nonneg h]
          have := le_abs_self (z j)
          nlinarith
        · rw [abs_of_neg h]
          have := neg_le_abs (z j)
          nlinarith
      have h' : (|(w j : ℝ)| - 1) * (L : ℝ) ≤ |(z j : ℝ)| := by exact_mod_cast h
      rw [le_div_iff₀ (by linarith)]
      rcases le_total (|(w j : ℝ)| - 1) 0 with s | s
      · exact (mul_nonpos_of_nonpos_of_nonneg s (norm_nonneg _)).trans (abs_nonneg _)
      · exact (mul_le_mul_of_nonneg_left Lge s).trans h'
    have ex : Real.exp (-(size z / (4 * Real.sqrt T))) ≤ Real.exp (1 / 2) * (e (w 0) * e (w 1)) := by
      simp only [he]
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h0 := coord 0
      have h1 := coord 1
      have q : size z / (4 * Real.sqrt T)
          = (|(z 0 : ℝ)| / ‖toC p‖ + |(z 1 : ℝ)| / ‖toC p‖) / 4 := by
        rw [rT, size]
        field_simp
      rw [q]
      linarith
    have KT : 0 ≤ K / T := div_nonneg K0 T0.le
    refine (mul_le_mul_of_nonneg_left ex KT).trans (le_of_eq ?_)
    ring
  have bound : ∀ S : Finset Z2, ∑ z ∈ S, ‖heat T z * gradF g i (x - z)‖
      ≤ 12 * K * Real.exp (1 / 2) * E ^ 2 := by
    intro S
    have norm : ∀ z, ‖heat T z * gradF g i (x - z)‖ = heat T z * |gradF g i (x - z)| := by
      intro z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nn z)]
    set blk : Z2 → Z2 := fun z j => z j / (L : ℤ) with hblk
    set W := S.image blk with hW
    have one : ∀ w ∈ W, ∑ z ∈ S.filter (fun z => blk z = w), heat T z * |gradF g i (x - z)|
        ≤ 12 * K * Real.exp (1 / 2) * (e (w 0) * e (w 1)) := by
      intro w _
      set M : ℝ := K * Real.exp (1 / 2) / T * (e (w 0) * e (w 1)) with hM
      have M0 : 0 ≤ M :=
        mul_nonneg (div_nonneg (mul_nonneg K0 (Real.exp_pos _).le) T0.le) (mul_nonneg (e0 _) (e0 _))
      have le : ∀ z ∈ S.filter (fun z => blk z = w),
          heat T z * |gradF g i (x - z)| ≤ M * |gradF g i (x - z)| := by
        intro z hz
        have h := (Finset.mem_filter.1 hz).2
        exact mul_le_mul_of_nonneg_right (big w z fun j => congrFun h j) (abs_nonneg _)
      -- the reflected block
      set a : Z2 := fun j => x j - (w j * (L : ℤ) + L - 1) with ha
      have sum : ∑ z ∈ S.filter (fun z => blk z = w), |gradF g i (x - z)| ≤ 3 * (L : ℝ) ^ 2 := by
        have inj : Set.InjOn (fun z : Z2 => x - z) (S.filter fun z => blk z = w) :=
          fun _ _ _ _ h => sub_right_injective h
        have sub : (S.filter fun z => blk z = w).image (fun z => x - z) ⊆ block a L := by
          intro y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
          have h := (Finset.mem_filter.1 hz).2
          rw [mem_block]
          intro j
          have hj : z j / (L : ℤ) = w j := congrFun h j
          have c := Int.ediv_mul_le (z j) LZ.ne'
          have f := Int.lt_ediv_add_one_mul_self (z j) LZ
          rw [hj, add_one_mul] at f
          rw [hj] at c
          simp only [ha, Pi.sub_apply]
          omega
        rw [← Finset.sum_image (f := fun y => |gradF g i y|) inj]
        refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun y _ _ => abs_nonneg _).trans ?_
        exact block_bound d n0 hn Lge i a
      refine (Finset.sum_le_sum le).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left sum M0).trans ?_
      have three : 3 * (L : ℝ) ^ 2 ≤ 12 * T := by linarith
      refine (mul_le_mul_of_nonneg_left three M0).trans (le_of_eq ?_)
      rw [hM]
      field_simp
    have total : ∑ w ∈ W, e (w 0) * e (w 1) ≤ E ^ 2 := by
      have sub : W ⊆ Fintype.piFinset fun j => W.image fun w => w j := by
        intro w hw
        rw [Fintype.mem_piFinset]
        exact fun j => Finset.mem_image_of_mem _ hw
      refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun w _ _ => mul_nonneg (e0 _) (e0 _)).trans ?_
      have prod := Finset.prod_univ_sum (fun j => W.image fun w => w j) fun _ m => e m
      simp only [Fin.prod_univ_two] at prod
      rw [← prod, sq]
      exact mul_le_mul (es.sum_le_tsum _ fun m _ => e0 m) (es.sum_le_tsum _ fun m _ => e0 m)
        (Finset.sum_nonneg fun m _ => e0 m) E0
    rw [Finset.sum_congr rfl fun z _ => norm z,
      ← Finset.sum_fiberwise_of_maps_to (t := W) (g := blk) fun z hz => Finset.mem_image_of_mem _ hz]
    refine (Finset.sum_le_sum one).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left total
      (mul_nonneg (mul_nonneg (by norm_num) K0) (Real.exp_pos _).le)
  have sm : Summable fun z => ‖heat T z * gradF g i (x - z)‖ :=
    summable_of_sum_le (fun _ => norm_nonneg _) bound
  calc |hconv T (gradF g i) x| = ‖∑' z, heat T z * gradF g i (x - z)‖ := by
        rw [Real.norm_eq_abs]; rfl
    _ ≤ ∑' z, ‖heat T z * gradF g i (x - z)‖ := norm_tsum_le_tsum_norm sm
    _ ≤ _ := sm.tsum_le_of_sum_le bound

end FinalRotors

#print axioms FinalRotors.lowFreq_of
