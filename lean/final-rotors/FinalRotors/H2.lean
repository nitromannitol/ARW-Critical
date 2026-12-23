/-
The true fields, the bulk bound and the fields of the half-edge fields: three statements as `def ... : Prop`
and the proofs that the first two give the bulk bound.

  statement        uses
  kernelGradient   `kernel_representation`, `kernelDifferences_holds`
  radialFacts      `kernelAsymptotics_holds`, Δ K = δ₀
  trueSysSystem    `AggregateInflow_holds`, `inflow_rotCount_holds`
  (composed here)  `alignedCircularity_holds`, `StackField_holds`

The two facts about pairings on a torus are not in this file.

One change of source, not of the statement: where the text takes the shell of width `C log² r` from the book,
the composition uses `alignedCircularity_holds`, which gives a shell of constant width.
-/
import FinalRotors.R0
import AlignedRotor.Circularity
import AlignedRotor.Comparison
import AlignedRotor.Field

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex Filter

/-- The gradient of a finitely supported function from its Laplacian, `Δ f = g + Div β`: `β` is bounded and
lives in the disk, `g` is bounded and lives on a shell of constant width about the circle. At distance `D`
inside the circle, `|∇ f| ≲ log r + r / D`. -/
def kernelGradient : Prop :=
  ∀ Cs : ℝ, ∃ C r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r → ∀ (f g : Z2 → ℝ) (β : Fin 2 → Z2 → ℝ),
    (Function.support f).Finite → (∀ x, lap f x = g x + divg β x) → (∀ i x, |β i x| ≤ 2) →
    (∀ i x, β i x ≠ 0 → zdNorm x ≤ r + Cs) → (∀ x, |g x| ≤ Cs) → (∀ x, g x ≠ 0 → |zdNorm x - r| ≤ Cs) →
    ∀ (D : ℝ) (x : Z2), 1 ≤ D → D ≤ r → zdNorm x ≤ r - D →
      ∀ i, |f (x + unitStep i) - f x| ≤ C * (Real.log r + r / D)

/-- The constant `Q₀`; `κ` is the constant of the kernel. -/
noncomputable def Qcut (n : ℕ) (r κ : ℝ) (x : Z2) : ℝ :=
  if zdNorm x ≤ r then (zdNorm x ^ 2 - r ^ 2) / 4 - n * (potentialKernel 2 x - κ - Real.log r / (2 * Real.pi))
  else 0

/-- `ΔQ₀` inside, outside and at the circle, and on the square about `r z` the closeness of `∇Q₀` to
`∇P₀` (through `P`, by Taylor). -/
def radialFacts : Prop :=
  ∃ κ C r₀ : ℝ, ∀ (n : ℕ) (r : ℝ), r = Real.sqrt (n / Real.pi) → r₀ ≤ r →
    (∀ x, zdNorm x ≤ r - 1 → lap (Qcut n r κ) x = 1 - if x = 0 then (n : ℝ) else 0) ∧
    (∀ x, r + 1 < zdNorm x → lap (Qcut n r κ) x = 0) ∧
    (∀ x, r - 1 < zdNorm x → zdNorm x ≤ r + 1 → |lap (Qcut n r κ) x| ≤ C) ∧
    (∀ z : ℂ, Ann r z → ∀ x ∈ boxAt (r * z) (20 * S0 r ^ 2), ∀ i,
      zdNorm x ≤ r - r * cutInv r / 2 ∧
      |(Qcut n r κ (x + unitStep i) - Qcut n r κ x) - (P0 r z (x + unitStep i) - P0 r z x)|
        ≤ C * (cutInv r)⁻¹ ^ 2)

/-- The bulk bound for one list of counts: `U` is a quarter of the counts, `χ` the occupied sites after the
source is taken away, `β = j + ∇U`. -/
def odometerGradient : Prop :=
  ∀ Cs : ℝ, ∃ C r₀ : ℝ, ∀ (n : ℕ) (r : ℝ), r = Real.sqrt (n / Real.pi) → r₀ ≤ r →
    ∀ (U χ : Z2 → ℝ) (β : Fin 2 → Z2 → ℝ), (Function.support U).Finite →
    (∀ x, lap U x = χ x - (if x = 0 then (n : ℝ) else 0) + divg β x) → (∀ i x, |β i x| ≤ 2) →
    (∀ i x, β i x ≠ 0 → zdNorm x ≤ r + Cs) → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
    (∀ x, zdNorm x ≤ r - Cs → χ x = 1) → (∀ x, r + Cs ≤ zdNorm x → χ x = 0) →
    ∀ z : ℂ, Ann r z → ∀ x ∈ boxAt (r * z) (20 * S0 r ^ 2), ∀ i,
      |(U (x + unitStep i) - U x) - (P0 r z (x + unitStep i) - P0 r z x)|
        ≤ C * (Real.log r + (cutInv r)⁻¹ ^ 2)

/-- The bulk bound. -/
def bulkBound : Prop :=
  ∃ r₀ : ℝ, ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ r : ℝ, r = Real.sqrt (n / Real.pi) → r₀ ≤ r →
    ∀ z : ℂ, Ann r z → ∀ x ∈ boxAt (r * z) (20 * S0 r ^ 2), ∀ y ∈ boxAt (r * z) (20 * S0 r ^ 2), ∀ i j,
      |Efld (fun w => (u w : ℤ)) r z 0 i x| + |Efld (fun w => (rotCount A u w : ℤ)) r z 0 j y|
        ≤ (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 3

/-- The pairings: each of the two true fields with its orientation is a system on a
comparison region, with the class `θ₀ - m₀ + λ x̄`. Its fields `solenoidal` and `frac` give the fields of the
half-edge fields. -/
def trueSysSystem : Prop :=
  ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ (r : ℝ) (z m0 : ℂ), z ≠ 0 →
    ∀ B : Set Z2, Region A u B → ∀ w : (Fin 2 → ℤ) → ℕ, w = u ∨ w = rotCount A u →
    ∀ η : Fin 2 → Z2 → ℝ, IsEta (fun x => (w x : ℤ)) B η →
      IsSystem B (lamOf z) (theta0 r z - m0) (trueSys (fun x => (w x : ℤ)) r z m0 η)

/-! ### The compositions -/

theorem lap_sub' (f g : Z2 → ℝ) (x : Z2) : lap (fun y => f y - g y) x = lap f x - lap g x := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem finite_disk (r : ℝ) : {x : Z2 | zdNorm x ≤ r}.Finite := by
  refine Set.Finite.subset (Set.Finite.pi' (fun _ : Fin 2 => Set.finite_Icc (-⌈r⌉) ⌈r⌉)) fun x hx i => ?_
  have h1 : |((x i : ℤ) : ℝ)| ≤ zdNorm x := by
    unfold zdNorm
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun k => ((x k : ℤ) : ℝ) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i))
  have h2 : |((x i : ℤ) : ℝ)| ≤ (⌈r⌉ : ℝ) := h1.trans (le_trans hx (Int.le_ceil r))
  rw [abs_le] at h2
  exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩

theorem cutInv_inv {r : ℝ} (hr : 0 < r) : (cutInv r)⁻¹ = r ^ ((1 : ℝ) / 10 ^ 6) := by
  unfold cutInv
  rw [Real.rpow_neg hr.le, inv_inv]

theorem odometerGradient_of (h1 : kernelGradient) (h2 : radialFacts) : odometerGradient := by
  intro Cs
  obtain ⟨κ, C2, r2, h2⟩ := h2
  set Cs' : ℝ := max (max Cs 1) (1 + max C2 0) with hCs'
  obtain ⟨C1, r1, h1⟩ := h1 Cs'
  refine ⟨2 * max C1 0 + max C2 0, max (max r1 r2) 4, ?_⟩
  intro n r hr hrr U χ β hU hlap hβ hβs hχ hχ1 hχ0 z hz x hx i
  have hr1 : r1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hrr
  have hr2 : r2 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hrr
  have hr4 : (4 : ℝ) ≤ r := le_trans (le_max_right _ _) hrr
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨qin, qout, qmid, qsq⟩ := h2 n r hr hr2
  have hCsCs : Cs ≤ Cs' := le_trans (le_max_left _ _) (le_max_left _ _)
  have h1Cs : (1 : ℝ) ≤ Cs' := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC2Cs : 1 + max C2 0 ≤ Cs' := le_max_right _ _
  set Q : Z2 → ℝ := Qcut n r κ with hQ
  set f : Z2 → ℝ := fun y => U y - Q y with hf
  set g : Z2 → ℝ := fun y => χ y - (if y = 0 then (n : ℝ) else 0) - lap Q y with hg
  have hfs : (Function.support f).Finite := by
    refine (hU.union (finite_disk r)).subset fun y hy => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, Set.mem_setOf_eq, not_or, not_not] at h
    apply hy
    simp only [hf, hQ, Qcut, h.1, if_neg h.2, sub_zero]
  have hlapf : ∀ y, lap f y = g y + divg β y := fun y => by
    rw [hf, lap_sub', hlap, hg]
    ring
  have hfar : ∀ y : Z2, r + 1 < zdNorm y → y ≠ 0 := fun y hy h => by
    have : zdNorm (0 : Z2) = 0 := by simp [zdNorm]
    rw [h, this] at hy
    linarith
  have hg' : ∀ y, |g y| ≤ Cs' ∧ (g y ≠ 0 → |zdNorm y - r| ≤ Cs') := by
    intro y
    have hC20 : 0 ≤ max C2 0 := le_max_right _ _
    rcases le_or_gt (zdNorm y) (r - 1) with hin | hin
    · have e : g y = χ y - 1 := by
        simp only [hg]
        rw [qin y hin]
        ring
      refine ⟨?_, fun hne => ?_⟩
      · rw [e, abs_le]
        constructor <;> linarith [(hχ y).1, (hχ y).2]
      · have : r - Cs < zdNorm y := by
          by_contra h
          push Not at h
          exact hne (by rw [e, hχ1 y h, sub_self])
        rw [abs_le]
        constructor <;> linarith
    · rcases le_or_gt (zdNorm y) (r + 1) with hmid | hout
      · have hy0 : y ≠ 0 := fun h => by
          have : zdNorm (0 : Z2) = 0 := by simp [zdNorm]
          rw [h, this] at hin
          linarith
        have e : g y = χ y - lap Q y := by simp only [hg, if_neg hy0, sub_zero]
        have hq := (qmid y hin hmid).trans (le_max_left C2 0)
        refine ⟨?_, fun _ => by rw [abs_le]; constructor <;> linarith⟩
        rw [e]
        refine le_trans (abs_sub _ _) ?_
        have : |χ y| ≤ 1 := by
          rw [abs_of_nonneg (hχ y).1]
          exact (hχ y).2
        linarith
      · have e : g y = χ y := by
          simp only [hg]
          rw [if_neg (hfar y hout), qout y hout]
          ring
        refine ⟨?_, fun hne => ?_⟩
        · rw [e, abs_of_nonneg (hχ y).1]
          exact (hχ y).2.trans h1Cs
        · have : zdNorm y < r + Cs := by
            by_contra h
            push Not at h
            exact hne (by rw [e, hχ0 y h])
          rw [abs_le]
          constructor <;> linarith
  have hcut0 : 0 < cutInv r := Real.rpow_pos_of_pos hr0 _
  have hcut1 : cutInv r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hD1 : 1 ≤ r * cutInv r / 2 := by
    have e : r * cutInv r = r ^ (1 - (1 : ℝ) / 10 ^ 6) := by
      unfold cutInv
      rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_one]
    have h : (4 : ℝ) ^ ((1 : ℝ) / 2) ≤ r ^ (1 - (1 : ℝ) / 10 ^ 6) :=
      le_trans (Real.rpow_le_rpow (by norm_num) hr4 (by norm_num))
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e]
    linarith
  have hDr : r * cutInv r / 2 ≤ r := by
    have := mul_le_mul_of_nonneg_left hcut1 hr0.le
    linarith
  obtain ⟨hxD, hQP⟩ := qsq z hz x hx i
  have hgrad := h1 r hr1 f g β hfs hlapf hβ
    (fun k y h => (hβs k y h).trans (by linarith)) (fun y => (hg' y).1) (fun y => (hg' y).2)
    (r * cutInv r / 2) x hD1 hDr hxD i
  set T : ℝ := (cutInv r)⁻¹ with hT
  have hT1 : 1 ≤ T := (one_le_inv₀ hcut0).2 hcut1
  have hrD : r / (r * cutInv r / 2) = 2 * T := by
    rw [hT]
    field_simp
  rw [hrD] at hgrad
  have hlog : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hsplit : (U (x + unitStep i) - U x) - (P0 r z (x + unitStep i) - P0 r z x)
      = (f (x + unitStep i) - f x)
        + ((Q (x + unitStep i) - Q x) - (P0 r z (x + unitStep i) - P0 r z x)) := by
    simp only [hf]
    ring
  rw [hsplit]
  refine le_trans (abs_add_le _ _) ?_
  have hTT : T ≤ T ^ 2 := le_self_pow₀ hT1 two_ne_zero
  have a1 : |f (x + unitStep i) - f x| ≤ 2 * max C1 0 * (Real.log r + T ^ 2) := by
    refine hgrad.trans ?_
    have h : Real.log r + 2 * T ≤ 2 * (Real.log r + T ^ 2) := by linarith
    calc C1 * (Real.log r + 2 * T) ≤ max C1 0 * (2 * (Real.log r + T ^ 2)) :=
          mul_le_mul (le_max_left _ _) h (by linarith) (le_max_right _ _)
      _ = 2 * max C1 0 * (Real.log r + T ^ 2) := by ring
  have a2 : |(Q (x + unitStep i) - Q x) - (P0 r z (x + unitStep i) - P0 r z x)|
      ≤ max C2 0 * (Real.log r + T ^ 2) :=
    hQP.trans (mul_le_mul (le_max_left _ _) (by linarith) (sq_nonneg _) (le_max_right _ _))
  linarith [a1, a2]

theorem bulkBound_of (h : odometerGradient) (hrot : inflow_rotCount) : bulkBound := by
  obtain ⟨C0, hcirc⟩ := alignedCircularity_holds
  set c0 : ℝ := max C0 0 with hc0
  obtain ⟨C, r1, h⟩ := h (c0 + 3)
  set c : ℝ := max C 0 with hc
  have hT : Tendsto (fun r : ℝ => r ^ ((1 : ℝ) / 10 ^ 6)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hlog : ∀ᶠ r : ℝ in atTop, Real.log r ≤ r ^ ((2 : ℝ) / 10 ^ 6) := by
    have h := (isLittleO_log_rpow_atTop (r := (2 : ℝ) / 10 ^ 6) (by norm_num)).bound one_pos
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with r hr h1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hr
    exact le_trans (le_abs_self _) hr
  obtain ⟨r2, hr2⟩ := eventually_atTop.1 (hlog.and (hT.eventually_ge_atTop (4 * c + 2)))
  refine ⟨max (max r1 r2) (c0 + 4), fun n A u hagg r hr hrr z hz x hx y hy i j => ?_⟩
  have hr1 : r1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hrr
  have hr2' : r2 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hrr
  have hr4 : c0 + 4 ≤ r := le_trans (le_max_right _ _) hrr
  have hc00 : 0 ≤ c0 := le_max_right _ _
  have hC0c : C0 ≤ c0 := le_max_left _ _
  have hr0 : (0 : ℝ) < r := by linarith
  have hn : 1 ≤ n := by
    by_contra h0
    have h0' : n = 0 := by omega
    rw [h0', Nat.cast_zero, zero_div, Real.sqrt_zero] at hr
    linarith
  obtain ⟨hin, hmid, hout⟩ := (hcirc n hn r hr).2 A u hagg
  have huA : ∀ w : Z2, zdNorm w < r - C0 → w ∈ A := fun w hw => hmid (hin hw)
  have hAu : ∀ w : Z2, r + C0 ≤ zdNorm w → w ∉ A := fun w hw hA => by
    have : zdNorm w < r + C0 := hout hA
    linarith
  have hu0 : ∀ w : Z2, w ∉ A → u w = 0 := fun w hw => by
    by_contra h0
    exact hw (hmid (Nat.pos_of_ne_zero h0))
  have hnm : ∀ a b : Z2, zdNorm a ≤ zdNorm b + 1 → zdNorm (mulI a) ≤ zdNorm b + 1 := fun a b hab => by
    have e : zdNorm (mulI a) = zdNorm a := by
      unfold zdNorm
      congr 1
      simp [Fin.sum_univ_two, mulI, add_comm]
    rwa [e]
  have hnorm : ∀ (a b : Z2), zdNorm a = ‖toC a‖ ∧ zdNorm (a + b) ≤ zdNorm a + zdNorm b := fun a b => by
    have e : ∀ w : Z2, zdNorm w = ‖toC w‖ := fun w => by
      have hw : toC w = ((w 0 : ℝ) : ℂ) + ((w 1 : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [toC]
      unfold zdNorm
      rw [Fin.sum_univ_two, hw, Complex.norm_add_mul_I]
    refine ⟨e a, ?_⟩
    rw [e, e, e]
    have : toC (a + b) = toC a + toC b := by
      apply Complex.ext <;> simp [toC]
    rw [this]
    exact norm_add_le _ _
  have hunit : ∀ k : Fin 2, zdNorm (unitStep k) = 1 ∧ zdNorm (-unitStep k) = 1 := fun k => by
    constructor <;> fin_cases k <;> simp [zdNorm, unitStep, Fin.sum_univ_two]
  have key : ∀ w : (Fin 2 → ℤ) → ℕ, w = u ∨ w = rotCount A u →
      ∀ x ∈ boxAt (r * z) (20 * S0 r ^ 2), ∀ i,
        |Efld (fun a => (w a : ℤ)) r z 0 i x| ≤ 3 / 4 + c * (Real.log r + (cutInv r)⁻¹ ^ 2) := by
    intro w hw x hx i
    set W : Z2 → ℤ := fun a => (w a : ℤ) with hW
    set χ : Z2 → ℝ := fun a => (inflow W a : ℝ) + (if a = 0 then (n : ℝ) else 0) with hχ
    set β : Fin 2 → Z2 → ℝ := fun k a => errField W k a + (![1 / 2, -1 / 2] : Fin 2 → ℝ) k with hβ
    set U : Z2 → ℝ := fun a => (w a : ℝ) / 4 with hU
    -- the occupied sites seen by this list
    have hind : ∃ S : Set Z2, (∀ a, (inflow W a : ℝ) = S.indicator (fun _ => (1 : ℝ)) a
          - (if a = 0 then (n : ℝ) else 0)) ∧ (∀ a, zdNorm a ≤ r - (c0 + 3) → a ∈ S) ∧
        (∀ a, r + (c0 + 3) ≤ zdNorm a → a ∉ S) ∧ (∀ a, r + c0 + 1 ≤ zdNorm a → w a = 0) := by
      rcases hw with hw | hw
      · refine ⟨A, fun a => ?_, fun a ha => huA a (by linarith), fun a ha => hAu a (by linarith),
          fun a ha => ?_⟩
        · have h := AggregateInflow_holds n A u hagg a
          rw [hW, hw, h]
          push_cast
          by_cases ha : a ∈ A <;> simp [ha, Set.indicator]
        · rw [hw]
          exact hu0 a (hAu a (by linarith))
      · refine ⟨{a | mulI (a - ![1, 0]) ∈ A}, fun a => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
        · have h := hrot n A u hagg a
          rw [hW, hw, h]
          push_cast
          by_cases ha : mulI (a - ![1, 0]) ∈ A <;> simp [Set.indicator]
        · have e : a - ![1, 0] = a + -unitStep 0 := by
            rw [sub_eq_add_neg]
            congr 1
            funext k
            fin_cases k <;> simp [unitStep]
          refine huA _ (lt_of_le_of_lt (hnm (a - ![1, 0]) a ?_) (by linarith))
          rw [e]
          exact (hnorm a (-unitStep 0)).2.trans (by rw [(hunit 0).2])
        · have e : a = (a - ![1, 0]) + unitStep 0 := by
            funext k
            fin_cases k <;> simp [unitStep, Matrix.vecHead, Matrix.vecTail]
          have h1 : zdNorm a ≤ zdNorm (a - ![1, 0]) + 1 := by
            conv_lhs => rw [e]
            exact (hnorm _ _).2.trans (by rw [(hunit 0).1])
          have e2 : zdNorm (mulI (a - ![1, 0])) = zdNorm (a - ![1, 0]) := by
            unfold zdNorm
            congr 1
            simp [Fin.sum_univ_two, mulI, add_comm]
          exact hAu _ (by rw [e2]; linarith)
        · have hnot : mulI a ∉ A := by
            have e2 : zdNorm (mulI a) = zdNorm a := by
              unfold zdNorm
              congr 1
              simp [Fin.sum_univ_two, mulI, add_comm]
            exact hAu _ (by rw [e2]; linarith)
          rw [hw]
          unfold rotCount
          rw [hu0 _ hnot, Set.indicator_of_notMem hnot]
          simp
    obtain ⟨S, hS, hS1, hS0, hw0⟩ := hind
    have hχS : ∀ a, χ a = S.indicator (fun _ => (1 : ℝ)) a := fun a => by
      simp only [hχ, hS a]
      ring
    have hUs : (Function.support U).Finite := by
      refine (finite_disk (r + c0 + 1)).subset fun a ha => ?_
      by_contra h0
      have h0' : r + c0 + 1 < zdNorm a := not_le.1 h0
      apply ha
      simp only [hU, hw0 a h0'.le, Nat.cast_zero, zero_div]
    have hlap : ∀ a, lap U a = χ a - (if a = 0 then (n : ℝ) else 0) + divg β a := fun a => by
      have h := (StackField_holds W).2.2 a
      have e : (fun y => (W y : ℝ) / 4) = U := by
        funext y
        simp [hW, hU]
      rw [e] at h
      have ed : divg β a = divg (errField W) a := by
        unfold divg
        exact Finset.sum_congr rfl fun k _ => by simp only [hβ]; ring
      rw [h, ed]
      simp only [hχ]
      ring
    have hβ2 : ∀ k a, |β k a| ≤ 2 := fun k a => by
      have h1 := abs_errField_le_three_quarters W k a
      have h2 : |(![1 / 2, -1 / 2] : Fin 2 → ℝ) k| ≤ 1 / 2 := by
        fin_cases k <;> norm_num [abs_le]
      simp only [hβ]
      exact (abs_add_le _ _).trans (by linarith)
    have hβs : ∀ k a, β k a ≠ 0 → zdNorm a ≤ r + (c0 + 3) := fun k a hne => by
      by_contra h0
      have h0' : r + (c0 + 3) < zdNorm a := not_le.1 h0
      apply hne
      have h1 : zdNorm a ≤ zdNorm (a + unitStep k) + 1 := by
        have h := (hnorm (a + unitStep k) (-unitStep k)).2
        rwa [add_neg_cancel_right, (hunit k).2] at h
      have z1 : W a = 0 := by simp [hW, hw0 a (by linarith)]
      have z2 : W (a + unitStep k) = 0 := by simp [hW, hw0 (a + unitStep k) (by linarith)]
      have d0 : ∀ e : Fin 4, dep e 0 = 0 := fun e => by fin_cases e <;> rfl
      simp only [hβ, errField, cur, z1, z2, d0]
      norm_num
    have hχ01 : ∀ a, 0 ≤ χ a ∧ χ a ≤ 1 := fun a => by
      rw [hχS]
      by_cases ha : a ∈ S <;> simp [ha]
    have hg := h n r hr hr1 U χ β hUs hlap hβ2 hβs hχ01
      (fun a ha => by rw [hχS, Set.indicator_of_mem (hS1 a ha)])
      (fun a ha => by rw [hχS, Set.indicator_of_notMem (hS0 a ha)]) z hz x hx i
    have hE : Efld W r z 0 i x
        = errField W i x - ((U (x + unitStep i) - U x) - (P0 r z (x + unitStep i) - P0 r z x)) := by
      have hc : constField (1 / 2 - I / 2) i x = (![1 / 2, -1 / 2] : Fin 2 → ℝ) i := by
        fin_cases i <;> simp [constField]
        all_goals norm_num
      have h0 : constField 0 i x = 0 := by simp [constField]
      have hUW : ∀ a, U a = (W a : ℝ) / 4 := fun a => by simp [hW, hU]
      simp only [Efld, errField, hc, h0, hUW]
      ring
    rw [hE]
    refine le_trans (abs_sub _ _) (add_le_add (abs_errField_le_three_quarters _ _ _) ?_)
    refine hg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact add_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg _)
  have a1 := key u (Or.inl rfl) x hx i
  have a2 := key (rotCount A u) (Or.inr rfl) y hy j
  obtain ⟨hl, hTr⟩ := hr2 r hr2'
  rw [cutInv_inv hr0] at a1 a2
  set T : ℝ := r ^ ((1 : ℝ) / 10 ^ 6) with hTdef
  have hT2 : r ^ ((2 : ℝ) / 10 ^ 6) = T ^ 2 := by
    rw [hTdef, ← Real.rpow_natCast (r ^ ((1 : ℝ) / 10 ^ 6)) 2, ← Real.rpow_mul hr0.le]
    norm_num
  rw [hT2] at hl
  have hc00' : 0 ≤ c := le_max_right _ _
  have hT2' : 2 ≤ T := by linarith
  have hlc := mul_le_mul_of_nonneg_left hl hc00'
  have h3 : (4 * c + 2) * T ^ 2 ≤ T ^ 3 := by
    rw [pow_succ T 2, mul_comm (T ^ 2) T]
    exact mul_le_mul_of_nonneg_right hTr (sq_nonneg _)
  have h4 : 3 / 2 ≤ 2 * T ^ 2 := by nlinarith
  nlinarith [a1, a2, hlc, h3, h4]

end FinalRotors

#print axioms FinalRotors.odometerGradient_of
#print axioms FinalRotors.bulkBound_of
