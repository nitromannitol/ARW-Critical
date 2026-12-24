/-
The sum over chains of independent events (l.1056-1062). Events depending on disjoint boxes are
independent, so a chain costs the product of the probabilities. Half of each exponent pays for the
length of the path; with the other half the chains starting at a given cube add up to at most a
power of its radius, once the smallest scale is large.

Copied from `arw-point-source/ArwPoint/Peierls.lean` (commit ad3ed2e), with the law
`wovenMeasure` in place of `instrMeasure`: only independence of the sites and total mass 1 are used.
-/
import SandpilePoint.Pieces
import ArwDensity.StackProb

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

variable {d : ℕ}

/-! ### The laws of the entries -/

private lemma arrowLaw_prob [NeZero d] : IsProbabilityMeasure (arrowLaw d) := by
  constructor
  have hd : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    linarith
  simp only [arrowLaw, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  rw [show ((d * 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * d) by
    rw [mul_comm, ← ENNReal.ofReal_natCast]; push_cast; rfl,
    ← ENNReal.ofReal_mul hd.le, mul_one_div_cancel hd.ne', ENNReal.ofReal_one]

private lemma stepLaw_prob [NeZero d] (i : ℕ) : IsProbabilityMeasure (stepLaw d i) := by
  have := arrowLaw_prob (d := d)
  unfold stepLaw
  split
  · infer_instance
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance

/-! ### Independence on disjoint boxes -/

private lemma inter_of_disjoint [∀ i, IsProbabilityMeasure (stepLaw d i)] {B1 B2 : Finset (Site d)}
    (h : Disjoint B1 B2) {S T : Set (Site d → ℕ → Instr d)} (hS : DependsOn B1 S)
    (hT : DependsOn B2 T) :
    wovenMeasure d (S ∩ T) = wovenMeasure d S * wovenMeasure d T := by
  have key : ∀ (B : Finset (Site d)) (U : Set (Site d → ℕ → Instr d)), DependsOn B U →
      ∃ U' : Set (B → ℕ → Instr d), MeasurableSet U' ∧
        U = (fun (ω : Site d → ℕ → Instr d) (i : B) => ω i) ⁻¹' U' := by
    intro B U hU
    set ext : (B → ℕ → Instr d) → Site d → ℕ → Instr d :=
      fun g y => if hy : y ∈ B then g ⟨y, hy⟩ else fun _ => none with hext
    have hm : Measurable ext := by
      refine Measurable.of_eval fun y => ?_
      by_cases hy : y ∈ B
      · simp only [hext, dite_eq_left hy]
        exact measurable_pi_apply _
      · simp only [hext, dite_eq_right hy]
        exact measurable_const
    refine ⟨ext ⁻¹' U, hm hU.1, ?_⟩
    ext ω
    exact hU.2 _ _ fun y hy => by simp only [hext, dite_eq_left hy]
  obtain ⟨S', hS', eS⟩ := key B1 S hS
  obtain ⟨T', hT', eT⟩ := key B2 T hT
  have hind : iIndepFun (fun (y : Site d) (ω : Site d → ℕ → Instr d) => ω y)
      (wovenMeasure d) :=
    iIndepFun_infinitePi (P := fun _ : Site d => Measure.infinitePi fun i : ℕ => stepLaw d i)
      (X := fun _ => id) fun _ => measurable_id
  have h2 := hind.indepFun_finset B1 B2 h fun y => measurable_pi_apply y
  rw [eS, eT]
  exact h2.measure_inter_preimage_eq_mul S' T' hS' hT'

/-- The events of a chain with pairwise disjoint boxes are independent. -/
private lemma measure_all [∀ i, IsProbabilityMeasure (stepLaw d i)] (b : ℕ → ℕ)
    (K : ℕ → Site d → Set (Site d → ℕ → Instr d)) (hK : ∀ j z, DependsOn (nbox z (b j)) (K j z))
    (ch : List (Site d × ℕ))
    (hch : ch.Pairwise fun q q' => Disjoint (nbox q.1 (b q.2)) (nbox q'.1 (b q'.2))) :
    wovenMeasure d {ins | ∀ q ∈ ch, ins ∈ K q.2 q.1}
      = (ch.map fun q => wovenMeasure d (K q.2 q.1)).prod := by
  have : IsProbabilityMeasure (wovenMeasure d) := by
    unfold wovenMeasure
    infer_instance
  have dep : ∀ l : List (Site d × ℕ), DependsOn (l.toFinset.biUnion fun q => nbox q.1 (b q.2))
      {ins | ∀ q ∈ l, ins ∈ K q.2 q.1} := by
    intro l
    refine ⟨?_, fun ω ω' h => ?_⟩
    · have e : {ins | ∀ q ∈ l, ins ∈ K q.2 q.1} = ⋂ q ∈ l.toFinset, K q.2 q.1 := by
        ext ins
        simp
      rw [e]
      exact Finset.measurableSet_biInter _ fun q _ => (hK q.2 q.1).1
    · have : ∀ q ∈ l, (ω ∈ K q.2 q.1 ↔ ω' ∈ K q.2 q.1) := fun q hq =>
        (hK q.2 q.1).2 ω ω' fun y hy =>
          h y (Finset.mem_biUnion.2 ⟨q, List.mem_toFinset.2 hq, hy⟩)
      exact forall₂_congr this
  induction ch with
  | nil => simp
  | cons q l ih =>
    rw [List.pairwise_cons] at hch
    have e : {ins | ∀ q' ∈ q :: l, ins ∈ K q'.2 q'.1}
        = K q.2 q.1 ∩ {ins | ∀ q' ∈ l, ins ∈ K q'.2 q'.1} := by
      ext ins
      simp
    have hd : Disjoint (nbox q.1 (b q.2)) (l.toFinset.biUnion fun q => nbox q.1 (b q.2)) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun q' hq' => hch.1 q' (List.mem_toFinset.1 hq')
    rw [e, inter_of_disjoint hd (hK q.2 q.1) (dep l), ih hch.2, List.map_cons, List.prod_cons]

/-! ### Counting the chains -/

private lemma sum_cube_le (z0 : Site d) (R : ℕ) (P : Site d → Prop) [DecidablePred P] (a : ℝ≥0∞)
    (hP : ∀ z, P z → z ∈ nbox z0 R) :
    ∑' z, (if P z then a else 0) ≤ ((2 * R + 1) ^ d : ℕ) * a := by
  have hc : (nbox z0 R).card = (2 * R + 1) ^ d := by
    have : ∀ i : Fin d, (Finset.Icc (z0 i - R) (z0 i + R)).card = 2 * R + 1 := fun i => by
      rw [Int.card_Icc]
      omega
    simp [nbox, Fintype.card_piFinset, this]
  rw [tsum_eq_sum (s := nbox z0 R) fun z hz => by
    rw [ite_eq_right fun h => hz (hP z h)]]
  refine (Finset.sum_le_sum (g := fun _ => a) fun z _ => ?_).trans_eq ?_
  · split
    exacts [le_rfl, zero_le]
  · rw [Finset.sum_const, hc, nsmul_eq_mul]

private lemma mem_nbox_of_supNorm {z z' : Site d} {R : ℕ} (h : supNorm (z - z') ≤ R) :
    z' ∈ nbox z R := by
  rw [nbox, Fintype.mem_piFinset]
  intro i
  have := (Finset.le_sup (f := fun k => ((z - z') k).natAbs) (Finset.mem_univ i)).trans h
  rw [Pi.sub_apply] at this
  rw [Finset.mem_Icc]
  omega

private lemma tsum_list {α : Type*} (g : List α → ℝ≥0∞) :
    ∑' l, g l = g [] + ∑' a, ∑' l, g (a :: l) := by
  rw [ENNReal.tsum_eq_add_tsum_ite (f := g) []]
  congr 1
  have hinj : Function.Injective fun p : α × List α => p.1 :: p.2 := fun p p' h => by
    simp only [List.cons.injEq] at h
    exact Prod.ext h.1 h.2
  have h := hinj.tsum_eq (f := fun l => if l = [] then 0 else g l) fun l hl => by
    cases l with
    | nil => simp at hl
    | cons a l => exact ⟨(a, l), rfl⟩
  have e : ∑' p : α × List α, (if p.1 :: p.2 = [] then 0 else g (p.1 :: p.2))
      = ∑' p : α × List α, g (p.1 :: p.2) := tsum_congr fun p => by simp
  rw [e] at h
  rw [← ENNReal.tsum_prod (f := fun a l => g (a :: l))]
  convert h.symm

/-- The sum over the chains which continue a given cube. -/
private lemma chain_sum (w : ℕ → ℝ≥0∞) (b : ℕ → ℕ) (adj : Site d × ℕ → Site d × ℕ → Prop)
    [DecidableRel adj] (hb : ∀ j, 13 ≤ b j)
    (hadj : ∀ q q', adj q q' → supNorm (q.1 - q'.1) ≤ 3 * b q.2 + 3 * b q'.2 + 1)
    (hρ : ∑' j, ((b j ^ (3 * d) : ℕ) : ℝ≥0∞) * w j ≤ 2⁻¹) (q : Site d × ℕ) :
    ∑' l : List (Site d × ℕ), (if (q :: l).IsChain adj then (l.map fun p => w p.2).prod else 0)
      ≤ 2 * ((b q.2 ^ d : ℕ) : ℝ≥0∞) := by
  set f : Site d × ℕ → List (Site d × ℕ) → ℝ≥0∞ :=
    fun q l => if (q :: l).IsChain adj then (l.map fun p => w p.2).prod else 0 with hf
  have hb1 : ∀ j, (1 : ℝ≥0∞) ≤ ((b j ^ d : ℕ) : ℝ≥0∞) := fun j => by
    have := hb j
    exact_mod_cast Nat.one_le_pow d (b j) (by omega)
  have trunc : ∀ (n : ℕ) (q : Site d × ℕ),
      ∑' l, (if l.length ≤ n then f q l else 0) ≤ 2 * ((b q.2 ^ d : ℕ) : ℝ≥0∞) := by
    intro n
    induction n with
    | zero =>
      intro q
      rw [tsum_eq_single [] fun l hl => ite_eq_right
        (fun h => hl (List.length_eq_zero_iff.1 (Nat.le_zero.1 h)))]
      simp only [List.length_nil, le_refl, ite_true, hf, List.isChain_singleton, List.map_nil,
        List.prod_nil]
      exact (hb1 q.2).trans (le_mul_of_one_le_left' one_le_two)
    | succ n ih =>
      intro q
      rw [tsum_list]
      have e0 : (if ([] : List (Site d × ℕ)).length ≤ n + 1 then f q [] else 0) = 1 := by
        simp [hf]
      have e1 : ∀ (a : Site d × ℕ) (l : List (Site d × ℕ)),
          (if (a :: l).length ≤ n + 1 then f q (a :: l) else 0)
            = (if adj q a then w a.2 else 0) * (if l.length ≤ n then f a l else 0) := by
        intro a l
        simp only [List.length_cons, add_le_add_iff_right, hf, List.isChain_cons_cons,
          List.map_cons, List.prod_cons, ite_and]
        by_cases h1 : l.length ≤ n <;> by_cases h2 : adj q a <;> simp [h1, h2]
      rw [e0]
      simp only [e1, ENNReal.tsum_mul_left]
      have h1 : ∀ a : Site d × ℕ, (if adj q a then w a.2 else 0)
          * ∑' l, (if l.length ≤ n then f a l else 0)
          ≤ (if adj q a then 2 * (((b a.2 ^ d : ℕ) : ℝ≥0∞) * w a.2) else 0) := by
        intro a
        split
        · refine (mul_le_mul_right (ih a) _).trans_eq ?_
          ring
        · simp
      have h2 : ∀ j, ∑' z : Site d, (if adj q (z, j) then 2 * (((b j ^ d : ℕ) : ℝ≥0∞) * w j)
          else 0) ≤ 2 * ((b q.2 ^ d : ℕ) : ℝ≥0∞) * (((b j ^ (3 * d) : ℕ) : ℝ≥0∞) * w j) := by
        intro j
        refine (sum_cube_le q.1 (3 * b q.2 + 3 * b j + 1) (fun z => adj q (z, j)) _
          fun z hz => mem_nbox_of_supNorm (hadj q (z, j) hz)).trans ?_
        have hnat : (2 * (3 * b q.2 + 3 * b j + 1) + 1) ^ d * b j ^ d
            ≤ b q.2 ^ d * b j ^ (3 * d) := by
          have h13 := hb q.2
          have h13' := hb j
          have h3 : 2 * (3 * b q.2 + 3 * b j + 1) + 1 ≤ b q.2 * b j := by
            nlinarith [Nat.mul_le_mul h13 (le_refl (b j)), Nat.mul_le_mul (le_refl (b q.2)) h13']
          calc (2 * (3 * b q.2 + 3 * b j + 1) + 1) ^ d * b j ^ d
              ≤ (b q.2 * b j) ^ d * b j ^ d :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3 d)
            _ = b q.2 ^ d * b j ^ (2 * d) := by
                rw [mul_pow, mul_assoc, ← pow_add, two_mul]
            _ ≤ b q.2 ^ d * b j ^ (3 * d) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        have hcast := Nat.cast_le (α := ℝ≥0∞).2 hnat
        rw [Nat.cast_mul, Nat.cast_mul] at hcast
        calc _ = 2 * ((((2 * (3 * b q.2 + 3 * b j + 1) + 1) ^ d : ℕ) : ℝ≥0∞)
              * ((b j ^ d : ℕ) : ℝ≥0∞)) * w j := by ring
          _ ≤ 2 * (((b q.2 ^ d : ℕ) : ℝ≥0∞) * ((b j ^ (3 * d) : ℕ) : ℝ≥0∞)) * w j :=
              mul_le_mul_left (mul_le_mul_right hcast 2) _
          _ = _ := by ring
      calc 1 + ∑' a, (if adj q a then w a.2 else 0) * ∑' l, (if l.length ≤ n then f a l else 0)
          ≤ 1 + ∑' a : Site d × ℕ,
              (if adj q a then 2 * (((b a.2 ^ d : ℕ) : ℝ≥0∞) * w a.2) else 0) :=
            add_le_add_right (ENNReal.tsum_le_tsum h1) 1
        _ ≤ 1 + ∑' j, 2 * ((b q.2 ^ d : ℕ) : ℝ≥0∞) * (((b j ^ (3 * d) : ℕ) : ℝ≥0∞) * w j) := by
            rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
            exact add_le_add_right (ENNReal.tsum_le_tsum h2) 1
        _ ≤ 1 + 2 * ((b q.2 ^ d : ℕ) : ℝ≥0∞) * 2⁻¹ := by
            rw [ENNReal.tsum_mul_left]
            exact add_le_add_right (mul_le_mul_right hρ _) 1
        _ = 1 + ((b q.2 ^ d : ℕ) : ℝ≥0∞) := by
            rw [mul_right_comm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2 * ((b q.2 ^ d : ℕ) : ℝ≥0∞) := by
            rw [two_mul]
            exact add_le_add_left (hb1 q.2) _
  change ∑' l, f q l ≤ _
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  refine le_trans ?_ (trunc (F.sup List.length) q)
  refine le_trans (Finset.sum_le_sum fun l hl => ?_) (ENNReal.sum_le_tsum F)
  rw [ite_eq_left (Finset.le_sup (f := List.length) hl)]

/-! ### The choice of the smallest scale -/

private lemma choose_R0 (d A : ℕ) (c8 D : ℝ) (hc8 : 0 < c8) (hD : 0 ≤ D) (R0min : ℕ) :
    ∃ R0 : ℕ, R0min ≤ R0 ∧ 2 ≤ R0 ∧
      ∑' j : ℕ, (((4 * (R0 ^ 4 + 2 + A * (2 ^ j * R0))) ^ (3 * d) : ℕ) : ℝ≥0∞)
        * ENNReal.ofReal (D * Real.exp (-c8 / 2 * (2 ^ j * R0 : ℕ))) ≤ 2⁻¹ := by
  set K : ℝ := ((4 * (2 + A) : ℕ) : ℝ) ^ (3 * d) * D with hK
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) hD
  have h1 : ∀ᶠ x : ℝ in atTop, x ^ (12 * d) * Real.exp (-(c8 / 4) * x) ≤ 1 := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((12 * d : ℕ) : ℝ) (c8 / 4)
      (by positivity)).eventually_le_const one_pos).mono fun x hx => ?_
    rwa [Real.rpow_natCast] at hx
  have hq : Tendsto (fun n : ℕ => Real.exp (-(c8 / 4) * n)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith)
  have h2 : ∀ᶠ n : ℕ in atTop, K * Real.exp (-(c8 / 4) * n) ≤ 1 / 4 := by
    have := hq.const_mul K
    rw [mul_zero] at this
    exact this.eventually_le_const (by norm_num)
  have h3 : ∀ᶠ n : ℕ in atTop, Real.exp (-(c8 / 4) * n) ≤ 1 / 2 :=
    hq.eventually_le_const (by norm_num)
  have h4 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_forall_ge_atTop.2 h1)
  obtain ⟨R0, hR1, hR2, hR3, hR4, hR5⟩ := ((eventually_ge_atTop R0min).and
    ((eventually_ge_atTop 2).and (h2.and (h3.and h4)))).exists
  refine ⟨R0, hR1, hR2, ?_⟩
  set q := Real.exp (-(c8 / 4) * R0) with hqd
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hterm : ∀ j : ℕ, (((4 * (R0 ^ 4 + 2 + A * (2 ^ j * R0))) ^ (3 * d) : ℕ) : ℝ≥0∞)
      * ENNReal.ofReal (D * Real.exp (-c8 / 2 * (2 ^ j * R0 : ℕ)))
      ≤ ENNReal.ofReal (K * q * q ^ j) := by
    intro j
    set s := 2 ^ j * R0 with hs
    have hsR : R0 ≤ s := Nat.le_mul_of_pos_left _ (by positivity)
    have hsj : (j + 1) * R0 ≤ s := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    have hs2 : 2 ≤ s := hR2.trans hsR
    have hbs : 4 * (R0 ^ 4 + 2 + A * s) ≤ 4 * (2 + A) * s ^ 4 := by
      have e1 : R0 ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left hsR 4
      have e2 : 2 ≤ s ^ 4 := hs2.trans (Nat.le_self_pow (by norm_num) s)
      have e3 : A * s ≤ A * s ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) s)
      nlinarith
    have hbR : (((4 * (R0 ^ 4 + 2 + A * s)) ^ (3 * d) : ℕ) : ℝ)
        ≤ ((4 * (2 + A) : ℕ) : ℝ) ^ (3 * d) * (s : ℝ) ^ (12 * d) := by
      have := Nat.pow_le_pow_left hbs (3 * d)
      rw [mul_pow (4 * (2 + A)) (s ^ 4), ← pow_mul s 4, show 4 * (3 * d) = 12 * d by ring] at this
      exact_mod_cast this
    have hexp : Real.exp (-c8 / 2 * s)
        = Real.exp (-(c8 / 4) * s) * Real.exp (-(c8 / 4) * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hle : Real.exp (-(c8 / 4) * s) ≤ q * q ^ j := by
      rw [← pow_succ', hqd, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : (((j + 1) * R0 : ℕ) : ℝ) ≤ s := Nat.cast_le.2 hsj
      push_cast at this ⊢
      nlinarith
    have h1s := hR5 (s : ℝ) (by exact_mod_cast hsR)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hexp]
    calc (((4 * (R0 ^ 4 + 2 + A * s)) ^ (3 * d) : ℕ) : ℝ)
          * (D * (Real.exp (-(c8 / 4) * s) * Real.exp (-(c8 / 4) * s)))
        ≤ (((4 * (2 + A) : ℕ) : ℝ) ^ (3 * d) * (s : ℝ) ^ (12 * d))
          * (D * (Real.exp (-(c8 / 4) * s) * Real.exp (-(c8 / 4) * s))) :=
          mul_le_mul_of_nonneg_right hbR (mul_nonneg hD (by positivity))
      _ = K * ((s : ℝ) ^ (12 * d) * Real.exp (-(c8 / 4) * s)) * Real.exp (-(c8 / 4) * s) := by
          rw [hK]
          ring
      _ ≤ K * 1 * (q * q ^ j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1s hK0) hle (Real.exp_pos _).le
            (mul_nonneg hK0 zero_le_one)
      _ = K * q * q ^ j := by ring
  have hq1 : q < 1 := hR4.trans_lt (by norm_num)
  have hsum : Summable fun j : ℕ => K * q * q ^ j :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (mul_nonneg hK0 hq0)
    (pow_nonneg hq0 j)) hsum, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1,
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc K * q * (1 - q)⁻¹ ≤ (1 / 4) * 2 :=
        mul_le_mul hR3 this (inv_nonneg.2 (by linarith)) (by norm_num)
    _ = 2⁻¹ := by norm_num

/-- The sum over chains of independent events (l.1056-1062), for woven lists. -/
theorem PeierlsPiece_holds : PeierlsPiece := by
  intro hF d _ _ A _ c8 hc8 C8 R0min
  have := stepLaw_prob (d := d)
  have := (hF d).1
  set D := max C8 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  obtain ⟨R0, hR1, hR2, hρ⟩ := choose_R0 d A c8 D hc8 hD0 R0min
  refine ⟨R0, hR1, hR2, ?_⟩
  intro b
  set C11 : ℝ := 4 * ((R0 : ℝ) ^ 3 + 1 + A) with hC11
  have hC0 : 0 < C11 := by positivity
  set c : ℝ := c8 / (14 * C11) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, 1, fun Kev hdep hprob l x0 hl => ?_⟩
  rw [one_mul]
  set w : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (D * Real.exp (-c8 / 2 * (2 ^ j * R0 : ℕ)))
    with hw
  set adj : Site d × ℕ → Site d × ℕ → Prop :=
    fun q q' => supNorm (q.1 - q'.1) ≤ 3 * b q.2 + 3 * b q'.2 + 1 with hadj
  have h13 : ∀ j, 13 ≤ b j := fun j => by
    have : 2 ^ 4 ≤ R0 ^ 4 := Nat.pow_le_pow_left hR2 4
    simp only [b]
    omega
  have hbC : ∀ j, (b j : ℝ) ≤ C11 * (2 ^ j * R0 : ℕ) := by
    intro j
    have hs : 2 ≤ 2 ^ j * R0 := hR2.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have : b j ≤ 4 * (R0 ^ 3 + 1 + A) * (2 ^ j * R0) := by
      have e1 : R0 ^ 4 ≤ R0 ^ 3 * (2 ^ j * R0) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
      simp only [b]
      nlinarith
    rw [hC11]
    exact_mod_cast this
  -- the price of one chain
  have hprice : ∀ ch : List (Site d × ℕ),
      (ch.map fun q => wovenMeasure d (Kev q.2 q.1)).prod
        ≤ (ch.map fun q => w q.2).prod * ENNReal.ofReal
          (Real.exp (-c8 / 2 * (ch.map fun q => ((2 ^ q.2 * R0 : ℕ) : ℝ)).sum)) := by
    intro ch
    induction ch with
    | nil => simp
    | cons q ch ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have h1 : wovenMeasure d (Kev q.2 q.1)
          ≤ w q.2 * ENNReal.ofReal (Real.exp (-c8 / 2 * (2 ^ q.2 * R0 : ℕ))) := by
        refine (hprob q.2 q.1).trans ?_
        rw [hw]
        dsimp only
        rw [← ENNReal.ofReal_mul (mul_nonneg hD0 (Real.exp_pos _).le), mul_assoc,
          ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_right (le_max_left C8 0) (Real.exp_pos _).le).trans_eq ?_
        congr 2
        ring
      refine (mul_le_mul' h1 ih).trans_eq ?_
      rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring
  have hlen : ∀ ch : List (Site d × ℕ), l ≤ 7 * (ch.map fun q => b q.2).sum →
      Real.exp (-c8 / 2 * (ch.map fun q => ((2 ^ q.2 * R0 : ℕ) : ℝ)).sum)
        ≤ Real.exp (-c * l) := by
    intro ch h
    have hs : ∀ ch : List (Site d × ℕ), (((ch.map fun q => b q.2).sum : ℕ) : ℝ)
        ≤ C11 * (ch.map fun q => ((2 ^ q.2 * R0 : ℕ) : ℝ)).sum := by
      intro ch
      induction ch with
      | nil => simp
      | cons q ch ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
        exact add_le_add (hbC q.2) ih
    have h7 : (l : ℝ) ≤ 7 * (((ch.map fun q => b q.2).sum : ℕ) : ℝ) := by exact_mod_cast h
    refine Real.exp_le_exp.2 ?_
    have h8 := h7.trans (mul_le_mul_of_nonneg_left (hs ch) (by norm_num : (0 : ℝ) ≤ 7))
    have h9 := mul_le_mul_of_nonneg_left h8 hc0.le
    have e : c * (7 * (C11 * (ch.map fun q => ((2 ^ q.2 * R0 : ℕ) : ℝ)).sum))
        = c8 / 2 * (ch.map fun q => ((2 ^ q.2 * R0 : ℕ) : ℝ)).sum := by
      rw [hc]
      field_simp
      ring
    rw [e] at h9
    linarith
  -- the union over the chains
  set good : Site d × ℕ → List (Site d × ℕ) → Prop := fun q t =>
    (q :: t).Pairwise (fun q q' => Disjoint (nbox q.1 (b q.2)) (nbox q'.1 (b q'.2))) ∧
      x0 ∈ nbox q.1 (3 * b q.2) ∧ (q :: t).IsChain adj ∧
      l ≤ 7 * ((q :: t).map fun q => b q.2).sum with hgood
  have hsub : {ins | ∃ ch : List (Site d × ℕ), ch ≠ [] ∧ (∀ q ∈ ch, ins ∈ Kev q.2 q.1) ∧
        ch.Pairwise (fun q q' => Disjoint (nbox q.1 (b q.2)) (nbox q'.1 (b q'.2))) ∧
        (∀ q ∈ ch.head?, x0 ∈ nbox q.1 (3 * b q.2)) ∧
        ch.IsChain adj ∧ l ≤ 7 * (ch.map fun q => b q.2).sum}
      ⊆ ⋃ q, ⋃ t, {ins | good q t ∧ ∀ p ∈ q :: t, ins ∈ Kev p.2 p.1} := by
    rintro ins ⟨ch, hne, hK, hpw, hhead, hch, hle⟩
    cases ch with
    | nil => exact absurd rfl hne
    | cons q t =>
      exact Set.mem_iUnion.2 ⟨q, Set.mem_iUnion.2 ⟨t, ⟨hpw, hhead q rfl, hch, hle⟩, hK⟩⟩
  have hone : ∀ q t, wovenMeasure d {ins | good q t ∧ ∀ p ∈ q :: t, ins ∈ Kev p.2 p.1}
      ≤ (if x0 ∈ nbox q.1 (3 * b q.2) then w q.2 else 0)
        * (if (q :: t).IsChain adj then (t.map fun p => w p.2).prod else 0)
        * ENNReal.ofReal (Real.exp (-c * l)) := by
    intro q t
    by_cases h : good q t
    · have e : {ins | good q t ∧ ∀ p ∈ q :: t, ins ∈ Kev p.2 p.1}
          = {ins | ∀ p ∈ q :: t, ins ∈ Kev p.2 p.1} := by
        ext ins
        simp only [Set.mem_ofPred_eq, h, true_and]
      obtain ⟨hpw, hx, hch, hle⟩ := h
      rw [e, measure_all b Kev hdep _ hpw, ite_eq_left hx, ite_eq_left hch]
      refine (hprice _).trans ?_
      rw [List.map_cons (f := fun p : Site d × ℕ => w p.2), List.prod_cons]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hlen _ hle)) _
    · have e : {ins | good q t ∧ ∀ p ∈ q :: t, ins ∈ Kev p.2 p.1} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ins hi => h hi.1
      rw [e, measure_empty]
      exact zero_le
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum fun q => (measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum (hone q))).trans ?_
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  refine le_trans (mul_le_mul_left (?_ : _ ≤ (1 : ℝ≥0∞)) _) (one_mul _).le
  have h1 : ∀ q : Site d × ℕ, (if x0 ∈ nbox q.1 (3 * b q.2) then w q.2 else 0)
      * ∑' t : List (Site d × ℕ),
        (if (q :: t).IsChain adj then (t.map fun p => w p.2).prod else 0)
      ≤ (if x0 ∈ nbox q.1 (3 * b q.2) then 2 * (((b q.2 ^ d : ℕ) : ℝ≥0∞) * w q.2) else 0) := by
    intro q
    split
    · refine (mul_le_mul_right (chain_sum w b adj h13 (fun _ _ h => h) hρ q) _).trans_eq ?_
      ring
    · simp
  have h2 : ∀ j, ∑' z : Site d, (if x0 ∈ nbox z (3 * b j)
      then 2 * (((b j ^ d : ℕ) : ℝ≥0∞) * w j) else 0)
      ≤ 2 * (((b j ^ (3 * d) : ℕ) : ℝ≥0∞) * w j) := by
    intro j
    refine (sum_cube_le x0 (3 * b j) (fun z => x0 ∈ nbox z (3 * b j)) _ fun z hz => ?_).trans ?_
    · simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
      intro i
      have := hz i
      omega
    have hnat : (2 * (3 * b j) + 1) ^ d * b j ^ d ≤ b j ^ (3 * d) := by
      have h13j := h13 j
      have h3 : 2 * (3 * b j) + 1 ≤ b j ^ 2 := by nlinarith
      calc (2 * (3 * b j) + 1) ^ d * b j ^ d ≤ (b j ^ 2) ^ d * b j ^ d :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3 d)
        _ = b j ^ (3 * d) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
    have hcast := Nat.cast_le (α := ℝ≥0∞).2 hnat
    rw [Nat.cast_mul] at hcast
    calc _ = 2 * ((((2 * (3 * b j) + 1) ^ d : ℕ) : ℝ≥0∞) * ((b j ^ d : ℕ) : ℝ≥0∞)) * w j := by
          ring
      _ ≤ 2 * ((b j ^ (3 * d) : ℕ) : ℝ≥0∞) * w j :=
          mul_le_mul_left (mul_le_mul_right hcast 2) _
      _ = _ := by ring
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine (ENNReal.tsum_le_tsum h2).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right hρ _).trans_eq ?_
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

end SandpilePoint
