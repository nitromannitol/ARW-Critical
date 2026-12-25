import StoredChipsShape.Claims
import StoredChipsThreshold.KilledWalkGreenBounds
import StoredChipsThreshold.WalksAfterStacks

/-!
The two walk estimates behind equation (pot), S l.379-383, for `n` particles at the origin killed
outside the box of side about `2 J R`. The visits of the walks from the origin have the tolerance
`ε (n G(0,x) + R^2)`, those of the walks that carry the terminal particles on have the tolerance
`ε R^2`. Each fails with probability at most `2 exp (-c R)`, so by Borel-Cantelli almost surely both
hold at all sites of the box for all large `n`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)
open StoredChips.Shape (scale source)
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

/-! ### The scale and the box -/

/-- For `n ≥ 1` the scale `R = n^(1/d)` lies between `1` and `n`, and `R^d = n`. -/
lemma scale_facts [NeZero d] {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ scale d n ∧ scale d n ^ d = n ∧ scale d n ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  unfold scale
  exact ⟨Real.one_le_rpow hn' (by positivity),
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (NeZero.ne d),
    Real.rpow_le_self_of_one_le hn' (inv_le_one_of_one_le₀ hd)⟩

/-- The killing box is a cube whose side is at most `2 (J + 1) R`. -/
lemma killBox_facts [NeZero d] {J n : ℕ} (hJ : 1 ≤ J) (hn : 1 ≤ n) :
    ∃ (m : ℕ) (z : Site d), 1 ≤ m ∧ killBox d J n = shift d z (cube d m) ∧
      (m : ℝ) ≤ 2 * (J + 1) * scale d n ∧ 0 < gBound d m ∧
      gBound d m ≤ 4 * (J + 1) * scale d n ∧ (0 : Site d) ∈ killBox d J n ∧
      ((killBox d J n).card : ℝ) ≤ (2 * (J + 1)) ^ d * n := by
  obtain ⟨hS, hSd, -⟩ := scale_facts (d := d) hn
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hpos : 0 < (J : ℝ) * scale d n := mul_pos (by linarith) (by linarith)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈(J : ℝ) * scale d n⌉₊ := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact Nat.ceil_pos.2 hpos
  have hLS : (L : ℝ) ≤ (J + 1) * scale d n := by
    have := Nat.ceil_lt_add_one hpos.le
    rw [← hL] at this
    linarith
  have hV : killBox d J n = centred 0 L := by rw [killBox, hL]
  have hm1 : 1 ≤ 2 * L - 1 := by omega
  have hm1' : (1 : ℝ) ≤ ((2 * L - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
  have hmL : ((2 * L - 1 : ℕ) : ℝ) ≤ 2 * L := by exact_mod_cast (show 2 * L - 1 ≤ 2 * L by omega)
  have hmS : ((2 * L - 1 : ℕ) : ℝ) ≤ 2 * (J + 1) * scale d n := by linarith
  refine ⟨2 * L - 1, fun i => (0 : Site d) i - ((L : ℤ) - 1), hm1, ?_, hmS, ?_, ?_, ?_, ?_⟩
  · rw [hV]
    exact centred_eq_shift 0 hL1
  · unfold gBound
    split_ifs
    · linarith
    · exact Real.log_pos (by linarith)
  · unfold gBound
    split_ifs
    · linarith
    · have := Real.log_le_self (show (0 : ℝ) ≤ 2 * ((2 * L - 1 : ℕ) : ℝ) by linarith)
      linarith
  · rw [hV]
    simp only [centred, Fintype.mem_piFinset, Finset.mem_Ioo, Pi.zero_apply]
    exact fun _ => by omega
  · have hcard : (killBox d J n).card ≤ (2 * L) ^ d := by
      rw [hV]
      unfold StoredChips.centred
      rw [Fintype.card_piFinset]
      refine le_trans (Finset.prod_le_prod (g := fun _ => 2 * L) fun i _ => ?_) (by simp)
      rw [Int.card_Ioo]
      omega
    calc ((killBox d J n).card : ℝ) ≤ (((2 * L) ^ d : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (2 * (L : ℝ)) ^ d := by simp
      _ ≤ (2 * (J + 1) * scale d n) ^ d :=
        pow_le_pow_left₀ (by positivity) (by linarith) d
      _ = (2 * (J + 1)) ^ d * n := by rw [mul_pow, hSd]

/-- The Green function of the box from the origin is nonnegative and at most of order `R`. -/
lemma green_box_le (h0 : KilledWalkGreenBounds) (d : ℕ) [NeZero d] {J : ℕ} (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x,
      0 ≤ greenAt d (killBox d J n) 0 x ∧ greenAt d (killBox d J n) 0 x ≤ C * scale d n := by
  obtain ⟨C, hC, hG⟩ := (h0 d).1
  refine ⟨C * (4 * (J + 1)), by positivity, fun n hn x => ?_⟩
  obtain ⟨m, z, hm1, hV, -, -, hg, -, -⟩ := killBox_facts (d := d) hJ hn
  obtain ⟨h₁, h₂⟩ := (hG m hm1 z _ hV.subset).2 0 x
  refine ⟨h₁, h₂.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hg hC.le

/-! ### The two bad events -/

/-- The visits at `x` of the walks from the origin are not within `ε (n G(0,x) + R^2)` of their mean
`n G(0,x)`. -/
def firstBad (R : Rule) (J n : ℕ) (ε : ℝ) (x : Site d) : Set (Env R d) :=
  {ω | ¬ ∃ r : ℕ, walkVisits (killBox d J n) (source d n) ω.1 x = r ∧
    |(r : ℝ) - n * greenAt d (killBox d J n) 0 x|
      ≤ ε * (n * greenAt d (killBox d J n) 0 x + scale d n ^ 2)}

/-- The visits at `x` of the walks from the terminal heights, on the directions that are left, are
not within `ε R^2` of the potential of these heights. -/
def secondBad (R : Rule) (J n : ℕ) (ε : ℝ) (x : Site d) : Set (Env R d) :=
  {ω | ¬ ∃ r : ℕ,
    walkVisits (killBox d J n) (fun y => (terminal (killBox d J n) (source d n) ω y : ℕ))
        (after ω.1 (madeJumps (killBox d J n) (source d n) ω)) x = r ∧
      |(r : ℝ) - gpot (killBox d J n) (boxEta J n ω) x| ≤ ε * scale d n ^ 2}

/-- The exponent for the tolerance `ε (w + S^2)`, where `w` is the mean. -/
lemma mean_exponent {c ε a g w S : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (ha : 0 < a) (hS : 0 < S)
    (hg : 0 < g) (hga : g ≤ a * S) (hw : 0 ≤ w) :
    c * ε ^ 2 / (a * (1 + ε)) * S
      ≤ c * (ε * (w + S ^ 2)) ^ 2 / (g * (w + ε * (w + S ^ 2))) := by
  have hS2 : 0 < S ^ 2 := by positivity
  have hden : 0 < g * (w + ε * (w + S ^ 2)) := by positivity
  rw [le_div_iff₀ hden]
  have h₁ : g * (w + ε * (w + S ^ 2)) ≤ a * S * ((1 + ε) * (w + S ^ 2)) :=
    mul_le_mul hga (by nlinarith) (by positivity) (by positivity)
  have h₂ : c * ε ^ 2 / (a * (1 + ε)) * S * (a * S * ((1 + ε) * (w + S ^ 2)))
      = c * ε ^ 2 * (S ^ 2 * (w + S ^ 2)) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  calc c * ε ^ 2 / (a * (1 + ε)) * S * (g * (w + ε * (w + S ^ 2)))
      ≤ c * ε ^ 2 / (a * (1 + ε)) * S * (a * S * ((1 + ε) * (w + S ^ 2))) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = c * ε ^ 2 * (S ^ 2 * (w + S ^ 2)) := h₂
    _ ≤ c * ε ^ 2 * ((w + S ^ 2) * (w + S ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by positivity)
    _ = c * (ε * (w + S ^ 2)) ^ 2 := by ring

/-- Both events have probability at most `2 exp (-c R)`. -/
lemma walk_bad_le (h0 : KilledWalkGreenBounds) (h10 : VisitDeviation) (h1 : JumpCountEquation)
    (hb : FreshAfterStabilization) (R : Rule) [NeZero d] {J : ℕ}
    (hJ : 1 ≤ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ killBox d J n,
      stackLaw R d (fun _ => 0) (firstBad R J n ε x)
          ≤ ENNReal.ofReal (2 * Real.exp (-(c * scale d n))) ∧
        stackLaw R d (fun _ => 0) (secondBad R J n ε x)
          ≤ ENNReal.ofReal (2 * Real.exp (-(c * scale d n))) := by
  obtain ⟨CG, hCG, hG⟩ := (h0 d).1
  have hsym := (h0 d).2.1
  obtain ⟨c, hc, hw⟩ := h10 d
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 * (J + 1) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = R.B * (CG * (2 * (J + 1)) ^ 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = c * ε ^ 2 / (a * (1 + ε)) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = c * ε ^ 2 / (a * (K + ε)) := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  refine ⟨min c₁ c₂, lt_min hc₁0 hc₂0, fun n hn x hx => ?_⟩
  have hdir : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hch : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw; infer_instance
  have hht : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
    unfold heightLaw; infer_instance
  obtain ⟨m, z, hm1, hV, hmS, hg0, hgS, h0V, -⟩ := killBox_facts (d := d) hJ hn
  have hS0 : 0 < scale d n := lt_of_lt_of_le one_pos (scale_facts hn).1
  rw [← ha] at hgS
  obtain ⟨hlife, hgreen⟩ := hG m hm1 z _ hV.subset
  have hw' := hw m hm1 z
  simp only [← hV] at hw'
  have hexp : ∀ c₀ E : ℝ, min c₁ c₂ ≤ c₀ → c₀ * scale d n ≤ E →
      ENNReal.ofReal (2 * Real.exp (-E))
        ≤ ENNReal.ofReal (2 * Real.exp (-(min c₁ c₂ * scale d n))) := fun c₀ E h₁ h₂ =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      ((mul_le_mul_of_nonneg_right h₁ hS0.le).trans h₂))) (by norm_num))
  constructor
  · have hpot : gpot (killBox d J n) (fun y => (source d n y : ℝ)) x
        = n * greenAt d (killBox d J n) 0 x := by
      rw [gpot_eq_sum _ _ hx, Finset.sum_eq_single 0]
      · rw [source, Pi.single_eq_same, hsym _ x 0, mul_comm]
      · intro y _ hy
        rw [source, Pi.single_eq_of_ne hy, Nat.cast_zero, mul_zero]
      · exact fun h => absurd h0V h
    have hw0 : 0 ≤ (n : ℝ) * greenAt d (killBox d J n) 0 x :=
      mul_nonneg (Nat.cast_nonneg n) (hgreen 0 x).1
    have hwalk := hw' (source d n) x hx
      (ε * (n * greenAt d (killBox d J n) 0 x + scale d n ^ 2))
      (mul_pos hε (add_pos_of_nonneg_of_pos hw0 (pow_pos hS0 2)))
    rw [hpot] at hwalk
    have hmean := mean_exponent hc.le hε ha0 hS0 hg0 hgS hw0
    rw [← hc₁] at hmean
    refine le_trans ?_ (hwalk.trans (hexp c₁ _ (min_le_left _ _) hmean))
    have hmap : (stackLaw R d fun _ => 0).map Prod.fst = dirLaw d := by
      unfold stackLaw
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← hmap]
    refine (measure_mono ?_).trans (Measure.le_map_apply measurable_fst.aemeasurable _)
    exact fun ω hω => hω
  · have hA : ∀ κ : killBox d J n → Fin (R.B + 1), MeasurableSet {e : DirSt d | ¬ ∃ r : ℕ,
        walkVisits (killBox d J n) (fun y => (extend κ 0 y).val) e x = r ∧
          |(r : ℝ) - gpot (killBox d J n) (fun y => ((extend κ 0 y).val : ℝ)) x|
            ≤ ε * scale d n ^ 2} := fun κ =>
      (Characters.measurable_walk h1 (killBox d J n) (fun y => (extend κ 0 y).val) x)
        (MeasurableSet.of_discrete (s := {v : ℕ∞ | ¬ ∃ r : ℕ, v = r ∧
          |(r : ℝ) - gpot (killBox d J n) (fun y => ((extend κ 0 y).val : ℝ)) x|
            ≤ ε * scale d n ^ 2}))
    refine le_trans (measure_mono ?_) (stackLaw_after_le h1 hb R (killBox d J n) (source d n)
      (fun _ => 0) _ hA (ENNReal.ofReal (2 * Real.exp (-(min c₁ c₂ * scale d n)))) fun κ => ?_)
    · intro ω hω
      set κ : killBox d J n → Fin (R.B + 1) :=
        fun y => terminal (killBox d J n) (source d n) ω y with hκ
      have hstart : ∀ y ∈ killBox d J n, (terminal (killBox d J n) (source d n) ω y : ℕ)
          = (extend κ 0 y).val := fun y hy => by rw [RawWalks.extend_of_mem κ 0 hy]
      have hg : gpot (killBox d J n) (boxEta J n ω) x
          = gpot (killBox d J n) (fun y => ((extend κ 0 y).val : ℝ)) x := by
        rw [gpot_eq_sum _ _ hx, gpot_eq_sum _ _ hx]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [← hstart y hy, boxEta, ite_eq_left hy]
      show ¬ ∃ r : ℕ, walkVisits (killBox d J n) (fun y => (extend κ 0 y).val)
        (after ω.1 (madeJumps (killBox d J n) (source d n) ω)) x = r ∧ _
      rw [← Characters.walk_congr (killBox d J n) _ _ _ hstart, ← hg]
      exact hω
    · have hle : ∀ y, ((extend κ 0 y).val : ℝ) ≤ R.B := fun y => by
        exact_mod_cast Nat.le_of_lt_succ (extend κ 0 y).2
      have hw0 : 0 ≤ gpot (killBox d J n) (fun y => ((extend κ 0 y).val : ℝ)) x := by
        rw [gpot_eq_sum _ _ hx]
        exact Finset.sum_nonneg fun y _ => mul_nonneg (hgreen x y).1 (Nat.cast_nonneg _)
      have hwK : gpot (killBox d J n) (fun y => ((extend κ 0 y).val : ℝ)) x
          ≤ K * scale d n ^ 2 := by
        have h₁ : gpot (killBox d J n) (fun y => ((extend κ 0 y).val : ℝ)) x
            ≤ R.B * gpot (killBox d J n) 1 x := by
          rw [gpot_eq_sum _ _ hx, gpot_eq_sum _ 1 hx, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Pi.one_apply, mul_one, mul_comm (R.B : ℝ)]
          exact mul_le_mul_of_nonneg_left (hle y) (hgreen x y).1
        have h₂ : (m : ℝ) ^ 2 ≤ (2 * (J + 1) * scale d n) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hmS 2
        calc gpot (killBox d J n) (fun y => ((extend κ 0 y).val : ℝ)) x
            ≤ R.B * gpot (killBox d J n) 1 x := h₁
          _ ≤ R.B * (CG * (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (hlife x).2 (Nat.cast_nonneg _)
          _ ≤ R.B * (CG * (2 * (J + 1) * scale d n) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hCG.le) (Nat.cast_nonneg _)
          _ = K * scale d n ^ 2 := by rw [hK]; ring
      have hmean := walk_exponent hc.le hε hK0 ha0 hS0 hg0 hgS hw0 hwK
      rw [← hc₂] at hmean
      exact (hw' (fun y => (extend κ 0 y).val) x hx (ε * scale d n ^ 2) (by positivity)).trans
        (hexp c₂ _ (min_le_right _ _) hmean)

end HeightStacks.Shape
