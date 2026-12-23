/-
Symmetry in final rotors: the trials and the conclusion of the good periods lemma.
`GoodPeriods` asks for one pair of periods, so three successes are enough: the second (type II) and the
third (type I) give the pair. The text counts a positive fraction of successes; its estimate is used
here as it stands.
-/
import FinalRotors.G9c

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory
open scoped ENNReal

/-- The state after some indices: the first index at which a trial is allowed again, the number of
trials and the number of successes. -/
structure TrialState where
  free : ℕ
  trials : ℕ
  succ : ℕ

/-- The data of the trials: the level of the square of an index, which squares admit a disk, and the
success set of a square for a requested type (`true` is type I). -/
structure Trials where
  level : ℕ → ℕ
  admit : ℕ → Z2 → Prop
  win : ℕ → Z2 → Bool → Set ℂ

open Classical in
/-- One index: a trial if the square admits a disk and `H` indices have passed; the requested
type alternates and the list advances on success only. -/
noncomputable def Trials.step (A : Trials) (H j : ℕ) (st : TrialState) (lam : ℂ) : TrialState :=
  if st.free ≤ j ∧ A.admit j (dyadOf (A.level j) lam) then
    ⟨j + H, st.trials + 1,
      st.succ + if lam ∈ A.win j (dyadOf (A.level j) lam) (decide (st.succ % 2 = 0)) then 1 else 0⟩
  else st

/-- The indices `j0, ..., j0 + m - 1` in increasing order. -/
noncomputable def Trials.run (A : Trials) (H j0 m : ℕ) (lam : ℂ) : TrialState :=
  (List.range m).foldl (fun st k => A.step H (j0 + k) st lam) ⟨j0, 0, 0⟩

/-- What the data must satisfy: the success set lies in its square, is decided at level `level (j + H)`,
and has at least the fraction `p` of the square when the square admits a disk. -/
structure Trials.Fair (A : Trials) (H : ℕ) (p : ℝ) : Prop where
  mono : Monotone A.level
  sub : ∀ j a t, A.win j a t ⊆ dyad (A.level j) a
  decided : ∀ j a t lam z, dyadOf (A.level (j + H)) lam = dyadOf (A.level (j + H)) z →
    (lam ∈ A.win j a t ↔ z ∈ A.win j a t)
  large : ∀ j a t, A.admit j a →
    ENNReal.ofReal p * volume (dyad (A.level j) a) ≤ volume (A.win j a t)

/-- The exponential supermartingale, with `e^{c₁} (1 - p + p e^{-1}) = 1`. -/
def successExp : Prop :=
  ∀ (A : Trials) (H j0 m : ℕ) (p : ℝ), 1 ≤ H → 0 < p → p ≤ 1 → A.Fair H p →
    ∫⁻ lam in usq, ENNReal.ofReal
        (Real.exp (-Real.log (1 - p * (1 - Real.exp (-1))) * (A.run H j0 m lam).trials
          - (A.run H j0 m lam).succ)) ≤ 1

open Classical in
/-- Each trial blocks at most `H` indices, and three successes give a success of
type II followed, `H` indices later or more, by one of type I. -/
def trialFacts : Prop :=
  ∀ (A : Trials) (H j0 m : ℕ) (lam : ℂ), 1 ≤ H →
    ((Finset.range m).filter fun k => A.admit (j0 + k) (dyadOf (A.level (j0 + k)) lam)).card
        ≤ H * (A.run H j0 m lam).trials ∧
    (3 ≤ (A.run H j0 m lam).succ →
      ∃ a b : ℕ, j0 ≤ a ∧ a + H ≤ b ∧ b < j0 + m ∧
        A.admit a (dyadOf (A.level a) lam) ∧ A.admit b (dyadOf (A.level b) lam) ∧
        lam ∈ A.win a (dyadOf (A.level a) lam) false ∧ lam ∈ A.win b (dyadOf (A.level b) lam) true)

/-- The points whose whole square of level `n` lies in `B`. -/
def inner (n : ℕ) (B : Set ℂ) : Set ℂ := {lam | dyad n (dyadOf n lam) ⊆ B}

/-- The squares of index `j + H` inside the subdisk cover a fixed part `p` of the
square of index `j` (they cover half the subdisk). `H` can be taken as large as `K0` asks. -/
def winArea : Prop :=
  ∀ (σ : ℝ), 0 < σ → σ ≤ 1 / 2 → ∀ D : ℕ, 8 ≤ D → ∃ (H0 : ℕ) (p : ℝ), 0 < p ∧ p ≤ 1 ∧
    ∀ H j : ℕ, H0 ≤ H → D + 3 ≤ j → ∀ (q a : Z2) (z : ℂ), 0 < ‖toC q‖ → ‖toC q‖ ≤ 2 ^ (j + 1) →
      Metric.closedBall z (σ ^ 5 / (10 * ‖toC q‖ ^ 2)) ⊆ dyad (sqLevel D j) a →
      ENNReal.ofReal p * volume (dyad (sqLevel D j) a)
        ≤ volume (inner (sqLevel D (j + H)) (Metric.closedBall z (σ ^ 5 / (10 * ‖toC q‖ ^ 2))))

/-- Choose the disk of each square, take `H` with `2^{H - D - 1} ≥ K0`, `j0` the
first and `m` the number of scales with `L* r^{1/1000} ≤ 2^j ≤ r^{1/500} / 2`; three exceptional sets
(`badMeasure`, `centralMany`, the trials) and `shiftArea` at `S0 r`. -/
def goodAssembly : Prop :=
  badMeasure → centralMany → diskFromCentral → subdisk → winArea → successExp → trialFacts → shiftArea →
    ∃ c0 Cs : ℝ, GoodPeriods c0 Cs

/-! ### The assembly: four statements and the union bound -/

/-- A disk chosen for a square and a type: the fraction of `HasDisk` and a centre as in `subdisk`,
with `p = (q, m, z)`. -/
def TrialDisk (σ : ℝ) (D j : ℕ) (a : Z2) (t : Bool) (p : Z2 × Z2 × ℂ) : Prop :=
  (2 : ℝ) ^ j / 2 ^ D ≤ ‖toC p.1‖ ∧ ‖toC p.1‖ ≤ 2 ^ (j + 1) ∧
    IsCoprime (gi p.2.1) (star (gi p.1)) ∧ Dioph ((2 : ℝ) ^ (-(4 * (D : ℤ)))) p.1 p.2.1 ∧
    Metric.closedBall p.2.2 (σ ^ 5 / (10 * ‖toC p.1‖ ^ 2)) ⊆ dyad (sqLevel D j) a ∧
    ∀ lam ∈ Metric.closedBall p.2.2 (σ ^ 5 / (10 * ‖toC p.1‖ ^ 2)),
      σ ^ 3 ≤ epsOf lam p.1 p.2.1 ∧ epsOf lam p.1 p.2.1 ≤ 2 * σ ^ 3 ∧ OffDiag t σ lam p.1 p.2.1

open Classical in
/-- The trials of the good periods lemma, with one fixed choice of disk for each square and type. -/
noncomputable def goodTrials (σ : ℝ) (D H : ℕ) : Trials where
  level := sqLevel D
  admit j a := D + 3 ≤ j ∧ HasDisk D j a
  win j a t :=
    if h : D + 3 ≤ j ∧ ∃ p, TrialDisk σ D j a t p then
      inner (sqLevel D (j + H))
        (Metric.closedBall h.2.choose.2.2 (σ ^ 5 / (10 * ‖toC h.2.choose.1‖ ^ 2)))
    else ∅

/-- These trials are fair, and a success gives the fraction of its type at its scale. -/
def diskTrials : Prop :=
  subdisk → winArea → ∀ σ : ℝ, 0 < σ → σ ≤ 1 / 2 → ∀ D : ℕ, 8 ≤ D → ∃ (H0 : ℕ) (p : ℝ), 0 < p ∧ p ≤ 1 ∧
    ∀ H : ℕ, H0 ≤ H → (goodTrials σ D H).Fair H p ∧
      ∀ (j : ℕ) (lam : ℂ) (t : Bool), lam ∈ (goodTrials σ D H).win j (dyadOf (sqLevel D j) lam) t →
        ∃ q m : Z2, (2 : ℝ) ^ j / 2 ^ D ≤ ‖toC q‖ ∧ ‖toC q‖ ≤ 2 ^ (j + 1) ∧
          IsCoprime (gi m) (star (gi q)) ∧ σ ^ 3 ≤ epsOf lam q m ∧ epsOf lam q m ≤ 2 * σ ^ 3 ∧
          OffDiag t σ lam q m ∧ Dioph ((2 : ℝ) ^ (-(4 * (D : ℤ)))) q m

open Classical in
/-- Markov's inequality applied to `successExp`, with the number of
trials bounded below by `trialFacts`. The run depends on finitely many dyadic digits, hence is
measurable. -/
def fewSuccesses : Prop :=
  successExp → trialFacts → ∀ (A : Trials) (H j0 m : ℕ) (p : ℝ), 1 ≤ H → 0 < p → p ≤ 1 → A.Fair H p →
    volume {lam ∈ usq | (A.run H j0 m lam).succ < 3 ∧
        m ≤ 10 * ((Finset.range m).filter fun k =>
          A.admit (j0 + k) (dyadOf (A.level (j0 + k)) lam)).card}
      ≤ ENNReal.ofReal (Real.exp (2 - -Real.log (1 - p * (1 - Real.exp (-1))) * m / (10 * H)))

/-- The range of scales: for large `r` there are enough scales with
`2^D r^{1/1000} ≤ 2^j ≤ r^{1/500} / 2`. -/
def scaleRange : Prop :=
  ∀ D : ℕ, ∀ᶠ r : ℝ in Filter.atTop, ∃ j0 m : ℕ, D + 3 ≤ j0 ∧ 1 ≤ m ∧ j0 + m ≤ 4 * m ∧
    Real.log r / 1000 ≤ m ∧ 5 ≤ r ^ ((1 : ℝ) / 1000) ∧
    ∀ j : ℕ, j0 ≤ j → j < j0 + m →
      (2 : ℝ) ^ D * r ^ ((1 : ℝ) / 1000) ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ r ^ ((1 : ℝ) / 500) / 2

/-- `shiftArea` at the scale `S0 r`. -/
def shiftAtS0 : Prop :=
  shiftArea → ∃ Cs C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in Filter.atTop,
    volume {lam ∈ usq | ¬ Shift Cs (S0 r) lam} ≤ ENNReal.ofReal (C * r ^ (-((1 : ℝ) / 120)))

theorem exp_le_rpow_neg {r γ a x : ℝ} (hr : 1 ≤ r) (hγ : γ ≤ a) (hx : x ≤ -(a * Real.log r)) :
    Real.exp x ≤ r ^ (-γ) := by
  rw [Real.rpow_def_of_pos (lt_of_lt_of_le one_pos hr), Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_right hγ (Real.log_nonneg hr)
  linarith

open Classical in
theorem goodAssembly_of (h1 : diskTrials) (h2 : fewSuccesses) (h3 : scaleRange) (h4 : shiftAtS0) :
    goodAssembly := by
  intro hbad hcen hdisk hsub hwin hexp hfacts hshift
  obtain ⟨D, hD8, hbadD⟩ := hbad
  obtain ⟨Cs, Cf, hCf, hsh⟩ := h4 hshift
  refine ⟨(2 : ℝ) ^ (-(4 * (D : ℤ))), Cs, by positivity, 1 / 2, by norm_num, fun σ hσ hσ2 K0 _ => ?_⟩
  obtain ⟨H0, p, hp, hp1, htr⟩ := h1 hsub hwin σ hσ hσ2 D hD8
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K0 (one_lt_two (α := ℝ))
  set H := max H0 (D + 1 + n) with hH
  have hH1 : 1 ≤ H := by omega
  obtain ⟨hfair, hsucc⟩ := htr H (le_max_left _ _)
  set c1 := -Real.log (1 - p * (1 - Real.exp (-1))) with hc1
  have hc1pos : 0 < c1 := by
    have he1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    have he0 := Real.exp_pos (-1)
    have hle : p * (1 - Real.exp (-1)) ≤ 1 - Real.exp (-1) := mul_le_of_le_one_left (by linarith) hp1
    have hlt : 0 < p * (1 - Real.exp (-1)) := mul_pos hp (by linarith)
    rw [hc1, neg_pos]
    exact Real.log_neg (by linarith) (by linarith)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set γ := min (min ((1 : ℝ) / 64000) (Real.log 2 / 800000))
    (min (c1 / (10 * H) / 1000) ((1 : ℝ) / 120)) with hγ
  have hγpos : 0 < γ :=
    lt_min (lt_min (by norm_num) (div_pos hlog2 (by norm_num)))
      (lt_min (div_pos (div_pos hc1pos (by positivity)) (by norm_num)) (by norm_num))
  refine ⟨γ, 1 + 1 + Real.exp 2 + Cf, hγpos, ?_⟩
  filter_upwards [h3 D, hsh, Filter.eventually_ge_atTop (1 : ℝ)] with r hrg hshr hr
  obtain ⟨j0, m, hj0, hm, hjm, hlog, h5, hrange⟩ := hrg
  set A := goodTrials σ D H with hA
  set E1 := {lam ∈ usq | 8 * ((Finset.range m).filter fun k =>
    Central (sqLevel D j0 + 2 * k) lam).card < m} with hE1
  set E2 := {lam ∈ usq | m ≤ 100 * ((Finset.Ico j0 (j0 + m)).filter fun j =>
    Witnessed D j lam).card} with hE2
  set E3 := {lam ∈ usq | (A.run H j0 m lam).succ < 3 ∧ m ≤ 10 * ((Finset.range m).filter fun k =>
    A.admit (j0 + k) (dyadOf (A.level (j0 + k)) lam)).card} with hE3
  set E4 := {lam ∈ usq | ¬ Shift Cs (S0 r) lam} with hE4
  have hsubset : {lam : ℂ | 0 ≤ lam.re ∧ lam.re < 1 ∧ 0 ≤ lam.im ∧ lam.im < 1 ∧
      ¬ ∃ q₁ m₁ q₂ m₂, GoodPair σ K0 ((2 : ℝ) ^ (-(4 * (D : ℤ)))) Cs r lam q₁ m₁ q₂ m₂}
      ⊆ E1 ∪ E2 ∪ E3 ∪ E4 := by
    rintro lam ⟨ha, hb, hc, hd, hno⟩
    have hu : lam ∈ usq := ⟨ha, hb, hc, hd⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hnot
    apply hno
    have hcentral : m ≤ 8 * ((Finset.range m).filter fun k =>
        Central (sqLevel D j0 + 2 * k) lam).card := le_of_not_gt fun h => n1 ⟨hu, h⟩
    have hwit : 100 * ((Finset.Ico j0 (j0 + m)).filter fun j => Witnessed D j lam).card < m :=
      lt_of_not_ge fun h => n2 ⟨hu, h⟩
    have hs : Shift Cs (S0 r) lam := by_contra fun h => n4 ⟨hu, h⟩
    have hlevel : ∀ k, sqLevel D (j0 + k) = sqLevel D j0 + 2 * k := fun k => by
      unfold sqLevel; omega
    have hcount : ((Finset.range m).filter fun k => Central (sqLevel D j0 + 2 * k) lam).card
        ≤ ((Finset.range m).filter fun k =>
            A.admit (j0 + k) (dyadOf (A.level (j0 + k)) lam)).card
          + ((Finset.range m).filter fun k => Witnessed D (j0 + k) lam).card := by
      refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le _ _)
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hw : Witnessed D (j0 + k) lam
      · exact Or.inr ⟨hk.1, hw⟩
      · have had : D + 3 ≤ j0 + k ∧ HasDisk D (j0 + k) (dyadOf (sqLevel D (j0 + k)) lam) :=
          ⟨by omega, hdisk D (j0 + k) hD8 (by omega) lam (by rw [hlevel]; exact hk.2) hw⟩
        exact Or.inl ⟨hk.1, had⟩
    have hmove : ((Finset.range m).filter fun k => Witnessed D (j0 + k) lam).card
        ≤ ((Finset.Ico j0 (j0 + m)).filter fun j => Witnessed D j lam).card := by
      refine Finset.card_le_card_of_injOn (fun k => j0 + k) (fun k hk => ?_)
        (fun a _ b _ h => Nat.add_left_cancel h)
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨by dsimp only; omega, hk.2⟩
    have hadm : m ≤ 10 * ((Finset.range m).filter fun k =>
        A.admit (j0 + k) (dyadOf (A.level (j0 + k)) lam)).card := by omega
    have h3s : 3 ≤ (A.run H j0 m lam).succ := le_of_not_gt fun h => n3 ⟨hu, h, hadm⟩
    obtain ⟨a, b, haj, hab, hbm, _, _, wa, wb⟩ := (hfacts A H j0 m lam hH1).2 h3s
    obtain ⟨q₂, m₂, l2, u2, cop2, e2, f2, off2, dio2⟩ := hsucc a lam false wa
    obtain ⟨q₁, m₁, l1, u1, cop1, e1, f1, off1, dio1⟩ := hsucc b lam true wb
    have hD0 : (0 : ℝ) < 2 ^ D := by positivity
    have low : ∀ j, j0 ≤ j → j < j0 + m → r ^ ((1 : ℝ) / 1000) ≤ 2 ^ j / 2 ^ D := by
      intro j hj hj'
      rw [le_div_iff₀ hD0, mul_comm]
      exact (hrange j hj hj').1
    have low1 := (low b (by omega) hbm).trans l1
    have low2 := (low a haj (by omega)).trans l2
    have up1 : ‖toC q₁‖ ≤ r ^ ((1 : ℝ) / 500) := by
      have := (hrange b (by omega) hbm).2
      rw [pow_succ] at u1
      linarith
    have ratio : K0 * ‖toC q₂‖ ≤ ‖toC q₁‖ := by
      refine le_trans ?_ l1
      rw [le_div_iff₀ hD0]
      calc K0 * ‖toC q₂‖ * 2 ^ D ≤ 2 ^ n * 2 ^ (a + 1) * 2 ^ D :=
            mul_le_mul_of_nonneg_right (mul_le_mul hn.le u2 (norm_nonneg _) (by positivity)) hD0.le
        _ = 2 ^ (n + (a + 1) + D) := by ring
        _ ≤ 2 ^ b := pow_le_pow_right₀ one_le_two (by omega)
    exact ⟨q₁, m₁, q₂, m₂, ⟨h5.trans low1, cop1, e1, f1, off1, dio1⟩,
      ⟨h5.trans low2, cop2, e2, f2, off2, dio2⟩, low2, up1, ratio, hs⟩
  have B1 : volume E1 ≤ ENNReal.ofReal (1 * r ^ (-γ)) := by
    refine (hcen (sqLevel D j0) m).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [one_mul]
    refine exp_le_rpow_neg hr (a := 1 / 64000) ((min_le_left _ _).trans (min_le_left _ _)) ?_
    linarith
  have B2 : volume E2 ≤ ENNReal.ofReal (1 * r ^ (-γ)) := by
    refine (hbadD D le_rfl j0 m hm hjm).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [one_mul, Real.rpow_def_of_pos two_pos]
    refine exp_le_rpow_neg hr (a := Real.log 2 / 800000)
      ((min_le_left _ _).trans (min_le_right _ _)) ?_
    have := mul_le_mul_of_nonneg_left hlog hlog2.le
    linarith
  have B3 : volume E3 ≤ ENNReal.ofReal (Real.exp 2 * r ^ (-γ)) := by
    refine (h2 hexp hfacts A H j0 m p hH1 hp hp1 hfair).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hc1, sub_eq_add_neg, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine exp_le_rpow_neg hr (a := c1 / (10 * H) / 1000)
      ((min_le_right _ _).trans (min_le_left _ _)) ?_
    have hk : 0 ≤ c1 / (10 * H) := (div_pos hc1pos (by positivity)).le
    have h := mul_le_mul_of_nonneg_left hlog hk
    have e1 : c1 * m / (10 * H) = c1 / (10 * H) * m := by ring
    have e2 : c1 / (10 * H) / 1000 * Real.log r = c1 / (10 * H) * (Real.log r / 1000) := by ring
    rw [e1, e2]
    linarith
  have B4 : volume E4 ≤ ENNReal.ofReal (Cf * r ^ (-γ)) := by
    refine hshr.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCf))
    exact Real.rpow_le_rpow_of_exponent_le hr
      (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _)))
  have hr0 : (0 : ℝ) ≤ r ^ (-γ) := Real.rpow_nonneg (le_trans zero_le_one hr) _
  refine (measure_mono hsubset).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add B1 B2)) B3)) B4).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hCf hr0)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The good periods lemma, in the form `GoodPeriods`. -/
theorem goodPeriods_of (h : goodAssembly) (h1 : badMeasure) (h2 : centralMany) (h3 : diskFromCentral)
    (h4 : subdisk) (h5 : winArea) (h6 : successExp) (h7 : trialFacts) (h8 : shiftArea) :
    ∃ c0 Cs : ℝ, GoodPeriods c0 Cs :=
  h h1 h2 h3 h4 h5 h6 h7 h8

end FinalRotors
