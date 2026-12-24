/-
Cut of `ThreeProbStmt` of `UpperReturns.lean` (l.263) into three pieces:
  `SquareUpperStmt` 200  the returns through the three sites of a square have at most the weights
                         `squareSum`, up to `tau^3`
  `SquareLowerStmt` 250  and at least these weights (the overlaps of the events)
  `OtherRetStmt` 220     the other short returns are negligible
`threeProbStmt_of_cut` proves `ThreeProbStmt` from them.

A square is `(v, v+e, v+e+f, v+f)` with `e` and `f` along different axes.  No piece has to prove
that the events are summable or measurable: they are inside `Held v 0`, whose probabilities are
summable by `ConservGoal`, and the assembly uses only monotonicity and subadditivity.
-/
import HighDimSeeded.UpperReturns
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

/-- The first release comes back using only the three other sites of some square at `v`. -/
def SquareRet {d : ℕ} (v : Site d) (κ : KEnv d) : Prop :=
  ∃ e f : Fin d × Bool, f.1 ≠ e.1 ∧ RetAt v 0 {nbr v e, nbr (nbr v e) f, nbr v f} κ

/-- The returns through a square which are not counted before. -/
def NewSquareRet {d : ℕ} (v : Site d) (κ : KEnv d) : Prop :=
  Held v 0 κ ∧ SquareRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ

/-- The short returns which are neither counted before nor through a square. -/
def OtherRet {d : ℕ} (v : Site d) (κ : KEnv d) : Prop :=
  ShortRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ ∧ ¬SquareRet v κ

open scoped Classical in
/-- Given the weak state, the returns through the squares cost at most `squareSum`. -/
def SquareUpperGoal : Prop :=
  NearS fun lam p d r C =>
    (∑' v : Site d, (lawK d lam r p).real {κ | NewSquareRet v κ})
      ≤ (∑' v : Site d, ∫ κ, (if Held v 0 κ then squareSum lam p v κ else 0) ∂lawK d lam r p)
        + C * tauOf d ^ 3

def SquareUpperStmt : Prop :=
  ConservGoal → SubcritStmt → PointBoundStmt → WalkFiniteGoal → LeastWStmt → MeasWStmt →
    FreshGoal → ReturnFacts → SquareUpperGoal

open scoped Classical in
/-- And at least `squareSum`, up to `O(tau^3)`. -/
def SquareLowerGoal : Prop :=
  NearS fun lam p d r C =>
    (∑' v : Site d, ∫ κ, (if Held v 0 κ then squareSum lam p v κ else 0) ∂lawK d lam r p)
      ≤ (∑' v : Site d, (lawK d lam r p).real {κ | NewSquareRet v κ}) + C * tauOf d ^ 3

def SquareLowerStmt : Prop :=
  ConservGoal → SubcritStmt → PointBoundStmt → WalkFiniteGoal → LeastWStmt → MeasWStmt →
    FreshGoal → ReturnFacts → SquareLowerGoal

/-- The other short returns cost `O(tau^3)`. -/
def OtherRetGoal : Prop :=
  NearS fun lam p d r C =>
    (∑' v : Site d, (lawK d lam r p).real {κ | OtherRet v κ}) ≤ C * tauOf d ^ 3

def OtherRetStmt : Prop :=
  ConservGoal → SubcritStmt → PointBoundStmt → WalkFiniteGoal → LeastWStmt → MeasWStmt →
    FreshGoal → ReturnFacts → OtherRetGoal

private lemma nbr_apply_ne {d : ℕ} (x : Site d) (a : Fin d × Bool) :
    nbr x a a.1 ≠ x a.1 := by
  unfold nbr
  rw [Function.update_self]
  split_ifs <;> omega

/-- A return through a square is a return through at most three sites. -/
private lemma shortRet_of_square {d : ℕ} (v : Site d) (κ : KEnv d) (hH : Held v 0 κ)
    (h : SquareRet v κ) : ShortRet v κ := by
  classical
  obtain ⟨e, f, hfe, hr⟩ := h
  refine ⟨hH, {nbr v e, nbr (nbr v e) f, nbr v f}, Finset.card_le_three, ?_, ?_⟩
  · have h1 : v ≠ nbr v e := fun h => nbr_apply_ne v e (congrFun h e.1).symm
    have h2 : v ≠ nbr v f := fun h => nbr_apply_ne v f (congrFun h f.1).symm
    have h3 : v ≠ nbr (nbr v e) f := fun h => by
      have h4 : nbr (nbr v e) f e.1 = nbr v e e.1 := Function.update_of_ne hfe.symm _ _
      exact nbr_apply_ne v e (h4.symm.trans (congrFun h e.1).symm)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1, h3, h2⟩
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using hr

theorem threeProb_of_cut (conserv : ConservGoal) (a : SquareUpperGoal) (b : SquareLowerGoal)
    (c : OtherRetGoal) : ThreeProbGoal := by
  intro lam hlam p hp0 hp8
  obtain ⟨C₀, ρ₀, d₀, hρ₀, h₀⟩ := conserv lam hlam p hp0 hp8
  obtain ⟨C₁, ρ₁, d₁, hρ₁, h₁⟩ := a lam hlam p hp0 hp8
  obtain ⟨C₂, ρ₂, d₂, hρ₂, h₂⟩ := b lam hlam p hp0 hp8
  obtain ⟨C₃, ρ₃, d₃, hρ₃, h₃⟩ := c lam hlam p hp0 hp8
  have hs : sOf lam = lam / (1 + lam) := rfl
  have hs0 : 0 < sOf lam := by rw [hs]; positivity
  have hs1 : sOf lam < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
  refine ⟨max (C₁ + C₃) C₂,
    min (min (min ρ₀ ρ₁) (min ρ₂ ρ₃)) (min (sOf lam) (1 - sOf lam)),
    max (max (max d₀ d₁) (max d₂ d₃)) 1,
    lt_min (lt_min (lt_min hρ₀ hρ₁) (lt_min hρ₂ hρ₃)) (lt_min hs0 (by linarith)),
    fun d hd r hr => ?_⟩
  have hdd : max (max d₀ d₁) (max d₂ d₃) ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 0 < d := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hd)
  have hrρ : |r - sOf lam| ≤ min (min ρ₀ ρ₁) (min ρ₂ ρ₃) := hr.trans (min_le_left _ _)
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have : IsProbabilityMeasure (lawK d lam r p) := by
    have := isProbabilityMeasure_instrLaw d lam hd1 hlam
    have hc : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr01.2, max_eq_right hr01.1]
    have : IsProbabilityMeasure (coin r) := by rw [hc]; infer_instance
    unfold lawK lawKV
    infer_instance
  have hheld : Summable (fun v : Site d => (lawK d lam r p).real {κ | Held v 0 κ}) :=
    (h₀ d (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hdd) r
      (le_trans hrρ ((min_le_left _ _).trans (min_le_left _ _)))).1
  have hA := h₁ d (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hdd) r
    (le_trans hrρ ((min_le_left _ _).trans (min_le_right _ _)))
  have hB := h₂ d (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hdd) r
    (le_trans hrρ ((min_le_right _ _).trans (min_le_left _ _)))
  have hC := h₃ d (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hdd) r
    (le_trans hrρ ((min_le_right _ _).trans (min_le_right _ _)))
  have hsum : ∀ E : Site d → KEnv d → Prop, (∀ v κ, E v κ → Held v 0 κ) →
      Summable (fun v : Site d => (lawK d lam r p).real {κ | E v κ}) := fun E hE =>
    Summable.of_nonneg_of_le (fun v => measureReal_nonneg)
      (fun v => measureReal_mono (fun κ h => hE v κ h)) hheld
  have hsT := hsum (fun v κ => ShortRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ) fun v κ h => h.1.1
  have hsN := hsum NewSquareRet fun v κ h => h.1
  have hsO := hsum OtherRet fun v κ h => h.1.1
  have hlow : (∑' v : Site d, (lawK d lam r p).real {κ | NewSquareRet v κ})
      ≤ ∑' v : Site d, (lawK d lam r p).real
          {κ | ShortRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ} := by
    refine hsN.tsum_le_tsum (fun v => measureReal_mono fun κ h => ?_) hsT
    exact ⟨shortRet_of_square v κ h.1 h.2.1, h.2.2.1, h.2.2.2⟩
  have hup : (∑' v : Site d, (lawK d lam r p).real
        {κ | ShortRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ})
      ≤ (∑' v : Site d, (lawK d lam r p).real {κ | NewSquareRet v κ})
        + ∑' v : Site d, (lawK d lam r p).real {κ | OtherRet v κ} := by
    rw [← hsN.tsum_add hsO]
    refine hsT.tsum_le_tsum (fun v => ?_) (hsN.add hsO)
    refine le_trans (measureReal_mono fun κ h => ?_) (measureReal_union_le _ _)
    by_cases hq : SquareRet v κ
    · exact Or.inl ⟨h.1.1, hq, h.2.1, h.2.2⟩
    · exact Or.inr ⟨h.1, h.2.1, h.2.2, hq⟩
  have htau : 0 ≤ tauOf d ^ 3 := by
    have : 0 ≤ tauOf d := by
      unfold tauOf
      positivity
    positivity
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (C₁ + C₃) C₂) htau
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (C₁ + C₃) C₂) htau
  rw [add_mul] at h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem threeProbStmt_of_cut (a : SquareUpperStmt) (b : SquareLowerStmt) (c : OtherRetStmt) :
    ThreeProbStmt :=
  fun conserv subcrit point fin least meas fr T =>
    threeProb_of_cut conserv (a conserv subcrit point fin least meas fr T)
      (b conserv subcrit point fin least meas fr T) (c conserv subcrit point fin least meas fr T)

end ArwHighDim.Seeded

#print axioms ArwHighDim.Seeded.threeProbStmt_of_cut
