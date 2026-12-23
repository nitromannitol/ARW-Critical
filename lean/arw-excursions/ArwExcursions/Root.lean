/-
The radial gap of point-source activated random walk. ROOT: `PointSourceGapStatement` of `Statements.lean`
follows from `RunStatement`, `RunLinkStatement`, `LeastActionStatement`, `RateRootStatement`,
`RateLipschitzStatement` and the pieces below. None of these is proved here. `0 < rhoC ≤ 1` is `density_conjecture_holds`, proved in
`ArwDensity`. "l." is the line of excursions.tex.
-/
import ArwExcursions.Statements
import ArwDensity.DensityConjectureFinal

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint
open scoped Topology NNReal

namespace ArwExcursions

/-! ### Pieces -/

/-- `t = (d-1) L - (d+4) log L` with `L = log m` (l.199-200). -/
noncomputable def tOf (d m : ℕ) : ℝ := (d - 1) * Real.log m - (d + 4) * Real.log (Real.log m)

/-- `k = m^(d-1) L^(-d-1)` (l.200). -/
noncomputable def kOf (d m : ℕ) : ℝ := (m : ℝ) ^ (d - 1) * (Real.log m) ^ (-(d : ℝ) - 1)

/-- The event outside the exceptional one (l.202-206): `A` is finite, has at least `n` sites, and with
`m = ⌈R⌉` fewer than `k` of them lie in the shell. -/
def FewOK (d : ℕ) (lam : ℝ) (n : ℕ) (ins : Site d → ℕ → Instr d) : Prop :=
  let A := visited d n ins
  let m := ⌈outRad d A⌉₊
  A.Finite ∧ n ≤ A.ncard ∧ ((A ∩ shell d lam m (tOf d m)).ncard : ℝ) < kOf d m

/-- The exceptional event is small (l.202-206). -/
def FewVisits : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    instrMeasure d lam {ins | ¬ FewOK d lam n ins} ≤ ENNReal.ofReal (Real.exp (-c * (Real.log n) ^ 3))

/-- The two coefficients of `log` are positive (l.51-59). Needed to replace `R` by `r` (l.250-251). -/
def RateFacts : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam → 0 < bStar d lam ∧ 0 < bBar d lam

/-- Outside the exceptional event both gaps hold, for all large `n` (l.249-251). -/
def Deterministic : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam → 0 < rhoC d lam → rhoC d lam ≤ 1 → ∃ (C : ℝ) (n0 : ℕ),
    ∀ n : ℕ, n0 ≤ n → ∀ ins : Site d → ℕ → Instr d, FewOK d lam n ins → Good d lam C n ins

/-- Finitely many particles stabilise. -/
def StabilizesPiece : Prop :=
  RunStatement → RunLinkStatement → LeastActionStatement → StabilizesStatement

/-- Lemma `shell`. -/
def ShellPiece : Prop :=
  RunStatement → RunLinkStatement → StabilizesStatement → LeastActionStatement → RateRootStatement →
    ShellStatement

/-- The geometry of the visited set (l.208-249), from the facts on the rate. -/
def GeometryPiece : Prop := RateRootStatement → RateLipschitzStatement → GeometryStatement

/-- Union over the radius `m` of the shell lemma. -/
def FewVisitsPiece : Prop := StabilizesStatement → ShellStatement → FewVisits

/-- From `m` to `R` and `r`. -/
def DeterministicPiece : Prop := RateFacts → GeometryStatement → Deterministic

/-! ### Root -/

/-- Theorem `main` from the pieces. -/
theorem pointSourceGap_of_pieces (run : RunStatement) (link : RunLinkStatement) (least : LeastActionStatement)
    (root : RateRootStatement) (lip : RateLipschitzStatement) (stabP : StabilizesPiece) (shellP : ShellPiece)
    (geomP : GeometryPiece) (rate : RateFacts) (few : FewVisitsPiece) (det : DeterministicPiece) : PointSourceGapStatement := by
  have stab : StabilizesStatement := stabP run link least
  have shellLemma : ShellStatement := shellP run link stab least root
  intro d lam hd hlam
  have h := density_conjecture_holds d lam (by omega) hlam
  refine ⟨h.1, h.2.1, ?_⟩
  obtain ⟨c, hc, n1, h1⟩ := few stab shellLemma d lam hd hlam
  obtain ⟨C, n2, h2⟩ := det rate (geomP root lip) d lam hd hlam h.1 h.2.1
  refine ⟨c, hc, C, max n1 n2, fun n hn => ?_⟩
  have hsub : {ins | ¬Good d lam C n ins} ⊆ {ins | ¬FewOK d lam n ins} :=
    fun ins hbad hok => hbad (h2 n (le_trans (le_max_right _ _) hn) ins hok)
  exact (measure_mono hsub).trans (h1 n (le_trans (le_max_left _ _) hn))

end ArwExcursions
