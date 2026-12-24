/-
`le:tv` and `th:unif` of the one-dimensional stochastic sandpile, l.1958-2043, with the root that
proves the two results from the single statements. Line numbers "l." are those of `paired.tex`.

`π_N` is here `(lineZ N).stat parityBits`, the law of the terminal bits on the sites `1, ..., N`
(index `i : Fin N` is the site `i + 1`). The interval `[0, n]` is `lineZ (n + 1)` (index `j` is the
site `j`). The bits of the paper are `parityBits`, and the environment "conditioned on `G`" is
`lawG parityBits`.
-/
import PairedD1.Avalanche.Statements

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired

/-! ### What the other parts give

From `Pile/Statements.lean`: `PileLaw`, the stationary law of the chain is the law of the terminal
bits, and `WindowProduct`, `eq:prod` for one window (l.174-176, used on l.2040).

From `Avalanche/Statements.lean`: the window patterns `part` and `pat`, the environment `pileEnv`, the input
`src`, the arrival probability `arrive`, `th:q` (`AvalancheAt`, `ThQ`) and `le:frequency`
(`BlockFrequency`). -/

/-! ### The reverse exit counts, l.1970-1980 -/

/-- The signed number of exits to the left, from the site `1`, at the input `k` at the site `1`. -/
noncomputable def exits (n : ℕ) (ω : Env fun _ : Fin n => Bool) (k : ℤ) : ℤ :=
  ∑ i : Fin n, if i.1 = 0 then outCount ω ((ArwHyper.lineZ n).zL ω (src n k)) i false else 0

/-- `F(k)`, l.1970: the left exits of the greatest reverse solution at the input `k`, which is the
least solution at the input `-k` with the sign changed (l.1980). -/
noncomputable def F (n : ℕ) (ω : Env fun _ : Fin n => Bool) (k : ℕ) : ℤ := -exits n ω (-(k : ℤ))

/-- `F(0) = 0`, `F` is nondecreasing with stationary additive increments under `U` (that `U`
preserves the law is `ArwStacks.AdditionsPreserve`), it has the law of the forward exit count, and
its mean is `h k` with `h = n / (n + 1)`. -/
def ExitCounts : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ᵐ ω ∂pileEnv n, F n ω 0 = 0 ∧ (∀ k, F n ω k ≤ F n ω (k + 1)) ∧
      ∀ i j, F n ω (i + j)
        = F n ω i + F n ((ArwHyper.lineZ n).U (src n (-(i : ℤ))) ω) j) ∧
    ∀ k : ℕ,
      Measurable (fun ω => F n ω k) ∧ Measurable (fun ω => exits n ω k) ∧
      Measure.map (fun ω => F n ω k) (pileEnv n)
        = Measure.map (fun ω => exits n ω k) (pileEnv n) ∧
      Integrable (fun ω => (F n ω k : ℝ)) (pileEnv n) ∧
      ∫ ω, (F n ω k : ℝ) ∂pileEnv n = (n : ℝ) / (n + 1) * k

/-! ### `eq:disp`, l.1982-1986 -/

def ExitDisp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    Integrable (fun ω => (exits n ω k : ℝ)) (pileEnv n) ∧
    ∫ ω, |(exits n ω k : ℝ) - (n : ℝ) / (n + 1) * k| ∂pileEnv n ≤ C * Real.sqrt k

/-! ### One more site at `0`, l.1988-1996

The environment lives on the `n + 1` sites `0, ..., n`. The site `0` is not conditioned; the sites
`1, ..., n` are conditioned on their own event `G`. -/

/-- The stacks of the sites `1, ..., n`. -/
def tailEnv (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) : Env fun _ : Fin n => Bool :=
  (fun i => ω.1 i.succ, fun i => ω.2 i.succ)

noncomputable def extLaw (n : ℕ) : Measure (Env fun _ : Fin (n + 1) => Bool) :=
  ((ArwHyper.lineZ (n + 1)).law parityBits)[|{ω | tailEnv n ω ∈ (ArwHyper.lineZ n).Gev}]

/-- `L(i)`, l.1988: the reverse outputs from the site `0` to the site `1` at the input `i`. -/
noncomputable def retCount (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) (i : ℕ) : ℕ :=
  (-(count (ω.1 0) {true} (dL ω.2 (src (n + 1) (-(i : ℤ))) 0))).toNat

/-- `H_i = i - F(L(i))`, l.1990. -/
noncomputable def hgt (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) (i : ℕ) : ℤ :=
  (i : ℤ) - F n (tailEnv n ω) (retCount n ω i)

/-- `A_i`, l.1991. -/
def rise (n i : ℕ) : Set (Env fun _ : Fin (n + 1) => Bool) :=
  {ω | ∀ j, i < j → hgt n ω i < hgt n ω j}

/-- `p_0 = 1 - h/2`, l.1990. -/
noncomputable def p0 (n : ℕ) : ℝ := ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))

/-- The extra test of `[0, n]` is `A_0`, it has probability `p_0`, and given `A_0` the bits are
`π_{[0,n]}`. -/
def Extension : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    IsProbabilityMeasure (extLaw n) ∧
    (∀ j, Measurable fun ω => hgt n ω j) ∧
    (∀ᵐ ω ∂extLaw n, hgt n ω 0 = 0 ∧ (∀ i, hgt n ω (i + 1) ≤ hgt n ω i + 1) ∧
      (∀ i, retCount n ω i ≤ i + 1) ∧
      (ω ∈ (ArwHyper.lineZ (n + 1)).Gev ↔ ω ∈ rise n 0)) ∧
    extLaw n (rise n 0) = ENNReal.ofReal (p0 n) ∧
    Measure.map (fun ω i => ω.2 i 0) ((extLaw n)[|rise n 0])
      = (ArwHyper.lineZ (n + 1)).stat parityBits

/-- The display of l.1994-1996. -/
def ExtDisp : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n i : ℕ, 1 ≤ n → 1 ≤ i →
    Integrable (fun ω => (hgt n ω i : ℝ)) (extLaw n) ∧
    ∫ ω, |(hgt n ω i : ℝ) - p0 n * i| ∂extLaw n ≤ C * Real.sqrt i

/-! ### The shifts `T_i`, l.1998 -/

/-- `T_i`: the site `0` is shifted past its first `i` reverse inputs with their directions, and
`U_{-L(i) e_1}` is applied to the sites `1, ..., n`. -/
noncomputable def extShift (n i : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) :
    Env fun _ : Fin (n + 1) => Bool :=
  let old := (ArwHyper.lineZ n).U (src n (-(retCount n ω i : ℤ))) (tailEnv n ω)
  (Fin.cons (α := fun _ => ℤ → Bool)
      (fun k => ω.1 0 (dL ω.2 (src (n + 1) (-(i : ℤ))) 0 + k)) old.1,
    Fin.cons (α := fun _ => ℤ → Bool) (fun k => ω.2 0 (-(i : ℤ) + k)) old.2)

def ShiftInvariance : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ,
    MeasurePreserving (extShift n i) (extLaw n) (extLaw n) ∧
    ∀ᵐ ω ∂extLaw n, ∀ j, hgt n (extShift n i ω) j = hgt n ω (i + j) - hgt n ω i

/-! ### The number of the `i < M` at which `A_i` holds, l.2000-2008, for any such process -/

def SumDeviation : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ C' : ℝ, 0 < C' ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (H : Ω → ℕ → ℤ) (p : ℝ),
      (∀ j, Measurable fun ω => H ω j) →
      (∀ᵐ ω ∂μ, H ω 0 = 0 ∧ ∀ i, H ω (i + 1) ≤ H ω i + 1) →
      1 / 2 ≤ p → p ≤ 1 →
      (∀ i : ℕ, 1 ≤ i → Integrable (fun ω => (H ω i : ℝ)) μ ∧
        ∫ ω, |(H ω i : ℝ) - p * i| ∂μ ≤ C * Real.sqrt i) →
      (∀ i, μ {ω | ∀ j, i < j → H ω i < H ω j} = ENNReal.ofReal p) →
      ∀ M : ℕ, 1 ≤ M →
        ∫ ω, |(∑ i ∈ Finset.range M,
            if ∀ j, i < j → H ω i < H ω j then (1 : ℝ) else 0) - p * M| ∂μ
          ≤ C' * Real.sqrt M

/-! ### `le:tv`, l.1962-1968 and l.2010-2015

The proof gives `C (M q_R + M^(-1/2))` for every `M`, without `th:q`. The power of `R` is the
corollary `tvAt_of` below. -/

/-- `le:tv` before `th:q` is put in: the laws of the bits of the sites `R, ..., n` under
`π_{[0,n]}` and under `π_{[1,n]}`, with `q_R = arrive n R`. -/
def TvArrive : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n R M : ℕ, 2 ≤ R → R ≤ n → 1 ≤ M → ∀ E : Set (Fin (n + 1 - R) → Bool),
    |pat (n + 1) R (n + 1 - R) E - pat n (R - 1) (n + 1 - R) E|
      ≤ C * ((M : ℝ) * arrive n R + (M : ℝ) ^ (-(1 / 2 : ℝ)))

/-- `le:tv` with a given exponent of `th:q`. -/
def TvAt (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n R : ℕ, 2 ≤ R → R ≤ n → ∀ E : Set (Fin (n + 1 - R) → Bool),
    |pat (n + 1) R (n + 1 - R) E - pat n (R - 1) (n + 1 - R) E| ≤ C * (R : ℝ) ^ (-(γ / 3))

/-- `le:tv`. -/
def TvLemma : Prop := ∃ γ : ℝ, 0 < γ ∧ TvAt γ

/-- l.2015: `M` is the integer part, rounded up, of `R^(2γ/3)`. -/
theorem tvAt_of (h : TvArrive) (γ : ℝ) (hγ : 0 < γ) (hq : AvalancheAt γ) : TvAt γ := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, hq⟩ := hq
  refine ⟨C * (2 * D + 1), by positivity, fun n R h2 hR E => ?_⟩
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) h2
  have hR0 : (0 : ℝ) < R := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈(R : ℝ) ^ (2 * γ / 3)⌉₊ := ⟨_, rfl⟩
  have hpow : (1 : ℝ) ≤ (R : ℝ) ^ (2 * γ / 3) := Real.one_le_rpow hR1 (by positivity)
  have hMlo : (R : ℝ) ^ (2 * γ / 3) ≤ M := hM ▸ Nat.le_ceil _
  have hM1 : 1 ≤ M := by exact_mod_cast le_trans hpow hMlo
  have hMhi : (M : ℝ) ≤ 2 * (R : ℝ) ^ (2 * γ / 3) := by
    have := Nat.ceil_lt_add_one (le_trans zero_le_one hpow)
    rw [← hM] at this
    linarith
  have h1 : (M : ℝ) * arrive n R ≤ 2 * D * (R : ℝ) ^ (-(γ / 3)) := by
    calc (M : ℝ) * arrive n R ≤ (2 * (R : ℝ) ^ (2 * γ / 3)) * (D * (R : ℝ) ^ (-γ)) :=
          mul_le_mul hMhi (hq n R h2 hR) measureReal_nonneg (by positivity)
      _ = 2 * D * ((R : ℝ) ^ (2 * γ / 3) * (R : ℝ) ^ (-γ)) := by ring
      _ = 2 * D * (R : ℝ) ^ (-(γ / 3)) := by rw [← Real.rpow_add hR0]; congr 2; ring
  have h3 : (M : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (R : ℝ) ^ (-(γ / 3)) := by
    calc (M : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((R : ℝ) ^ (2 * γ / 3)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hMlo (by norm_num)
      _ = (R : ℝ) ^ (-(γ / 3)) := by rw [← Real.rpow_mul hR0.le]; congr 1; ring
  calc |pat (n + 1) R (n + 1 - R) E - pat n (R - 1) (n + 1 - R) E|
      ≤ C * ((M : ℝ) * arrive n R + (M : ℝ) ^ (-(1 / 2 : ℝ))) := h n R M h2 hR hM1 E
    _ ≤ C * (2 * D * (R : ℝ) ^ (-(γ / 3)) + (R : ℝ) ^ (-(γ / 3))) := by gcongr
    _ = C * (2 * D + 1) * (R : ℝ) ^ (-(γ / 3)) := by ring

/-! ### A window shifted by one place, l.2032 -/

/-- The windows at the sites `x` and `x + 1` are both at distance at least `D` from the sinks. -/
def TransAt (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n m x D : ℕ, 1 ≤ D → 1 ≤ m → D ≤ x → x + m + D ≤ n + 1 →
    ∀ E : Set (Fin m → Bool),
      |pat n x m E - pat n (x - 1) m E| ≤ C * (D : ℝ) ^ (-(γ / 3))

/-! ### The comparison, l.2034-2040 -/

/-- The first display of `th:unif` for the law of the terminal bits. -/
def Comparison : Prop :=
  ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ n m x : ℕ, 1 ≤ m → 1 ≤ x → x + m ≤ n + 1 →
    ∀ E : Set (Fin m → Bool), pat n (x - 1) m E ≤ C * m * pat m 0 m E ^ α

/-! ### The root

`k9` is l.2042 with the passage to the stationary laws of the chain: the factor `m` is absorbed by
a larger exponent, and the tails are integrated for the variance. -/

theorem tv_of (hq : ThQ) (k1 : ExitCounts) (k2 : ExitCounts → ExitDisp)
    (k3 : ExitCounts → Extension) (k3b : ExitCounts → ExitDisp → Extension → ExtDisp)
    (k4 : ExitCounts → Extension → ShiftInvariance) (k5 : SumDeviation)
    (k6 : Extension → ExtDisp → ShiftInvariance → SumDeviation → TvArrive) :
    TvLemma := by
  obtain ⟨γ, hγ, hav⟩ := hq
  have h3 := k3 k1
  have h3b := k3b k1 (k2 k1) h3
  exact ⟨γ, hγ, tvAt_of (k6 h3 h3b (k4 k1 h3) k5) γ hγ hav⟩

theorem unif_of (hchain : PileChain) (hlaw : PileLaw) (hprod : WindowProduct) (hq : ThQ)
    (hfreq : BlockFrequency) (hfull : FullTheorem)
    (k1 : ExitCounts) (k2 : ExitCounts → ExitDisp) (k3 : ExitCounts → Extension)
    (k3b : ExitCounts → ExitDisp → Extension → ExtDisp)
    (k4 : ExitCounts → Extension → ShiftInvariance) (k5 : SumDeviation)
    (k6 : Extension → ExtDisp → ShiftInvariance → SumDeviation → TvArrive)
    (k7 : ∀ γ : ℝ, 0 < γ → TvAt γ → TransAt γ)
    (k8 : ∀ γ : ℝ, 0 < γ → TransAt γ → BlockFrequency → PileChain → PileLaw → WindowProduct →
      Comparison)
    (k9 : PileChain → PileLaw → Comparison → FullTheorem → UnifTheorem ∧ EveryInterval) :
    UnifTheorem ∧ EveryInterval := by
  obtain ⟨γ, hγ, htv⟩ := tv_of hq k1 k2 k3 k3b k4 k5 k6
  exact k9 hchain hlaw (k8 γ hγ (k7 γ hγ htv) hfreq hchain hlaw hprod) hfull

end ArwPaired
