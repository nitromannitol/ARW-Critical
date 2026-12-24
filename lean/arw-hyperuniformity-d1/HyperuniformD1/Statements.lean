import ArwDensity.Defs

/-!
Number fluctuations in the wired stationary state: definitions and statements.

The finite stationary law `wired` is that of the library `ArwMonotonicity`; the critical density
`rhoC` and the infinite-volume limit `IsWiredLimit` are those of `ArwDensity`. That library proves
that for every `d >= 1` and every positive sleep rate the limit exists, that `0 < rhoC <= 1`, and
that the density of the limit is `rhoC`. So the statements below that quantify over every limit `μ`
are not empty.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology

namespace ArwHyper

/-- The integer interval `{x, ..., x + n - 1}` as a set of sites of `ℤ^1`. -/
def seg (x : ℤ) (n : ℕ) : Finset (Site 1) :=
  (Finset.Ico x (x + n)).map ⟨fun z _ => z, fun _ _ h => congrFun h 0⟩

/-- Number of occupied sites of `I` in a pattern on `V`. A site of `I` outside `V` is not
counted; the statements only use `I ⊆ V`. -/
def countIn (V I : Finset (Site 1)) (y : V → Bool) : ℕ :=
  (Finset.univ.filter fun v : V => (v : Site 1) ∈ I ∧ y v = true).card

/-- Number of occupied sites of `I` in a pattern on the whole line. -/
def countZ (I : Finset (Site 1)) (ω : Site 1 → Bool) : ℕ := (I.filter fun z => ω z = true).card

/-- Probability under `π_V` that the count in `I` differs from `m` by more than `a`. -/
noncomputable def tailV (lam : ℝ) (V I : Finset (Site 1)) (m a : ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : V → Bool => a < |(countIn V I y : ℝ) - m|),
    wired 1 lam V y

/-- The same probability under a measure on patterns of the whole line. -/
noncomputable def tailZ (μ : Measure (Site 1 → Bool)) (I : Finset (Site 1)) (m a : ℝ) : ℝ :=
  μ.real {ω | a < |(countZ I ω : ℝ) - m|}

/-- Variance of the count in `I` under `π_V`, about its own mean. -/
noncomputable def varV (lam : ℝ) (V I : Finset (Site 1)) : ℝ :=
  ∑ y : V → Bool, wired 1 lam V y *
    ((countIn V I y : ℝ) - ∑ z : V → Bool, wired 1 lam V z * (countIn V I z : ℝ)) ^ 2

/-- Variance of the count in `I` under `μ`, about its own mean. The function is bounded and
depends on finitely many coordinates, so both integrals converge. -/
noncomputable def varZ (μ : Measure (Site 1 → Bool)) (I : Finset (Site 1)) : ℝ :=
  ∫ ω, ((countZ I ω : ℝ) - ∫ ω', (countZ I ω' : ℝ) ∂μ) ^ 2 ∂μ

/-- Exponential tails at scale `n ^ β` about `rhoC * n`, in every finite domain and in the
limit, with one pair of constants. -/
def TailAt (lam β c C : ℝ) : Prop :=
  (∀ (V : Finset (Site 1)) (x : ℤ) (n : ℕ), 1 ≤ n → seg x n ⊆ V → ∀ t : ℝ, 1 ≤ t →
      tailV lam V (seg x n) ((rhoC 1 lam : ℝ) * n) (t * (n : ℝ) ^ β)
        ≤ C * Real.exp (-(c * t))) ∧
  (∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ → ∀ (x : ℤ) (n : ℕ), 1 ≤ n →
      ∀ t : ℝ, 1 ≤ t →
      tailZ μ (seg x n) ((rhoC 1 lam : ℝ) * n) (t * (n : ℝ) ^ β)
        ≤ C * Real.exp (-(c * t)))

/--
The statement with the exponential tail and the variance, with one constant for both, since a
constant may be enlarged.
-/
def Fluctuations : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    TailAt lam β c C ∧
    (∀ (V : Finset (Site 1)) (x : ℤ) (n : ℕ), 1 ≤ n → seg x n ⊆ V →
      varV lam V (seg x n) ≤ C * (n : ℝ) ^ (2 * β)) ∧
    (∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ → ∀ (x : ℤ) (n : ℕ), 1 ≤ n →
      varZ μ (seg x n) ≤ C * (n : ℝ) ^ (2 * β))

/-- The first bound: every exponent above one half. This does not give hyperuniformity. -/
def FirstBound : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ β : ℝ, 1 / 2 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ TailAt lam β c C

/--
The variance of the number of particles in `{0, ..., n - 1}`, divided by `n`, tends to 0, under
every wired limit.
-/
def Hyperuniform : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ →
    Tendsto (fun n : ℕ => varZ μ (seg 0 n) / n) atTop (𝓝 0)

end ArwHyper
