/-
Notation shared by the statements of the sections.  Line numbers `l.N` refer to the
text `d4-diffusive.tex`.  Definitions only.
-/
import D4.Objects

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-- `Π_N(y) = N^2 (1+|y|)^{-2} P(E_0 ∩ E_y)` (l.405). -/
noncomputable def pairWeight (χ : ℝ → ℝ) (N b L : ℝ) (P : Measure Ω) (h : ℝ → Z4 → Ω → ℝ)
    (y : Z4) : ℝ :=
  N ^ 2 * ((1 + ‖toE y‖) ^ 2)⁻¹ *
    (P {ω | Ev (Vsc χ N) b L h ω 0 ∧ Ev (Vsc χ N) b L h ω y}).toReal

/-- The path at `y` with its part before `n - L` replaced by that at `x`
(l.964-967).  Here `L` is the age cutoff, not the level of `E_x`. -/
def colPath (n L : ℝ) (h : ℝ → Z4 → Ω → ℝ) (x : Z4) : ℝ → Z4 → Ω → ℝ :=
  fun s y ω => h (min s (n - L)) x ω + h s y ω - h (min s (n - L)) y ω

/-- `ρ_0 = H`, `ρ_{j+1} = (H - P v_j)_+`, `v_j = S_j H` (l.1143). -/
noncomputable def rho (H : Z4 → ℝ) : ℕ → Z4 → ℝ
  | 0 => H
  | j + 1 => fun x => max (H x - walkPow 1 (Sval H j) x) 0

/-- `γ_N(ψ) = N^{-4} Σ_{j ≤ J} Σ_x ρ_j(x) ψ(j/N², x/N)` (l.1151-1153). -/
noncomputable def gammaPair (N : ℝ) (J : ℕ) (r : ℕ → Z4 → ℝ) (ψ : ℝ × E4 → ℝ) : ℝ :=
  (N ^ 4)⁻¹ * ∑ j ∈ Finset.range (J + 1), ∑' x : Z4, r j x * ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE x)

/-- `ω_N(φ) = N^{-2} Σ_x w(x) φ(x/N)` (l.1151). -/
noncomputable def omegaPair (N : ℝ) (w : Z4 → ℝ) (φ : E4 → ℝ) : ℝ :=
  (N ^ 2)⁻¹ * ∑' x : Z4, w x * φ (N⁻¹ • toE x)

open scoped Classical in
/-- `B_{N,δ}(j, x) = Σ_{δN² ≤ i ≤ j} P^i ρ_{j-i}(x)` (l.1188). -/
noncomputable def Bsum (N δ : ℝ) (r : ℕ → Z4 → ℝ) (j : ℕ) (x : Z4) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), if δ * N ^ 2 ≤ (i : ℝ) then walkPow i (r (j - i)) x else 0

/-- `B_δ(t, z) = ∫_{0 ≤ r ≤ t - δ} p_{t-r}(z - y) γ(dr, dy)` (l.1189). -/
noncomputable def Bcont (δ : ℝ) (γ : Measure (ℝ × E4)) (t : ℝ) (z : E4) : ℝ :=
  ∫ q in {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 ≤ t - δ}, heatKernelBM 4 (t - q.1) z q.2 ∂γ

/-- `heat γ` (eq:heatsource, l.768-770), in `[0, ∞]`. -/
noncomputable def heatOf (γ : Measure (ℝ × E4)) (t : ℝ) (z : E4) : ℝ≥0∞ :=
  ∫⁻ q in {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 < t},
    ENNReal.ofReal (heatKernelBM 4 (t - q.1) z q.2) ∂γ

/-- `e_j = v_j - B_{N,δ}(j, ·) - G_{Q(x)} ρ_j` (l.1227). -/
noncomputable def eerr (N δ : ℝ) (M : ℕ) (H : Z4 → ℝ) (j : ℕ) (x : Z4) : ℝ :=
  Sval H j x - Bsum N δ (rho H) j x - greenOn (cubeOf M x) (rho H j) x

/-- `dt μ(dx)` on non-negative times. -/
noncomputable def timeSpace (μ : Measure E4) : Measure (ℝ × E4) :=
  (volume.restrict (Set.Ici (0 : ℝ))).prod μ

/-- Weak convergence on `[0, T] × ℝ⁴` of the lattice sources to `γ` (l.1166-1175). -/
def SourceTendsto (Nk : ℕ → ℝ) (T : ℝ) (r : ℕ → ℕ → Z4 → ℝ) (γ : Measure (ℝ × E4)) : Prop :=
  ∀ ψ : ℝ × E4 → ℝ, Continuous ψ → HasCompactSupport ψ →
    Tendsto (fun k => gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊ (r k) ψ) atTop
      (𝓝 (∫ q in Set.Icc 0 T ×ˢ Set.univ, ψ q ∂γ))

/-- The two facts used about `ω_N`: bounded mass on compacts and, against a
Gaussian weight, small mass far away (l.1211-1221). -/
structure MassBounds (Nk : ℕ → ℝ) (w : ℕ → Z4 → ℝ) : Prop where
  nonneg : ∀ k x, 0 ≤ w k x
  compact : ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
    ∃ C, ∀ k, |omegaPair (Nk k) (w k) φ| ≤ C
  tail : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ k in atTop,
    Summable (fun x : Z4 => {x : Z4 | R * Nk k < ‖toE x‖}.indicator
      (fun x => w k x * Real.exp (-c * (‖toE x‖ / Nk k) ^ 2)) x) ∧
    (Nk k ^ 2)⁻¹ * ∑' x : Z4, {x : Z4 | R * Nk k < ‖toE x‖}.indicator
      (fun x => w k x * Real.exp (-c * (‖toE x‖ / Nk k) ^ 2)) x ≤ ε

end D4
