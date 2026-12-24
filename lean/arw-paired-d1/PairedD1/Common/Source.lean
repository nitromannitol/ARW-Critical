/-
The signed system on the line with a source, the shift of the two stacks, the crude bound and the
law `P^tree`.

Every statement that is deterministic is stated on the set `GoodEnv` of environments, which `GoodAE`
says has full measure under `P^L`.
-/

import PairedD1.Common.Inputs
import PairedD1.Common.Main

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-! ### The signed system with a source (lines 296-318, 393-405) -/

/-- Source plus the two exterior inputs on the sites `u+1, ..., u+m`. -/
def srcAt (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ) : Fin m → ℤ := fun i =>
  h (u + 1 + i.1) + (if i.1 = 0 then a else 0) + (if i.1 + 1 = m then c else 0)

/-- Signed departure counts of the least solution. -/
noncomputable def ysolS (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) : Fin m → ℤ :=
  (lineZ m).ysol (restr u m ω) (srcAt h u m a c)

/-- The signed arrivals `z` of the least solution. -/
noncomputable def zsolS (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) : Fin m → ℤ :=
  (lineZ m).zsol (restr u m ω) (srcAt h u m a c)

/-- The two outputs `(L_out, R_out)`: jumps to the left from the first site and to the right from
the last one. The empty interval passes the inputs through. -/
noncomputable def outS (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) : ℤ × ℤ :=
  if hm : 0 < m then
    (count (ω.1 (u + 1)) {false} (ysolS h ω u m a c ⟨0, hm⟩),
      count (ω.1 (u + m)) {true} (ysolS h ω u m a c ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩))
  else (c, a)

/-- The responses `(F, G) = (a - L_out, c - R_out)`, lines 404-406. `resp lam θ` of the files of
the limit family is `respS (balanced (rhoC 1 lam) θ)`. -/
noncomputable def respS (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) : ℝ × ℝ :=
  (((a - (outS h ω u m a c).1 : ℤ) : ℝ), ((c - (outS h ω u m a c).2 : ℤ) : ℝ))

/-- The flux to the right across the cut behind the site `u+k`: the left input of what lies to
the right of the cut. For `k = 0` it is `a`. Used for `k ≤ m`. -/
noncomputable def cutR (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) (k : ℕ) : ℤ :=
  if k = 0 then a
  else if hk : k - 1 < m then count (ω.1 (u + k)) {true} (ysolS h ω u m a c ⟨k - 1, hk⟩) else 0

/-- The flux to the left across the same cut: the right input of what lies to its left. For
`k = m` it is `c`. Used for `k ≤ m`. -/
noncomputable def cutL (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) (k : ℕ) : ℤ :=
  if hk : k < m then count (ω.1 (u + k + 1)) {false} (ysolS h ω u m a c ⟨k, hk⟩) else c

/-- The responses without their affine parts, lines 409-414. -/
noncomputable def residS (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) : ℝ × ℝ :=
  ((respS h ω u m a c).1 - ((a : ℝ) - c) / (m + 1),
    (respS h ω u m a c).2 - ((c : ℝ) - a) / (m + 1))

/-- Arrows at index zero point left, every signed number of left jumps is reached at every site,
and every system has a least solution. -/
def GoodEnv (ω : LineEnv) : Prop :=
  (∀ s : ℤ, ω.1 s 0 = false) ∧
  (∀ s δ : ℤ, ∃ q : ℤ, ω.1 s q = false ∧ count (ω.1 s) {false} q = δ) ∧
  (∀ (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ),
    ∃ z, IsLeast {z | (lineZ m).Super (restr u m ω) (srcAt h u m a c) z} z)

/-- `sam:least` (lines 308-318) for the law with the pinned arrows (line 405). -/
def GoodAE (𝓜 : Set Model) : Prop := ∀ lam : Model, lam ∈ 𝓜 → ∀ᵐ ω ∂lawLeft lam, GoodEnv ω

def MeasOut : Prop :=
  ∀ (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ),
    (Measurable fun ω => outS h ω u m a c) ∧ Measurable fun ω => zsolS h ω u m a c

/-- Lines 405-406: nondecreasing in both inputs. -/
def MonoInputs : Prop :=
  ∀ ω, GoodEnv ω → ∀ (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a a' c c' : ℤ), a ≤ a' → c ≤ c' →
    ∀ k ≤ m, cutR h ω u m a c k ≤ cutR h ω u m a' c' k ∧
      cutL h ω u m a c k ≤ cutL h ω u m a' c' k

/-- Lines 405-408: the restriction to an interval is its least solution at its actual inputs. -/
def Restriction : Prop :=
  ∀ ω, GoodEnv ω → ∀ (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ) (k k' : ℕ), k ≤ k' → k' ≤ m →
    outS h ω (u + k) (k' - k) (cutR h ω u m a c k) (cutL h ω u m a c k')
      = (cutL h ω u m a c k, cutR h ω u m a c k')

/-- Minimality among supersolutions (line 405) for two adjacent blocks: if each block is solved
at inputs not below what the other sends, the outputs of the whole are not larger. -/
def GlueLe : Prop :=
  ∀ ω, GoodEnv ω → ∀ (h : ℤ → ℤ) (u : ℤ) (k l : ℕ) (a c x z : ℤ),
    (outS h ω u k a z).2 ≤ x → (outS h ω (u + k) l x c).1 ≤ z →
    (outS h ω u (k + l) a c).1 ≤ (outS h ω u k a z).1 ∧
      (outS h ω u (k + l) a c).2 ≤ (outS h ω (u + k) l x c).2

/-- Moving the origin of the sites. -/
def moveSites (u : ℤ) (ω : LineEnv) : LineEnv := (fun s => ω.1 (s + u), fun s => ω.2 (s + u))

def Translate (𝓜 : Set Model) : Prop :=
  (∀ lam : Model, lam ∈ 𝓜 → ∀ u : ℤ, MeasurePreserving (moveSites u) (lawLeft lam) (lawLeft lam)) ∧
  ∀ (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ),
    outS h ω u m a c = outS (fun s => h (s + u)) (moveSites u ω) 0 m a c

/-! ### Zero source: means and errors (lines 404-416) -/

/-- The terminal bits at zero source and zero inputs on `1, ..., n`. -/
noncomputable def termBits (ω : LineEnv) (n : ℕ) : Fin n → Bool :=
  (lineZ n).eta (restr 0 n ω) 0

/-- Number of sleepers in a pattern. -/
def cnt {n : ℕ} (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- `scale:eq:zero` (line 407) and conservation (line 406). -/
def ZeroBound : Prop :=
  ∀ ω, GoodEnv ω → ∀ (u : ℤ) (n : ℕ),
    0 ≤ (respS 0 ω u n 0 0).1 ∧ (respS 0 ω u n 0 0).1 ≤ n ∧
    0 ≤ (respS 0 ω u n 0 0).2 ∧ (respS 0 ω u n 0 0).2 ≤ n ∧
    (u = 0 → (respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 = (cnt (termBits ω n) : ℝ))

/-- `f_n`. The integrand is bounded on `GoodEnv` (`ZeroBound`) and measurable (`MeasOut`). -/
noncomputable def fmean (lam : Model) (n : ℕ) : ℝ := ∫ ω, (respS 0 ω 0 n 0 0).1 ∂lawLeft lam

/-- `g_n`. -/
noncomputable def gmean (lam : Model) (n : ℕ) : ℝ := ∫ ω, (respS 0 ω 0 n 0 0).2 ∂lawLeft lam

/-- `E_m(a, c)` of line 415 on the sites `u+1, ..., u+m`. -/
noncomputable def errS (lam : Model) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) : ℝ :=
  bigger (residS 0 ω u m a c - (fmean lam m, gmean lam m))

/-! ### Changing origins (lines 418-445, and 812-828 for a change of source) -/

open Classical in
/-- The index of the `δ`-th left jump relative to the left jump at index zero. -/
noncomputable def leftIdx (e : ℤ → Bool) (δ : ℤ) : ℤ :=
  if hq : ∃ q : ℤ, e q = false ∧ count e {false} q = δ then hq.choose else 0

/-- `j_{i+1}` of line 812: the flux shift behind the site `u+i` when the source `h` of the
translated copy is replaced by `h'`. It is `j` if `h = h'`. -/
def fluxAt (h h' : ℤ → ℤ) (u j : ℤ) (i : ℕ) : ℤ := j - ∑ s ∈ Finset.Ioc u (u + i), (h' s - h s)

/-- `δ_{i+1}` of lines 431-433 (and 815-817). -/
noncomputable def dlt (h h' : ℤ → ℤ) (u d j : ℤ) (ω : LineEnv) : ℕ → ℤ
  | 0 => d
  | i + 1 => leftIdx (ω.1 (u + i + 1)) (dlt h h' u d j ω i) - dlt h h' u d j ω i
      + fluxAt h h' u j (i + 1)

/-- The shift `q_s` of both stacks at the site `s`. -/
noncomputable def shiftAt (h h' : ℤ → ℤ) (u : ℤ) (n : ℕ) (d j : ℤ) (ω : LineEnv) (s : ℤ) : ℤ :=
  if u < s ∧ s ≤ u + n then leftIdx (ω.1 s) (dlt h h' u d j ω (s - u - 1).toNat) else 0

/-- The other copy `W`, read from `W' = ω`. -/
noncomputable def shiftEnv (h h' : ℤ → ℤ) (u : ℤ) (n : ℕ) (d j : ℤ) (ω : LineEnv) : LineEnv :=
  (fun s k => ω.1 s (shiftAt h h' u n d j ω s + k),
    fun s k => ω.2 s (shiftAt h h' u n d j ω s + k))

/-- `scale:eq:shift` (lines 423-427, proof 439-440; `critical:eq:shoot`, line 822). -/
def ShiftId : Prop :=
  ∀ ω, GoodEnv ω → ∀ (h h' : ℤ → ℤ) (u : ℤ) (n : ℕ) (d j : ℤ),
    GoodEnv (shiftEnv h h' u n d j ω) ∧
    ∀ a c : ℤ, respS h' ω u n (a + d - j) (c + dlt h h' u d j ω n)
      = respS h (shiftEnv h h' u n d j ω) u n a c + (-(j : ℝ), (fluxAt h h' u j n : ℝ))

/-- Lines 434-437: the new stacks have the same joint law. -/
def ShiftLaw (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ (h h' : ℤ → ℤ) (u : ℤ) (n : ℕ) (d j : ℤ),
    (∀ i, Measurable fun ω => dlt h h' u d j ω i) ∧
      MeasurePreserving (shiftEnv h h' u n d j) (lawLeft lam) (lawLeft lam)

/-- The deterministic path that `dlt` follows. It is `d + i * j` if `h = h'`. -/
def traj (h h' : ℤ → ℤ) (u d j : ℤ) (i : ℕ) : ℤ := d + ∑ k ∈ Finset.Ioc 0 i, fluxAt h h' u j k

/-- `scale:eq:shifttail` (lines 429-431, proof 442-445) in the maximal form that the stopped
martingale gives (used at lines 931 and 1581). `C` is numerical. -/
def ShiftTail (𝓜 : Set Model) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ lam : Model, lam ∈ 𝓜 → ∀ (h h' : ℤ → ℤ) (u : ℤ) (n : ℕ) (d j : ℤ) (V : ℝ),
    (∀ i ≤ n, |(traj h h' u d j i : ℝ)| ≤ V) → ∀ t : ℝ, 1 ≤ t →
      lawLeft lam {ω | ∃ i ≤ n,
          C * (Real.sqrt (n * t * V) + n * t) < |(dlt h h' u d j ω i : ℝ) - traj h h' u d j i|}
        ≤ ENNReal.ofReal (2 * Real.exp (-t))

/-! ### The crude bound (lines 449-464) -/

/-- `scale:le:coarse`. The moment claim of its second sentence is not used by a statement here. -/
def Coarse (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a c : ℤ) (t : ℝ), 1 ≤ t →
    lawLeft lam {ω | (n : ℝ)
        + C * (Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t) < errS lam ω 0 n a c}
      ≤ ENNReal.ofReal (C * (n + 1) * Real.exp (-t))

/-! ### All subintervals at once (lines 809-825) -/

/-- One environment `W = shiftEnv h h' 0 n d j ω` serves all subintervals `(u, u+m]` of
`(0, n]` at once (lines 809-825). It follows from `ShiftId` applied at the origin `u`. -/
def WalkStmt (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ (n : ℕ) (d j : ℤ) (h h' : ℤ → ℤ),
    ∀ᵐ ω ∂lawLeft lam, ∀ u m : ℕ, 1 ≤ m → u + m ≤ n → ∀ a c : ℤ,
      respS h' ω u m (a + dlt h h' 0 d j ω u - fluxAt h h' 0 j u)
          (c + dlt h h' 0 d j ω (u + m))
        = respS h (shiftEnv h h' 0 n d j ω) u m a c
          + (-(fluxAt h h' 0 j u : ℝ), (fluxAt h h' 0 j (u + m) : ℝ))

/-- The bound with the maximum over all sites (lines 440-444 and 831-832). -/
abbrev WalkTail (𝓜 : Set Model) : Prop := ShiftTail 𝓜

/-! ### The tree law -/

/-- The arrows at index zero on the sites `1, ..., n` point left up to the site `b` and right
after it. -/
def setArrows (n b : ℕ) (ω : LineEnv) : LineEnv :=
  (fun x k => if k = 0 ∧ 1 ≤ x ∧ x ≤ (n : ℤ) then decide ((b : ℤ) < x) else ω.1 x k, ω.2)

/-- `P^tree` on the sites `1, ..., n`, in the variables of the line: `b` is uniform on
`0, ..., n` and everything else is as under `P^L`. The case `b = n` is `P^L`. -/
noncomputable def lawTree (lam : Model) (n : ℕ) : Measure LineEnv :=
  ((n : ENNReal) + 1)⁻¹ • ∑ b ∈ Finset.range (n + 1), (lawLeft lam).map (setArrows n b)

end ArwHyper
