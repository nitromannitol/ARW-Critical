/-
The cut of `LinkStep` (the seed and the tree, lines 146 and 159) into three claims: the exploration
with omitted steps is the tree with retention, the iterates of `eq:q` are means over that tree, and
the limits. Definitions, statements and the implication between them.

Line numbers are those of the text.
-/
import LongRange.StageBSeedParts
import LongRange.StepLaw

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

variable {d : ℕ}

/-! ## The two sides -/

/-- The number of addresses of length `m` which the exploration processes at some time. -/
noncomputable def levelCount (K : Set (Site d)) (h : ℕ) (ω : List (Fin 2) → Mark d) (m : ℕ) : ℕ :=
  Set.ncard {w : Fin m → Fin 2 | ∃ n : ℕ, ∃ v ∈ (after K h n ω).1, v.addr = List.ofFn w}

section Tree

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- The number of vertices of depth `m` of a tree. -/
def lvl (t : ℕ → TCell G) (m : ℕ) : ℕ :=
  ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Present t)).card

/-- The mean of `F` over the tree with lookback `h` visited through the depths below `N`, the root
reading its old bit by `o`. -/
noncomputable def treeMean (P : G → ℝ) (s r p : ℝ) (h : ℕ) (o : Option Bool) (N : ℕ)
    (F : (ℕ → TCell G) → ℝ) : ℝ :=
  oldSum r o fun a _ => emitSum s p a fun b k =>
    visitsBack P s r p h (List.range' 2 (2 ^ N - 2)) F
      (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)

end Tree

/-! ## The three claims -/

/-- **(i) The exploration with omitted steps is the tree with retention.** The numbers of processed
vertices at the depths below `N` have the law of the numbers of vertices of the tree in which each
child is kept with the mass `p` of `K` and a kept child takes a step of the conditioned law.

Text: lines 103-105; the retention is the split of the step law of line 165. -/
def LinkExplorePiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ h : ℕ, 1 ≤ h → ∀ lam α r δ : ℝ, 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    IsStepLaw (fun x : Site d => stepP α x) δ → ∀ K : Set (Site d), 0 < (stepLaw d α).real K →
    ∀ N : ℕ, 1 ≤ N → ∀ F : (ℕ → ℕ) → ℝ, (∀ c c' : ℕ → ℕ, (∀ m < N, c m = c' m) → F c = F c') →
      ∫ ω, F (levelCount K h (rootZero ω)) ∂markLaw d lam α r
        = treeMean (condStep α K) (sOf lam) r ((stepLaw d α).real K) h (some false) N
            (fun t => F (lvl t))

/-- **(ii) The iterates of `eq:q` are means over the tree.** From the constant `a` the `n`-th
iterate counts the vertices of the depths `h, …, h + n - 1` with the weight `z`, and every vertex
of depth `n` with the factor `1 - a`. `a = 0` gives the Laplace transform; `z = 0` with `a = 1`
gives the survival to depth `n`.

Text: lines 105 and 146. -/
def LinkStatePiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ →
    ∀ h : ℕ, 1 ≤ h → ∀ s r p z a : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ z → a ∈ Set.Icc (0 : ℝ) 1 → ∀ n : ℕ,
        nuZero (h := h) P s r p ((stepZ P s r p z)^[n] fun _ => a)
          = treeMean P s r p h (some false) (h + n) fun t =>
              1 - Real.exp (-(z * ∑ j ∈ Finset.range n, (lvl t (h + j) : ℝ))) * (1 - a) ^ lvl t n

/-- **The identity between the exploration and the operators on states**, at any retention. -/
def LinkIdentity : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ h : ℕ, 1 ≤ h → ∀ lam α r δ z a : ℝ, 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    IsStepLaw (fun x : Site d => stepP α x) δ → ∀ K : Set (Site d), 0 < (stepLaw d α).real K →
    0 ≤ z → a ∈ Set.Icc (0 : ℝ) 1 → ∀ n : ℕ,
      nuZero (h := h) (condStep α K) (sOf lam) r ((stepLaw d α).real K)
          ((stepZ (condStep α K) (sOf lam) r ((stepLaw d α).real K) z)^[n] fun _ => a)
        = ∫ ω, (1 - Real.exp (-(z * ∑ j ∈ Finset.range n,
              (levelCount K h (rootZero ω) (h + j) : ℝ)))
            * (1 - a) ^ levelCount K h (rootZero ω) n) ∂markLaw d lam α r

/-- **(iii) The limits** `n → ∞`: survival and the Laplace transform of `J`.

Text: lines 146 and 159. -/
def LinkLimitPiece : Prop :=
  LinkIdentity → OrderPiece → EquationPiece → LinkPiece

/-! ## The implication -/

lemma condStep_isStepLaw {α δ : ℝ} (hP : IsStepLaw (fun x : Site d => stepP α x) δ)
    {K : Set (Site d)} (hK : 0 < (stepLaw d α).real K) :
    IsStepLaw (condStep α K) (δ / (stepLaw d α).real K) ∧ (stepLaw d α).real K ≤ 1 := by
  classical
  obtain ⟨h0, h1, h2⟩ := hP
  have hind : ∀ x, 0 ≤ K.indicator (fun x : Site d => stepP α x) x :=
    fun x => Set.indicator_nonneg (fun y _ => h0 y) x
  have hsum : Summable (K.indicator fun x : Site d => stepP α x) := h1.summable.indicator K
  have hmass : (stepLaw d α).real K = ∑' x, K.indicator (fun x : Site d => stepP α x) x := by
    have e : stepLaw d α K
        = ENNReal.ofReal (∑' x, K.indicator (fun x : Site d => stepP α x) x) := by
      rw [Short.StepLawFacts.eq_tsum, ENNReal.ofReal_tsum_of_nonneg hind hsum]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ K <;> simp [hx]
    rw [measureReal_def, e, ENNReal.toReal_ofReal (tsum_nonneg hind)]
  have hc : condStep α K
      = fun x => K.indicator (fun x : Site d => stepP α x) x / (stepLaw d α).real K := by
    funext x
    by_cases hx : x ∈ K <;> simp [condStep, hx]
  refine ⟨⟨fun x => ?_, ?_, fun x => ?_⟩, ?_⟩
  · rw [hc]
    exact div_nonneg (hind x) hK.le
  · have := hsum.hasSum.div_const ((stepLaw d α).real K)
    rw [← hmass, div_self hK.ne'] at this
    rw [hc]
    exact this
  · rw [hc]
    refine div_le_div_of_nonneg_right ?_ hK.le
    exact (Set.indicator_le_self' (fun y _ => h0 y) x).trans (h2 x)
  · rw [hmass, ← h1.tsum_eq]
    exact hsum.tsum_le_tsum (fun x => Set.indicator_le_self' (fun y _ => h0 y) x) h1.summable

/-- The identity follows from the claims (i) and (ii). -/
theorem linkIdentity_of_parts (explore : LinkExplorePiece) (state : LinkStatePiece) :
    LinkIdentity := by
  intro d hd h hh lam α r δ z a hlam hr hP K hK hz ha n
  obtain ⟨hc, h1⟩ := condStep_isStepLaw hP hK
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    have h2 : 0 < 1 + lam := by linarith
    exact ⟨div_nonneg hlam.le h2.le, (div_le_one h2).2 (by linarith)⟩
  have e := explore d hd h hh lam α r δ hlam hr hP K hK (h + n) (by omega)
    (fun c => 1 - Real.exp (-(z * ∑ j ∈ Finset.range n, (c (h + j) : ℝ))) * (1 - a) ^ c n)
    (fun c c' hcc => by
      have hsum : ∑ j ∈ Finset.range n, (c (h + j) : ℝ)
          = ∑ j ∈ Finset.range n, (c' (h + j) : ℝ) :=
        Finset.sum_congr rfl fun j hj => by
          rw [hcc (h + j) (by have := Finset.mem_range.1 hj; omega)]
      simp only [hsum, hcc n (by omega)])
  rw [state (Site d) (condStep α K) _ hc h hh (sOf lam) r _ z a hs hr ⟨hK.le, h1⟩ hz ha n]
  exact e.symm

/-- `LinkStep` from its three parts. -/
theorem linkStep_of_parts (explore : LinkExplorePiece) (state : LinkStatePiece)
    (limit : LinkLimitPiece) : LinkStep :=
  limit (linkIdentity_of_parts explore state)

end StageB
end ArwLongrange
