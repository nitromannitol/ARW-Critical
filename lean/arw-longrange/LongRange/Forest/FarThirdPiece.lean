/-
The third bound of `eq:far`, lines 251 and 257-259: the deferred jumps are at most the share in
`B(P)` and `ε ^ q T`. The estimate for one tree (`ThirdBoundPiece`), summed over the trees of the
forest, with the facts on the process, on the torus step and on the sums over the trees.
-/
import LongRange.StageBFar
import LongRange.StageBLink
import LongRange.Forest.LocalPieceCore
import LongRange.Forest.Shared

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace Forest

open StageB

/-- A termwise bound of a sum over a list by two sums over the same list. -/
lemma third_list_sum {α : Type*} (f g h : α → ℝ) (c₁ c₂ : ℝ) (l : List α)
    (hl : ∀ e ∈ l, f e ≤ c₁ * g e + c₂ * h e) :
    (l.map f).sum ≤ c₁ * (l.map g).sum + c₂ * (l.map h).sum := by
  refine (List.sum_le_sum hl).trans_eq ?_
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]

/-- `FarThirdPiece`, from the shared facts of the process (`good`, `vert`), of the torus step
(`step`) and of the sums over the trees (`sums`). -/
theorem farThird_of_facts (good : LinkGoodPiece) (vert : NewVertexPiece)
    (step : WalkMassPiece → WalkTorusPiece → ∀ d : ℕ, 1 ≤ d → ∀ D : ℕ,
      ∃ Cw α₀ : ℝ, 0 < Cw ∧ 0 < α₀ ∧ α₀ ≤ 1 / 4 ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
          1 < N ∧ 0 < torusEps d N α ∧ eps d α ≤ torusEps d N α ∧
          torusEps d N α ≤ 2 * eps d α ∧
          StepOK (fun x : Torus d N => torusStep α x) (torusEps d N α) Cw D ∧
          IsStepLaw (fun x : Torus d N => torusStep α x) (torusEps d N α))
    (sums : LinkBound → MarkovPiece → MeasurablePiece →
      ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), ModelOK d N lam α r p → ∀ H : ℕ, 1 ≤ H →
        ∀ β : Torus d N → ℕ,
          let total : (Finset (Torus d N) → ℝ) → ℝ := fun f =>
            ∫ ω, ((proc H β ω).done.map fun e => f e.seen).sum ∂(torusLaw d N lam α r p)
          total (sizeT (torusStep α) (sOf lam) r p H) = reachMean d N lam α r p β ∧
          total (deferK (torusStep α) (sOf lam) r p H) = kZero d N lam α r p H β ∧
          ∀ K : Torus d N → ℝ, (∀ x, K (-x) = K x) → ∀ L : ℕ,
            total (fun E => farSum (torusStep α) (sOf lam) r p H E K L)
              = bSum d N lam α r p H L β K) :
    FarThirdPiece := by
  intro link markov meas mass torus facts basic tries coin third d hd lam hlam q L H hq hqL hLH
  have h1H : 1 ≤ H := by omega
  have hL : L < H := by omega
  obtain ⟨Cw, αs, -, hαs, -, hstep⟩ := step mass torus d hd (4 * H + L + 1)
  obtain ⟨C, hC, htree⟩ := third facts basic tries coin H L Cw h1H hL
  refine ⟨C + 1, αs, by linarith, hαs, ?_⟩
  intro α hα
  obtain ⟨Ns, hNs⟩ := hstep α hα
  refine ⟨Ns, ?_⟩
  intro N _ hN hodd p hp r hr β
  obtain ⟨hNN, hε0, -, -, hP, -⟩ := hNs N hN hodd
  have hmod : ModelOK d N lam α r p :=
    ⟨hd, hNN, hlam, hα.1, hr, ⟨by linarith [hp.1], hp.2⟩⟩
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold sOf
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  have hpr : Probs (sOf lam) r p := ⟨hs, hr, by linarith [hp.1], hp.2.le⟩
  have : IsProbabilityMeasure (torusLaw d N lam α r p) := by
    exact (TorusLawPiece_holds d N lam α r p hmod.1 hmod.2.1 hlam hα.1 hr
      ⟨by linarith [hp.1], hp.2.le⟩).2
  set ε : ℝ := torusEps d N α with hε
  have hPnn : ∀ x : Torus d N, 0 ≤ torusStep α x := hP.1
  have hPsym : ∀ x : Torus d N, torusStep α (-x) = torusStep α x := hP.2.2.1
  have hε1 : ε ≤ 1 := hP.2.2.2.2.2.1
  obtain ⟨hsize, hdef, hfar⟩ := sums link markov meas d N lam α r p hmod H h1H β
  set S : TorusEnv d N → ℝ := fun ω => ((proc H β ω).done.map fun e =>
    sizeT (torusStep α) (sOf lam) r p H e.seen).sum with hS
  set W : TorusEnv d N → ℝ := fun ω => ((proc H β ω).done.map fun e =>
    farSum (torusStep α) (sOf lam) r p H e.seen (torusStep α) L).sum with hW
  set D : TorusEnv d N → ℝ := fun ω => ((proc H β ω).done.map fun e =>
    deferK (torusStep α) (sOf lam) r p H e.seen).sum with hD
  have iS : Integrable S (torusLaw d N lam α r p) :=
    local_int good vert meas d N lam α r p hmod H h1H β (sizeT (torusStep α) (sOf lam) r p H)
  have iW : Integrable W (torusLaw d N lam α r p) :=
    local_int good vert meas d N lam α r p hmod H h1H β
      (fun E => farSum (torusStep α) (sOf lam) r p H E (torusStep α) L)
  have iD : Integrable D (torusLaw d N lam α r p) :=
    local_int good vert meas d N lam α r p hmod H h1H β (deferK (torusStep α) (sOf lam) r p H)
  set B : ℝ := bSum d N lam α r p H L β (torusStep α) with hB
  set T : ℝ := reachMean d N lam α r p β with hT
  have hsize' : ∫ ω, S ω ∂(torusLaw d N lam α r p) = T := hsize
  have hfar' : ∫ ω, W ω ∂(torusLaw d N lam α r p) = B := hfar (torusStep α) hPsym L
  have hdef' : ∫ ω, D ω ∂(torusLaw d N lam α r p) = kZero d N lam α r p H β := hdef
  have hpt : ∀ ω, D ω ≤ C * W ω + C * ε ^ (H + 1) * S ω := by
    intro ω
    refine third_list_sum _ _ _ _ _ _ fun e he => ?_
    refine (htree (Torus d N) (torusStep α) ε (sOf lam) r p e.seen hP hpr
      ((local_trees good vert d N H β ω).1 e he)).trans_eq ?_
    ring
  have hmain : kZero d N lam α r p H β ≤ C * B + C * ε ^ (H + 1) * T := by
    rw [← hdef', ← hsize', ← hfar', ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iW.const_mul _) (iS.const_mul _)]
    exact integral_mono iD ((iW.const_mul _).add (iS.const_mul _)) hpt
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hB0 : 0 ≤ B := integral_nonneg fun ω => Residual.farPairs_nonneg H L hPnn _
  have hεq : ε ^ (H + 1) ≤ ε ^ q := pow_le_pow_of_le_one hε0.le hε1 (by omega)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεq hC) hT0
  have h2 := mul_nonneg (pow_nonneg hε0.le q) hT0
  linear_combination hmain + h1 + hB0 + h2

/-- **The third bound of `eq:far`**, lines 251 and 257-259. -/
theorem FarThirdPiece_holds : FarThirdPiece :=
  farThird_of_facts LinkGoodPiece_holds NewVertexPiece_holds TorusStepFacts_holds
    (TreeSumFacts_holds LinkGoodPiece_holds NewVertexPiece_holds)

end Forest
end ArwLongrange
