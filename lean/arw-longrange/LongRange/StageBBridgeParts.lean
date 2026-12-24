/-
The bridge `BridgeEnd` cut into rows: the random stacks on the torus are the independent
instructions of the finite network `torusChain`, and the final state of the stacks has the law
given by the threshold stabilization of that network. The stacks are those of line 93 of the text;
the second clause of `BridgeEnd` is the particle conservation of lines 180-182.

The rows are statements only, `def ... : Prop`, and nothing about them is proved here. The one
theorem, `BridgeEnd_of`, derives `BridgeEnd` from them.
-/
import LongRange.StageBBridge
import LongRange.StageBModelPieces
import LongRange.Model.MeasurablePiece
import ArwDensity.MoveLawSpec

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

/-! ## The final state of a stack -/

/-- Every site of `W` uses a jump to the sink infinitely often. -/
def SinkOften {V : Type} (W : Finset V) (s : MStacks V) : Prop :=
  ∀ x ∈ W, {j : ℕ | s x j = some none}.Infinite

/-- `l` is a legal list which leaves `W` stable and never topples outside `W`. -/
def Settles {V : Type} [DecidableEq V] (W : Finset V) (s : MStacks V) (η : Conf V)
    (l : List V) : Prop :=
  TLegal (inside (↑W) fun _ => 1) s η l ∧ TStable (inside (↑W) fun _ => 1) s η l Set.univ

/-- The configuration after a list which settles `W`; `η` itself if there is none. -/
noncomputable def settled {V : Type} [DecidableEq V] (W : Finset V) (s : MStacks V)
    (η : Conf V) : Conf V :=
  open Classical in
  if h : ∃ l, Settles W s η l then (mrun s η h.choose).1 else η

/-! ## The rows -/

/-- The network of the torus is admissible and each of its rows sums to `p`. -/
def BridgeChainPiece : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α p : ℝ), 0 < lam → 0 ≤ p → p < 1 →
    (∑ x : Torus d N, torusStep α x) = 1 →
    Admissible (torusChain d N α p lam) ∧ ∀ x, ∑ y, (torusChain d N α p lam).P x y = p

/-- The sleepers and the thinned stacks of the torus are independent, and the thinned stacks have
the law of the instructions of the network. -/
def BridgeLawPiece : Prop :=
  BridgeChainPiece →
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), 0 < lam → 0 ≤ r → r ≤ 1 → 0 ≤ p → p < 1 →
    (∑ x : Torus d N, torusStep α x) = 1 →
    Measurable (torusMoves : TorusEnv d N → MStacks (Torus d N)) ∧
      (torusLaw d N lam α r p).map (fun ω => (ω.1, torusMoves ω))
        = (Measure.infinitePi fun _ : Torus d N => coin r).prod
            (moveMeasure (torusChain d N α p lam))

/-- Integration over the sleeper pattern. -/
def BridgePatternPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℝ), 0 ≤ r → r ≤ 1 →
    (∑ a : V → Bool, patWeight r a) = 1 ∧
    (∀ x : V, (∑ a : V → Bool, patWeight r a * (if a x then 1 else 0)) = r) ∧
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (f : (V → Bool) × X → ℝ), (∀ a, Integrable (fun y => f (a, y)) μ) →
      Integrable f ((Measure.infinitePi fun _ : V => coin r).prod μ) ∧
        ∫ z, f z ∂((Measure.infinitePi fun _ : V => coin r).prod μ)
          = ∑ a : V → Bool, patWeight r a * ∫ y, f (a, y) ∂μ

/-- Where every row of the network loses mass, almost surely every site jumps to the sink
infinitely often. -/
def SinkOftenPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    (∀ i, ∑ j, N.P i j < 1) → ∀ᵐ s ∂(moveMeasure N), SinkOften Finset.univ s

/-- The final state: it does not depend on the list; it exists when the sinks are used often, with
the odometer counted by the same list; it is `η` on a stable state; and it is unchanged by using
the first instruction at an active site of `W`. -/
def SettlePiece : Prop :=
  ∀ (V : Type) [DecidableEq V] (W : Finset V) (s : MStacks V) (η : Conf V),
    (∀ l, Settles W s η l → settled W s η = (mrun s η l).1) ∧
    (SinkOften W s → ∃ l, Settles W s η l ∧
      ∀ x, odometer (inside (↑W) fun _ => 1) s η x = (l.count x : ℕ∞)) ∧
    ((∀ i ∈ W, actives (η i) = 0) → settled W s η = η) ∧
    ∀ z ∈ W, 0 < actives (η z) → SinkOften W s →
      settled W s η = settled W (shiftAt z s) (move z (s z 0) η)

/-- The final state is measurable in the stacks. -/
def SettleMeasPiece : Prop :=
  SettlePiece →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (W : Finset V) (η : Conf V) (A : Set (Conf V)),
    MeasurableSet {s : MStacks V | settled W s η ∈ A}

/-- No site of `E` is ever reached exactly when the run which never topples `E` ends with no active
particle on `E`. -/
def SettleUnreachedPiece : Prop :=
  SettlePiece →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset V) (s : MStacks V) (η : Conf V),
    SinkOften (Finset.univ \ E) s →
    ((∀ v ∈ E, v ∉ visitedSites (fun _ => 1) s η) ↔
      ∀ i ∈ E, actives (settled (Finset.univ \ E) s η i) = 0)

/-- The law of the final state of the stacks is the stabilization of the network. -/
def SettleMeanPiece : Prop :=
  SinkOftenPiece → SettlePiece → SettleMeasPiece →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    (∀ i, ∑ j, N.P i j < 1) → ∀ (W : Finset V) (A : Set (Conf V)) (η : Conf V),
    (moveMeasure N).real {s | settled W s η ∈ A}
      = ArwMonotonicity.stab N W (A.indicator fun _ => 1) η

/-- With threshold one, `stabAt` is the stabilization of the library. -/
def SettleOrderPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (W : Finset V) (f : Conf V → ℝ) (η : Conf V),
    StepOne.stabAt N (fun _ => 1) W f η = ArwMonotonicity.stab N W f η

/-- Particle conservation for one stack: the sleepers at the end and the particles lost to the sink
make up the added particles and the sleepers at the start. -/
def SettleMassPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (β : V → ℕ) (a : V → Bool) (s : MStacks V)
    (l : List V), Settles Finset.univ s (initConf β a) l →
    (Finset.univ.filter fun x => (mrun s (initConf β a) l).1 x = none).card
        + ∑ x, ((Finset.range (l.count x)).filter fun j => s x j = some none).card
      = ∑ x, β x + (Finset.univ.filter fun x => a x = true).card

/-- Whether instruction `j` of `x` is used does not depend on that instruction. -/
def FreshInstrPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (η : Conf V) (x : V) (j : ℕ) (M : Set (Move V)),
    MeasurableSet {s : MStacks V | (j : ℕ∞) < odometer (fun _ => 1) s η x} ∧
    moveMeasure N {s | (j : ℕ∞) < odometer (fun _ => 1) s η x ∧ s x j ∈ M}
      = moveMeasure N {s | (j : ℕ∞) < odometer (fun _ => 1) s η x} * moveLaw N x M

/-- Particle conservation in the mean, `eq:mass`: the number of jumps is integrable, and a jump is
lost with probability `1 - p`. -/
def SettleBalancePiece : Prop :=
  SinkOftenPiece → SettlePiece → SettleMeasPiece → SettleMassPiece → FreshInstrPiece →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (p : ℝ), p < 1 → (∀ i, ∑ j, N.P i j = p) → ∀ (β : V → ℕ) (a : V → Bool),
    Integrable (fun s : MStacks V => ((∑ x, departures s x
        (odometer (fun _ => 1) s (initConf β a) x).toNat : ℕ) : ℝ)) (moveMeasure N) ∧
    ∑ v, (moveMeasure N).real {s | settled Finset.univ s (initConf β a) v = none}
      = (∑ x, (β x : ℝ)) + ((Finset.univ.filter fun x => a x = true).card : ℝ)
        - (1 - p) * ∫ s, ((∑ x, departures s x
            (odometer (fun _ => 1) s (initConf β a) x).toNat : ℕ) : ℝ) ∂(moveMeasure N)

/-! ## The bridge from the rows -/

theorem BridgeEnd_of (hC : BridgeChainPiece) (hL : BridgeLawPiece) (hP : BridgePatternPiece)
    (hS : SinkOftenPiece) (hF : SettlePiece) (hM : SettleMeasPiece) (hU : SettleUnreachedPiece)
    (hH : SettleMeanPiece) (hO : SettleOrderPiece) (hMa : SettleMassPiece) (hI : FreshInstrPiece)
    (hB : SettleBalancePiece) : BridgeEnd := by
  intro d N _ lam α r p hlam hr0 hr1 hp0 hp1 hsum β
  obtain ⟨hadm, hrow⟩ := hC d N lam α p hlam hp0 hp1 hsum
  obtain ⟨hmv, hlaw⟩ := hL hC d N lam α r p hlam hr0 hr1 hp0 hp1 hsum
  set μ := moveMeasure (torusChain d N α p lam) with hμ
  set π := Measure.infinitePi fun _ : Torus d N => coin r with hπ
  have : ∀ i, IsProbabilityMeasure (moveLaw (torusChain d N α p lam) i) :=
    fun i => (moveLawSpec_holds _ _ hadm i).1
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    unfold moveMeasure
    infer_instance
  have hlt : ∀ i, ∑ j, (torusChain d N α p lam).P i j < 1 := fun i => by
    rw [hrow]; exact hp1
  have hsink : ∀ᵐ s ∂μ, SinkOften Finset.univ s := hS _ _ hadm hlt
  have hG : Measurable fun ω : TorusEnv d N => (ω.1, torusMoves ω) := measurable_fst.prodMk hmv
  obtain ⟨hw1, hwx, hint⟩ := hP (Torus d N) r hr0 hr1
  constructor
  · intro E
    set T : Set ((Torus d N → Bool) × MStacks (Torus d N)) :=
      {z | ∀ v ∈ E, v ∉ visitedSites (fun _ => 1) z.2 (initConf β z.1)} with hT
    have hTm : MeasurableSet T := by
      have hvis := fun v => ((MeasurablePiece_holds.1 (Torus d N)
        ((Torus d N → Bool) × MStacks (Torus d N)) (fun z => z.2)
        (fun z => initConf β z.1)
        (fun x j m => by
          have h : Measurable fun z : (Torus d N → Bool) × MStacks (Torus d N) => z.2 x j :=
            (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_snd)
          exact h (show MeasurableSet ({m} : Set (Move (Torus d N))) from trivial))
        (fun x o => by
          have h : Measurable fun z : (Torus d N → Bool) × MStacks (Torus d N) => z.1 :=
            measurable_fst
          exact h (Set.toFinite {a : Torus d N → Bool | initConf β a x = o}).measurableSet)
        (fun _ => 1)).1 v).2
      have h : T = ⋂ v ∈ E,
          {z : (Torus d N → Bool) × MStacks (Torus d N) |
            v ∈ visitedSites (fun _ => 1) z.2 (initConf β z.1)}ᶜ := by
        ext z
        simp [hT]
      rw [h]
      exact E.measurableSet_biInter fun v _ => (hvis v).compl
    have hmap : (torusLaw d N lam α r p).real
        {ω | ∀ v ∈ E, v ∉ visitedSites (fun _ => 1) (torusMoves ω) (initConf β ω.1)}
          = (π.prod μ).real T := by
      rw [← hlaw, map_measureReal_apply hG hTm]
      rfl
    have hslice : ∀ a, MeasurableSet (Prod.mk a ⁻¹' T) := fun a => measurable_prodMk_left hTm
    have hpat : (π.prod μ).real T = ∑ a, patWeight r a * μ.real (Prod.mk a ⁻¹' T) := by
      have hind : ∀ a, (fun s => T.indicator (fun _ => (1 : ℝ)) (a, s))
          = (Prod.mk a ⁻¹' T).indicator (fun _ => (1 : ℝ)) := fun a => rfl
      have h := (hint (MStacks (Torus d N)) μ (T.indicator fun _ => (1 : ℝ)) fun a => by
        rw [hind a]
        exact (integrable_const (1 : ℝ)).indicator (hslice a)).2
      rw [← hπ, integral_indicator_const (1 : ℝ) hTm, smul_eq_mul, mul_one] at h
      rw [h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hind a, integral_indicator_const (1 : ℝ) (hslice a), smul_eq_mul, mul_one]
    rw [hmap, hpat]
    unfold patMean
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have hae : μ.real (Prod.mk a ⁻¹' T) = μ.real {s | settled (Finset.univ \ E) s (initConf β a)
        ∈ {ζ : Conf (Torus d N) | ∀ i ∈ E, actives (ζ i) = 0}} := by
      refine measureReal_congr ?_
      filter_upwards [hsink] with s hs
      exact propext (hU hF (Torus d N) E s (initConf β a) fun x _ => hs x (Finset.mem_univ x))
    have hne : (noneActive E : Conf (Torus d N) → ℝ)
        = Set.indicator {ζ | ∀ i ∈ E, actives (ζ i) = 0} (fun _ => 1) := by
      funext ζ
      simp [noneActive, Set.indicator_apply]
    rw [hae, hO _ _ hadm, hne]
    exact hH hS hF hM _ _ hadm hlt _ _ _
  · have hbal := fun a => hB hS hF hM hMa hI _ _ hadm p hp1 hrow β a
    set J : (Torus d N → Bool) × MStacks (Torus d N) → ℝ := fun z =>
      ((∑ x, departures z.2 x
        (odometer (fun _ => 1) z.2 (initConf β z.1) x).toNat : ℕ) : ℝ) with hJ
    obtain ⟨hJi, hJe⟩ := hint (MStacks (Torus d N)) μ J fun a => (hbal a).1
    rw [← hπ] at hJi hJe
    have hmean : ∫ ω, (torusJumps β ω : ℝ) ∂(torusLaw d N lam α r p)
        = ∑ a, patWeight r a * ∫ s, J (a, s) ∂μ := by
      rw [← hJe, ← hlaw, integral_map hG.aemeasurable]
      · rfl
      · rw [hlaw]
        exact hJi.aestronglyMeasurable
    have hstab : ∀ v a, StepOne.stabAt (torusChain d N α p lam) (fun _ => 1) Finset.univ
        (asleepAt v) (initConf β a)
          = μ.real {s | settled Finset.univ s (initConf β a) v = none} := by
      intro v a
      have h : (asleepAt v : Conf (Torus d N) → ℝ)
          = Set.indicator {ζ | ζ v = none} (fun _ => 1) := by
        funext ζ
        simp [asleepAt, Set.indicator_apply]
      rw [hO _ _ hadm, h]
      exact (hH hS hF hM _ _ hadm hlt _ _ _).symm
    have hcard : ∑ a : Torus d N → Bool, patWeight r a *
        ((Finset.univ.filter fun x => a x = true).card : ℝ) = Fintype.card (Torus d N) * r := by
      have h : ∀ a : Torus d N → Bool,
          ((Finset.univ.filter fun x => a x = true).card : ℝ)
            = ∑ x, if a x then (1 : ℝ) else 0 := fun a => by
        rw [Finset.sum_boole]
      simp only [h, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [hwx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hr : ∑ a : Torus d N → Bool, patWeight r a *
        ∑ v, μ.real {s | settled Finset.univ s (initConf β a) v = none}
          = (∑ x, (β x : ℝ)) + Fintype.card (Torus d N) * r
            - (1 - p) * ∑ a, patWeight r a * ∫ s, J (a, s) ∂μ := by
      have h : ∀ a : Torus d N → Bool, patWeight r a *
          ∑ v, μ.real {s | settled Finset.univ s (initConf β a) v = none}
            = patWeight r a * (∑ x, (β x : ℝ))
              + patWeight r a * ((Finset.univ.filter fun x => a x = true).card : ℝ)
              - (1 - p) * (patWeight r a * ∫ s, J (a, s) ∂μ) := fun a => by
        rw [(hbal a).2]
        ring
      rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hw1, one_mul, hcard, ← Finset.mul_sum]
    unfold excess
    rw [hmean]
    simp only [hstab, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [hr]
    simp only [← Finset.sum_mul, hw1, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

end StageB
end ArwLongrange
