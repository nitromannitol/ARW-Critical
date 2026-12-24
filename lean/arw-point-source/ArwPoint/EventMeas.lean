/-
The conditions (L1)-(L3) on the box, for fixed data `(V, S, u, η)`, define a measurable set of
numbers of particles and instructions.
-/
import ArwPoint.PiecesB
import ArwDensity.OdoVMeas
import ArwPoint.ArrowPush

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ} [NeZero d] {lam : ℝ}

private lemma measurable_arrow (y : Site d) (k : ℕ) :
    Measurable fun ω : Stacks d => (arwModel d lam).arrow ω.2 y k :=
  (measurable_jumpDir k).comp ((measurable_pi_apply y).comp measurable_snd)

omit [NeZero d] in
private lemma measurable_instr (y : Site d) (j : ℕ) : Measurable fun ω : Stacks d => ω.2 y j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply y).comp measurable_snd)

omit [NeZero d] in
private lemma measurable_part (y : Site d) : Measurable fun ω : Stacks d => ω.1 y :=
  (measurable_pi_apply y).comp measurable_fst

omit [NeZero d] in
private lemma measurable_card_range (n : ℕ) (P : ℕ → Stacks d → Prop)
    [∀ ω, DecidablePred fun j => P j ω] (hP : ∀ j, MeasurableSet {ω | P j ω}) :
    Measurable fun ω => ((Finset.range n).filter fun j => P j ω).card := by
  have e : (fun ω => ((Finset.range n).filter fun j => P j ω).card)
      = fun ω => ∑ j ∈ Finset.range n, if P j ω then 1 else 0 := by
    funext ω
    exact Finset.card_filter _ _
  rw [e]
  exact Finset.measurable_sum _ fun j _ => Measurable.ite (hP j) measurable_const measurable_const

omit [NeZero d] in
private lemma measurable_apply_nat {β : Type*} [MeasurableSpace β] (F : ℕ → Stacks d → β)
    (hF : ∀ n, Measurable (F n)) (n : Stacks d → ℕ) (hn : Measurable n) :
    Measurable fun ω => F (n ω) ω := by
  have h : Measurable fun p : Stacks d × ℕ => F p.2 p.1 :=
    measurable_from_prod_countable_left hF
  exact h.comp (measurable_id.prodMk hn)

omit [NeZero d] in
private lemma measurable_jumpsOut (x : Site d) (n : Stacks d → ℕ) (hn : Measurable n) :
    Measurable fun ω : Stacks d => jumpsOut d ω x (n ω) := by
  refine measurable_apply_nat (fun k ω => jumpsOut d ω x k) (fun k => ?_) n hn
  refine measurable_card_range k (fun j ω => ω.2 x j ≠ none) fun j => ?_
  exact (measurable_instr x j (MeasurableSet.of_discrete (s := {(none : Instr d)}))).compl

omit [NeZero d] in
private lemma measurable_jumpsTo (y x : Site d) (n : Stacks d → ℕ) (hn : Measurable n) :
    Measurable fun ω : Stacks d => jumpsTo d ω y x (n ω) := by
  refine measurable_apply_nat (fun k ω => jumpsTo d ω y x k) (fun k => ?_) n hn
  refine measurable_card_range k (fun j ω => ∃ p, ω.2 y j = some p ∧ nbr y p = x) fun j => ?_
  exact measurable_instr y j
    (MeasurableSet.of_discrete (s := {o : Instr d | ∃ p, o = some p ∧ nbr y p = x}))

omit [NeZero d] in
private lemma measurable_odoNat (V : Finset (Site d)) (x : Site d) :
    Measurable fun ω : Stacks d => (odoV d V ω x).toNat :=
  (Measurable.of_discrete (f := fun a : ℕ∞ => a.toNat)).comp (odoVMeas_holds d V x)

/-- The number of jumps of a stabilization is measurable. -/
lemma measurable_jumps (V : Finset (Site d)) (x : Site d) :
    Measurable fun ω : Stacks d => (arwModel d lam).jumps V ω.1 ω.2 x := by
  show Measurable fun ω : Stacks d => if odoV d V ω x = ⊤ then (⊤ : ℕ∞)
    else (jumpsOut d ω x (odoV d V ω x).toNat : ℕ∞)
  refine Measurable.ite (odoVMeas_holds d V x (measurableSet_singleton ⊤)) measurable_const ?_
  exact (Measurable.of_discrete (f := fun n : ℕ => (n : ℕ∞))).comp
    (measurable_jumpsOut x _ (measurable_odoNat V x))

lemma measurableSet_occ (V : Finset (Site d)) (x : Site d) (b : Bool) :
    MeasurableSet {ω : Stacks d | b = (arwModel d lam).occ V ω.1 ω.2 x} := by
  have hc : Measurable fun ω : Stacks d => partCount d ω (fun y => (odoV d V ω y).toNat) x := by
    unfold partCount
    refine ((measurable_part x).add (Finset.measurable_sum _ fun y _ => ?_)).sub
      (measurable_jumpsOut x _ (measurable_odoNat V x))
    exact measurable_jumpsTo y x _ (measurable_odoNat V y)
  have h : Measurable fun ω : Stacks d => (arwModel d lam).occ V ω.1 ω.2 x := by
    show Measurable fun ω : Stacks d => finalOcc d V ω x
    unfold finalOcc
    refine (Measurable.of_discrete
      (f := fun n : ℕ => decide (x ∈ V ∧ n = 1))).comp hc
  have := h (measurableSet_singleton b)
  simpa only [Set.preimage, Set.mem_singleton_iff, eq_comm] using this

private lemma measurable_arrivals (u : Site d → ℕ) (F : Finset (Site d)) (z : Site d) :
    Measurable fun ω : Stacks d => arrivals ((arwModel d lam).arrow ω.2) u F z := by
  unfold arrivals
  refine Finset.measurable_sum _ fun y _ => ?_
  refine measurable_card_range (u y) (fun k ω => nbr y ((arwModel d lam).arrow ω.2 y k) = z)
    fun k => ?_
  exact measurable_arrow (lam := lam) y k
    (MeasurableSet.of_discrete (s := {e : Fin d × Bool | nbr y e = z}))

private lemma measurable_divE (u : Site d → ℕ) (x : Site d) :
    Measurable fun ω : Stacks d => divE ((arwModel d lam).arrow ω.2) u x := by
  unfold divE disc
  refine Finset.measurable_sum _ fun e _ => Measurable.sub ?_ measurable_const
  refine (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp ?_
  refine measurable_card_range _ (fun k ω =>
    (arwModel d lam).arrow ω.2 (nbr x (e.1, !e.2)) k = e) fun k => ?_
  exact measurable_arrow (lam := lam) _ k (measurableSet_singleton e)

/-- The tuples with given data are admissible on a measurable set of inputs. -/
theorem measurableSet_stabilizes (N : ℕ) (M : ℝ) (R : ℕ) (t : Tuple d) :
    MeasurableSet {ω : Stacks d | Stabilizes (arwModel d lam) N M R ω.1 ω.2 t} := by
  have e : {ω : Stacks d | Stabilizes (arwModel d lam) N M R ω.1 ω.2 t}
      = {_ω | (∃ Q : Finset (Site d), IsCube Q ∧ t.V = ↑Q) ∨ t.V = Set.univ}
        ∩ {_ω | t.S = ∅ ∨ IsCube t.S}
        ∩ {_ω | ∀ x ∉ t.V, t.u x = 0}
        ∩ {_ω | ∀ x ∈ nbox (0 : Site d) (N + 1), (t.u x : ℝ) ≤ M * (R : ℝ) ^ 2}
        ∩ (⋂ x, {ω | x ∈ nbox (0 : Site d) (N - 1) → x ∈ t.V →
            lap t.u x = (input ω.1 t.S x : ℝ) - (if t.η x then 1 else 0)
              + divE ((arwModel d lam).arrow ω.2) t.u x})
        ∩ (⋂ Q : Finset (Site d), {ω | IsCube Q → (Q : Set (Site d)) ⊆ t.V →
            Q ⊆ nbox (0 : Site d) (N - 1) → ∀ x ∈ Q,
              (t.u x : ℕ∞) = (arwModel d lam).jumps Q (fun z => input ω.1 t.S z +
                arrivals ((arwModel d lam).arrow ω.2) t.u
                  ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z) ω.2 x ∧
              t.η x = (arwModel d lam).occ Q (fun z => input ω.1 t.S z +
                arrivals ((arwModel d lam).arrow ω.2) t.u
                  ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z) ω.2 x}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨h.domain, h.seed⟩, h.vanish⟩, h.cap⟩, h.balance⟩, h.stab⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hin : ∀ z : Site d, Measurable fun ω : Stacks d => input ω.1 t.S z := fun z =>
    (measurable_part z).add measurable_const
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    (MeasurableSet.inter (.const _) (.const _)) (.const _)) (.const _)) ?_) ?_
  · refine MeasurableSet.iInter fun x => ?_
    by_cases h1 : x ∈ nbox (0 : Site d) (N - 1)
    swap
    · simp only [h1, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]
    by_cases h2 : x ∈ t.V
    swap
    · simp only [h2, IsEmpty.forall_iff, implies_true, Set.ofPred_true, MeasurableSet.univ]
    simp only [h1, h2, forall_const]
    refine measurableSet_eq_fun measurable_const (Measurable.add (Measurable.sub ?_
      measurable_const) (measurable_divE t.u x))
    exact (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp (hin x)
  · refine MeasurableSet.iInter fun Q => ?_
    by_cases h1 : IsCube Q ∧ (Q : Set (Site d)) ⊆ t.V ∧ Q ⊆ nbox (0 : Site d) (N - 1)
    swap
    · have : {ω : Stacks d | IsCube Q → (Q : Set (Site d)) ⊆ t.V →
          Q ⊆ nbox (0 : Site d) (N - 1) → ∀ x ∈ Q,
            (t.u x : ℕ∞) = (arwModel d lam).jumps Q (fun z => input ω.1 t.S z +
              arrivals ((arwModel d lam).arrow ω.2) t.u
                ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z) ω.2 x ∧
            t.η x = (arwModel d lam).occ Q (fun z => input ω.1 t.S z +
              arrivals ((arwModel d lam).arrow ω.2) t.u
                ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z) ω.2 x} = Set.univ :=
        Set.eq_univ_of_forall fun ω a b c => absurd ⟨a, b, c⟩ h1
      rw [this]
      exact .univ
    simp only [h1.1, h1.2.1, h1.2.2, forall_const, Set.ofPred_forall, Set.ofPred_and]
    refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => ?_
    have hg : Measurable fun ω : Stacks d => ((fun z => input ω.1 t.S z +
        arrivals ((arwModel d lam).arrow ω.2) t.u
          ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z, ω.2) : Stacks d) :=
      (Measurable.of_eval fun z => (hin z).add (measurable_arrivals _ _ z)).prodMk measurable_snd
    refine MeasurableSet.inter ?_ ?_
    · exact ((measurable_jumps (lam := lam) Q x).comp hg)
        (MeasurableSet.of_discrete (s := {a : ℕ∞ | (t.u x : ℕ∞) = a}))
    · exact hg (measurableSet_occ (lam := lam) Q x (t.η x))

end ArwPoint
