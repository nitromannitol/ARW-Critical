/-
`SettleMassPiece` (lines 180-182 of the text): particle conservation for one stack. The balance
of a legal list, summed over the sites: the jumps between sites cancel, so the particles at the
end and the jumps to the sink make up the particles at the start. In a stable state the particles
are the sleepers.
-/
import LongRange.StageBBridgeParts
import LongRange.Model.RunPiece

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A departure is a jump to the sink or a jump to a site. -/
private lemma departures_split (s : MStacks V) (x : V) (n : ℕ) :
    departures s x n = ((Finset.range n).filter fun j => s x j = some none).card
      + ∑ y, ((Finset.range n).filter fun j => s x j = some (some y)).card := by
  simp only [departures, Finset.card_filter]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases s x j with _ | _ | z <;> simp

private lemma arrivals_univ (s : MStacks V) (l : List V) (x : V) :
    arrivals s l x
      = ∑ y, ((Finset.range (l.count y)).filter fun j => s y j = some (some x)).card := by
  unfold arrivals
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  rw [List.mem_toFinset] at hy
  simp [List.count_eq_zero_of_not_mem hy]

theorem SettleMassPiece_holds : SettleMassPiece := by
  intro V _ _ β a s l h
  have hθ : ∀ x : V, inside (↑(Finset.univ : Finset V)) (fun _ => 1) x = (1 : ℕ∞) := fun x => by
    simp [inside]
  have hbal := (RunPiece_holds V s (initConf β a)).2.2.2.1 _ l (fun x => (hθ x).ge) h.1
  have hsum := Finset.sum_congr rfl fun x (_ : x ∈ (Finset.univ : Finset V)) => hbal x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hdep : ∑ x, departures s x (l.count x)
      = (∑ x, ((Finset.range (l.count x)).filter fun j => s x j = some none).card)
        + ∑ x, arrivals s l x := by
    simp only [departures_split, arrivals_univ, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  have hfin : ∑ x, ArwMonotonicity.count ((mrun s (initConf β a) l).1 x)
      = (Finset.univ.filter fun x => (mrun s (initConf β a) l).1 x = none).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := h.2 x (Set.mem_univ x)
    rw [hθ] at hx
    have h0 : actives ((mrun s (initConf β a) l).1 x) < 1 := by exact_mod_cast hx
    rcases e : (mrun s (initConf β a) l).1 x with _ | k
    · simp [ArwMonotonicity.count]
    · rw [e] at h0
      simp only [actives, Option.getD_some] at h0
      simp only [ArwMonotonicity.count, reduceCtorEq, ite_false]
      omega
  have hini : ∑ x, ArwMonotonicity.count (initConf β a x)
      = ∑ x, β x + (Finset.univ.filter fun x => a x = true).card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold initConf
    split_ifs <;> simp [ArwMonotonicity.count, *]
  omega

end StageB
end ArwLongrange
