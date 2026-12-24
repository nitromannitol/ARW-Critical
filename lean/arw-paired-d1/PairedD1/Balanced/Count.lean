import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

/-! # Counts in a segment, read on `Fin n` -/

open MeasureTheory ArwStacks ArwDensity ArwMonotonicity

namespace ArwHyper

/-- The count on `x, ..., x+n-1` of a pattern on the line. -/
theorem Lib_Count_countZ (x : ℤ) (n : ℕ) (ω : Site 1 → Bool) :
    countZ (seg x n) ω = cnt (fun i : Fin n => ω (fun _ => x + (i.1 : ℤ))) := by
  classical
  unfold countZ cnt
  symm
  refine Finset.card_bij (fun (i : Fin n) _ => (fun _ => x + (i.1 : ℤ) : Site 1)) ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_filter.2 ⟨?_, (Finset.mem_filter.1 hi).2⟩
    refine Finset.mem_map.2 ⟨x + (i.1 : ℤ), Finset.mem_Ico.2 ⟨by omega, ?_⟩, rfl⟩
    have := i.2
    omega
  · intro i _ j _ h
    have h0 := congrFun h 0
    exact Fin.ext (by omega)
  · intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hv1
    rw [Finset.mem_Ico] at hz
    have hzx : x + ((z - x).toNat : ℤ) = z := by omega
    refine ⟨⟨(z - x).toNat, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · show ω (fun _ => x + ((z - x).toNat : ℤ)) = true
      rw [hzx]
      exact hv2
    · funext _
      exact hzx

/-- The count on the whole of `1, ..., n` of a pattern on it. -/
theorem Lib_Count_countIn (n : ℕ) (y : seg 1 n → Bool) :
    countIn (seg 1 n) (seg 1 n) y = cnt (fun i : Fin n => y (segSite n i)) := by
  classical
  unfold countIn cnt
  symm
  refine Finset.card_bij (fun (i : Fin n) _ => segSite n i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, (segSite n i).2, (Finset.mem_filter.1 hi).2⟩
  · intro i _ j _ h
    have h0 : (1 : ℤ) + (i.1 : ℤ) = 1 + (j.1 : ℤ) :=
      congrFun (congrArg (fun v : seg 1 n => (v : Site 1)) h) 0
    exact Fin.ext (by omega)
  · intro v hv
    obtain ⟨-, -, hv2⟩ := Finset.mem_filter.1 hv
    obtain ⟨z, hz, hzv⟩ := Finset.mem_map.1 v.2
    rw [Finset.mem_Ico] at hz
    have hsite : segSite n ⟨(z - 1).toNat, by omega⟩ = v := by
      apply Subtype.ext
      rw [← hzv]
      funext _
      show (1 : ℤ) + ((z - 1).toNat : ℤ) = z
      omega
    refine ⟨⟨(z - 1).toNat, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hsite⟩
    show y (segSite n ⟨(z - 1).toNat, by omega⟩) = true
    rw [hsite]
    exact hv2

/-- The tail of the count under `π_n` as the probability of a set of patterns. -/
theorem Lib_Count_tailV (lam : Model) (n : ℕ) (m a : ℝ) :
    tailS lam n (seg 1 n) m a = piFin lam n {z | a < |(cnt z : ℝ) - m|} := by
  classical
  unfold tailS piFin
  refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
  rw [Set.mem_ofPred_eq, Lib_Count_countIn]

end ArwHyper

#print axioms ArwHyper.Lib_Count_countZ
#print axioms ArwHyper.Lib_Count_countIn
#print axioms ArwHyper.Lib_Count_tailV
