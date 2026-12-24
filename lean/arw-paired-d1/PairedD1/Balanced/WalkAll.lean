/-
The shift identity on all subintervals at once (lines 809-825), from the identity at each origin.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

lemma WalkAllStmt_flux (h h' : ℤ → ℤ) (u i : ℕ) (j : ℤ) :
    fluxAt h h' u (fluxAt h h' 0 j u) i = fluxAt h h' 0 j (u + i) := by
  unfold fluxAt
  have e : (0 : ℤ) + ((u + i : ℕ) : ℤ) = (u : ℤ) + (i : ℤ) := by push_cast; ring
  have h1 : (0 : ℤ) + (u : ℤ) = u := zero_add _
  have h2 : (∑ s ∈ Finset.Ioc (0 : ℤ) u, (h' s - h s))
      + ∑ s ∈ Finset.Ioc (u : ℤ) (u + i), (h' s - h s)
      = ∑ s ∈ Finset.Ioc (0 : ℤ) (u + i), (h' s - h s) := by
    rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx hy => by
      rw [Finset.mem_Ioc] at hx hy; omega),
      Finset.Ioc_union_Ioc_eq_Ioc (by omega) (by omega)]
  rw [e, h1, ← h2]
  ring

lemma WalkAllStmt_dlt (h h' : ℤ → ℤ) (u : ℕ) (d j : ℤ) (ω : LineEnv) (i : ℕ) :
    dlt h h' u (dlt h h' 0 d j ω u) (fluxAt h h' 0 j u) ω i = dlt h h' 0 d j ω (u + i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : (u : ℤ) + (i : ℤ) + 1 = (0 : ℤ) + ((u + i : ℕ) : ℤ) + 1 := by push_cast; ring
    show leftIdx (ω.1 ((u : ℤ) + i + 1)) _ - _ + _ = _
    rw [ih, WalkAllStmt_flux h h' u (i + 1) j, e]
    rfl

/-- The outputs of an interval depend on the stacks at its sites only. -/
lemma WalkAllStmt_resp (h : ℤ → ℤ) (ω ω' : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ)
    (heq : ∀ s : ℤ, u < s → s ≤ u + m → ω.1 s = ω'.1 s ∧ ω.2 s = ω'.2 s) :
    respS h ω u m a c = respS h ω' u m a c := by
  have hr : restr u m ω = restr u m ω' := by
    unfold restr
    refine Prod.ext ?_ ?_
    · funext i k
      have := i.2
      exact congrFun (heq (u + 1 + i.1) (by omega) (by omega)).1 k
    · funext i k
      have := i.2
      exact congrFun (heq (u + 1 + i.1) (by omega) (by omega)).2 k
  have ho : outS h ω u m a c = outS h ω' u m a c := by
    unfold outS
    split_ifs with hm
    · have h1 := (heq (u + 1) (by omega) (by omega)).1
      have h2 := (heq (u + m) (by omega) le_rfl).1
      simp only [ysolS, hr, h1, h2]
    · rfl
  simp only [respS, ho]

theorem WalkAllStmt_holds (𝓜 : Set Model) : WalkAllStmt 𝓜 := by
  intro good shiftId lam hlam n d j h h'
  filter_upwards [good lam hlam] with ω hω
  intro u m hm hum a c
  have key := (shiftId ω hω h h' u m (dlt h h' 0 d j ω u) (fluxAt h h' 0 j u)).2 a c
  rw [WalkAllStmt_dlt h h' u d j ω m, WalkAllStmt_flux h h' u m j] at key
  rw [key]
  refine congrArg₂ (· + ·) ?_ rfl
  refine WalkAllStmt_resp h _ _ _ _ _ _ fun s hs1 hs2 => ?_
  have hsh : shiftAt h h' u m (dlt h h' 0 d j ω u) (fluxAt h h' 0 j u) ω s
      = shiftAt h h' 0 n d j ω s := by
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, s = (u : ℤ) + i + 1 := ⟨(s - u - 1).toNat, by omega⟩
    have e1 : ((u : ℤ) + i + 1 - u - 1).toNat = i := by omega
    have e2 : ((u : ℤ) + i + 1 - 0 - 1).toNat = u + i := by omega
    unfold shiftAt
    rw [ite_eq_left (by omega), ite_eq_left (by omega), e1, e2, WalkAllStmt_dlt h h' u d j ω i]
  unfold shiftEnv
  simp only [hsh, and_self]

end ArwHyper
