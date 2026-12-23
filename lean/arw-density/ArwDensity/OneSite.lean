import ArwDensity.FamilyWired
/-
One-site probabilities and the bounds for the density.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

/-- Probability under `p V` that `x` is occupied. -/
noncomputable def oneSite (d : ℕ) (p : (V : Finset (Site d)) → (V → Bool) → ℝ)
    (V : Finset (Site d)) (x : V) : ℝ :=
  ∑ y, if y x then p V y else 0

/-- The cylinder "the origin is occupied". -/
lemma cylP_zero (p : (V : Finset (Site d)) → (V → Bool) → ℝ) (V : Finset (Site d))
    (h0 : (0 : Site d) ∈ V) :
    cylP d V {0} (p V) (fun _ => true) = oneSite d p V ⟨0, h0⟩ := by
  unfold cylP oneSite
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
  constructor
  · intro h
    simpa [h0] using h ⟨0, Finset.mem_singleton_self 0⟩
  · rintro h ⟨w, hw⟩
    obtain rfl := Finset.mem_singleton.mp hw
    simpa [h0] using h

lemma tendsto_cylP_zero (p : (V : Finset (Site d)) → (V → Bool) → ℝ)
    (μ : Measure (Site d → Bool)) (hμ : IsLocalLimit d p μ) :
    Tendsto (fun V => cylP d V {0} (p V) (fun _ => true)) atTop (𝓝 (dens d μ)) := by
  have h := hμ.2.2 {0} (fun _ => true)
  have hs : {ω : Site d → Bool | ∀ w : ({0} : Finset (Site d)), ω w = true}
      = {ω | ω 0 = true} := by
    ext ω
    constructor
    · intro h
      exact h ⟨0, Finset.mem_singleton_self 0⟩
    · rintro h ⟨w, hw⟩
      obtain rfl := Finset.mem_singleton.mp hw
      exact h
  unfold dens
  rw [← hs]
  exact h

/-- On one site the particle sleeps with probability `lam/(1+lam)`, otherwise it leaves. -/
lemma wired_single (hd : 1 ≤ d) (hlam : 0 < lam) :
    wired d lam ({0} : Finset (Site d)) (fun _ => true) = lam / (1 + lam) := by
  have hN : Admissible (grid d lam ({0} : Finset (Site d))) := gridAdmissible d hd lam hlam _
  let i : ({0} : Finset (Site d)) := ⟨0, Finset.mem_singleton_self 0⟩
  have one : ∀ j : ({0} : Finset (Site d)), j = i := fun j =>
    Subtype.ext (Finset.mem_singleton.mp j.2)
  set f : Conf ({0} : Finset (Site d)) → ℝ :=
    fun ζ => if pattern ζ = (fun _ => true) then 1 else 0 with hf
  have h1 : wired d lam ({0} : Finset (Site d)) (fun _ => true)
      = stab (grid d lam {0}) Finset.univ f (fun _ => some 1) := lawFrom_eq_stab hN _ _
  have ha : attempt (fun _ => some 1) i = fun _ => none := by
    funext j
    rw [one j]
    simp [attempt, sleepTry]
  have hl : leave (fun _ => some 1) i = fun _ => some 0 := by
    funext j
    rw [one j]
    simp [leave, actives]
  have sa : stab (grid d lam {0}) Finset.univ f (fun _ => none) = 1 := by
    rw [stab_of_stable (fun _ _ => rfl)]
    have : pattern (fun _ : ({0} : Finset (Site d)) => (none : Option ℕ)) = fun _ => true := rfl
    simp [hf, this]
  have sl : stab (grid d lam {0}) Finset.univ f (fun _ => some 0) = 0 := by
    rw [stab_of_stable (fun _ _ => rfl)]
    have : pattern (fun _ : ({0} : Finset (Site d)) => (some 0 : Option ℕ)) ≠ fun _ => true :=
      fun h => Bool.false_ne_true (congrFun h i)
    exact ite_eq_right this
  have hP : ∀ j, (grid d lam ({0} : Finset (Site d))).P i j = 0 := fun j => by
    rw [one j]
    exact hN.zero_diag i
  have h2 := harmonic_stab (W := Finset.univ) hN f (fun _ => some 1) i (Finset.mem_univ i)
    (by simp [actives])
  rw [h1, ← h2]
  simp only [topple, ha, hl, sa, sl, hP, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero,
    add_zero, mul_one]
  rfl

lemma oneSite_mono (p : (V : Finset (Site d)) → (V → Bool) → ℝ) (hp : Family d p)
    (U V : Finset (Site d)) (h : U ⊆ V) (x : U) :
    oneSite d p U x ≤ oneSite d p V ⟨x, h x.2⟩ := by
  have hf : Monotone fun y : U → Bool => if y x then (1 : ℝ) else 0 := by
    intro a b hab
    have := hab x
    revert this
    cases ha : a x <;> cases hb : b x <;> simp [ha, hb]
  have key := hp.mono U V h _ hf
  rw [sum_mul_marginal] at key
  simpa only [oneSite, ite_mul, one_mul, zero_mul, Function.comp] using key

/-- The density of the wired limit lies between `lam/(1+lam)` and `1`. -/
lemma dens_bounds (hd : 1 ≤ d) (hlam : 0 < lam) (μ : Measure (Site d → Bool))
    (hμ : IsWiredLimit d lam μ) : lam / (1 + lam) ≤ dens d μ ∧ dens d μ ≤ 1 := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  refine ⟨?_, measureReal_le_one⟩
  have hp := family_wired (d := d) hd hlam
  refine ge_of_tendsto (tendsto_cylP_zero (wired d lam) μ hμ) ?_
  filter_upwards [eventually_ge_atTop ({0} : Finset (Site d))] with V hV
  have h0 : (0 : Site d) ∈ V := hV (Finset.mem_singleton_self 0)
  rw [cylP_zero _ V h0]
  refine le_trans ?_ (oneSite_mono _ hp {0} V hV ⟨0, Finset.mem_singleton_self 0⟩)
  rw [← wired_single (d := d) hd hlam]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun y =>
    if y ⟨0, Finset.mem_singleton_self 0⟩ then wired d lam {0} y else 0)
    (fun y _ => ?_) (Finset.mem_univ (fun _ => true)))
  · simp
  · split
    · exact hp.nonneg _ _
    · exact le_rfl

end ArwDensity

#print axioms ArwDensity.cylP_zero
#print axioms ArwDensity.tendsto_cylP_zero
#print axioms ArwDensity.wired_single
#print axioms ArwDensity.oneSite_mono
#print axioms ArwDensity.dens_bounds
