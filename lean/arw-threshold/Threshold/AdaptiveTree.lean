/-
The tree of the answers when bits are asked one at a time, each at most once. The mean of a
function of the answers over the bits of density `ρ` is its mean over the tree.
-/
import Threshold.Pieces
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArwThreshold.Adaptive

variable {ι : Type}

/-! ## The tree of answers -/

/-- The answers after at most `n` more questions, when `l` has been answered. -/
def run (next : List Bool → Option ι) (a : ι → Bool) : ℕ → List Bool → List Bool
  | 0, l => l
  | n + 1, l => match next l with
    | none => l
    | some i => run next a n (l ++ [a i])

/-- The mean of `f` over the final answers, when `l` has been answered and each further answer is
`true` with probability `ρ`. -/
def treeMean (next : List Bool → Option ι) (ρ : ℝ) (f : List Bool → ℝ) :
    ℕ → List Bool → ℝ
  | 0, l => f l
  | n + 1, l => match next l with
    | none => f l
    | some _ => ρ * treeMean next ρ f n (l ++ [true])
        + (1 - ρ) * treeMean next ρ f n (l ++ [false])

private lemma answers_stop (next : List Bool → Option ι) (a : ι → Bool) (k : ℕ)
    (h : next (answers next a k) = none) (m : ℕ) :
    answers next a (k + m) = answers next a k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (match next (answers next a (k + m)) with
      | none => answers next a (k + m)
      | some i => answers next a (k + m) ++ [a i]) = _
    rw [ih, h]

lemma run_answers (next : List Bool → Option ι) (a : ι → Bool) (n k : ℕ) :
    run next a n (answers next a k) = answers next a (k + n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases h : next (answers next a k) with
    | none => rw [answers_stop next a k h]; simp [run, h]
    | some i =>
      have e : answers next a (k + 1) = answers next a k ++ [a i] := by simp [answers, h]
      rw [show k + (n + 1) = (k + 1) + n by omega, ← ih, e]
      simp [run, h]

/-- The answers from `l` on do not read the bits which were asked before `l`. -/
private lemma run_congr (next : List Bool → Option ι)
    (hdist : ∀ (l : List Bool) (j k : ℕ), j < k → k ≤ l.length → (next (l.take k)).isSome →
      next (l.take j) ≠ next (l.take k))
    (a a' : ι → Bool) (n : ℕ) (l : List Bool)
    (h : ∀ i, (∀ j < l.length, next (l.take j) ≠ some i) → a i = a' i) :
    run next a n l = run next a' n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases hl : next l with
    | none => simp [run, hl]
    | some i =>
      have hi : a i = a' i := by
        refine h i fun j hj => ?_
        have := hdist l j l.length hj le_rfl (by simp [hl])
        rwa [List.take_length, hl] at this
      simp only [run, hl, ← hi]
      refine ih _ fun i' hi' => h i' fun j hj => ?_
      have := hi' j (by simp; omega)
      rwa [List.take_append_of_le_length hj.le] at this

/-! ## The mean over the tree is the integral over the bits -/

lemma isProbabilityMeasure_coin {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (coin ρ) := by
  constructor
  simp only [coin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hρ.1 (sub_nonneg.2 hρ.2), add_sub_cancel, ENNReal.ofReal_one]

/-- A function which does not read the bit `i` is independent of it. -/
private lemma indepFun_bit [DecidableEq ι] {ρ : ℝ} [IsProbabilityMeasure (coin ρ)] (i : ι)
    (g : (ι → Bool) → ℝ) (hg : Measurable g) (hloc : ∀ a c, g (Function.update a i c) = g a) :
    IndepFun (fun a : ι → Bool => a i) g (Measure.infinitePi fun _ : ι => coin ρ) := by
  set m : ι → MeasurableSpace (ι → Bool) := fun j =>
    MeasurableSpace.comap (fun a => a j) inferInstance with hm
  have hle : ∀ j, m j ≤ MeasurableSpace.pi := fun j => (measurable_pi_apply j).comap_le
  have hind : iIndep m (Measure.infinitePi fun _ : ι => coin ρ) :=
    (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_infinitePi (P := fun _ : ι => coin ρ) (X := fun _ => id)
        fun _ => measurable_id)
  have key := indep_iSup_of_disjoint hle hind (disjoint_compl_right (a := ({i} : Set ι)))
  have hem : Measurable[⨆ j ∈ ({i} : Set ι)ᶜ, m j]
      fun a : ι → Bool => Function.update a i false := by
    refine @Measurable.of_eval _ _ _ (⨆ j ∈ ({i} : Set ι)ᶜ, m j) _ _ fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact measurable_const
    · simp only [Function.update_of_ne hj]
      exact Measurable.of_comap_le
        (le_iSup₂ (f := fun k (_ : k ∈ ({i} : Set ι)ᶜ) => m k) j hj)
  have hg' : Measurable[⨆ j ∈ ({i} : Set ι)ᶜ, m j] g := by
    have e : g = g ∘ fun a => Function.update a i false := funext fun a => (hloc a false).symm
    rw [e]
    exact hg.comp hem
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left key
    (le_iSup₂ (f := fun k (_ : k ∈ ({i} : Set ι)) => m k) i rfl)) hg'.comap_le

/-- Splitting according to a bit which neither function reads. -/
private lemma integral_bit [DecidableEq ι] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (i : ι)
    (g₁ g₂ : (ι → Bool) → ℝ) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hi₁ : Integrable g₁ (Measure.infinitePi fun _ : ι => coin ρ))
    (hi₂ : Integrable g₂ (Measure.infinitePi fun _ : ι => coin ρ))
    (h₁ : ∀ a c, g₁ (Function.update a i c) = g₁ a)
    (h₂ : ∀ a c, g₂ (Function.update a i c) = g₂ a) :
    Integrable (fun a => if a i = true then g₁ a else g₂ a)
        (Measure.infinitePi fun _ : ι => coin ρ) ∧
      ∫ a, (if a i = true then g₁ a else g₂ a) ∂(Measure.infinitePi fun _ : ι => coin ρ)
        = ρ * ∫ a, g₁ a ∂(Measure.infinitePi fun _ : ι => coin ρ)
          + (1 - ρ) * ∫ a, g₂ a ∂(Measure.infinitePi fun _ : ι => coin ρ) := by
  have := isProbabilityMeasure_coin hρ
  set ν : Measure (ι → Bool) := Measure.infinitePi fun _ : ι => coin ρ with hν
  set φ : Bool → ℝ := fun b => if b = true then 1 else 0 with hφ
  set ψ : Bool → ℝ := fun b => if b = true then 0 else 1 with hψ
  have e : (fun a : ι → Bool => if a i = true then g₁ a else g₂ a)
      = fun a => φ (a i) * g₁ a + ψ (a i) * g₂ a := by
    funext a
    cases h : a i <;> simp [hφ, hψ]
  have hmφ : Measurable fun a : ι → Bool => φ (a i) :=
    (Measurable.of_discrete (f := φ)).comp (measurable_pi_apply i)
  have hmψ : Measurable fun a : ι → Bool => ψ (a i) :=
    (Measurable.of_discrete (f := ψ)).comp (measurable_pi_apply i)
  have j₁ : Integrable (fun a => φ (a i) * g₁ a) ν :=
    hi₁.bdd_mul (c := 1) hmφ.aestronglyMeasurable (.of_forall fun a => by
      cases h : a i <;> simp [hφ])
  have j₂ : Integrable (fun a => ψ (a i) * g₂ a) ν :=
    hi₂.bdd_mul (c := 1) hmψ.aestronglyMeasurable (.of_forall fun a => by
      cases h : a i <;> simp [hψ])
  have hmean : ∀ f : Bool → ℝ, ∫ a, f (a i) ∂ν = ρ * f true + (1 - ρ) * f false := by
    intro f
    have hp := measurePreserving_eval_infinitePi (fun _ : ι => coin ρ) i
    have h : ∫ b, f b ∂coin ρ = ∫ a, f (a i) ∂ν := by
      rw [← hp.map_eq]
      exact integral_map hp.measurable.aemeasurable
        (Measurable.of_discrete (f := f)).aestronglyMeasurable
    have ht : (coin ρ).real {true} = ρ := by
      simp [coin, measureReal_def, ENNReal.toReal_ofReal hρ.1]
    have hf : (coin ρ).real {false} = 1 - ρ := by
      simp [coin, measureReal_def, ENNReal.toReal_ofReal (sub_nonneg.2 hρ.2)]
    rw [← h, integral_fintype Integrable.of_finite, Fintype.sum_bool, ht, hf,
      smul_eq_mul, smul_eq_mul]
  have split : ∀ (f : Bool → ℝ) (g : (ι → Bool) → ℝ), Measurable g →
      (∀ a c, g (Function.update a i c) = g a) →
      ∫ a, f (a i) * g a ∂ν = (∫ a, f (a i) ∂ν) * ∫ a, g a ∂ν := by
    intro f g hg hloc
    have h := (indepFun_bit (ρ := ρ) i g hg hloc).comp (Measurable.of_discrete (f := f))
      measurable_id
    exact h.integral_fun_mul_eq_mul_integral
      ((Measurable.of_discrete (f := f)).comp (measurable_pi_apply i)).aestronglyMeasurable
      hg.aestronglyMeasurable
  rw [e]
  refine ⟨j₁.add j₂, ?_⟩
  rw [integral_add j₁ j₂, split φ g₁ hg₁ h₁, split ψ g₂ hg₂ h₂, hmean, hmean]
  simp [hφ, hψ]

private lemma measurable_run (next : List Bool → Option ι) (f : List Bool → ℝ) (n : ℕ)
    (l : List Bool) : Measurable fun a : ι → Bool => f (run next a n l) := by
  induction n generalizing l with
  | zero =>
    simp only [run]
    exact measurable_const
  | succ n ih =>
    cases hl : next l with
    | none =>
      simp only [run, hl]
      exact measurable_const
    | some i =>
      have e : (fun a : ι → Bool => f (run next a (n + 1) l))
          = fun a => if a i = true then f (run next a n (l ++ [true]))
              else f (run next a n (l ++ [false])) := by
        funext a
        cases h : a i <;> simp [run, hl, h]
      rw [e]
      exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
        (ih _) (ih _)

lemma integral_run (next : List Bool → Option ι)
    (hdist : ∀ (l : List Bool) (j k : ℕ), j < k → k ≤ l.length → (next (l.take k)).isSome →
      next (l.take j) ≠ next (l.take k))
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (f : List Bool → ℝ) (n : ℕ) (l : List Bool) :
    Integrable (fun a => f (run next a n l)) (Measure.infinitePi fun _ : ι => coin ρ) ∧
      ∫ a, f (run next a n l) ∂(Measure.infinitePi fun _ : ι => coin ρ)
        = treeMean next ρ f n l := by
  classical
  have := isProbabilityMeasure_coin hρ
  induction n generalizing l with
  | zero =>
    simp only [run, treeMean]
    exact ⟨integrable_const _, by simp⟩
  | succ n ih =>
    cases hl : next l with
    | none =>
      simp only [run, treeMean, hl]
      exact ⟨integrable_const _, by simp⟩
    | some i =>
      have e : (fun a : ι → Bool => f (run next a (n + 1) l))
          = fun a => if a i = true then f (run next a n (l ++ [true]))
              else f (run next a n (l ++ [false])) := by
        funext a
        cases h : a i <;> simp [run, hl, h]
      have loc : ∀ (b : Bool) (a : ι → Bool) (c : Bool),
          f (run next (Function.update a i c) n (l ++ [b]))
            = f (run next a n (l ++ [b])) := by
        intro b a c
        refine congrArg f (run_congr next hdist _ _ n _ fun i' hi' => ?_)
        refine Function.update_of_ne ?_ _ _
        rintro rfl
        refine hi' l.length (by simp) ?_
        rw [List.take_left' rfl, hl]
      have h := integral_bit hρ i _ _ (measurable_run next f n (l ++ [true]))
        (measurable_run next f n (l ++ [false])) (ih _).1 (ih _).1 (loc true) (loc false)
      rw [e]
      refine ⟨h.1, ?_⟩
      rw [h.2, (ih _).2, (ih _).2]
      simp [treeMean, hl]

end ArwThreshold.Adaptive
