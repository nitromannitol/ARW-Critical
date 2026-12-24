/-
The row `FirstStmt` (o.384-386): the first release has a signed error, root by root. The exact
formula and the interpolation turn the error into the difference of the occupation and its
truncation, which is the sign row.
-/
import HighDimSeeded.Lower.Cuts.Expand
import HighDimSeeded.Lower.Cuts.Propag
import HighDimSeeded.Lower.Proofs.Shared.ReleaseFib
import HighDimSeeded.Proofs.MeasW

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

private lemma meas_visT (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)) (x : Torus d n) :
    MeasurableSet (visT α S x : Set (KEnvV (Torus d n) d)) :=
  ((MeasWStmt_holds (Torus d n) d tstep Set.univ ↑S α).2 x).1.congr (by simp [visT])

private lemma meas_occT (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)) (x : Torus d n) :
    MeasurableSet (occT α S x : Set (KEnvV (Torus d n) d)) :=
  (((MeasWStmt_holds (Torus d n) d tstep Set.univ ↑S α).2 x).2.1 (some 0)).compl.congr
    (by ext κ; simp [occT, occW, holdT]; exact decide_eq_true_iff.symm)

private lemma meas_holdT (α : Torus d n →₀ ℕ) (S : Finset (Torus d n))
    (s : Conf (Torus d n) × (Torus d n → ℕ)) :
    MeasurableSet {κ : KEnvV (Torus d n) d | holdT α S κ = s} := by
  have h := (MeasWStmt_holds (Torus d n) d tstep Set.univ ↑S α).2
  have e : {κ : KEnvV (Torus d n) d | holdT α S κ = s}
      = (⋂ x, {κ | (holdK tstep Set.univ ↑S α κ).1 x = s.1 x})
        ∩ ⋂ x, {κ | (holdK tstep Set.univ ↑S α κ).2 x = s.2 x} := by
    ext κ
    simp only [holdT, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Prod.ext_iff,
      funext_iff]
  rw [e]
  exact (MeasurableSet.iInter fun x => (h x).2.1 _).inter
    (MeasurableSet.iInter fun x => (h x).2.2 _)

private lemma meas_occHat (α : Torus d n →₀ ℕ) (b₀ : ℕ) (S : Finset (Torus d n))
    (j x : Torus d n) : MeasurableSet (occHat α b₀ S j x : Set (KEnvV (Torus d n) d)) := by
  have hl : ∀ c, MeasurableSet {κ : KEnvV (Torus d n) d | relT α S j κ b₀ = c} :=
    measurableSet_bind (meas_holdT α (insert j S))
      (g := fun s κ => levelW tstep κ ↑S j s b₀)
      (fun s c => measurableSet_levelW tstep ↑S j s b₀ c)
  have e : (occHat α b₀ S j x : Set (KEnvV (Torus d n) d))
      = ⋃ c ∈ {c : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) | occW c.1.1 x = true},
          {κ | relT α S j κ b₀ = c} := by
    ext κ
    simp [occHat]
  rw [e]
  exact .biUnion (Set.to_countable _) fun c _ => hl c

private lemma int_term {d n : ℕ} {lam r p : ℝ} [IsFiniteMeasure (lawT d n lam r p)]
    {A B : Set (KEnvV (Torus d n) d)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun κ => ind A κ * (ind B κ - r)) (lawT d n lam r p) := by
  have hm : ∀ C : Set (KEnvV (Torus d n) d), MeasurableSet C → Measurable (ind C) :=
    fun C hC => measurable_const.indicator hC
  refine Integrable.of_bound ((hm A hA).mul ((hm B hB).sub_const r)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun κ => ?_)
  have h1 : |ind A κ| ≤ 1 := by
    unfold ind
    by_cases h : κ ∈ A <;> simp [h]
  have h2 : |ind B κ - r| ≤ 1 := by
    unfold ind
    rw [abs_le]
    by_cases h : κ ∈ B <;> simp [h] <;> constructor <;> linarith [hr.1, hr.2]
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1

theorem FirstStmt_holds : FirstStmt := by
  intro exact1 interp sign lam hlam b₀ hb₀ p₀ hp₀
  obtain ⟨ds, hs⟩ := sign lam hlam b₀ hb₀ p₀ hp₀
  obtain ⟨d₁, h₁⟩ := shift_mem hlam
  refine ⟨max ds d₁, fun d hd => ?_⟩
  obtain ⟨hd1, hr⟩ := h₁ d ((le_max_right _ _).trans hd)
  obtain ⟨ns, Hs⟩ := hs d ((le_max_left _ _).trans hd)
  refine ⟨ns, fun n hn z p hz hp α v => ?_⟩
  have hr' := hr z hz
  have hsign := Hs n hn z p hz hp α v
  dsimp only at hsign ⊢
  set r := sOf lam + z * tauOf d with hrdef
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr'
  have hpI : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have := prop_prob (n := n) (p := p) hd1 hlam hrI
  have hwf : Wf ((∅, ∅, {v}) : Term d n) := ⟨Finset.empty_subset _, Finset.disjoint_empty_right _⟩
  have h1 := exact1 d n lam r p hd1 hlam hrI hpI α ∅ ∅ {v} v hwf (Finset.mem_singleton_self v)
  have h2 := interp d n lam r p hd1 hlam hr' hpI α b₀ ∅ ∅ {v} v hwf (Finset.mem_singleton_self v)
  simp only [Finset.prod_empty, Finset.prod_singleton, mul_one, insert_empty_eq] at h1 h2
  have hA := meas_visT α {v} v
  have i1 : Integrable (fun κ => ind (visT α {v} v) κ * (ind (occT α ∅ v) κ - r))
      (lawT d n lam r p) := int_term hA (meas_occT α ∅ v) hrI
  have i2 : Integrable (fun κ => ind (visT α {v} v) κ * (ind (occHat α b₀ ∅ v v) κ - r))
      (lawT d n lam r p) := int_term hA (meas_occHat α b₀ ∅ v v) hrI
  have herr : Lf lam r p α ∅ ∅ {v}
      - ∑ t' : Term d n, K1 lam r p b₀ (∅, ∅, {v}) v t' * Lt lam r p α t'
      = ∫ κ, ind (visT α {v} v) κ * (ind (occT α ∅ v) κ - ind (occHat α b₀ ∅ v v) κ)
          ∂lawT d n lam r p := by
    rw [h1, h2, ← integral_sub i1 i2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun κ => by ring)
  rw [herr]
  exact hsign

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.FirstStmt_holds
