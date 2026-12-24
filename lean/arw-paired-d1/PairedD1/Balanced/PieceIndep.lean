import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

/-!
# The largest residuals on the pieces are independent

The largest residual on `(u, u+n]` depends only on the stacks at the sites of that interval, and
the intervals are disjoint.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal

namespace ArwHyper

/-- Disjoint blocks of independent sites are independent. -/
private lemma PieceIndepStmt_blocks {A : Type} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {K : ℕ} (S : Fin K → Set ℤ)
    (hS : ∀ i j x, x ∈ S i → x ∈ S j → i = j) :
    iIndepFun (fun (i : Fin K) (ω : ℤ → A) (x : S i) => ω x.1)
      (Measure.infinitePi fun _ : ℤ => μ) := by
  have hinj : Function.Injective (fun p : (i : Fin K) × S i => p.2.1) := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
    dsimp only at h
    subst h
    have := hS i j x hx hy
    subst this
    rfl
  have hinj' : ∀ i : Fin K, Function.Injective (fun x : S i => x.1) :=
    fun _ => Subtype.val_injective
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).2 ?_
  have h1 : (Measure.infinitePi fun _ : ℤ => μ).map
        (fun ω (p : (i : Fin K) × S i) => ω p.2.1)
      = Measure.infinitePi fun _ : (i : Fin K) × S i => μ :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => μ) hinj
  have h2 : ∀ i : Fin K, (Measure.infinitePi fun _ : ℤ => μ).map (fun ω (x : S i) => ω x.1)
      = Measure.infinitePi fun _ : S i => μ :=
    fun i => Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => μ) (hinj' i)
  have h3 := Measure.infinitePi_map_piCurry (X := fun (i : Fin K) (_ : S i) => A)
    (fun (i : Fin K) (_ : S i) => μ)
  rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)] at h3
  simp only [h2]
  exact h3

/-- Independence in each factor of a product gives independence of the pairs. -/
private lemma PieceIndepStmt_prod {ι A B : Type} [Fintype ι] [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X : ι → A → A} {Y : ι → B → B} (mX : ∀ i, Measurable (X i))
    (mY : ∀ i, Measurable (Y i)) (hX : iIndepFun X μ) (hY : iIndepFun Y ν) :
    iIndepFun (fun i (ω : A × B) => (X i ω.1, Y i ω.2)) (μ.prod ν) := by
  have mXY : ∀ i, Measurable fun ω : A × B => (X i ω.1, Y i ω.2) :=
    fun i => ((mX i).comp measurable_fst).prodMk ((mY i).comp measurable_snd)
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (mXY i).aemeasurable).2 ?_
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (mX i).aemeasurable).1 hX
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (mY i).aemeasurable).1 hY
  have mXall : Measurable fun a i => X i a := measurable_pi_iff.2 mX
  have mYall : Measurable fun b i => Y i b := measurable_pi_iff.2 mY
  have hpair : ∀ i, (μ.prod ν).map (fun ω => (X i ω.1, Y i ω.2))
      = (μ.map (X i)).prod (ν.map (Y i)) :=
    fun i => (Measure.map_prod_map μ ν (mX i) (mY i)).symm
  have : ∀ i, IsProbabilityMeasure (μ.map (X i)) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (mX i).aemeasurable).2 inferInstance
  have : ∀ i, IsProbabilityMeasure (ν.map (Y i)) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (mY i).aemeasurable).2 inferInstance
  have mp := (measurePreserving_arrowProdEquivProdArrow A B ι (fun i => μ.map (X i))
    (fun i => ν.map (Y i))).symm (MeasurableEquiv.arrowProdEquivProdArrow A B ι)
  simp only [hpair]
  rw [← mp.map_eq, ← h1, ← h2, Measure.map_prod_map μ ν mXall mYall,
    Measure.map_map (MeasurableEquiv.measurable _) (mXall.prodMap mYall)]
  rfl

private lemma PieceIndepStmt_resp (lam : Model) (θ : ℝ) {ω ω' : LineEnv} (u : ℤ) (n : ℕ)
    (h1 : ∀ x, u < x → x ≤ u + n → ω.1 x = ω'.1 x)
    (h2 : ∀ x, u < x → x ≤ u + n → ω.2 x = ω'.2 x) (a c : ℤ) :
    resp lam θ ω u n a c = resp lam θ ω' u n a c := by
  unfold resp
  split
  · rename_i hn
    have hr : restr u n ω = restr u n ω' := by
      unfold restr
      refine Prod.ext (funext fun i => funext fun k => ?_) (funext fun i => funext fun k => ?_)
      · have := i.2
        exact congrFun (h1 (u + 1 + i.1) (by omega) (by omega)) k
      · have := i.2
        exact congrFun (h2 (u + 1 + i.1) (by omega) (by omega)) k
    have hs : sol lam θ ω u n a c = sol lam θ ω' u n a c := by
      unfold sol
      rw [hr]
    rw [hs, h1 (u + 1) (by omega) (by omega), h1 (u + n) (by omega) le_rfl]
  · rfl

private lemma PieceIndepStmt_fold {Ω : Type*} [MeasurableSpace Ω] (s : Finset (ℤ × ℤ))
    (f : ℤ × ℤ → Ω → ℝ) (hf : ∀ p, Measurable (f p)) :
    Measurable fun ω => s.fold max 0 fun p => f p ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    simp only [Finset.fold_insert hp]
    exact (hf p).max ih

private lemma PieceIndepStmt_boxSup (lam : Model) (θ R : ℝ) {ω ω' : LineEnv} (u : ℤ) (n : ℕ)
    (h1 : ∀ x, u < x → x ≤ u + n → ω.1 x = ω'.1 x)
    (h2 : ∀ x, u < x → x ≤ u + n → ω.2 x = ω'.2 x) :
    boxSup lam θ ω u n R = boxSup lam θ ω' u n R := by
  unfold boxSup
  refine Finset.fold_congr fun p _ => ?_
  unfold resAt
  rw [PieceIndepStmt_resp lam θ u n h1 h2]

theorem PieceIndepStmt_holds (𝓜 : Set Model) : PieceIndepStmt 𝓜 := by
  intro hshift lam hlam θ R m K
  have hmeas : ∀ (u : ℤ) (n : ℕ), Measurable fun ω => boxSup lam θ ω u n R := by
    intro u n
    unfold boxSup
    refine PieceIndepStmt_fold _ (fun p ω => resAt lam θ ω u n p.1 p.2) fun p => ?_
    have h := (hshift lam hlam).1 θ u n p.1 p.2
    unfold resAt bigger
    exact (continuous_abs.measurable.comp (h.fst.sub_const _)).max
      (continuous_abs.measurable.comp (h.snd.sub_const _))
  refine ⟨fun i => hmeas _ _, ?_⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Fin K → Set ℤ, S = fun i : Fin K =>
      Set.Ioc ((i.1 * m / K : ℕ) : ℤ) (((i.1 + 1) * m / K : ℕ) : ℤ) := ⟨_, rfl⟩
  have hS : ∀ i j x, x ∈ S i → x ∈ S j → i = j := by
    have key : ∀ i j : Fin K, i < j → ∀ x, x ∈ S i → x ∈ S j → False := by
      intro i j hij x hi hj
      rw [hSdef] at hi hj
      have h : (i.1 + 1) * m / K ≤ j.1 * m / K :=
        Nat.div_le_div_right (Nat.mul_le_mul_right m hij)
      have h' : (((i.1 + 1) * m / K : ℕ) : ℤ) ≤ ((j.1 * m / K : ℕ) : ℤ) := by exact_mod_cast h
      exact absurd (hi.2.trans h') (not_le.2 hj.1)
    intro i j x hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact (key i j h x hi hj).elim
    · exact h
    · exact (key j i h x hj hi).elim
  classical
  -- the stacks of one piece, put to zero elsewhere
  obtain ⟨M, hM⟩ : ∃ M : Fin K → (ℤ → ℤ → Bool) → (ℤ → ℤ → Bool),
      M = fun i a x => if x ∈ S i then a x else fun _ => false := ⟨_, rfl⟩
  have mM : ∀ i, Measurable (M i) := by
    intro i
    rw [hM]
    refine measurable_pi_iff.2 fun x => ?_
    by_cases hx : x ∈ S i
    · simp only [ite_eq_left hx]
      exact measurable_pi_apply x
    · simp only [ite_eq_right hx]
      exact measurable_const
  have hind : ∀ (μ : Measure (ℤ → Bool)) [IsProbabilityMeasure μ],
      iIndepFun M (Measure.infinitePi fun _ : ℤ => μ) := by
    intro μ _
    have h := PieceIndepStmt_blocks μ S hS
    have h' := h.comp (fun i (v : S i → ℤ → Bool) (x : ℤ) =>
      if hx : x ∈ S i then v ⟨x, hx⟩ else fun _ => false) (by
        intro i
        refine measurable_pi_iff.2 fun x => ?_
        by_cases hx : x ∈ S i
        · simp only [dite_eq_left hx]
          exact measurable_pi_apply _
        · simp only [dite_eq_right hx]
          exact measurable_const)
    refine h'.congr fun i => ae_of_all _ fun a => funext fun x => ?_
    rw [hM]
    by_cases hx : x ∈ S i <;> simp [Function.comp_apply, hx]
  have hW : iIndepFun (fun i (ω : LineEnv) => ((M i ω.1, M i ω.2) : LineEnv)) (lawLeft lam) := by
    unfold lawLeft
    exact PieceIndepStmt_prod _ _ mM mM (hind _) (hind _)
  have h := hW.comp (fun (i : Fin K) (ω : LineEnv) =>
    boxSup lam θ ω (i.1 * m / K : ℕ) ((i.1 + 1) * m / K - i.1 * m / K) R) (fun i => hmeas _ _)
  refine h.congr fun i => ae_of_all _ fun ω => ?_
  have hle : i.1 * m / K ≤ (i.1 + 1) * m / K :=
    Nat.div_le_div_right (Nat.mul_le_mul_right m (Nat.le_succ _))
  have hsites : ∀ x : ℤ, ((i.1 * m / K : ℕ) : ℤ) < x →
      x ≤ ((i.1 * m / K : ℕ) : ℤ) + (((i.1 + 1) * m / K - i.1 * m / K : ℕ) : ℤ) → x ∈ S i := by
    intro x h1 h2
    rw [hSdef]
    exact ⟨h1, by omega⟩
  have hMx : ∀ (a : ℤ → ℤ → Bool) (x : ℤ), x ∈ S i → M i a x = a x := by
    intro a x hx
    rw [hM]
    exact ite_eq_left hx
  exact PieceIndepStmt_boxSup lam θ R (ω := (M i ω.1, M i ω.2)) (ω' := ω) _ _
    (fun x h1 h2 => hMx _ _ (hsites x h1 h2)) (fun x h1 h2 => hMx _ _ (hsites x h1 h2))

end ArwHyper
