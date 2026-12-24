/-
The coefficients are invariant under the automorphisms of the torus. `Phi` is the average of
`phiW` over the histories of directions, and `phiW` commutes with an automorphism, which also
relabels the histories.
-/
import HighDimSeeded.Lower.Cuts.Poly
import HighDimSeeded.Lower.Proofs.Shared.AutT

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower

open LowerCut

variable {d n : ℕ}

/-- The map of directions which goes with `autT σ ε w`. -/
private def dirE (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) :
    Fin d × Bool ≃ Fin d × Bool where
  toFun e := (σ.symm e.1, e.2 == ε (σ.symm e.1))
  invFun e := (σ e.1, e.2 == ε e.1)
  left_inv e := by
    obtain ⟨a, b⟩ := e
    refine Prod.ext (σ.apply_symm_apply a) ?_
    show ((b == ε (σ.symm a)) == ε (σ.symm a)) = b
    cases b <;> cases ε (σ.symm a) <;> rfl
  right_inv e := by
    obtain ⟨a, b⟩ := e
    refine Prod.ext (σ.symm_apply_apply a) ?_
    show ((b == ε a) == ε (σ.symm (σ a))) = b
    rw [σ.symm_apply_apply]
    cases b <;> cases ε a <;> rfl

private def finE (g : Torus d n ≃ Torus d n) : Finset (Torus d n) ≃ Finset (Torus d n) where
  toFun s := s.image g
  invFun s := s.image g.symm
  left_inv s := by simp [Finset.image_image]
  right_inv s := by simp [Finset.image_image]

private def termE (g : Torus d n ≃ Torus d n) : Term d n ≃ Term d n :=
  (finE g).prodCongr ((finE g).prodCongr (finE g))

private noncomputable def autE (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (w : Torus d n) :
    Torus d n ≃ Torus d n :=
  Equiv.ofBijective (autT σ ε w) (Finite.injective_iff_bijective.1 (autT_inj σ ε w))

private lemma phi_aut (hist : HistStmt) (trans : TransportStmt) {lam r p : ℝ} (hd : 0 < d)
    (hlam : 0 < lam) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (w : Torus d n) (b₀ k : ℕ) (v : Torus d n)
    (t : Term d n) :
    Phi lam r p b₀ (autE σ ε w v) k (termE (autE σ ε w) t) = Phi lam r p b₀ v k t := by
  rw [hist b₀ d n lam r p hd hlam hr hp, hist b₀ d n lam r p hd hlam hr hp]
  congr 1
  let θ : (Fin k → Steps d (b₀ + 1)) ≃ (Fin k → Steps d (b₀ + 1)) :=
    Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => dirE σ ε
  refine (Fintype.sum_equiv θ _ _ fun s => ?_).symm
  have h := trans (Torus d n) (Torus d n) d d tstep tstep (dirE σ ε) (autT σ ε w) lam b₀ k v
    (autT_inj σ ε w).injOn (fun x e => autT_tstep σ ε w x e) s
  show ev (phiW lam tstep b₀ v k s t) r p 0
    = ev (phiW lam tstep b₀ (autT σ ε w v) k (fun i u => dirE σ ε (s i u))
        (mapT (autT σ ε w) t)) r p 0
  rw [h]
  refine congrArg (fun c => ev c r p 0) (Finsupp.mapDomain_apply_of_injective ?_ _ _).symm
  intro a b hab
  exact (termE (autE σ ε w)).injective hab

private lemma aC_aut (hist : HistStmt) (trans : TransportStmt) {lam r p : ℝ} (hd : 0 < d)
    (hlam : 0 < lam) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (w : Torus d n) (b₀ k : ℕ) (v : Torus d n)
    (A : Finset (Torus d n)) :
    aC lam r p b₀ (autE σ ε w v) k (finE (autE σ ε w) A) = aC lam r p b₀ v k A := by
  unfold aC
  refine (Fintype.sum_equiv (termE (autE σ ε w)) _ _ fun t => ?_).symm
  have h1 : (termE (autE σ ε w) t).2.2 = ∅ ↔ t.2.2 = ∅ := Finset.image_eq_empty
  have h2 : (termE (autE σ ε w) t).2.1 = finE (autE σ ε w) A ↔ t.2.1 = A :=
    (finE (autE σ ε w)).injective.eq_iff
  exact if_congr (and_congr h1.symm h2.symm)
    (phi_aut hist trans hd hlam hr hp σ ε w b₀ k v t).symm rfl

theorem SymInvStmt_of (hist : HistStmt) (trans : TransportStmt) : SymInvStmt := by
  intro d n q lam r p hd hlam hr hp σ ε w A
  unfold cT
  refine (Fintype.sum_equiv (autE σ ε w) _ _ fun v => ?_).symm
  exact Finset.sum_congr rfl fun k _ =>
    (aC_aut hist trans hd hlam hr hp σ ε w (2 * q) k v A).symm

#print axioms SymInvStmt_of

end ArwHighDim.Seeded.Lower
