/-
The release step and the coefficients of the release are translation invariant (lines 184-186).
The proof is for a permutation `σ` of the sites which keeps the step law: every object of the
release step, up to the coefficients, is carried to the same object under `σ`.
-/
import LongRange.StageBReleasePoly

namespace ArwLongrange
namespace StageB
namespace Release

namespace Relabel

variable {V : Type} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V)

/-- A term with its three sets of sites carried by `σ`. -/
def termEquiv : Term V ≃ Term V :=
  (Equiv.finsetCongr σ).prodCongr ((Equiv.finsetCongr σ).prodCongr (Equiv.finsetCongr σ))

omit [Fintype V] in
lemma termEquiv_apply (τ : Term V) :
    termEquiv σ τ = (τ.1.image σ, τ.2.1.image σ, τ.2.2.image σ) := by
  simp only [termEquiv, Equiv.prodCongr_apply, Prod.map, Equiv.finsetCongr_apply,
    Finset.map_eq_image]
  rfl

section Process

variable (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (hP : ∀ x y, P (σ x) (σ y) = P x y)
include hP

lemma val_relabel (w : V → Bool → ℝ) (g : (V → Bool) → List (V × ℕ) → ℝ) (n : ℕ)
    (a : V → Bool) (q : List (V × ℕ)) :
    StepOne.val P s p D w g n a (q.map (Prod.map σ id)) =
      StepOne.val P s p D (fun y b => w (σ y) b)
        (fun a' q' => g (a' ∘ σ.symm) (q'.map (Prod.map σ id))) n (a ∘ σ) q := by
  induction n generalizing a q with
  | zero => simp [StepOne.val, Function.comp_assoc]
  | succ n ih =>
    have hfind : (q.map (Prod.map σ id)).find? (fun e => decide (e.2 ≤ D))
        = (q.find? (fun e => decide (e.2 ≤ D))).map (Prod.map σ id) := by
      rw [List.find?_map]
      rfl
    simp only [StepOne.val]
    rw [hfind]
    cases q.find? (fun e => decide (e.2 ≤ D)) with
    | none => simp [Function.comp_assoc]
    | some e =>
      obtain ⟨x, m⟩ := e
      simp only [Option.map_some, Prod.map_apply, id_eq]
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun i _ => ?_
      have hu : Function.update a (σ y) b ∘ σ = Function.update (a ∘ σ) y b := by
        rw [Function.update_comp_equiv, Equiv.symm_apply_apply]
      have hq : (q.map (Prod.map σ id)).eraseP (fun e => decide (e.2 ≤ D))
            ++ List.replicate i (σ y, m + 1)
          = (q.eraseP (fun e => decide (e.2 ≤ D)) ++ List.replicate i (y, m + 1)).map
              (Prod.map σ id) := by
        rw [List.map_append, List.map_replicate, List.eraseP_map]
        rfl
      rw [hP, hq, ih, hu]
      rfl

lemma relTrunc_relabel (H E : Finset V) (j : V) (g : (V → Bool) → ℝ) (a : V → Bool) :
    relTrunc P s p D (H.image σ) (E.image σ) (σ j) g a =
      relTrunc P s p D H E j (fun b => g (b ∘ σ.symm)) (a ∘ σ) := by
  have hu : ∀ t, Function.update a (σ j) t = Function.update (a ∘ σ) j t ∘ σ.symm := by
    intro t
    rw [Function.update_comp_equiv, Equiv.symm_symm, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id]
  have ha : Function.update a (σ j) false ∘ σ = Function.update (a ∘ σ) j false := by
    rw [Function.update_comp_equiv, Equiv.symm_apply_apply]
  have hw : (fun y b => wKill s (H.image σ) (E.image σ) (σ y) b) = wKill s H E := by
    funext y b
    simp only [wKill, StepOne.wHeld, σ.injective.mem_finset_image]
  have hv := val_relabel σ P s p D hP (wKill s (H.image σ) (E.image σ)) (fun b _ => g b)
    (2 ^ D - 1) (Function.update a (σ j) false) [(j, 1)]
  rw [hw, ha] at hv
  unfold relTrunc
  dsimp only
  rw [← hu, ← hu]
  exact congrArg (fun t => _ + (1 - s) * p * t) hv

lemma phiRel_relabel (H F : Finset V) (j : V) (g : (V → Bool) → ℝ) (x : V → Bool) :
    phiRel P s p r D (H.image σ) (F.image σ) (σ j) g x =
      phiRel P s p r D H F j (fun b => g (b ∘ σ.symm)) (x ∘ σ) := by
  unfold phiRel
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl Bool))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show (Equiv.arrowCongr σ (Equiv.refl Bool)) z = z ∘ σ.symm from rfl]
  have hw : patWeight r (z ∘ σ.symm) = patWeight r z :=
    Equiv.prod_comp σ.symm fun i => if z i then r else 1 - r
  have hb : heldBits (H.image σ) x (z ∘ σ.symm) ∘ σ = heldBits H (x ∘ σ) z := by
    funext i
    simp only [Function.comp_apply, heldBits, σ.injective.mem_finset_image,
      Equiv.symm_apply_apply]
  rw [hw, Finset.powerset_image,
    Finset.sum_image (Finset.image_injective σ.injective).injOn]
  refine congrArg _ (Finset.sum_congr rfl fun E _ => ?_)
  rw [Finset.card_image_of_injective _ σ.injective, Finset.prod_image σ.injective.injOn,
    relTrunc_relabel σ P s p D hP, hb]
  rfl

end Process

lemma cf_relabel (H B : Finset V) (r : ℝ) (f : (V → Bool) → ℝ) :
    cf (rho (H.image σ) r) f (B.image σ) = cf (rho H r) (fun x => f (x ∘ σ.symm)) B := by
  unfold cf
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl Bool))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show (Equiv.arrowCongr σ (Equiv.refl Bool)) y = y ∘ σ.symm from rfl]
  refine congrArg _ ?_
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [rho, σ.injective.mem_finset_image, Function.comp_apply, Equiv.symm_apply_apply]

lemma put_relabel (r : ℝ) (H : Finset V) (j : V) (f : (V → Bool) → ℝ) (τ' : Term V) :
    put r (H.image σ) (σ j) f (termEquiv σ τ') =
      put r H j (fun x => f (x ∘ σ.symm)) τ' := by
  unfold put
  rw [← Equiv.sum_comp (Equiv.finsetCongr σ)]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hB : Equiv.finsetCongr σ B = B.image σ := by simp [Finset.map_eq_image]
  have ht : (insert (σ j) (H.image σ), insert (σ j) (B.image σ ∩ H.image σ),
        B.image σ \ insert (σ j) (H.image σ))
      = termEquiv σ (insert j H, insert j (B ∩ H), B \ insert j H) := by
    simp only [termEquiv_apply, Finset.image_insert, Finset.image_inter _ _ σ.injective,
      Finset.image_sdiff _ _ σ.injective]
  rw [hB, ht, cf_relabel]
  simp only [(termEquiv σ).injective.eq_iff]

section Rules

variable (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (hP : ∀ x y, P (σ x) (σ y) = P x y)
include hP

lemma gain_relabel (E : Finset V) (j : V) (F : Finset V) (τ' : Term V) :
    gain P s p r D (E.image σ) (σ j) (F.image σ) (termEquiv σ τ') =
      gain P s p r D E j F τ' := by
  unfold gain
  rw [← Finset.image_erase σ.injective, put_relabel]
  refine congrArg (fun f => put r (E.erase j) j f τ') (funext fun x => ?_)
  unfold phiGain
  have hx : (x ∘ σ.symm) ∘ σ = x := funext fun i => congrArg x (σ.symm_apply_apply i)
  rw [← Finset.image_erase σ.injective, phiRel_relabel σ P s p r D hP, hx,
    Finset.prod_image σ.injective.injOn]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

lemma gammaN_relabel (n : ℕ) (E F : Finset V) (τ' : Term V) :
    gammaN P s p r D n (E.image σ) (F.image σ) (termEquiv σ τ') =
      gammaN P s p r D n E F τ' := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih =>
    simp only [gammaN]
    rw [← Finset.image_sdiff _ _ σ.injective, Finset.card_image_of_injective _ σ.injective,
      Finset.sum_image σ.injective.injOn]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [gain_relabel σ P s p r D hP, ← Finset.image_erase σ.injective, ih]

lemma gamma_relabel (E F : Finset V) (τ' : Term V) :
    gamma P s p r D (E.image σ) (F.image σ) (termEquiv σ τ') = gamma P s p r D E F τ' := by
  unfold gamma
  rw [← Finset.image_sdiff _ _ σ.injective, Finset.card_image_of_injective _ σ.injective,
    gammaN_relabel σ P s p r D hP]

lemma stepOne_relabel (S F C : Finset V) (τ' : Term V) :
    stepOne P s p r D (S.image σ) (F.image σ) (C.image σ) (termEquiv σ τ') =
      stepOne P s p r D S F C τ' := by
  unfold stepOne
  rw [Finset.card_image_of_injective _ σ.injective, Finset.sum_image σ.injective.injOn]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [put_relabel]
  refine congrArg (fun f => put r S j f τ') (funext fun x => ?_)
  unfold phiOne
  have hx : (x ∘ σ.symm) ∘ σ = x := funext fun i => congrArg x (σ.symm_apply_apply i)
  have hg : (fun b : V → Bool => bitsProd r (C.image σ) (b ∘ σ.symm)) = bitsProd r C := by
    funext b
    unfold bitsProd
    rw [Finset.prod_image σ.injective.injOn]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [phiRel_relabel σ P s p r D hP, hx, hg]

lemma step_relabel (τ τ' : Term V) :
    step P s p r D (termEquiv σ τ) (termEquiv σ τ') = step P s p r D τ τ' := by
  have hi : Function.Injective (Finset.image σ) := Finset.image_injective σ.injective
  have hs : ∀ E : Finset V,
      (E.image σ).ssubsets.erase ∅ = (E.ssubsets.erase ∅).image (Finset.image σ) := by
    intro E
    have h : (E.image σ).ssubsets = E.ssubsets.image (Finset.image σ) := by
      unfold Finset.ssubsets
      rw [Finset.powerset_image, Finset.image_erase hi]
    rw [h, Finset.image_erase hi, Finset.image_empty]
  rw [termEquiv_apply σ τ]
  simp only [step, Finset.image_eq_empty]
  split_ifs
  · rw [gamma_relabel σ P s p r D hP, Finset.powerset_image, Finset.sum_image hi.injOn]
    refine congrArg _ (Finset.sum_congr rfl fun E _ => ?_)
    rw [hs, Finset.sum_image hi.injOn]
    refine Finset.sum_congr rfl fun E' _ => ?_
    rw [Finset.card_image_of_injective _ σ.injective,
      Finset.card_image_of_injective _ σ.injective, gamma_relabel σ P s p r D hP]
  · exact stepOne_relabel σ P s p r D hP _ _ _ _

lemma mu_relabel (a : ℕ) (τ : Term V) :
    mu P s p r D a (termEquiv σ τ) = mu P s p r D a τ := by
  induction a generalizing τ with
  | zero =>
    have h1 : ∀ v : V, termEquiv σ (∅, ∅, {v}) = (∅, ∅, {σ v}) := fun v => by
      simp [termEquiv_apply]
    have h : (∃ v : V, termEquiv σ τ = (∅, ∅, {v})) ↔ ∃ v : V, τ = (∅, ∅, {v}) := by
      constructor
      · rintro ⟨v, hv⟩
        refine ⟨σ.symm v, (termEquiv σ).injective ?_⟩
        rw [h1, Equiv.apply_symm_apply, hv]
      · rintro ⟨v, rfl⟩
        exact ⟨σ v, h1 v⟩
    simp only [mu, h]
  | succ a ih =>
    simp only [mu]
    rw [← Equiv.sum_comp (termEquiv σ)]
    exact Finset.sum_congr rfl fun τ₀ _ => by rw [ih, step_relabel σ P s p r D hP]

lemma coef_relabel (q : ℕ) (A : Finset V) :
    coef q P s p r D (A.image σ) = coef q P s p r D A := by
  unfold coef
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.finsetCongr σ)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [show (Equiv.finsetCongr σ S, A.image σ, (∅ : Finset V)) = termEquiv σ (S, A, ∅) by
    simp [termEquiv_apply, Finset.map_eq_image], mu_relabel σ P s p r D hP]

end Rules
end Relabel

open Relabel in
theorem PolyShiftPiece_holds : PolyShiftPiece := by
  constructor
  · intro V _ _ _ P s p r D z hP τ τ'
    have h : ∀ t : Term V, shiftT z t = termEquiv (Equiv.addRight z) t := fun t =>
      (termEquiv_apply (Equiv.addRight z) t).symm
    rw [h, h]
    exact step_relabel _ P s p r D (fun x y => hP x y z) τ τ'
  · intro V _ _ _ P s p r q D z hP A
    exact coef_relabel (Equiv.addRight z) P s p r D (fun x y => hP x y z) q A

end Release
end StageB
end ArwLongrange
