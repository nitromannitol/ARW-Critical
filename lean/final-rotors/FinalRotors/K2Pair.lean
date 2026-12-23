/-
Symmetry in final rotors, the half error lemma: at a vertex where `B_n` does not occur,
the difference of any two of the corrected `rf` vectors, the true one included, is the same in the two directions
of a group on which the retained references vary, and on the support of `E - E°`.

A retained reference whose current differs from the true one is handled by the zero-loss conclusion of the vertex
lemma. One that agrees with the truth on the group is compared with a retained reference that does not, through
the zero loss of the pair.
-/
import FinalRotors.K2

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

/-- The equality of the `rf` differences on a group. -/
theorem k2_pair_holds : k2_pair := by
  intro _ e1t e1c hv q m T R hq lam θ B X x n hAt ζ
  obtain ⟨⟨hsys, hx, hnb, -⟩, hbad⟩ := hAt
  obtain ⟨_, -, hv⟩ := hv
  have corrAt := fun k => e1c q m T hq lam θ x k k
  -- the true current differs from a reference by an integer field with no divergence
  have int : ∀ (k : Z2) (d : Fin 4), ∃ z : ℤ, stepVal X.E x d - Eref T lam ζ x k d = z := by
    intro k d
    rw [(corrAt k).1 d]
    have at_ : ∀ (i : Fin 2) (y : Z2), y ∈ B → ∃ z : ℤ, X.E i y - syncE T lam θ k i y = z :=
      fun i y hy => (e1t q m T hq lam θ B X hsys i y hy).1 k
    have back : ∀ (e : Fin 4) (i : Fin 2), step e = -unitStep i → x - unitStep i ∈ B := by
      intro e i he
      rw [sub_eq_add_neg, ← he]
      exact hnb e
    have neg : ∀ (i : Fin 2), x - unitStep i ∈ B →
        ∃ z : ℤ, -X.E i (x - unitStep i) - -syncE T lam θ k i (x - unitStep i) = z := by
      intro i hi
      obtain ⟨z, hz⟩ := at_ i _ hi
      exact ⟨-z, by push_cast; rw [← hz]; ring⟩
    unfold stepVal
    split_ifs
    · exact at_ 0 x hx
    · exact at_ 1 x hx
    · exact neg 0 (back 2 0 (by decide))
    · exact neg 1 (back 3 1 (by decide))
  have sumX : ∑ d : Fin 4, stepVal X.E x d = 0 := by
    have h := hsys.solenoidal x hx hnb
    have e : ∑ d : Fin 4, stepVal X.E x d = divg X.E x := by
      have s0 : stepVal X.E x 0 = X.E 0 x := rfl
      have s1 : stepVal X.E x 1 = X.E 1 x := rfl
      have s2 : stepVal X.E x 2 = -X.E 0 (x - unitStep 0) := rfl
      have s3 : stepVal X.E x 3 = -X.E 1 (x - unitStep 1) := rfl
      rw [Fin.sum_univ_four, s0, s1, s2, s3, divg, Fin.sum_univ_two]
      ring
    rw [e, h]
  -- the true vector against a reference of loss zero
  have truth : ∀ k ℓ : Z2, lossS T R X lam ζ x k ℓ = 0 → ∀ d d',
      stepVal X.E x d - Eref T lam ζ x k d ≠ 0 → stepVal X.E x d' - Eref T lam ζ x k d' ≠ 0 →
        rfTrue X x d - rfRef T R ζ x k ℓ d + corr lam q m d / 2
          = rfTrue X x d' - rfRef T R ζ x k ℓ d' + corr lam q m d' / 2 := by
    intro k ℓ h0 d d' hd hd'
    choose A hA using int k
    have A0 : ∑ d, A d = 0 := by
      have : ((∑ d, A d : ℤ) : ℝ) = 0 := by
        rw [Int.cast_sum]
        simp only [← hA]
        rw [Finset.sum_sub_distrib, sumX, (corrAt k).2.2.2.1, sub_zero]
      exact_mod_cast this
    have V := (hv (X.arrow x) (R.Ta k ℓ x) (fun d => stepVal X.E x d) (fun d => Eref T lam ζ x k d) A hA A0).2.1 h0
    have nz : ∀ e, stepVal X.E x e - Eref T lam ζ x k e ≠ 0 → A e ≠ 0 := by
      intro e he c
      rw [hA e, c, Int.cast_zero] at he
      exact he rfl
    have E := V.2 d d' (nz d hd) (nz d' hd')
    have form : ∀ e, rfTrue X x e - rfRef T R ζ x k ℓ e + corr lam q m e / 2
        = (pdir e (X.arrow x) - stepVal X.E x e / 2) - (pdir e (R.Ta k ℓ x) - Eref T lam ζ x k e / 2) := by
      intro e
      unfold rfTrue rfRef Eref
      ring
    rw [form d, form d']
    exact E
  -- two references of the ball
  have pair : ∀ k ℓ k' ℓ' : Z2, InBall n (kstar ζ) k → InBall n (kstar ζ) k' → Compatible k ℓ →
      Compatible k' ℓ' → ∀ d d', stepVal (T.E ζ k) x d ≠ stepVal (T.E ζ k') x d →
      stepVal (T.E ζ k) x d' ≠ stepVal (T.E ζ k') x d' →
        rfRef T R ζ x k ℓ d - rfRef T R ζ x k' ℓ' d = rfRef T R ζ x k ℓ d' - rfRef T R ζ x k' ℓ' d' := by
    intro k ℓ k' ℓ' hk hk' hc hc' d d' hd hd'
    have diff : ∀ e, ∃ z : ℤ, stepVal (T.E ζ k) x e - stepVal (T.E ζ k') x e = z := by
      intro e
      obtain ⟨a, ha⟩ := int k e
      obtain ⟨b, hb⟩ := int k' e
      refine ⟨b - a, ?_⟩
      unfold Eref at ha hb
      push_cast
      linarith
    choose A hA using diff
    have A0 : ∑ d, A d = 0 := by
      have : ((∑ d, A d : ℤ) : ℝ) = 0 := by
        rw [Int.cast_sum]
        simp only [← hA]
        rw [Finset.sum_sub_distrib, (corrAt k).2.2.2.2 ζ, (corrAt k').2.2.2.2 ζ, sub_zero]
      exact_mod_cast this
    have V := hv (R.Ta k ℓ x) (R.Ta k' ℓ' x) (fun d => stepVal (T.E ζ k) x d)
      (fun d => stepVal (T.E ζ k') x d) A hA A0
    have le : pairS T R ζ x k ℓ k' ℓ' ≤ 0 := by
      refine not_lt.1 fun c => hbad (Or.inr ?_)
      exact ⟨k, ℓ, k', ℓ', hk, hk', hc, hc', c⟩
    have zero : pairS T R ζ x k ℓ k' ℓ' = 0 := by
      obtain ⟨j, hj⟩ := V.1
      change pairS T R ζ x k ℓ k' ℓ' = j at hj
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have nz : ∀ e, stepVal (T.E ζ k) x e ≠ stepVal (T.E ζ k') x e → A e ≠ 0 := by
      intro e he c
      have := hA e
      rw [c, Int.cast_zero, sub_eq_zero] at this
      exact he this
    exact (V.2.1 zero).2 d d' (nz d hd) (nz d' hd')
  refine ⟨fun G hG g hg hvar => ?_, fun a ha d d' hd hd' => truth _ _ ha.2 d d' hd hd'⟩
  obtain ⟨r, C, hC, -, hrefs, htrue, -⟩ := hG.2.2.2.2 g hg
  have flat : ∀ a : Ref, Retained T R X lam ζ x n a → ∀ d ∈ g, ∀ d' ∈ g,
      rfTrue X x d - rfRef T R ζ x a.1.1 a.1.2 d + corr lam q m d / 2
        = rfTrue X x d' - rfRef T R ζ x a.1.1 a.1.2 d' + corr lam q m d' / 2 := by
    intro a ha d hd d' hd'
    have ne0 : ∀ e ∈ g, C e ≠ 0 := fun e he c => by
      rcases hC e he with h | h <;> rw [c] at h <;> norm_num at h
    -- a current that differs from the truth somewhere on the group differs from it everywhere on it
    have off : ∀ b : Ref, Retained T R X lam ζ x n b → ∀ d0 ∈ g,
        stepVal (T.E ζ b.1.1) x d0 ≠ stepVal X.E x d0 - corr lam q m d0 →
        ∀ e ∈ g, stepVal X.E x e - Eref T lam ζ x b.1.1 e ≠ 0 := by
      intro b hb d0 h0 hne e he c
      apply hne
      have c' : stepVal (T.E ζ b.1.1) x e = stepVal X.E x e - corr lam q m e := by
        unfold Eref at c
        linarith
      rcases hrefs _ hb.1 with hb' | hb' <;> rcases htrue with t | t <;> dsimp only at hb' t
      · rw [hb' d0 h0, t d0 h0]
      · have := ne0 e he
        rw [hb' e he, t e he] at c'
        exact absurd (by linarith) this
      · have := ne0 e he
        rw [hb' e he, t e he] at c'
        exact absurd (by linarith) this
      · rw [hb' d0 h0, t d0 h0]
    by_cases same : ∀ e ∈ g, stepVal (T.E ζ a.1.1) x e = stepVal X.E x e - corr lam q m e
    swap
    · rw [not_forall] at same
      obtain ⟨d0, h0⟩ := same
      rw [Classical.not_imp] at h0
      have A := off a ha d0 h0.1 h0.2
      exact truth _ _ ha.2 d d' (A d hd) (A d' hd')
    obtain ⟨c, c', hc, hc', d0, h0, hne⟩ := hvar
    obtain ⟨b, hb, hab⟩ : ∃ b : Ref, Retained T R X lam ζ x n b ∧
        stepVal (T.E ζ b.1.1) x d0 ≠ stepVal (T.E ζ a.1.1) x d0 := by
      by_cases h : stepVal (T.E ζ c.1.1) x d0 = stepVal (T.E ζ a.1.1) x d0
      · exact ⟨c', hc', fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨c, hc, h⟩
    have A := off b hb d0 h0 (by rwa [← same d0 h0])
    have differ : ∀ e ∈ g, stepVal (T.E ζ a.1.1) x e ≠ stepVal (T.E ζ b.1.1) x e := by
      intro e he c
      apply A e he
      unfold Eref
      rw [← c, same e he]
      ring
    have P := pair a.1.1 a.1.2 b.1.1 b.1.2 ha.1 hb.1 a.2 b.2 d d' (differ d hd) (differ d' hd')
    have Q := truth _ _ hb.2 d d' (A d hd) (A d' hd')
    linarith
  intro a b ha hb d hd d' hd'
  have u := flat a ha d hd d' hd'
  have w := flat b hb d hd d' hd'
  exact ⟨by linarith, u⟩

#print axioms k2_pair_holds

end FinalRotors
