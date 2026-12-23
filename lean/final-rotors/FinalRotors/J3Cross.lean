/-
Along the line of the current change the strip number of the same
coordinate goes up by one in each period, and that of the other coordinate is constant.
-/
import FinalRotors.J3
import FinalRotors.X8Count

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex X8

theorem crossOnce_holds : crossOnce := by
  intro C q m T _ ζ k ℓ hc j h hne Ct L hL F G hF hG
  have sF : flipL k ℓ j j - ℓ j = sg k ℓ j := by
    have := congrFun (flipL_sub k ℓ j) j
    simpa [unitStep] using this
  have sG : flipL k ℓ h h - ℓ h = sg k ℓ h := by
    have := congrFun (flipL_sub k ℓ h) h
    simpa [unitStep] using this
  have hp : L.p = mulG q (sg k ℓ j • unitStep j) := by rw [hL.period, sub_flipK]
  -- the integer change is the change `dE`
  have eCt : (fun i x => (Ct i x : ℝ)) = dE T ζ k ℓ j := by
    funext i x
    exact hL.eq i x
  have per : ∀ z x : Z2, ∀ d, stepVal (dE T ζ k ℓ j) (x + mulG q z) d
      = stepVal (dE T ζ k ℓ j) x d := by
    intro z x d
    have e : ∀ v : Z2, x + mulG q z - v = x - v + mulG q z := fun v => by abel
    unfold stepVal
    simp only [e, dE_per T ζ k ℓ j _ _ z]
  -- along the line the current change is one
  have one : ∀ z n, stepVal (dE T ζ k ℓ j) (L.X n + mulG q z) (L.D n) = 1 := by
    intro z n
    have := (hL.flow (L.X n) (L.D n)).2 ⟨n, 0, by rw [X24a.mulG_zero, add_zero], rfl⟩
    rw [per, ← eCt, ← cast_flowZ, this, Int.cast_one]
  -- hence each gradient change there is zero or one
  have step01 : ∀ (i : Fin 2) (x : Z2) (d : Fin 4), stepVal (dE T ζ k ℓ j) x d = 1 →
      stepVal (dAl T ζ k ℓ i) x d = 0 ∨ stepVal (dAl T ζ k ℓ i) x d = 1 := by
    intro i x d e
    have eq : ∀ a y, dE T ζ k ℓ j a y ≠ 0 → dAl T ζ k ℓ i a y = 0
        ∨ dAl T ζ k ℓ i a y = dE T ζ k ℓ j a y := by
      intro a y ne
      rcases dE_val T ζ hc j a y with z | ⟨u, _⟩
      · exact absurd z ne
      rcases dAl_val T ζ hc i a y with v | ⟨v, _⟩
      · exact Or.inl v
      · exact Or.inr (by rw [u, v])
    have key : stepVal (dAl T ζ k ℓ i) x d = 0
        ∨ stepVal (dAl T ζ k ℓ i) x d = stepVal (dE T ζ k ℓ j) x d := by
      unfold stepVal at e ⊢
      split_ifs at e ⊢
      · exact eq _ _ (by rw [e]; exact one_ne_zero)
      · exact eq _ _ (by rw [e]; exact one_ne_zero)
      all_goals
        rw [neg_eq_zero, neg_inj]
        exact eq _ _ (fun z => by rw [z, neg_zero] at e; exact zero_ne_one e)
    rwa [e] at key
  have along : ∀ (i : Fin 2) (W : Z2 → ℤ), IsStrip (dAl T ζ k ℓ i) W → ∀ z n,
      W (L.X (n + 1) + mulG q z) = W (L.X n + mulG q z) ∨
        W (L.X (n + 1) + mulG q z) = W (L.X n + mulG q z) + 1 := by
    intro i W hW z n
    have d := stepVal_strip hW (L.X n + mulG q z) (L.D n)
    have e : L.X n + mulG q z + step (L.D n) = L.X (n + 1) + mulG q z := by
      rw [L.next]; abel
    rw [e] at d
    rcases step01 i _ _ (one z n) with v | v <;> rw [v, sub_eq_iff_eq_add] at d
    · left
      rw [zero_add] at d
      exact_mod_cast d
    · right
      have e1 : (W (L.X (n + 1) + mulG q z) : ℝ) = ((W (L.X n + mulG q z) + 1 : ℤ) : ℝ) := by
        rw [d]; push_cast; ring
      exact_mod_cast e1
  have turnF : ∀ n, F (L.X (n + L.len)) = F (L.X n) + 1 := by
    intro n
    rw [L.per, hp, hF.quasi, sF]
    simp [unitStep, sg_sq hc j]
  have turnG : ∀ n, G (L.X (n + L.len)) = G (L.X n) := by
    intro n
    rw [L.per, hp, hG.quasi]
    simp [unitStep, Pi.single_eq_of_ne hne]
  have mono : Monotone fun n => G (L.X n) := by
    refine monotone_int_of_le_succ fun n => ?_
    have := along h G hG.grad 0 n
    rw [X24a.mulG_zero, add_zero, add_zero] at this
    show G (L.X n) ≤ G (L.X (n + 1))
    omega
  have conG : ∀ n, G (L.X n) = G (L.X 0) := by
    have per : Function.Periodic (fun n => G (L.X n)) (L.len : ℤ) := turnG
    have hlen : (0 : ℤ) < L.len := by exact_mod_cast L.pos
    have le : ∀ a b : ℤ, G (L.X b) ≤ G (L.X a) := by
      intro a b
      obtain ⟨y, hy, e⟩ := per.exists_mem_Ico hlen a b
      rw [e]
      exact mono hy.1
    exact fun n => le_antisymm (le 0 n) (le n 0)
  refine ⟨along j F hF.grad, turnF, fun z n => ?_, fun z z' n n' e => ?_⟩
  · rw [hG.quasi, hG.quasi, conG]
  · rw [hG.quasi, hG.quasi, conG n, conG n', sG, add_right_inj] at e
    have eh : z h = z' h := by
      have := congrArg (sg k ℓ h * ·) e
      simpa only [← mul_assoc, sg_sq hc h, one_mul] using this
    have ez : z' = (z' j - z j) • unitStep j + z := by
      funext a
      by_cases ha : a = j
      · subst ha
        simp [unitStep]
      · have : a = h := by omega
        subst this
        simp [unitStep, Pi.single_eq_of_ne ha, eh]
    refine ⟨n' + sg k ℓ j * (z' j - z j) * L.len, ?_⟩
    have es : (sg k ℓ j * (z' j - z j)) • (sg k ℓ j • unitStep j)
        = (z' j - z j) • unitStep j := by
      rw [smul_smul, mul_right_comm, sg_sq hc j, one_mul]
    rw [line_mul, hp, ← X24a.mulG_zsmul, es, add_assoc, ← X24a.mulG_add, ← ez]

end FinalRotors

#print axioms FinalRotors.crossOnce_holds
