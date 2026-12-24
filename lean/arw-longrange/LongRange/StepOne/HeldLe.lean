/-
`HeldLe`: holding the sites of `S` as well as `j` raises the quantity `Z_jx` by at most the factor
`s ^ -(|S| + 2 ^ D - 1)`.

Stabilize first with the sites of `S` held. In every state so reached, all held particles of `S`
fall asleep at once with probability at least `s ^ |S|`, after which the bits are the same, and the
forced bits of the release cost at most `s⁻¹` for each of the `2 ^ D - 1` deliveries.
-/
import LongRange.StepOne.StabNest
import LongRange.StepOne.StabSpecAt
import LongRange.StepOne.StabUniqueAt
import LongRange.StepOne.StabMonoAt
import LongRange.StepOne.StabMassAt

open Filter ArwMonotonicity
open scoped Topology

namespace ArwLongrange.StepOne

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Comparison of releases and landings -/

private lemma val_le (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (hP : ∀ x y, 0 ≤ P x y)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) (hc : 1 ≤ c)
    (w w' : V → Bool → ℝ) (hw : ∀ y b, 0 ≤ w y b ∧ w y b ≤ c * w' y b)
    (hw' : ∀ y b, 0 ≤ w' y b) (g g' : (V → Bool) → List (V × ℕ) → ℝ)
    (hg : ∀ a q, 0 ≤ g a q ∧ g a q ≤ g' a q) (n : ℕ) :
    ∀ a q, 0 ≤ val P s p D w g n a q ∧
      val P s p D w g n a q ≤ c ^ n * val P s p D w' g' n a q := by
  induction n with
  | zero =>
    intro a q
    simpa [val] using hg a q
  | succ n ih =>
    intro a q
    cases h : q.find? (fun e => decide (e.2 ≤ D)) with
    | none =>
      simp only [val, h]
      refine ⟨(hg a q).1, (hg a q).2.trans (le_mul_of_one_le_left ?_ (one_le_pow₀ hc))⟩
      exact (hg a q).1.trans (hg a q).2
    | some e =>
      obtain ⟨x, m⟩ := e
      simp only [val, h]
      have hb : ∀ b : Bool, 0 ≤ (if b then s else 1 - s) := by
        intro b; cases b <;> simp <;> linarith
      have h1p : 0 ≤ 1 - p := by linarith
      constructor
      · refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun b _ =>
          Finset.sum_nonneg fun i _ => ?_
        have := (ih (Function.update a y b)
          (q.eraseP (fun e => decide (e.2 ≤ D)) ++ List.replicate i (y, m + 1))).1
        have := (hw y b).1
        have := hP x y
        have := hb b
        positivity
      · simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun i _ => ?_
        obtain ⟨v0, v1⟩ := ih (Function.update a y b)
          (q.eraseP (fun e => decide (e.2 ≤ D)) ++ List.replicate i (y, m + 1))
        obtain ⟨w0, w1⟩ := hw y b
        have hPb : 0 ≤ P x y * (if b then s else 1 - s) := mul_nonneg (hP x y) (hb b)
        set C : ℝ := (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) with hC
        set r : ℝ := (1 - p) ^ (1 + (a y).toNat - b.toNat - i) with hr
        have hC0 : 0 ≤ C := Nat.cast_nonneg _
        have hr0 : 0 ≤ r := pow_nonneg h1p _
        have key := mul_le_mul w1 v1 v0 (mul_nonneg (zero_le_one.trans hc) (hw' y b))
        have := mul_le_mul_of_nonneg_left key
          (mul_nonneg hPb (mul_nonneg hC0 (mul_nonneg (pow_nonneg hp i) hr0)))
        rw [pow_succ]
        refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

private lemma landing_le (P : V → V → ℝ) (hP : ∀ x y, 0 ≤ P x y) (H H' : Conf V → ℝ)
    (h : ∀ η, 0 ≤ H η ∧ H η ≤ H' η) (q : List (V × ℕ)) :
    ∀ η, 0 ≤ landing P H q η ∧ landing P H q η ≤ landing P H' q η := by
  induction q with
  | nil => exact h
  | cons e q ih =>
    intro η
    simp only [landing]
    exact ⟨Finset.sum_nonneg fun y _ => mul_nonneg (hP _ _) (ih _).1,
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _).2 (hP _ _)⟩

/-! ## Stabilization with a threshold -/

private lemma stabAt_zero (N : Data V) (θ : V → ℕ) (W : Finset V) (η : Conf V) :
    stabAt N θ W (fun _ => 0) η = 0 := by
  have h : ∀ n, (ostepAt N θ W)^[n] (onStableAt θ W fun _ => 0) = fun _ => 0 := by
    intro n
    induction n with
    | zero => funext ζ; simp [onStableAt]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext ζ
      unfold ostepAt
      split <;> simp [topple]
  unfold stabAt
  simp only [h]
  exact tendsto_const_nhds.limUnder_eq

private lemma stabAt_nonneg (hmono : StabMonoAt.{u}) (N : Data V) (hN : Admissible N)
    (θ : V → ℕ) (hθ : ∀ i, 1 ≤ θ i) (W : Finset V) (f : Conf V → ℝ) (hf : ∀ ζ, 0 ≤ f ζ)
    (η : Conf V) : 0 ≤ stabAt N θ W f η := by
  have := hmono V N hN θ hθ W (fun _ => 0) f hf η
  rwa [stabAt_zero] at this

private lemma stabAt_onStable (N : Data V) (θ : V → ℕ) (W : Finset V) (f : Conf V → ℝ) :
    stabAt N θ W (onStableAt θ W f) = stabAt N θ W f := by
  have h : onStableAt θ W (onStableAt θ W f) = onStableAt θ W f := by
    funext ζ
    unfold onStableAt
    split_ifs <;> rfl
  funext η
  unfold stabAt
  rw [h]

/-- An active particle at `x` is still there when the other sites have been toppled. -/
private lemma stabAt_visit (hmass : StabMassAt.{u}) (N : Data V) (hN : Admissible N) (x : V)
    (η : Conf V) (hη : 0 < actives (η x)) :
    stabAt N (fun _ => 1) (Finset.univ.erase x)
      (fun ζ => if 0 < actives (ζ x) then 1 else 0) η = 1 := by
  set W := Finset.univ.erase x with hW
  have h : ∀ n (ζ : Conf V), 0 < actives (ζ x) →
      (ostepAt N (fun _ => 1) W)^[n]
        (onStableAt (fun _ => 1) W fun ζ => if 0 < actives (ζ x) then 1 else 0) ζ
      = (ostepAt N (fun _ => 1) W)^[n] (onStableAt (fun _ => 1) W fun _ => 1) ζ := by
    intro n
    induction n with
    | zero =>
      intro ζ hζ
      simp [onStableAt, hζ]
    | succ n ih =>
      intro ζ hζ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      by_cases hu : ∃ i, i ∈ W ∧ 1 ≤ actives (ζ i)
      swap
      · have st : ∀ F : Conf V → ℝ, ostepAt N (fun _ => 1) W F ζ = F ζ := fun F => dite_eq_right hu
        rw [st, st]
        exact ih ζ hζ
      have st : ∀ F : Conf V → ℝ, ostepAt N (fun _ => 1) W F ζ = topple N hu.choose F ζ :=
        fun F => dite_eq_left hu
      have hxi : x ≠ hu.choose := by
        have : hu.choose ∈ Finset.univ.erase x := hu.choose_spec.1
        exact (Finset.mem_erase.1 this).1.symm
      have e := fun m => ih _ (active_move hxi hζ m)
      have e1 := e none
      have e2 := e (some none)
      have e3 := fun k => e (some (some k))
      simp only [move] at e1 e2 e3
      rw [st, st]
      simp only [topple, e1, e2, e3]
  have h1 := hmass V N hN (fun _ => 1) (fun _ => le_rfl) W η
  unfold stabAt at h1 ⊢
  simp only [h _ η hη]
  exact h1

omit [Fintype V] in
private lemma one_le_two (S : Finset V) (i : V) : 1 ≤ two S i := by
  unfold two; split <;> omega

omit [Fintype V] in
private lemma two_empty : two (∅ : Finset V) = fun _ => 1 := by
  funext i; simp [two]

/-- Holding sites cannot raise the probability of a visit. -/
private lemma visAt_two_le (hnest : StabNest.{u}) (hmono : StabMonoAt.{u})
    (hmass : StabMassAt.{u}) (N : Data V) (hN : Admissible N) (S : Finset V) (x : V)
    (η : Conf V) :
    0 ≤ visAt N (two S) x η ∧ visAt N (two S) x η ≤ visAt N (fun _ => 1) x η := by
  set f : Conf V → ℝ := fun ζ => if 0 < actives (ζ x) then 1 else 0 with hf
  have f0 : ∀ ζ, 0 ≤ f ζ := fun ζ => by simp only [hf]; split <;> norm_num
  refine ⟨stabAt_nonneg hmono N hN _ (one_le_two S) _ f f0 η, ?_⟩
  change stabAt N (two S) (Finset.univ.erase x) f η
    ≤ stabAt N (fun _ => 1) (Finset.univ.erase x) f η
  have hfv : ∀ ζ, f ζ ≤ stabAt N (fun _ => 1) (Finset.univ.erase x) f ζ := by
    intro ζ
    by_cases h : 0 < actives (ζ x)
    · rw [hf, stabAt_visit hmass N hN x ζ h]
      simp [h]
    · have : f ζ = 0 := by simp [hf, h]
      rw [this]
      exact stabAt_nonneg hmono N hN _ (fun _ => le_rfl) _ f f0 ζ
  refine (hmono V N hN (two S) (one_le_two S) _ f _ hfv η).trans_eq ?_
  exact (congrFun (hnest V N hN _ _ _ _ (Finset.Subset.refl _) (fun _ => le_rfl)
    (one_le_two S) f) η).symm

/-- All lone particles on `T` fall asleep at once with probability at least `s ^ |T|`. -/
private lemma sleep_all (P : V → V → ℝ) (p lam : ℝ) (hlam : 0 < lam)
    (hN : Admissible (chain P p lam)) (θ : V → ℕ) (G : Conf V → ℝ) (hG : ∀ ζ, 0 ≤ G ζ)
    (hharm : HarmonicAt (chain P p lam) θ Finset.univ G) (T : Finset V)
    (hθ : ∀ i ∈ T, θ i ≤ 1) :
    ∀ ζ : Conf V, (∀ i ∈ T, ζ i = some 1) →
      (lam / (1 + lam)) ^ T.card * G (fun i => if i ∈ T then none else ζ i) ≤ G ζ := by
  induction T using Finset.induction_on with
  | empty => intro ζ _; simp
  | insert i T hi ih =>
    intro ζ hζ
    have hs : 0 ≤ lam / (1 + lam) := by positivity
    have hs1 : 0 ≤ 1 - lam / (1 + lam) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    set ζ₁ : Conf V := Function.update ζ i none with hζ₁
    have h1 : ∀ k ∈ T, ζ₁ k = some 1 := by
      intro k hk
      have hki : k ≠ i := fun h => hi (h ▸ hk)
      rw [hζ₁, Function.update_of_ne hki]
      exact hζ k (Finset.mem_insert_of_mem hk)
    have hfun : (fun k => if k ∈ insert i T then none else ζ k)
        = fun k => if k ∈ T then none else ζ₁ k := by
      funext k
      by_cases hki : k = i
      · subst hki
        simp [hζ₁, hi]
      · simp [hζ₁, hki]
    have hstep : lam / (1 + lam) * G ζ₁ ≤ G ζ := by
      have hi1 := hζ i (Finset.mem_insert_self _ _)
      have hu : θ i ≤ actives (ζ i) := by
        rw [hi1]; exact hθ i (Finset.mem_insert_self _ _)
      have e : attempt ζ i = ζ₁ := by
        rw [hζ₁]
        unfold attempt
        rw [hi1]
        rfl
      have hsp : sleepProb (chain P p lam) i = lam / (1 + lam) := rfl
      rw [← hharm ζ i (Finset.mem_univ _) hu]
      unfold topple
      rw [e, hsp]
      refine le_add_of_nonneg_right (mul_nonneg hs1 (add_nonneg ?_ (mul_nonneg ?_ (hG _))))
      · exact Finset.sum_nonneg fun k _ => mul_nonneg (hN.nonneg _ _) (hG _)
      · exact sub_nonneg.2 (hN.row_le_one i)
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc, hfun]
    exact (mul_le_mul_of_nonneg_left
      (ih (fun k hk => hθ k (Finset.mem_insert_of_mem hk)) ζ₁ h1) hs).trans hstep

/-! ## The statement -/

theorem HeldLe_holds : HeldLe.{u} := by
  have hnest : StabNest.{u} := StabNest_holds
  have hspec : StabSpecAt.{u} := StabSpecAt_holds
  have huniq : StabUniqueAt.{u} := StabUniqueAt_holds
  have hmono : StabMonoAt.{u} := StabMonoAt_holds
  have hmass : StabMassAt.{u} := StabMassAt_holds
  intro V _ _ P p lam D j hP hrow hp hp1 hlam hN S hj x η
  set s := lam / (1 + lam) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
  have hsi : 1 ≤ s⁻¹ := (one_le_inv₀ hs0).2 hs1.le
  set N := chain P p lam with hNdef
  set c : ℝ := s⁻¹ ^ (S.card + (2 ^ D - 1)) with hc
  have hc0 : 0 ≤ c := pow_nonneg (inv_nonneg.2 hs0.le) _
  -- the two final values
  set F : Finset V → Conf V → ℝ := fun S ζ =>
    if actives (ζ j) = 1 then
      (1 - s) * p * val P s p D (wHeld s S) (gAt N (two S) P x) (2 ^ D - 1)
        (Function.update (bitsHeld S ζ) j false) [(j, 1)]
    else 0 with hF
  have hz : ∀ S : Finset V, zHeld P p lam D j S x η
      = stabAt N (two (insert j S)) Finset.univ (F S) η := fun _ => rfl
  have hz0 : zHeld P p lam D j ∅ x η = stabAt N (two {j}) Finset.univ (F ∅) η := by
    rw [hz, show insert j (∅ : Finset V) = {j} from rfl]
  -- the release is nonnegative and its comparison
  have hwH : ∀ (S : Finset V) y b, 0 ≤ wHeld s S y b ∧ wHeld s S y b ≤ s⁻¹ * 1 := by
    intro S y b
    unfold wHeld
    rw [mul_one]
    split_ifs
    · exact ⟨inv_nonneg.2 hs0.le, le_rfl⟩
    · exact ⟨le_rfl, inv_nonneg.2 hs0.le⟩
    · exact ⟨zero_le_one, hsi⟩
  have hw0 : wHeld s (∅ : Finset V) = fun _ _ => 1 := by
    funext y b; simp [wHeld]
  have hg : ∀ (S : Finset V) a q, 0 ≤ gAt N (two S) P x a q ∧
      gAt N (two S) P x a q ≤ gAt N (two ∅) P x a q := by
    intro S a q
    unfold gAt
    rw [two_empty]
    exact landing_le P hP _ _ (fun ζ => visAt_two_le hnest hmono hmass N hN S x ζ) q _
  have hval : ∀ (S : Finset V) a q,
      0 ≤ val P s p D (wHeld s S) (gAt N (two S) P x) (2 ^ D - 1) a q ∧
      val P s p D (wHeld s S) (gAt N (two S) P x) (2 ^ D - 1) a q
        ≤ s⁻¹ ^ (2 ^ D - 1)
          * val P s p D (wHeld s ∅) (gAt N (two ∅) P x) (2 ^ D - 1) a q := by
    intro S a q
    refine val_le P s p D hP hs0.le hs1.le hp.le hp1.le s⁻¹ hsi _ _ (fun y b => ?_)
      (fun y b => ?_) _ _ (hg S) _ a q
    · rw [hw0]; exact hwH S y b
    · rw [hw0]; exact zero_le_one
  have hF0 : ∀ S ζ, 0 ≤ F S ζ := by
    intro S ζ
    simp only [hF]
    split
    · exact mul_nonneg (mul_nonneg (by linarith) hp.le) (hval S _ _).1
    · exact le_rfl
  -- the value with `j` alone held
  set G : Conf V → ℝ := stabAt N (two {j}) Finset.univ (F ∅) with hG
  have hG0 : ∀ ζ, 0 ≤ G ζ :=
    stabAt_nonneg hmono N hN _ (one_le_two _) _ _ (hF0 ∅)
  obtain ⟨hharm, hend⟩ := hspec V N hN (two {j}) (one_le_two _) Finset.univ (F ∅)
  have htwo : ∀ i, two {j} i ≤ two (insert j S) i := by
    intro i
    by_cases h : i = j
    · subst h; simp [two]
    · have e : two {j} i = 1 := by simp [two, h]
      rw [e]; exact one_le_two _ _
  have key : ∀ ζ, StableAt (two (insert j S)) Finset.univ ζ → F S ζ ≤ c * G ζ := by
    intro ζ hζ
    by_cases h1 : actives (ζ j) = 1
    swap
    · have : F S ζ = 0 := by simp [hF, h1]
      rw [this]; exact mul_nonneg hc0 (hG0 ζ)
    set T := S.filter (fun i => ζ i = some 1) with hT
    set ζ' : Conf V := fun i => if i ∈ T then none else ζ i with hζ'
    have hjT : j ∉ T := fun h => hj (Finset.mem_filter.1 h).1
    have hone : ∀ i, actives (ζ i) = 1 → ζ i = some 1 := by
      intro i hi
      unfold actives at hi
      cases h : ζ i with
      | none => rw [h] at hi; simp at hi
      | some k => rw [h] at hi; simp at hi; rw [hi]
    have hj' : ζ' j = ζ j := by simp [hζ', hjT]
    have hst : StableAt (two {j}) Finset.univ ζ' := by
      intro i _
      by_cases hij : i = j
      · subst hij
        rw [hj', h1]
        simp [two]
      have e : two {j} i = 1 := by simp [two, hij]
      rw [e]
      by_cases hiT : i ∈ T
      · have : ζ' i = none := by simp [hζ', hiT]
        rw [this]; exact Nat.zero_lt_one
      have e' : ζ' i = ζ i := by simp [hζ', hiT]
      rw [e']
      have h2 := hζ i (Finset.mem_univ _)
      by_cases hiS : i ∈ S
      · have e2 : two (insert j S) i = 2 := by simp [two, hiS]
        rw [e2] at h2
        have : actives (ζ i) ≠ 1 := fun h =>
          hiT (Finset.mem_filter.2 ⟨hiS, hone i h⟩)
        omega
      · have e2 : two (insert j S) i = 1 := by simp [two, hiS, hij]
        rwa [e2] at h2
    have hbits : Function.update (bitsHeld S ζ) j false
        = Function.update (bitsHeld ∅ ζ') j false := by
      funext i
      by_cases hij : i = j
      · subst hij; simp
      rw [Function.update_of_ne hij, Function.update_of_ne hij]
      by_cases hiT : i ∈ T
      · obtain ⟨hiS, hi1⟩ := Finset.mem_filter.1 hiT
        have : ζ' i = none := by simp [hζ', hiT]
        simp [bitsHeld, this, hiS, hi1, actives]
      · have e' : ζ' i = ζ i := by simp [hζ', hiT]
        have : ¬ (i ∈ S ∧ actives (ζ i) = 1) := fun h =>
          hiT (Finset.mem_filter.2 ⟨h.1, hone i h.2⟩)
        rw [not_and] at this
        by_cases hiS : i ∈ S
        · simp [bitsHeld, e', hiS, this hiS]
        · simp [bitsHeld, e', hiS]
    have hsleep : s ^ T.card * G ζ' ≤ G ζ := by
      refine sleep_all P p lam hlam hN (two {j}) G hG0 hharm T (fun i hi => ?_) ζ
        (fun i hi => (Finset.mem_filter.1 hi).2)
      have hij : i ≠ j := fun h => hjT (h ▸ hi)
      simp [two, hij]
    have hGz : G ζ' ≤ s⁻¹ ^ S.card * G ζ := by
      have h2 : G ζ' ≤ s⁻¹ ^ T.card * G ζ := by
        rw [inv_pow, le_inv_mul_iff₀ (pow_pos hs0 _)]
        exact hsleep
      exact h2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hsi (Finset.card_filter_le _ _)) (hG0 ζ))
    have hFS : F S ζ ≤ s⁻¹ ^ (2 ^ D - 1) * G ζ' := by
      have e1 : G ζ' = F ∅ ζ' := hend ζ' hst
      rw [e1]
      simp only [hF, hj', h1, ite_true]
      rw [hbits, mul_left_comm (s⁻¹ ^ (2 ^ D - 1))]
      exact mul_le_mul_of_nonneg_left (hval S _ _).2 (mul_nonneg (by linarith) hp.le)
    refine hFS.trans ((mul_le_mul_of_nonneg_left hGz
      (pow_nonneg (inv_nonneg.2 hs0.le) _)).trans_eq ?_)
    rw [hc, add_comm S.card, pow_add, mul_assoc]
  -- `c * G` is harmonic for the larger threshold
  have hharm' : HarmonicAt N (two (insert j S)) Finset.univ (fun ζ => c * G ζ) := by
    intro ζ i hi hu
    have h := hharm ζ i hi ((htwo i).trans hu)
    have : topple N i (fun ζ => c * G ζ) ζ = c * topple N i G ζ := by
      unfold topple
      simp only [mul_left_comm _ c, ← Finset.mul_sum]
      ring
    rw [this, h]
  have huq := huniq V N hN (two (insert j S)) (one_le_two _) Finset.univ
    (fun ζ => c * G ζ) (fun ζ => c * G ζ) hharm' (fun _ _ => rfl)
  rw [hz0, hz, ← stabAt_onStable N (two (insert j S)) Finset.univ (F S)]
  refine (hmono V N hN _ (one_le_two _) _ _ (fun ζ => c * G ζ) (fun ζ => ?_) η).trans_eq
    (congrFun huq η).symm
  unfold onStableAt
  split
  · rename_i h; exact key ζ h
  · exact mul_nonneg hc0 (hG0 ζ)

end ArwLongrange.StepOne
