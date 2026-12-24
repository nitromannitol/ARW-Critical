/-
The facts on the weighted chain which give `eq:penneg`: particles may be added before or after the
others are stabilized; on a state with a particle at every site a further particle only multiplies
all probabilities by one number; and at weight one the cone is not lowered against increasing tests
by adding particles.
-/
import Hyperuniformity.PenaltySteps
import ArwMonotonicity.Main

open MeasureTheory Filter
open scoped Topology ENNReal NNReal Classical Matrix

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞)

private lemma mem_onV (i : S.V) : some i ∈ S.onV :=
  Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩

private lemma of_mem_onV {x : Option S.V} (h : x ∈ S.onV) : ∃ i, x = some i := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 h
  exact ⟨i, rfl⟩

private lemma sleep_aug (i : S.V) : sleepProb (S.aug r) (some i) = S.s i := by
  have h : (1 : ℝ) - S.s i ≠ 0 := (sub_pos.2 (S.s_lt i)).ne'
  change S.s i / (1 - S.s i) / (1 + S.s i / (1 - S.s i)) = S.s i
  have e : (1 : ℝ) + S.s i / (1 - S.s i) = 1 / (1 - S.s i) := by
    field_simp
    ring
  rw [e]
  field_simp

/-! ### The held site -/

private lemma arrive_ne (o : Option ℕ) : arrive o ≠ some 0 := by
  cases o <;> simp [arrive]

private lemma attempt_none (η : Conf (Option S.V)) (i : S.V) :
    attempt η (some i) none = η none :=
  Function.update_of_ne (by simp) _ _

private lemma leave_none (η : Conf (Option S.V)) (i : S.V) : leave η (some i) none = η none :=
  Function.update_of_ne (by simp) _ _

private lemma jump_some_none (η : Conf (Option S.V)) (i j : S.V) :
    jump η (some i) (some j) none = η none := by
  unfold jump
  rw [Function.update_of_ne (by simp), leave_none]

private lemma jump_none_ne (η : Conf (Option S.V)) (i : S.V) :
    jump η (some i) none none ≠ some 0 := by
  unfold jump
  rw [Function.update_self]
  exact arrive_ne _

private lemma jump_ne (η : Conf (Option S.V)) (i : S.V) (k : Option S.V) (h : η none ≠ some 0) :
    jump η (some i) k none ≠ some 0 := by
  cases k with
  | none => exact S.jump_none_ne η i
  | some j => rwa [S.jump_some_none]

private lemma topple_vanish {g : Conf (Option S.V) → ℝ} (hg : ∀ ζ, ζ none ≠ some 0 → g ζ = 0)
    (η : Conf (Option S.V)) (i : S.V) (h : η none ≠ some 0) :
    topple (S.aug r) (some i) g η = 0 := by
  unfold topple
  rw [hg _ (by rwa [S.attempt_none]), hg _ (by rwa [S.leave_none]),
    Finset.sum_eq_zero (fun k _ => by rw [hg _ (S.jump_ne η i k h), mul_zero])]
  ring

lemma pchain_vanish (hN : Admissible (S.aug r)) {f : Conf (Option S.V) → ℝ}
    (hf : ∀ ζ, ζ none ≠ some 0 → f ζ = 0) (η : Conf (Option S.V)) (hη : η none ≠ some 0) :
    stab (S.aug r) S.onV f η = 0 := by
  have key : ∀ (n : ℕ) (ζ : Conf (Option S.V)), ζ none ≠ some 0 →
      (ostep (S.aug r) S.onV)^[n] (onStable S.onV f) ζ = 0 := by
    intro n
    induction n with
    | zero =>
      intro ζ h
      simp [onStable, hf ζ h]
    | succ n ih =>
      intro ζ h
      rw [Function.iterate_succ_apply']
      by_cases hs : StableOn S.onV ζ
      · rw [ostep_of_stable hs]
        exact ih ζ h
      obtain ⟨c, hc, -, e⟩ := ostep_choice (N := S.aug r) hs
      obtain ⟨i, rfl⟩ := S.of_mem_onV hc
      rw [e]
      exact S.topple_vanish r ih ζ i h
  exact tendsto_nhds_unique (tendsto_stab hN f η)
    (tendsto_const_nhds.congr fun n => (key n η hη).symm)

lemma pchain_nonneg (hN : Admissible (S.aug r)) {f : Conf (Option S.V) → ℝ}
    (hf : ∀ ζ, 0 ≤ f ζ) (η : Conf (Option S.V)) : 0 ≤ stab (S.aug r) S.onV f η := by
  have key : ∀ (n : ℕ) (ζ : Conf (Option S.V)),
      0 ≤ (ostep (S.aug r) S.onV)^[n] (onStable S.onV f) ζ := by
    intro n
    induction n with
    | zero =>
      intro ζ
      simp only [Function.iterate_zero, id_eq, onStable]
      split_ifs
      exacts [hf ζ, le_rfl]
    | succ n ih =>
      intro ζ
      rw [Function.iterate_succ_apply']
      by_cases hs : StableOn S.onV ζ
      · rw [ostep_of_stable hs]
        exact ih ζ
      obtain ⟨c, -, -, e⟩ := ostep_choice (N := S.aug r) hs
      rw [e]
      have := topple_mono hN c (f := fun _ => (0 : ℝ)) ih ζ
      rwa [topple_const] at this
  exact ge_of_tendsto' (tendsto_stab hN f η) fun n => key n η

/-! ### Adding the particles of a list -/

/-- One more active particle at every entry of the list. -/
def pchainAdd (l : List S.V) (η : Conf (Option S.V)) : Conf (Option S.V) :=
  l.foldl (fun ζ i => addParticle ζ (some i)) η

lemma pchainAdd_none (l : List S.V) (η : Conf (Option S.V)) : S.pchainAdd l η none = η none := by
  induction l generalizing η with
  | nil => rfl
  | cons i l ih =>
    change S.pchainAdd l (addParticle η (some i)) none = η none
    rw [ih]
    exact Function.update_of_ne (by simp) _ _

private lemma pchainAdd_some (l : List S.V) (η : Conf (Option S.V)) (i : S.V) :
    S.pchainAdd l η (some i) = arrive^[l.count i] (η (some i)) := by
  induction l generalizing η with
  | nil => rfl
  | cons j l ih =>
    change S.pchainAdd l (addParticle η (some j)) (some i) = _
    rw [ih]
    by_cases h : j = i
    · subst h
      rw [List.count_cons_self, Function.iterate_succ_apply]
      simp [addParticle]
    · rw [List.count_cons_of_ne h]
      unfold addParticle
      rw [Function.update_of_ne (fun c => h (Option.some.inj c).symm)]

/-- A list with `t i` entries equal to `i`. -/
noncomputable def pchainList (t : S.V → ℕ) : List S.V :=
  (∑ i, Multiset.replicate (t i) i).toList

private lemma count_pchainList (t : S.V → ℕ) (i : S.V) : (S.pchainList t).count i = t i := by
  unfold pchainList
  rw [← Multiset.coe_count, Multiset.coe_toList, Multiset.count_sum']
  simp [Multiset.count_replicate]

private lemma iterate_arrive (b : Bool) (k : ℕ) :
    arrive^[k] (if b then none else some 0)
      = if k = 0 then (if b then none else some 0) else some (k + if b then 1 else 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · cases b <;> rfl
    · rw [ite_eq_right hk.ne', ite_eq_right (Nat.succ_ne_zero k)]
      change some (k + (if b then 1 else 0) + 1) = _
      rw [Nat.add_right_comm]

lemma pchain_lift (x : S.V → Bool) (t : S.V → ℕ) :
    S.liftC (S.start x t) = S.pchainAdd (S.pchainList t) (S.liftC (ofPattern x)) := by
  funext k
  cases k with
  | none =>
    rw [S.pchainAdd_none]
    rfl
  | some i =>
    rw [S.pchainAdd_some, count_pchainList]
    exact (iterate_arrive (x i) (t i)).symm

/-- One particle at every site and then `t` more. -/
lemma pchain_lift_one (t : S.V → ℕ) :
    S.pchainAdd (S.pchainList t) (S.liftC fun _ => some 1) = S.liftC fun i => some (1 + t i) := by
  have h : ∀ k : ℕ, arrive^[k] (some 1) = some (1 + k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  funext k
  cases k with
  | none =>
    rw [S.pchainAdd_none]
    rfl
  | some i =>
    rw [S.pchainAdd_some, count_pchainList]
    exact h (t i)

lemma pchain_comm (hN : Admissible (S.aug r)) (F : Conf (Option S.V) → ℝ) (l : List S.V) :
    (fun ζ => stab (S.aug r) S.onV F (S.pchainAdd l ζ))
      = stab (S.aug r) S.onV (fun ζ => stab (S.aug r) S.onV F (S.pchainAdd l ζ)) := by
  induction l with
  | nil =>
    exact eq_stab_of_harmonic hN (harmonic_stab hN F) fun _ _ => rfl
  | cons i l ih =>
    have h := stab_addParticle (W := S.onV) hN (some i)
      (fun ζ => stab (S.aug r) S.onV F (S.pchainAdd l ζ))
    rw [← ih] at h
    exact h

/-! ### Stabilizing first and adding afterwards -/

private lemma eq_lift {ζ : Conf (Option S.V)} (hs : StableOn S.onV ζ) (h : ζ none = some 0) :
    ζ = S.liftC (ofPattern (pattern fun i => ζ (some i))) := by
  funext k
  cases k with
  | none => exact h
  | some i =>
    have ha : actives (ζ (some i)) = 0 := hs _ (S.mem_onV i)
    change ζ (some i) = if (ζ (some i)).isNone then none else some 0
    cases hz : ζ (some i) with
    | none => rfl
    | some n =>
      rw [hz] at ha
      simp only [actives, Option.getD_some] at ha
      subst ha
      rfl

lemma pchain_ind_vanish (y : S.V → Bool) (ζ : Conf (Option S.V)) (h : ζ none ≠ some 0) :
    S.ind y ζ = 0 := ite_eq_right fun c => h c.1

lemma pchain_ind_nonneg (y : S.V → Bool) (ζ : Conf (Option S.V)) : 0 ≤ S.ind y ζ := by
  unfold ind
  split_ifs <;> norm_num

lemma pchain_split (hN : Admissible (S.aug r)) {F : Conf (Option S.V) → ℝ}
    (hF : ∀ ζ, ζ none ≠ some 0 → F ζ = 0) (l : List S.V) (η : Conf (Option S.V)) :
    stab (S.aug r) S.onV F (S.pchainAdd l η)
      = ∑ ξ, stab (S.aug r) S.onV (S.ind ξ) η
          * stab (S.aug r) S.onV F (S.pchainAdd l (S.liftC (ofPattern ξ))) := by
  set G := fun ζ => stab (S.aug r) S.onV F (S.pchainAdd l ζ) with hG
  set H := fun ζ => ∑ ξ, stab (S.aug r) S.onV (S.ind ξ) ζ * G (S.liftC (ofPattern ξ)) with hH
  have hharm : HarmonicOn (S.aug r) S.onV H := by
    intro ζ i hi ha
    have lin : ∀ (s : Finset (S.V → Bool)),
        topple (S.aug r) i (fun ζ => ∑ ξ ∈ s,
            stab (S.aug r) S.onV (S.ind ξ) ζ * G (S.liftC (ofPattern ξ))) ζ
          = ∑ ξ ∈ s, topple (S.aug r) i (stab (S.aug r) S.onV (S.ind ξ)) ζ
              * G (S.liftC (ofPattern ξ)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [topple_const]
      | insert a s has ih =>
        simp only [Finset.sum_insert has]
        rw [topple_add, ih]
        congr 1
        rw [mul_comm, ← topple_smul]
        congr 1
        funext z
        exact mul_comm _ _
    rw [hH]
    dsimp only
    rw [lin]
    exact Finset.sum_congr rfl fun ξ _ => by rw [harmonic_stab hN (S.ind ξ) ζ i hi ha]
  have hstab : ∀ ζ, StableOn S.onV ζ → H ζ = G ζ := by
    intro ζ hs
    simp only [hH, stab_of_stable hs]
    by_cases h : ζ none = some 0
    · rw [Finset.sum_eq_single (pattern fun i => ζ (some i))]
      · rw [← S.eq_lift hs h]
        simp [ind, h]
      · intro ξ _ hne
        simp [ind, h, hne.symm]
      · exact fun c => absurd (Finset.mem_univ _) c
    · rw [Finset.sum_eq_zero fun ξ _ => by rw [S.pchain_ind_vanish ξ ζ h, zero_mul]]
      exact (S.pchain_vanish r hN hF _ (by rwa [S.pchainAdd_none])).symm
  have e : H = G := by
    rw [eq_stab_of_harmonic hN hharm hstab]
    exact (S.pchain_comm r hN F l).symm
  exact (congrFun e η).symm

/-! ### A further particle on a state with no empty and no sleeping site -/

/-- The jumps inside the network. -/
private noncomputable def Qm : Matrix S.V S.V ℝ := Matrix.of (S.wP r)

private lemma aug_mulVec (u : S.V → ℝ) :
    (S.aug r).P *ᵥ (fun k => Option.elim k 0 u)
      = fun k => Option.elim k 0 (S.Qm r *ᵥ u) := by
  funext k
  cases k with
  | none =>
    refine Finset.sum_eq_zero fun x _ => ?_
    have : (S.aug r).P none x = 0 := rfl
    change (S.aug r).P none x * _ = 0
    rw [this, zero_mul]
  | some i =>
    change ∑ x, (S.aug r).P (some i) x * Option.elim x 0 u = ∑ j, S.wP r i j * u j
    rw [Fintype.sum_option]
    simp only [Option.elim_none, mul_zero, zero_add, Option.elim_some]
    rfl

private lemma aug_pow_tendsto (hN : Admissible (S.aug r)) (w : Option S.V → ℝ) (k : Option S.V) :
    Tendsto (fun n => ((S.aug r).P ^ n *ᵥ w) k) atTop (𝓝 0) := by
  have h : ∀ x, Tendsto (fun n => ((S.aug r).P ^ n) k x * w x) atTop (𝓝 0) := by
    intro x
    have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hN.transient k) x
    simpa using h1.mul_const (w x)
  have := tendsto_finsetSum Finset.univ fun x _ => h x
  simpa [Matrix.mulVec, dotProduct] using this

private lemma fixed_zero (hN : Admissible (S.aug r)) (u : S.V → ℝ) (hu : S.Qm r *ᵥ u = u) :
    u = 0 := by
  set w : Option S.V → ℝ := fun k => Option.elim k 0 u with hw
  have h1 : (S.aug r).P *ᵥ w = w := by
    rw [hw, S.aug_mulVec r u, hu]
  have h2 : ∀ n, (S.aug r).P ^ n *ᵥ w = w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]
  funext i
  have := S.aug_pow_tendsto r hN w (some i)
  simp only [h2] at this
  exact tendsto_nhds_unique (tendsto_const_nhds (x := w (some i))) this

private lemma sum_wP_wSink (i : S.V) :
    ∑ j, S.wP (fun _ _ => 1) i j + S.wSink (fun _ _ => 1) i = 1 := by
  have hp : ∑ a, (S.net.p i a).toReal = 1 := by
    have h1 : ∑ a, S.net.p i a = 1 := by
      rw [← tsum_fintype (L := .unconditional _)]
      exact (S.net.p i).tsum_coe
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
  unfold wP wSink
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← hp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_one]
  cases h : S.net.head i a with
  | none => simp
  | some k => simp

/-- The held site is never reached from the network at weight one. -/
private lemma aug_one_none (i : S.V) : (S.aug fun _ _ => 1).P (some i) none = 0 := by
  change 1 - ∑ j, S.wP (fun _ _ => 1) i j - S.wSink (fun _ _ => 1) i = 0
  have := S.sum_wP_wSink i
  linarith

private lemma aug_sink (i : S.V) :
    1 - ∑ k, (S.aug r).P (some i) k = S.wSink r i := by
  rw [Fintype.sum_option]
  change 1 - ((1 - ∑ j, S.wP r i j - S.wSink r i) + ∑ j, S.wP r i j) = S.wSink r i
  ring

private lemma extra (hN : Admissible (S.aug r)) :
    ∃ g : S.V → ℝ, ((∀ i a, r i a = 1) → g = 1) ∧
      ∀ (x : S.V) (y : S.V → Bool) (η : Conf (Option S.V)), η none = some 0 →
        (∀ i, 0 < actives (η (some i))) →
        stab (S.aug r) S.onV (S.ind y) (addParticle η (some x))
          = g x * stab (S.aug r) S.onV (S.ind y) η := by
  have hinj : Function.Injective (1 - S.Qm r : Matrix S.V S.V ℝ).mulVec := by
    intro a b hab
    have h0 : S.Qm r *ᵥ (a - b) = a - b := by
      have : (1 - S.Qm r) *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
      exact this.symm
    exact sub_eq_zero.1 (S.fixed_zero r hN _ h0)
  obtain ⟨g, hg⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    (Matrix.mulVec_injective_iff_isUnit.1 hinj) (S.wSink r)
  have hg' : ∀ i, g i = ∑ j, S.wP r i j * g j + S.wSink r i := by
    intro i
    have := congrFun hg i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_eq_iff_eq_add] at this
    rw [this, add_comm]
    rfl
  refine ⟨g, fun hr => ?_, fun x y η h0 hocc => ?_⟩
  · have er : r = fun _ _ => 1 := by
      funext i a
      exact hr i a
    have h1 : (1 - S.Qm r) *ᵥ (1 : S.V → ℝ) = S.wSink r := by
      funext i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      have : (S.Qm r *ᵥ (1 : S.V → ℝ)) i = ∑ j, S.wP r i j := by
        simp [Matrix.mulVec, dotProduct, Qm]
      rw [this, er, Pi.one_apply]
      have := S.sum_wP_wSink i
      linarith
    exact hinj (hg.trans h1.symm)
  set F := stab (S.aug r) S.onV (S.ind y) with hF
  set v : S.V → ℝ := fun i => F (addParticle η (some i)) - g i * F η with hv
  have hrec : ∀ i, F (addParticle η (some i))
      = ∑ j, S.wP r i j * F (addParticle η (some j)) + S.wSink r i * F η := by
    intro i
    obtain ⟨k, hk, hk0⟩ : ∃ k, η (some i) = some k ∧ 0 < k := by
      have := hocc i
      cases h : η (some i) with
      | none => rw [h] at this; exact absurd this (lt_irrefl 0)
      | some k => rw [h] at this; exact ⟨k, rfl, this⟩
    set η' := addParticle η (some i) with hη'
    have hx : η' (some i) = some (k + 1) := by
      rw [hη']
      unfold addParticle
      rw [Function.update_self, hk]
      rfl
    have hatt : attempt η' (some i) = η' := by
      unfold attempt
      have : sleepTry (η' (some i)) = η' (some i) := by
        rw [hx]
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rfl
      rw [this, Function.update_eq_self]
    have hleave : leave η' (some i) = η := by
      unfold leave
      rw [hx]
      rw [hη']
      unfold addParticle
      rw [Function.update_idem]
      have : (some (actives (some (k + 1)) - 1) : Option ℕ) = η (some i) := by
        rw [hk]; rfl
      rw [this, Function.update_eq_self]
    have hjump : ∀ z, jump η' (some i) z = addParticle η z := by
      intro z
      unfold jump
      rw [hleave]
      rfl
    have hharm := harmonic_stab (W := S.onV) hN (S.ind y) η' (some i) (S.mem_onV i)
      (by rw [hx]; exact Nat.succ_pos k)
    rw [← hF] at hharm
    unfold topple at hharm
    rw [hatt, hleave, S.sleep_aug, S.aug_sink, Fintype.sum_option] at hharm
    simp only [hjump] at hharm
    have hzero : F (addParticle η none) = 0 := by
      refine S.pchain_vanish r hN (S.pchain_ind_vanish y) _ ?_
      unfold addParticle
      rw [Function.update_self]
      exact arrive_ne _
    rw [hzero, mul_zero, zero_add] at hharm
    have hP : ∀ j, (S.aug r).P (some i) (some j) = S.wP r i j := fun _ => rfl
    simp only [hP] at hharm
    have h1 : (1 : ℝ) - S.s i ≠ 0 := (sub_pos.2 (S.s_lt i)).ne'
    refine mul_left_cancel₀ h1 ?_
    linear_combination -hharm
  have hfix : S.Qm r *ᵥ v = v := by
    funext i
    change ∑ j, S.wP r i j * v j = v i
    simp only [hv]
    rw [hrec i]
    conv_rhs => rw [hg' i]
    simp only [mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_mul, mul_assoc]
    ring
  have := congrFun (S.fixed_zero r hN v hfix) x
  exact sub_eq_zero.1 this

/-- Every further particle multiplies all the probabilities of the final patterns by one number,
which is one at weight one. -/
lemma pchain_prop (hN : Admissible (S.aug r)) (l : List S.V) :
    ∃ κ : ℝ, ((∀ i a, r i a = 1) → κ = 1) ∧ ∀ (y : S.V → Bool),
      stab (S.aug r) S.onV (S.ind y) (S.pchainAdd l (S.liftC fun _ => some 1))
        = κ * stab (S.aug r) S.onV (S.ind y) (S.liftC fun _ => some 1) := by
  obtain ⟨g, hg1, hg⟩ := S.extra r hN
  have main : ∀ (l : List S.V) (η : Conf (Option S.V)), η none = some 0 →
      (∀ i, 0 < actives (η (some i))) → ∀ y : S.V → Bool,
      stab (S.aug r) S.onV (S.ind y) (S.pchainAdd l η)
        = (l.map g).prod * stab (S.aug r) S.onV (S.ind y) η := by
    intro l
    induction l with
    | nil =>
      intro η _ _ y
      simp [pchainAdd]
    | cons x l ih =>
      intro η h0 hocc y
      change stab (S.aug r) S.onV (S.ind y) (S.pchainAdd l (addParticle η (some x))) = _
      rw [ih (addParticle η (some x)), hg x y η h0 hocc, List.map_cons, List.prod_cons]
      · ring
      · unfold addParticle
        rw [Function.update_of_ne (by simp)]
        exact h0
      · intro i
        unfold addParticle
        by_cases h : (some i : Option S.V) = some x
        · rw [h, Function.update_self]
          exact actives_arrive_pos _
        · rw [Function.update_of_ne h]
          exact hocc i
  refine ⟨(l.map g).prod, fun hr => ?_, fun y => main l (S.liftC fun _ => some 1) rfl (fun _ => Nat.one_pos) y⟩
  rw [hg1 hr]
  exact List.prod_eq_one fun a ha => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
    rfl

/-! ### With positive probability no particle stays -/

private inductive Exits : S.V → Prop
  | sink (i) (h : 0 < S.wSink (fun _ _ => 1) i) : Exits i
  | step (i j) (h : 0 < S.wP (fun _ _ => 1) i j) (hj : Exits j) : Exits i

private lemma wP_nonneg (i j : S.V) : 0 ≤ S.wP r i j :=
  Finset.sum_nonneg fun a _ => by
    split_ifs
    exacts [ENNReal.toReal_nonneg, le_rfl]

private lemma exits_all (hN : Admissible (S.aug fun _ _ => 1)) (i : S.V) : S.Exits i := by
  set u : S.V → ℝ := fun i => if S.Exits i then 0 else 1 with hu
  set w : Option S.V → ℝ := fun k => Option.elim k 0 u with hw
  have hstep : ∀ k, w k ≤ ((S.aug fun _ _ => 1).P *ᵥ w) k := by
    intro k
    rw [hw, S.aug_mulVec]
    cases k with
    | none => exact le_rfl
    | some i =>
      change u i ≤ ∑ j, S.wP (fun _ _ => 1) i j * u j
      by_cases h : S.Exits i
      · rw [show u i = 0 from ite_eq_left h]
        refine Finset.sum_nonneg fun j _ => mul_nonneg (S.wP_nonneg _ i j) ?_
        simp only [hu]
        split_ifs <;> norm_num
      · rw [show u i = 1 from ite_eq_right h]
        have hs : S.wSink (fun _ _ => 1) i = 0 :=
          le_antisymm (not_lt.1 fun c => h (.sink i c))
            (Finset.sum_nonneg fun a _ => by split_ifs <;> simp)
        have he : ∀ j, S.wP (fun _ _ => 1) i j * u j = S.wP (fun _ _ => 1) i j := by
          intro j
          rcases (S.wP_nonneg (fun _ _ => 1) i j).lt_or_eq with c | c
          · rw [show u j = 1 from ite_eq_right fun e => h (.step i j c e), mul_one]
          · rw [← c, zero_mul]
        rw [Finset.sum_congr rfl fun j _ => he j]
        have := S.sum_wP_wSink i
        linarith
  have hpow : ∀ n k, w k ≤ ((S.aug fun _ _ => 1).P ^ n *ᵥ w) k := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      refine (hstep k).trans ?_
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih x) (hN.nonneg k x)
  by_contra h
  have h1 : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto' (S.aug_pow_tendsto _ hN w (some i)) fun n => ?_
    have := hpow n (some i)
    rwa [show w (some i) = 1 from ite_eq_right h] at this
  linarith

private lemma pos (hN : Admissible (S.aug fun _ _ => 1)) (n : ℕ) :
    ∀ η : Conf (Option S.V), η none = some 0 → (∀ i, η (some i) ≠ none) →
      ∑ i, actives (η (some i)) = n →
      0 < stab (S.aug fun _ _ => 1) S.onV (S.ind fun _ => false) η := by
  set F := stab (S.aug fun _ _ => 1) S.onV (S.ind fun _ => false) with hF
  have hF0 : ∀ ζ, 0 ≤ F ζ := S.pchain_nonneg _ hN (S.pchain_ind_nonneg _)
  induction n with
  | zero =>
    intro η h0 hns hsum
    have ha : ∀ i, actives (η (some i)) = 0 := fun i =>
      (Finset.sum_eq_zero_iff.1 hsum) i (Finset.mem_univ _)
    have hs : StableOn S.onV η := by
      intro x hx
      obtain ⟨i, rfl⟩ := S.of_mem_onV hx
      exact ha i
    have hp : (pattern fun i => η (some i)) = fun _ => false := by
      funext i
      change (η (some i)).isNone = false
      cases h : η (some i) with
      | none => exact absurd h (hns i)
      | some _ => rfl
    rw [hF, stab_of_stable hs]
    simp [ind, h0, hp]
  | succ n ih =>
    have hcount : ∀ η : Conf (Option S.V), (∀ j, η (some j) ≠ none) →
        ∑ j, actives (η (some j)) = n + 1 → ∀ i, 0 < actives (η (some i)) →
        (∀ j, leave η (some i) (some j) ≠ none) ∧
          ∑ j, actives (leave η (some i) (some j)) = n := by
      intro η hns hsum i hi
      constructor
      · intro j
        unfold leave
        by_cases h : (some j : Option S.V) = some i
        · rw [h, Function.update_self]
          exact Option.some_ne_none _
        · rw [Function.update_of_ne h]
          exact hns j
      · have e : ∀ j, actives (leave η (some i) (some j)) + (if j = i then 1 else 0)
            = actives (η (some j)) := by
          intro j
          unfold leave
          by_cases h : j = i
          · subst h
            rw [Function.update_self, ite_eq_left rfl]
            change actives (η (some j)) - 1 + 1 = _
            omega
          · rw [Function.update_of_ne (fun c => h (Option.some.inj c)), ite_eq_right h, add_zero]
        have := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => e j
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i fun _ => 1,
          ite_eq_left (Finset.mem_univ i), hsum] at this
        omega
    have low : ∀ (i : S.V) (η : Conf (Option S.V)), 0 < actives (η (some i)) →
        (∀ j, (1 - S.s i) * (S.wP (fun _ _ => 1) i j * F (jump η (some i) (some j))) ≤ F η) ∧
          (1 - S.s i) * (S.wSink (fun _ _ => 1) i * F (leave η (some i))) ≤ F η := by
      intro i η ha
      have hharm := harmonic_stab (W := S.onV) hN (S.ind fun _ => false) η (some i)
        (S.mem_onV i) ha
      rw [← hF] at hharm
      unfold topple at hharm
      rw [S.sleep_aug, S.aug_sink] at hharm
      have h1 : 0 ≤ S.s i * F (attempt η (some i)) := mul_nonneg (S.s_pos i).le (hF0 _)
      have h2 : 0 ≤ 1 - S.s i := (sub_pos.2 (S.s_lt i)).le
      have h3 : ∀ z, 0 ≤ (S.aug fun _ _ => 1).P (some i) z * F (jump η (some i) z) :=
        fun z => mul_nonneg (hN.nonneg _ _) (hF0 _)
      have h4 : 0 ≤ S.wSink (fun _ _ => 1) i * F (leave η (some i)) :=
        mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs <;> simp) (hF0 _)
      have h6 := Finset.sum_nonneg (s := Finset.univ) fun z _ => h3 z
      constructor
      · intro j
        have h5 := Finset.single_le_sum (fun z _ => h3 z) (Finset.mem_univ (some j))
        have hP : (S.aug fun _ _ => 1).P (some i) (some j) = S.wP (fun _ _ => 1) i j := rfl
        rw [hP] at h5
        nlinarith [mul_le_mul_of_nonneg_left h5 h2, mul_nonneg h2 h4]
      · nlinarith [mul_nonneg h2 h6]
    have hmain : ∀ i, S.Exits i → ∀ η : Conf (Option S.V), η none = some 0 →
        (∀ j, η (some j) ≠ none) → ∑ j, actives (η (some j)) = n + 1 →
        0 < actives (η (some i)) → 0 < F η := by
      intro i hex
      induction hex with
      | sink i hs =>
        intro η h0 hns hsum ha
        obtain ⟨hl1, hl2⟩ := hcount η hns hsum i ha
        have := ih (leave η (some i)) (by rwa [S.leave_none]) hl1 hl2
        exact lt_of_lt_of_le (mul_pos (sub_pos.2 (S.s_lt i)) (mul_pos hs this)) (low i η ha).2
      | step i j hp _ ihj =>
        intro η h0 hns hsum ha
        obtain ⟨hl1, hl2⟩ := hcount η hns hsum i ha
        have hij : j ≠ i := by
          rintro rfl
          have hz : S.wP (fun _ _ => 1) j j = 0 := by
            rw [← S.zeroDiag j]
            simp [wP, Net.P]
          exact hp.ne' hz
        have hjmp : ∀ k, jump η (some i) (some j) (some k)
            = if k = j then arrive (leave η (some i) (some j)) else leave η (some i) (some k) := by
          intro k
          unfold jump
          by_cases h : k = j
          · subst h
            rw [Function.update_self, ite_eq_left rfl]
          · rw [Function.update_of_ne (fun c => h (Option.some.inj c)), ite_eq_right h]
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (hl1 j)
        have hpos : 0 < F (jump η (some i) (some j)) := by
          refine ihj _ (by rwa [S.jump_some_none]) (fun k => ?_) ?_ ?_
          · rw [hjmp]
            split_ifs
            · rw [hm]
              exact Option.some_ne_none _
            · exact hl1 k
          · have e : ∀ k, actives (jump η (some i) (some j) (some k))
                = actives (leave η (some i) (some k)) + if k = j then 1 else 0 := by
              intro k
              rw [hjmp]
              split_ifs with h
              · subst h
                rw [hm]
                rfl
              · rfl
            rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib,
              Finset.sum_ite_eq' Finset.univ j fun _ => 1, ite_eq_left (Finset.mem_univ j), hl2]
          · rw [hjmp, ite_eq_left rfl]
            exact actives_arrive_pos _
        exact lt_of_lt_of_le (mul_pos (sub_pos.2 (S.s_lt i)) (mul_pos hp hpos)) ((low i η ha).1 j)
    intro η h0 hns hsum
    obtain ⟨i, hi⟩ : ∃ i, 0 < actives (η (some i)) := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero fun i _ => Nat.le_zero.1 (h i)] at hsum
      exact Nat.succ_ne_zero n hsum.symm
    exact hmain i (S.exits_all hN i) η h0 hns hsum hi

/-- From one active particle at every site, with positive probability no particle stays. -/
lemma pchain_pos (hN : Admissible (S.aug fun _ _ => 1)) :
    0 < stab (S.aug fun _ _ => 1) S.onV (S.ind fun _ => false) (S.liftC fun _ => some 1) :=
  S.pos hN _ _ rfl (fun _ => Option.some_ne_none 1) rfl

/-! ### Adding particles does not lower the mean of an increasing test on the cone -/

lemma pchain_cone (wf : WeightFacts) {g : (S.V → Bool) → ℝ} (hg : Monotone g)
    (l : List S.V) (μ : (S.V → Bool) → ℝ) (hμ : S.Kz (fun _ _ => 1) μ) :
    ∑ y, g y * μ y ≤ ∑ ξ, μ ξ * ∑ y, g y *
      stab (S.aug fun _ _ => 1) S.onV (S.ind y) (S.pchainAdd l (S.liftC (ofPattern ξ))) := by
  obtain ⟨adm, -, dual, keep, -, one, -⟩ := wf
  have hr : ∀ i (_ : S.A i), (1 : ℝ≥0∞) ≤ 1 := fun _ _ => le_rfl
  have hN := adm S _ hr
  set N := S.aug fun _ _ => 1 with hNdef
  set G : Conf (Option S.V) → ℝ := fun ζ => ∑ y, g y * S.ind y ζ with hG
  set G0 : Conf (Option S.V) → ℝ := fun ζ => g (pattern fun i => ζ (some i)) with hG0
  have hGv : ∀ ζ, ζ none ≠ some 0 → G ζ = 0 := fun ζ h =>
    Finset.sum_eq_zero fun y _ => by rw [S.pchain_ind_vanish y ζ h, mul_zero]
  have hGG0 : ∀ ζ, ζ none = some 0 → G ζ = G0 ζ := by
    intro ζ h
    simp [hG, hG0, ind, h]
  -- at weight one the two tests have the same value after stabilization
  have hsame : ∀ ζ, ζ none = some 0 → stab N S.onV G ζ = stab N S.onV G0 ζ := by
    set H : Conf (Option S.V) → ℝ := fun ζ =>
      if ζ none = some 0 then stab N S.onV G0 ζ else 0 with hH
    have hHv : ∀ ζ, ζ none ≠ some 0 → H ζ = 0 := fun ζ h => ite_eq_right h
    have hharm : HarmonicOn N S.onV H := by
      intro ζ x hx ha
      obtain ⟨i, rfl⟩ := S.of_mem_onV hx
      by_cases h : ζ none = some 0
      · have e1 : H (attempt ζ (some i)) = stab N S.onV G0 (attempt ζ (some i)) :=
          ite_eq_left (by rwa [S.attempt_none])
        have e2 : H (leave ζ (some i)) = stab N S.onV G0 (leave ζ (some i)) :=
          ite_eq_left (by rwa [S.leave_none])
        have e3 : ∀ k, N.P (some i) k * H (jump ζ (some i) k)
            = N.P (some i) k * stab N S.onV G0 (jump ζ (some i) k) := by
          intro k
          cases k with
          | none => rw [hNdef, S.aug_one_none, zero_mul, zero_mul]
          | some j => exact congrArg _ (ite_eq_left (by rwa [S.jump_some_none]))
        have := harmonic_stab (W := S.onV) hN G0 ζ (some i) hx ha
        unfold topple at this ⊢
        rw [e1, e2, Finset.sum_congr rfl fun k _ => e3 k, this]
        exact (ite_eq_left h).symm
      · rw [hNdef, S.topple_vanish _ hHv ζ i h, hHv ζ h]
    have hstab : ∀ ζ, StableOn S.onV ζ → H ζ = G ζ := by
      intro ζ hs
      by_cases h : ζ none = some 0
      · rw [show H ζ = stab N S.onV G0 ζ from ite_eq_left h, stab_of_stable hs, hGG0 ζ h]
      · rw [hHv ζ h, hGv ζ h]
    intro ζ h
    have e := eq_stab_of_harmonic hN hharm hstab
    rw [← e]
    exact ite_eq_left h
  have main : ∀ (l : List S.V) (μ : (S.V → Bool) → ℝ), S.Kz (fun _ _ => 1) μ →
      S.colF μ G ≤ S.colF μ (fun η => stab N S.onV G (S.pchainAdd l η)) := by
    intro l
    induction l with
    | nil =>
      intro μ _
      refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
      have hs : StableOn S.onV (S.liftC (ofPattern x)) := by
        intro z hz
        obtain ⟨i, rfl⟩ := S.of_mem_onV hz
        change actives (ofPattern x i) = 0
        unfold ofPattern
        split_ifs <;> rfl
      change _ = μ x * stab N S.onV G (S.liftC (ofPattern x))
      rw [stab_of_stable hs]
    | cons i l ih =>
      intro μ hμ
      have h1 : S.colF μ G
          ≤ S.colF μ (fun η => stab N S.onV G (addParticle η (some i))) := by
        have hci := coneIncrease.{0} (Option S.V) N hN S.onV (S.colF μ) (one S μ hμ) G0
          (fun η ζ h => by
            refine congrArg g (funext fun j => ?_)
            change (η (some j)).isNone = (ζ (some j)).isNone
            rw [h _ (S.mem_onV j)])
          (fun η _ x hx h0 => by
            obtain ⟨j, rfl⟩ := S.of_mem_onV hx
            refine hg fun k => ?_
            change (η (some k)).isNone ≤ (Function.update η (some j) none (some k)).isNone
            by_cases h : (some k : Option S.V) = some j
            · rw [h, Function.update_self]
              exact Bool.le_true _
            · rw [Function.update_of_ne h])
          (some i) (S.mem_onV i)
        have e1 : S.colF μ G = S.colF μ G0 :=
          Finset.sum_congr rfl fun x _ => congrArg _ (hGG0 _ rfl)
        have e2 : S.colF μ (fun η => stab N S.onV G (addParticle η (some i)))
            = S.colF μ (fun η => stab N S.onV G0 (addParticle η (some i))) := by
          refine Finset.sum_congr rfl fun x _ => congrArg _ (hsame _ ?_)
          unfold addParticle
          rw [Function.update_of_ne (by simp)]
          rfl
        rw [e1, e2]
        exact hci
      have hHv : ∀ ζ, ζ none ≠ some 0 → stab N S.onV G (S.pchainAdd l ζ) = 0 := fun ζ h =>
        S.pchain_vanish _ hN hGv _ (by rwa [S.pchainAdd_none])
      refine h1.trans ?_
      rw [← (dual S _ hr μ i G hGv).1]
      refine (ih _ (keep S _ hr μ hμ i)).trans (le_of_eq ?_)
      rw [(dual S _ hr μ i _ hHv).1, ← hNdef, ← S.pchain_comm _ hN G l]
      rfl
  have h := main l μ hμ
  have eL : S.colF μ G = ∑ y, g y * μ y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hGG0 _ rfl, mul_comm]
    refine congrArg (· * μ x) (congrArg g (funext fun i => ?_))
    change (ofPattern x i).isNone = x i
    unfold ofPattern
    cases x i <;> rfl
  have eR : S.colF μ (fun η => stab N S.onV G (S.pchainAdd l η))
      = ∑ ξ, μ ξ * ∑ y, g y * stab N S.onV (S.ind y) (S.pchainAdd l (S.liftC (ofPattern ξ))) := by
    refine Finset.sum_congr rfl fun ξ _ => congrArg _ ?_
    have hlin : ∀ η, stab N S.onV G η = ∑ y, g y * stab N S.onV (S.ind y) η := by
      have hharm : HarmonicOn N S.onV (fun η => ∑ y, g y * stab N S.onV (S.ind y) η) := by
        intro ζ x hx ha
        have lin : ∀ (s : Finset (S.V → Bool)),
            topple N x (fun η => ∑ y ∈ s, g y * stab N S.onV (S.ind y) η) ζ
              = ∑ y ∈ s, g y * topple N x (stab N S.onV (S.ind y)) ζ := by
          intro s
          induction s using Finset.induction with
          | empty => simp [topple_const]
          | insert a s has ih =>
            simp only [Finset.sum_insert has]
            rw [topple_add, ih, topple_smul]
        rw [lin]
        exact Finset.sum_congr rfl fun y _ => by rw [harmonic_stab hN (S.ind y) ζ x hx ha]
      have hstab : ∀ η, StableOn S.onV η →
          (∑ y, g y * stab N S.onV (S.ind y) η) = G η := by
        intro η hs
        simp only [hG, stab_of_stable hs]
      intro η
      rw [← eq_stab_of_harmonic hN hharm hstab]
    exact hlin _
  rw [eL, eR] at h
  exact h

end Sys
end ArwLower
