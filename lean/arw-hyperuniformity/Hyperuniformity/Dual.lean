/-
At weight `z`: the operators `A_x`, `B_i`, `Q_i` on columns are the operators on test functions,
and adding a particle keeps the cone `K_z`.
-/
import Hyperuniformity.Weight
import ArwMonotonicity.Sampling

open scoped ENNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞)

/-- `g` vanishes when the held site is not empty. -/
private def Van (g : Conf (Option S.V) → ℝ) : Prop := ∀ ζ, ζ none ≠ some 0 → g ζ = 0

/-- A test which vanishes off the empty held site, read on the stable patterns. -/
private lemma stab_expand (hN : Admissible (S.aug r)) {g : Conf (Option S.V) → ℝ} (hg : S.Van g)
    (ζ : Conf (Option S.V)) :
    stab (S.aug r) S.onV g ζ
      = ∑ y, g (S.liftC (ofPattern y)) * stab (S.aug r) S.onV (S.ind y) ζ := by
  have hH : HarmonicOn (S.aug r) S.onV
      (fun ξ => ∑ y, g (S.liftC (ofPattern y)) * stab (S.aug r) S.onV (S.ind y) ξ) := by
    have e : (fun ξ => ∑ y, g (S.liftC (ofPattern y)) * stab (S.aug r) S.onV (S.ind y) ξ)
        = stab (S.aug r) S.onV
          (fun ξ => ∑ y, g (S.liftC (ofPattern y)) * S.ind y ξ) := by
      funext ξ
      rw [stab_sum hN]
      exact Finset.sum_congr rfl fun y _ => (stab_smul hN _ _ _).symm
    rw [e]
    exact harmonic_stab hN _
  refine (congrFun (stabUnique (Option S.V) (S.aug r) hN S.onV _ g hH fun ξ hs => ?_) ζ).symm
  have hs' : ∀ y, stab (S.aug r) S.onV (S.ind y) ξ = S.ind y ξ := fun y => stab_of_stable hs _
  simp only [hs']
  by_cases h0 : ξ none = some 0
  swap
  · simp [ind, h0, hg ξ h0]
  have hξ : S.liftC (ofPattern (pattern fun i => ξ (some i))) = ξ := by
    funext x
    cases x with
    | none => exact h0.symm
    | some i =>
      have hi : actives (ξ (some i)) = 0 := hs (some i) (by simp [onV])
      change (if (ξ (some i)).isNone then none else some 0) = ξ (some i)
      cases h : ξ (some i) with
      | none => rfl
      | some k =>
        rw [h] at hi
        rw [show k = 0 from hi]
        rfl
  simp [ind, h0, hξ]

private lemma sendOut_expand (hN : Admissible (S.aug r)) (i : Option S.V)
    {g : Conf (Option S.V) → ℝ} (hg : S.Van g) (ζ : Conf (Option S.V)) :
    sendOut (S.aug r) i (stab (S.aug r) S.onV g) ζ = ∑ y, g (S.liftC (ofPattern y))
      * sendOut (S.aug r) i (stab (S.aug r) S.onV (S.ind y)) ζ := by
  rw [show stab (S.aug r) S.onV g = _ from funext fun ξ => S.stab_expand r hN hg ξ, sendOut_sum]

private lemma avoid_expand (hN : Admissible (S.aug r)) {i : Option S.V} {g : Conf (Option S.V) → ℝ}
    (hg : S.Van g) (ζ : Conf (Option S.V)) :
    avoid (S.aug r) (S.onV.erase i) (insert i S.cem) g ζ = ∑ y, g (S.liftC (ofPattern y))
      * avoid (S.aug r) (S.onV.erase i) (insert i S.cem) (S.ind y) ζ := by
  rw [← avoid_sum hN]
  unfold avoid
  refine stab_congr (fun ξ hs => ?_) ζ
  split_ifs with hd
  swap
  · rfl
  have hs' : StableOn S.onV ξ := fun k hk => by
    by_cases e : k = i
    · rw [hd k (e ▸ Finset.mem_insert_self _ _)]
      rfl
    · exact hs k (Finset.mem_erase.2 ⟨e, hk⟩)
  have h := S.stab_expand r hN hg ξ
  simp only [stab_of_stable hs'] at h
  exact h

private lemma proj_expand (hN : Admissible (S.aug r)) (i : Option S.V) {g : Conf (Option S.V) → ℝ}
    (hg : S.Van g) (ζ : Conf (Option S.V)) :
    proj (S.aug r) S.onV S.cem i g ζ = ∑ y, g (S.liftC (ofPattern y))
      * proj (S.aug r) S.onV S.cem i (S.ind y) ζ := by
  unfold proj
  split_ifs
  · exact S.avoid_expand r hN hg ζ
  · rw [show avoid (S.aug r) (S.onV.erase i) (insert i S.cem) g = _ from
      funext fun ξ => S.avoid_expand r hN hg ξ, sendOut_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  · simp

/-- Exchange the sum over the patterns of the start with the sum over those of the end. -/
private lemma colF_dual (μ : (S.V → Bool) → ℝ) (g : Conf (Option S.V) → ℝ)
    (T : (S.V → Bool) → Conf (Option S.V) → ℝ) (Tg : Conf (Option S.V) → ℝ)
    (h : ∀ ζ, Tg ζ = ∑ y, g (S.liftC (ofPattern y)) * T y ζ) :
    S.colF (fun y => S.colF μ (T y)) g = S.colF μ Tg := by
  unfold colF
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private lemma columnDual (hA : AugAdmissible) (hr : ∀ i a, r i a ≤ 1) (μ : (S.V → Bool) → ℝ)
    (i : S.V) (g : Conf (Option S.V) → ℝ) (hg : S.Van g) :
    S.colF (S.Aop r i μ) g
        = S.colF μ (fun η => stab (S.aug r) S.onV g (addParticle η (some i))) ∧
    S.colF (S.Bop r i μ) g
        = S.colF μ (sendOut (S.aug r) (some i) (stab (S.aug r) S.onV g)) ∧
    S.colF (S.Qop r i μ) g = S.colF μ (proj (S.aug r) S.onV S.cem (some i) g) := by
  have hN := hA S r hr
  exact ⟨S.colF_dual μ g _ _ fun ζ => S.stab_expand r hN hg _,
    S.colF_dual μ g _ _ fun ζ => S.sendOut_expand r hN _ hg ζ,
    S.colF_dual μ g _ _ fun ζ => S.proj_expand r hN _ hg ζ⟩

private lemma none_mem_cem (i : Option S.V) : (none : Option S.V) ∈ insert i S.cem :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private lemma none_notMem (i : Option S.V) : (none : Option S.V) ∉ S.onV.erase i := by
  simp [onV]

private lemma van_proj (hN : Admissible (S.aug r)) (i : S.V) (g : Conf (Option S.V) → ℝ) :
    S.Van (proj (S.aug r) S.onV S.cem (some i) g) := by
  intro ζ h
  have h0 : ∀ ξ : Conf (Option S.V), ξ none ≠ some 0 →
      avoid (S.aug r) (S.onV.erase (some i)) (insert (some i) S.cem) g ξ = 0 := fun ξ hξ =>
    avoid_eq_zero hN g (S.none_mem_cem _) (S.none_notMem _) hξ
  unfold proj
  split_ifs
  · exact h0 ζ h
  · have h1 : emptyAt (some i) ζ none ≠ some 0 := by rwa [emptyAt_apply_ne _ (by simp)]
    have h2 : ∀ j, addParticle (emptyAt (some i) ζ) j none ≠ some 0 := fun j =>
      addParticle_ne_empty h1 j
    simp [sendOut, h0 _ h1, h0 _ (h2 _)]
  · rfl

/-- A harmonic test which vanishes while a particle is active at `i`, and when the held site is
not empty, is its own projection at `i`. -/
private lemma proj_eq_self (hN : Admissible (S.aug r)) (i : S.V) (F : Conf (Option S.V) → ℝ)
    (hF : HarmonicOn (S.aug r) S.onV F) (hcem : S.Van F)
    (hact : ∀ ζ, 0 < actives (ζ (some i)) → F ζ = 0) :
    proj (S.aug r) S.onV S.cem (some i) F = F := by
  have hi : some i ∈ S.onV := by simp [onV]
  have hav : ∀ ζ : Conf (Option S.V), ζ (some i) ≠ none →
      avoid (S.aug r) (S.onV.erase (some i)) (insert (some i) S.cem) F ζ = F ζ := by
    intro ζ hζ
    unfold avoid
    have hF' : HarmonicOn (S.aug r) (S.onV.erase (some i)) F := fun η k hk ha =>
      hF η k (Finset.mem_of_mem_erase hk) ha
    have e : stab (S.aug r) (S.onV.erase (some i)) F = F :=
      (stabUnique (Option S.V) (S.aug r) hN _ F F hF' fun _ _ => rfl).symm
    conv_rhs => rw [← e]
    refine stab_congr_on (fun ξ => ξ (some i) ≠ none)
      (fun ξ hξ k hk _ m => move_ne_sleeper m (Finset.ne_of_mem_erase hk).symm hξ)
      (fun ξ hξ _ => ?_) hζ
    split_ifs with hd
    · rfl
    by_cases h0 : ξ none = some 0
    swap
    · exact (hcem ξ h0).symm
    refine (hact ξ (Nat.pos_of_ne_zero fun c => hd fun d hd' => ?_)).symm
    rcases Finset.mem_insert.1 hd' with rfl | hd'
    · cases h : ξ (some i) with
      | none => exact absurd h hξ
      | some k =>
        rw [h] at c
        rw [show k = 0 from c]
    · rw [Finset.mem_singleton.1 hd', h0]
  funext ζ
  unfold proj
  split_ifs with h0 hs
  · exact hav ζ (by rw [h0]; simp)
  · -- at a sleeper this is harmonicity at one active particle
    set η := Function.update ζ (some i) (some 1) with hη
    have h1 : η (some i) = some 1 := Function.update_self _ _ _
    have ha : 0 < actives (η (some i)) := by
      rw [h1]
      exact Nat.one_pos
    have att : attempt η (some i) = ζ := by
      unfold attempt
      rw [h1, hη, Function.update_idem]
      exact Function.update_eq_self_iff.2 hs.symm
    have lv : leave η (some i) = emptyAt (some i) ζ := by
      unfold leave emptyAt
      rw [h1, hη, Function.update_idem]
      rfl
    have jp : ∀ j, jump η (some i) j = addParticle (emptyAt (some i) ζ) j := fun j => by
      unfold jump
      rw [lv]
      rfl
    have key := hF η (some i) hi ha
    rw [hact η ha] at key
    unfold topple at key
    simp only [att, lv, jp] at key
    have hsend : sendOut (S.aug r) (some i)
        (avoid (S.aug r) (S.onV.erase (some i)) (insert (some i) S.cem) F) (emptyAt (some i) ζ)
        = sendOut (S.aug r) (some i) F (emptyAt (some i) ζ) := by
      have he : emptyAt (some i) ζ (some i) = some 0 := emptyAt_apply_self _ _
      have hj : ∀ j, addParticle (emptyAt (some i) ζ) j (some i) ≠ none := fun j => by
        by_cases c : some i = j
        · subst c
          rw [addParticle_apply_self]
          exact arrive_ne_sleeper _
        · rw [addParticle_apply_ne _ c, he]
          simp
      unfold sendOut
      rw [hav _ (by rw [he]; simp)]
      simp only [hav _ (hj _)]
    rw [hsend]
    have hp : 0 < sleepProb (S.aug r) (some i) := sleepProb_pos hN _
    unfold sendOut
    field_simp
    linarith
  · refine (hact ζ (Nat.pos_of_ne_zero fun c => ?_)).symm
    cases h : ζ (some i) with
    | none => exact hs h
    | some k =>
      rw [h] at c
      exact h0 (by rw [h, show k = 0 from c])

private lemma addKeepsCone (hA : AugAdmissible) (hr : ∀ i a, r i a ≤ 1)
    (μ : (S.V → Bool) → ℝ) (hμ : S.Kz r μ) (x : S.V) : S.Kz r (S.Aop r x μ) := by
  have hN := hA S r hr
  refine ⟨fun y => ?_, fun i g hg => ?_⟩
  · refine Finset.sum_nonneg fun z _ => mul_nonneg (hμ.nonneg z) (stab_nonneg hN (fun ξ _ => ?_) _)
    unfold ind
    split_ifs <;> norm_num
  set P := proj (S.aug r) S.onV S.cem (some i) g with hP
  have hPv : S.Van P := S.van_proj r hN i g
  have hPh : HarmonicOn (S.aug r) S.onV P :=
    projHarmonic (Option S.V) (S.aug r) hN S.onV S.cem (some i) (by simp [onV])
      (by simp [onV, cem]) g
  have hPs : stab (S.aug r) S.onV P = P :=
    (stabUnique (Option S.V) (S.aug r) hN _ P P hPh fun _ _ => rfl).symm
  have hPact : ∀ ζ : Conf (Option S.V), 0 < actives (ζ (some i)) → P ζ = 0 := by
    intro ζ ha
    rw [hP]
    unfold proj
    split_ifs with h0 hs
    · rw [h0] at ha
      exact absurd ha (lt_irrefl 0)
    · rw [hs] at ha
      exact absurd ha (lt_irrefl 0)
    · rfl
  rw [(S.columnDual r hA hr μ x P hPv).1, hPs]
  set F : Conf (Option S.V) → ℝ := fun η => P (addParticle η (some x)) with hFdef
  by_cases hxi : x = i
  · have hF0 : ∀ η, F η = 0 := by
      intro η
      have h1 : addParticle η (some x) (some i) = arrive (η (some i)) := by
        rw [hxi, addParticle_apply_self]
      change P (addParticle η (some x)) = 0
      rw [hP]
      unfold proj
      rw [h1, ite_eq_right (arrive_ne_empty _), ite_eq_right (arrive_ne_sleeper _)]
    simp [colF, hF0]
  have hne : (some i : Option S.V) ≠ some x := fun c => hxi (Option.some_injective _ c).symm
  have hFh : HarmonicOn (S.aug r) S.onV F := harmonic_addParticle hPh _
  have hFv : S.Van F := fun ζ h => hPv _ (by rwa [addParticle_apply_ne _ (by simp)])
  have hFact : ∀ ζ : Conf (Option S.V), 0 < actives (ζ (some i)) → F ζ = 0 := fun ζ ha =>
    hPact _ (by rwa [addParticle_apply_ne _ hne])
  -- `F` is the projection of its values on the states with `i` empty, which are nonnegative
  set h : Conf (Option S.V) → ℝ := fun ζ => if ζ (some i) = some 0 then F ζ else 0 with hh
  have hhn : NonnegOn S.onV h := by
    intro ζ hs
    simp only [hh]
    split_ifs with h0
    swap
    · exact le_rfl
    have h0' : addParticle ζ (some x) (some i) = some 0 := by rwa [addParticle_apply_ne _ hne]
    change 0 ≤ P (addParticle ζ (some x))
    rw [hP]
    unfold proj avoid
    rw [ite_eq_left h0']
    refine stab_nonneg hN (fun ξ hsξ => ?_) _
    split_ifs with hd
    swap
    · exact le_rfl
    refine hg ξ fun k hk => ?_
    by_cases e : k = some i
    · rw [hd k (e ▸ Finset.mem_insert_self _ _)]
      rfl
    · exact hsξ k (Finset.mem_erase.2 ⟨e, hk⟩)
  have havoid : avoid (S.aug r) (S.onV.erase (some i)) (insert (some i) S.cem) h
      = avoid (S.aug r) (S.onV.erase (some i)) (insert (some i) S.cem) F := by
    unfold avoid
    congr 1
    funext ζ
    split_ifs with hd
    · exact ite_eq_left (hd (some i) (Finset.mem_insert_self _ _))
    · rfl
  have hproj : proj (S.aug r) S.onV S.cem (some i) h = F := by
    refine Eq.trans ?_ (S.proj_eq_self r hN i F hFh hFv hFact)
    funext ζ
    unfold proj
    rw [havoid]
  have := hμ.proj i h hhn
  rwa [hproj] at this

end Sys

open Sys

theorem PieceDual_holds : PieceDual := by
  intro hA
  exact ⟨fun S r hr μ i g hg => S.columnDual r hA hr μ i g hg,
    fun S r hr μ hμ x => S.addKeepsCone r hA hr μ hμ x⟩

end ArwLower
