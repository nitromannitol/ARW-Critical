/-
What a pending jump can still change: the release with the deliveries to `E` killed, stopped at any
depth and closed with the exact mean, differs from the same release closed with the centred bits on
`C` by at most twice the probability that a pending jump reaches `E ∪ C`.
-/
import LongRange.StageBReleaseHeld
import LongRange.StageBStepOneEndRoot
import LongRange.StepOne.ValMono
import LongRange.StepOne.StabSpecAt
import LongRange.StepOne.StabUniqueAt
import LongRange.StepOne.StabMassAt
import LongRange.StepOne.StabMonoAt
import LongRange.StepOne.StabNest

open ArwMonotonicity ArwLongrange.StepOne

namespace ArwLongrange
namespace StageB
namespace Release
namespace ReleaseErr

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V} {θ : V → ℕ} {r : ℝ}

omit [Fintype V] [DecidableEq V] in
/-- A product of centred indicators has modulus at most one. -/
lemma abs_centred_prod (h0 : 0 ≤ r) (h1 : r ≤ 1) (C : Finset V) (Q : V → Prop)
    [DecidablePred Q] : |∏ c ∈ C, ((if Q c then (1 : ℝ) else 0) - r)| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun c _ => abs_le.2 ⟨?_, ?_⟩ <;>
    split <;> linarith

lemma abs_obsE (h0 : 0 ≤ r) (h1 : r ≤ 1) (E C : Finset V) (ζ : Conf V) : |obsE r E C ζ| ≤ 1 := by
  unfold obsE
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_centred_prod h0 h1 C _)
  split <;> simp

lemma abs_stabAt_le (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) (W : Finset V) {f : Conf V → ℝ}
    (hf : ∀ ζ, |f ζ| ≤ 1) (η : Conf V) : |stabAt N θ W f η| ≤ 1 := by
  have hmass := StabMassAt_holds V N hN θ hθ W η
  have hm := StabMonoAt_holds V N hN θ hθ W
  refine abs_le.2 ⟨?_, ?_⟩
  · have h := hm (fun _ => (-1) * (1 : ℝ)) f
      (fun ζ => by simpa using (abs_le.1 (hf ζ)).1) η
    rw [stabAt_smul StabSpecAt_holds StabUniqueAt_holds hN hθ (-1) (fun _ => 1), hmass] at h
    simpa using h
  · exact (hm f (fun _ => 1) (fun ζ => (abs_le.1 (hf ζ)).2) η).trans_eq hmass

lemma visAt_nonneg' (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) (x : V) (η : Conf V) :
    0 ≤ visAt N θ x η := by
  have h := StabMonoAt_holds V N hN θ hθ (Finset.univ.erase x) (fun _ => 0)
    (fun ζ => if 0 < actives (ζ x) then 1 else 0) (fun ζ => by split <;> norm_num) η
  rwa [stabAt_zero StabSpecAt_holds StabUniqueAt_holds hN hθ] at h

lemma visAt_active (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) {x : V} {η : Conf V}
    (h : 0 < actives (η x)) : visAt N θ x η = 1 := by
  unfold visAt
  refine Eq.trans ?_ (StabMassAt_holds V N hN θ hθ (Finset.univ.erase x) η)
  exact stabAt_congr_closed (fun ζ => 0 < actives (ζ x))
    (fun ζ i hi _ h m => active_move (Finset.ne_of_mem_erase hi).symm h m)
    (fun ζ h => by simp [h]) h

/-- The exact mean at a configuration whose unoccupied sites of `E ∪ C` still carry the bits `a`:
it differs from the centred bits only if `E ∪ C` is reached. -/
lemma off_visit (hN : Admissible N) (h0 : 0 ≤ r) (h1 : r ≤ 1) (S E C : Finset V)
    (a : V → Bool) (η : Conf V)
    (hη : ∀ x ∈ E ∪ C, actives (η x) = 0 → η x = ofPattern a x) :
    |stabAt N (two S) Finset.univ (obsE r E C) η - bitsProd r C a| ≤
      2 * ∑ x ∈ E ∪ C, visAt N (two S) x η := by
  set T := E ∪ C with hT
  set b := bitsProd r C a with hb
  set F := stabAt N (two S) Finset.univ (obsE r E C) with hF
  have hθ : ∀ i, 1 ≤ two S i := two_pos S
  have hb1 : |b| ≤ 1 := abs_centred_prod h0 h1 C (fun c => a c = true)
  have hFb : ∀ ζ, |F ζ - b| ≤ 2 := fun ζ => by
    have hF1 : |F ζ| ≤ 1 := abs_stabAt_le hN hθ _ (abs_obsE h0 h1 E C) ζ
    exact (abs_sub _ _).trans (by linarith)
  let Cl : Conf V → Prop := fun ζ => ∀ x ∈ T, actives (ζ x) = 0 → ζ x = ofPattern a x
  have hclosed : ∀ ζ, ∀ i ∈ Finset.univ \ T, two S i ≤ actives (ζ i) → Cl ζ →
      ∀ m : Move V, Cl (move i m ζ) := by
    intro ζ i hi _ h m x hx h0x
    have hix : i ≠ x := fun e => (Finset.mem_sdiff.1 hi).2 (e ▸ hx)
    by_cases hm : m = some (some x)
    · subst hm
      exact absurd h0x (active_jump ζ i x).ne'
    · rw [isSome_move hix hm] at h0x ⊢
      exact h x hx h0x
  have hnest : F = stabAt N (two S) (Finset.univ \ T) F :=
    StabNest_holds V N hN Finset.univ (Finset.univ \ T) (two S) (two S) Finset.sdiff_subset hθ
      (fun _ => le_rfl) _
  have hvis : ∀ x ∈ T, visAt N (two S) x =
      stabAt N (two S) (Finset.univ \ T) (visAt N (two S) x) := fun x hx =>
    StabNest_holds V N hN (Finset.univ.erase x) (Finset.univ \ T) (two S) (two S)
      (fun i hi => Finset.mem_erase.2
        ⟨fun e => (Finset.mem_sdiff.1 hi).2 (e ▸ hx), Finset.mem_univ _⟩)
      hθ (fun _ => le_rfl) _
  let K : Conf V → ℝ := fun ζ =>
    if StableAt (two S) (Finset.univ \ T) ζ then (if Cl ζ then F ζ - b else 0) else 0
  let H : Conf V → ℝ := fun ζ => 2 * ∑ x ∈ T, visAt N (two S) x ζ
  have hK : stabAt N (two S) (Finset.univ \ T) K η = F η - b := by
    have e1 : stabAt N (two S) (Finset.univ \ T) (fun ζ => 1 * F ζ + (-b) * 1) η = F η - b := by
      rw [stabAt_lin StabSpecAt_holds StabUniqueAt_holds hN hθ 1 (-b) F (fun _ => 1),
        StabMassAt_holds V N hN _ hθ, ← congrFun hnest η]
      ring
    have e2 : stabAt N (two S) (Finset.univ \ T) (fun ζ => 1 * F ζ + (-b) * 1) η =
        stabAt N (two S) (Finset.univ \ T) (fun ζ => if Cl ζ then F ζ - b else 0) η :=
      stabAt_congr_closed Cl hclosed
        (fun ζ h => by rw [ite_eq_left h]; ring) hη
    have e3 : stabAt N (two S) (Finset.univ \ T) (fun ζ => if Cl ζ then F ζ - b else 0) =
        stabAt N (two S) (Finset.univ \ T) K :=
      stabAt_congr_stable StabSpecAt_holds StabUniqueAt_holds hN hθ
        (fun ζ h => (ite_eq_left h).symm)
    rw [← congrFun e3 η, ← e2, e1]
  have hKH : ∀ ζ, |K ζ| ≤ H ζ := by
    intro ζ
    have hH : 0 ≤ H ζ :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun x _ => visAt_nonneg' hN hθ x ζ)
    by_cases hs : StableAt (two S) (Finset.univ \ T) ζ
    swap
    · simpa only [K, ite_eq_right hs, abs_zero] using hH
    by_cases hc : Cl ζ
    swap
    · simpa only [K, ite_eq_left hs, ite_eq_right hc, abs_zero] using hH
    simp only [K, ite_eq_left hs, ite_eq_left hc]
    by_cases hv : ∃ x ∈ T, 0 < actives (ζ x)
    · obtain ⟨x, hx, hax⟩ := hv
      have h1x := Finset.single_le_sum (fun y _ => visAt_nonneg' hN hθ y ζ) hx
      rw [visAt_active hN hθ hax] at h1x
      exact (hFb ζ).trans (by simp only [H]; linarith)
    · push Not at hv
      have h0T : ∀ x ∈ T, actives (ζ x) = 0 := fun x hx => Nat.le_zero.1 (hv x hx)
      have hst : StableAt (two S) Finset.univ ζ := fun i _ => by
        by_cases hi : i ∈ T
        · rw [h0T i hi]; exact hθ i
        · exact hs i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
      have hobs : obsE r E C ζ = b := by
        unfold obsE
        rw [ite_eq_left fun i hi => h0T i (Finset.mem_union_left _ hi), one_mul]
        refine Finset.prod_congr rfl fun c hcC => ?_
        have hcT : c ∈ T := Finset.mem_union_right _ hcC
        rw [hc c hcT (h0T c hcT)]
        cases h : a c <;> simp [ofPattern, h]
      have hFζ : F ζ = b :=
        ((StabSpecAt_holds V N hN _ hθ Finset.univ (obsE r E C)).2 ζ hst).trans hobs
      rwa [hFζ, sub_self, abs_zero]
  have hHv : stabAt N (two S) (Finset.univ \ T) H η = H η := by
    simp only [H]
    rw [stabAt_smul StabSpecAt_holds StabUniqueAt_holds hN hθ 2
        (fun ζ => ∑ x ∈ T, visAt N (two S) x ζ),
      stabAt_sum StabSpecAt_holds StabUniqueAt_holds hN hθ T]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun x hx => (congrFun (hvis x hx) η).symm)
  have hm := StabMonoAt_holds V N hN (two S) hθ (Finset.univ \ T)
  change |F η - b| ≤ H η
  rw [← hK, ← hHv]
  refine abs_le.2 ⟨?_, hm K H (fun ζ => (abs_le.1 (hKH ζ)).2) η⟩
  have h := hm (fun ζ => (-1) * H ζ) K (fun ζ => by linarith [(abs_le.1 (hKH ζ)).1]) η
  rw [stabAt_smul StabSpecAt_holds StabUniqueAt_holds hN hθ (-1) H] at h
  linarith

/-- The same after the pending jumps have landed. -/
lemma landed (P : V → V → ℝ) (hN : Admissible N) (h0P : ∀ x y, 0 ≤ P x y)
    (h1P : ∀ x, ∑ y, P x y = 1) (h0 : 0 ≤ r) (h1 : r ≤ 1) (S E C : Finset V) (a : V → Bool) :
    ∀ (q : List (V × ℕ)) (η : Conf V),
    (∀ x ∈ E ∪ C, actives (η x) = 0 → η x = ofPattern a x) →
    |landing P (stabAt N (two S) Finset.univ (obsE r E C)) q η - bitsProd r C a| ≤
      2 * ∑ x ∈ E ∪ C, landing P (visAt N (two S) x) q η
  | [], η, hη => off_visit hN h0 h1 S E C a η hη
  | e :: q, η, hη => by
    have hstep : ∀ y, ∀ x ∈ E ∪ C, actives (addParticle η y x) = 0 →
        addParticle η y x = ofPattern a x := by
      intro y x hx h
      by_cases hxy : x = y
      · subst hxy
        simp only [addParticle, Function.update_self] at h
        exact absurd h (actives_arrive_pos _).ne'
      · simp only [addParticle, Function.update_of_ne hxy] at h ⊢
        exact hη x hx h
    have ih := fun y => landed P hN h0P h1P h0 h1 S E C a q _ (hstep y)
    simp only [landing]
    have hb : bitsProd r C a = ∑ y, P e.1 y * bitsProd r C a := by
      rw [← Finset.sum_mul, h1P, one_mul]
    rw [hb, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (h0P _ _), ← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih y) (h0P _ _)

end ReleaseErr

open ReleaseErr in
theorem ReleaseErrPiece_holds : ReleaseErrPiece := by
  intro V _ _ P p lam hP r h0 h1 S E C _ _ D n a q
  obtain ⟨h0P, h1P, hp, hp1, hlam, hN⟩ := hP
  have hs0 : 0 ≤ sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam ≤ 1 := by
    unfold sOf; rw [div_le_one (by linarith)]; linarith
  set s := sOf lam
  have hwH : ∀ y b, 0 ≤ wHeld s S y b := fun y b => by
    unfold wHeld
    split
    · split
      · exact inv_nonneg.2 hs0
      · exact le_rfl
    · exact zero_le_one
  have hwK : ∀ y b, 0 ≤ wKill s S E y b ∧ wKill s S E y b ≤ wHeld s S y b := fun y b => by
    unfold wKill
    split
    · exact ⟨le_rfl, hwH y b⟩
    · exact ⟨hwH y b, le_rfl⟩
  set G : (V → Bool) → List (V × ℕ) → ℝ := fun a q =>
    landing P (stabAt (chain P p lam) (two S) Finset.univ (obsE r E C)) q (ofPattern a) with hG
  set G' : (V → Bool) → List (V × ℕ) → ℝ := fun b _ => bitsProd r C b with hG'
  set H : (V → Bool) → List (V × ℕ) → ℝ := fun a q =>
    ∑ x ∈ E ∪ C, 2 * gAt (chain P p lam) (two S) P x a q with hHdef
  have hg : ∀ x a q, 0 ≤ gAt (chain P p lam) (two S) P x a q := fun x a q => by
    have h := landing_mono h0P (H := fun _ => 0)
      (H' := visAt (chain P p lam) (two S) x)
      (fun η => visAt_nonneg' hN (two_pos S) x η) q (ofPattern a)
    rwa [landing_const h1P] at h
  have hH0 : ∀ a q, 0 ≤ H a q := fun a q =>
    Finset.sum_nonneg fun x _ => mul_nonneg zero_le_two (hg x a q)
  have hd : ∀ a q, |G a q - G' a q| ≤ H a q := fun a q => by
    have h := landed P hN h0P h1P h0 h1 S E C a q (ofPattern a) (fun _ _ _ => rfl)
    rw [Finset.mul_sum] at h
    exact h
  have key : ∀ c : ℝ, (∀ a q, 0 ≤ 1 * H a q + c * (1 * G a q + (-1) * G' a q)) →
      0 ≤ val P s p D (wKill s S E) H n a q +
        c * (val P s p D (wKill s S E) G n a q - val P s p D (wKill s S E) G' n a q) := by
    intro c hc
    have h := (ValMono_holds V P s p D h0P hs0 hs1 hp.le hp1.le (wKill s S E) (wKill s S E)
      _ _ (fun y b => ⟨(hwK y b).1, le_rfl⟩) (fun a q => ⟨hc a q, le_rfl⟩) n a q).1
    rw [val_lin (P := P) s p D _ 1 c H (fun a q => 1 * G a q + (-1) * G' a q),
      val_lin (P := P) s p D _ 1 (-1) G G'] at h
    linarith
  have hup := key (-1) fun a q => by linarith [(abs_le.1 (hd a q)).2]
  have hlo := key 1 fun a q => by linarith [(abs_le.1 (hd a q)).1]
  have hw := (ValMono_holds V P s p D h0P hs0 hs1 hp.le hp1.le (wKill s S E) (wHeld s S)
    H H hwK (fun a q => ⟨hH0 a q, le_rfl⟩) n a q).2
  have hsum : val P s p D (wHeld s S) H n a q =
      2 * ∑ x ∈ E ∪ C, val P s p D (wHeld s S) (gAt (chain P p lam) (two S) P x) n a q := by
    rw [hHdef, val_sum (P := P) s p D _ (E ∪ C) (fun _ => (2 : ℝ))
      (fun x => gAt (chain P p lam) (two S) P x), Finset.mul_sum]
  rw [← hsum]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Release
end StageB
end ArwLongrange
