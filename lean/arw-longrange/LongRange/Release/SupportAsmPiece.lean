/-
The terms which occur after `a` releases: held sites with flags, centred bits elsewhere, and bounded
size. By induction on `a` along the three rules, from the degree of the truncated release.
-/
import LongRange.StageBReleaseSupport

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release
namespace SupportAsm

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The release of `j` with the centred bits of `C` at its end has at most `2 ^ D - 1` sites
outside `F` and the other sites of `C`. -/
lemma low_phiRel (hd : SupportDegreePiece) (P : V → V → ℝ) (s p r : ℝ) (D : ℕ)
    (H F C : Finset V) (j : V) :
    Low (F ∪ C.erase j) (2 ^ D - 1) (phiRel P s p r D H F j (bitsProd r C)) := by
  obtain ⟨-, hsum, hmono, hmul, hheld, htr⟩ := hd
  have hg : ReadsOn C (bitsProd r C) := fun x x' h =>
    Finset.prod_congr rfl fun c hc => by rw [h c hc]
  have hprod : ∀ (h : Bool → ℝ) (G : (V → Bool) → ℝ), Low (C.erase j) (2 ^ D - 1) G →
      ∀ E : Finset V, Low (E ∪ C.erase j) (2 ^ D - 1) (fun x => (∏ i ∈ E, h (x i)) * G x) := by
    intro h G hG E
    induction E using Finset.induction_on with
    | empty => simpa using hG
    | insert y E hy ih =>
      have := hmul V _ _ _ h y ih
      simpa only [Finset.prod_insert hy, Finset.insert_union, mul_assoc] using this
  have e : phiRel P s p r D H F j (bitsProd r C) = fun x =>
      ∑ z : V → Bool, patWeight r z * ∑ E ∈ F.powerset, (-1 : ℝ) ^ E.card *
        ((∏ i ∈ E, if x i then (0 : ℝ) else 1) *
          relTrunc P s p D H E j (bitsProd r C) (heldBits H x z)) := by
    funext x
    simp only [phiRel, mul_assoc]
  rw [e]
  refine hsum V (V → Bool) Finset.univ (patWeight r) _ _ _ fun z _ => ?_
  refine hsum V (Finset V) F.powerset (fun E => (-1 : ℝ) ^ E.card) _ _ _ fun E hE => ?_
  exact hmono V _ _ _ _ _
    (Finset.union_subset_union (Finset.mem_powerset.1 hE) Finset.Subset.rfl) le_rfl
    (hprod (fun b => if b then 0 else 1) _
      (hheld V _ _ _ H z (htr V P s p D H E C j _ hg)) E)

/-- The function of a gain has at most `2 ^ D - 1` sites outside `F`. -/
lemma gain_card (hd : SupportDegreePiece) (P : V → V → ℝ) (s p r : ℝ) (D : ℕ)
    (E F : Finset V) (j : V) (ρ : V → ℝ) (B : Finset V)
    (h : cf ρ (phiGain P s p r D E j F) B ≠ 0) : (B \ F).card ≤ 2 ^ D - 1 := by
  refine not_lt.1 fun hlt => h ?_
  have h1 := low_phiRel hd P s p r D (E.erase j) F ∅ j
  obtain ⟨hreads, hsum, hmono, -⟩ := hd
  have hb : bitsProd r (∅ : Finset V) = fun _ => (1 : ℝ) := by
    funext b; simp [bitsProd]
  rw [Finset.erase_empty, Finset.union_empty, hb] at h1
  have h2 : Low F (2 ^ D - 1) (fun x : V → Bool => ∏ i ∈ F, if x i then (1 : ℝ) else 0) :=
    hmono V _ _ _ _ _ Finset.Subset.rfl (Nat.zero_le _)
      (hreads V F _ fun x x' h => Finset.prod_congr rfl fun i hi => by rw [h i hi])
  have h3 := hsum V Bool Finset.univ (fun b => if b then (1 : ℝ) else -1)
    (fun b x => if b then phiRel P s p r D (E.erase j) F j (fun _ => 1) x
      else ∏ i ∈ F, if x i then (1 : ℝ) else 0) F (2 ^ D - 1)
    (fun b _ => by cases b; exacts [h2, h1])
  have e : phiGain P s p r D E j F = fun x => ∑ b : Bool, (if b then (1 : ℝ) else -1) *
      (if b then phiRel P s p r D (E.erase j) F j (fun _ => 1) x
        else ∏ i ∈ F, if x i then (1 : ℝ) else 0) := by
    funext x
    simp [phiGain, sub_eq_add_neg]
  rw [e]
  exact h3 ρ B hlt

/-- A term which `put` produces comes from a nonzero coefficient. -/
lemma put_ne {r : ℝ} {H : Finset V} {j : V} {f : (V → Bool) → ℝ} {τ : Term V}
    (h : put r H j f τ ≠ 0) : ∃ B : Finset V,
    τ = (insert j H, insert j (B ∩ H), B \ insert j H) ∧ cf (rho H r) f B ≠ 0 := by
  obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hB with e
  · exact ⟨B, e, hB⟩
  · exact absurd rfl hB

/-- The terms of a chain of gains. -/
lemma gamma_terms (hd : SupportDegreePiece) (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) :
    ∀ (n : ℕ) (E F : Finset V) (τ : Term V), F ⊆ E → gammaN P s p r D n E F τ ≠ 0 →
    τ.1 ⊆ E ∧ τ.2.1 ⊆ τ.1 ∧ τ.2.1.Nonempty ∧ Disjoint τ.1 τ.2.2 ∧ τ.2.2.card ≤ 2 ^ D - 1
  | 0, _, _, _, _, h => absurd rfl h
  | n + 1, E, F, τ, hF, h => by
    rw [gammaN] at h
    obtain ⟨j, hj, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    obtain ⟨hjE, hjF⟩ := Finset.mem_sdiff.1 hj
    have hF' : F ⊆ E.erase j := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => hjF (e ▸ hx), hF hx⟩
    by_cases hg : gain P s p r D E j F τ = 0
    · rw [hg, zero_add] at h
      obtain ⟨h1, h2⟩ := gamma_terms hd P s p r D n _ F τ hF' h
      exact ⟨h1.trans (Finset.erase_subset _ _), h2⟩
    · obtain ⟨B, rfl, hB⟩ := put_ne hg
      have hc := gain_card hd P s p r D E F j _ B hB
      refine ⟨(Finset.insert_erase hjE).le,
        Finset.insert_subset_insert _ Finset.inter_subset_right, Finset.insert_nonempty _ _,
        Finset.disjoint_sdiff, (Finset.card_le_card ?_).trans hc⟩
      change B \ insert j (E.erase j) ⊆ B \ F
      rw [Finset.insert_erase hjE]
      exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hF

/-- What `SupportPiece` states of a term after `a` releases. -/
def Good (D a : ℕ) (τ : Term V) : Prop :=
  τ.2.1 ⊆ τ.1 ∧ Disjoint τ.1 τ.2.2 ∧ τ.1.card ≤ a ∧ (1 ≤ a → τ.2.1.Nonempty) ∧
    τ.2.2.card ≤ 1 + a * 2 ^ D

/-- One release step keeps the form of the terms. -/
lemma step_good (hd : SupportDegreePiece) (P : V → V → ℝ) (s p r : ℝ) (D a : ℕ) (τ τ' : Term V)
    (hτ : Good D a τ) (h : step P s p r D τ τ' ≠ 0) : Good D (a + 1) τ' := by
  obtain ⟨hFS, -, hS, -, hC⟩ := hτ
  have h2D : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  unfold step at h
  split_ifs at h with hC0
  · have key : ∀ E F : Finset V, E ⊆ τ.1 → F ⊆ E → gamma P s p r D E F τ' ≠ 0 →
        Good D (a + 1) τ' := by
      intro E F hE hFE hg
      obtain ⟨h1, h2, h3, h4, h5⟩ := gamma_terms hd P s p r D _ E F τ' hFE hg
      refine ⟨h2, h4, ?_, fun _ => h3, ?_⟩
      · exact ((Finset.card_le_card (h1.trans hE)).trans hS).trans (Nat.le_succ a)
      · rw [add_one_mul]; omega
    by_cases hg : gamma P s p r D τ.1 τ.2.1 τ' = 0
    · rw [hg, neg_zero, zero_add] at h
      obtain ⟨E, hE, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨E', hE', h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hE'E : E' ⊆ E := (Finset.mem_ssubsets.1 (Finset.mem_of_mem_erase hE')).subset
      exact key E E' ((Finset.mem_powerset.1 hE).trans hFS) hE'E (right_ne_zero_of_mul h)
    · exact key _ _ Finset.Subset.rfl hFS hg
  · unfold stepOne at h
    obtain ⟨j, hj, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    obtain ⟨B, rfl, hB⟩ := put_ne h
    have hcard : (B \ (τ.2.1 ∪ τ.2.2.erase j)).card ≤ 2 ^ D - 1 :=
      not_lt.1 fun hlt => hB (low_phiRel hd P s p r D τ.1 τ.2.1 τ.2.2 j _ B hlt)
    have hsub : B \ insert j τ.1 ⊆ B \ (τ.2.1 ∪ τ.2.2.erase j) ∪ τ.2.2.erase j := by
      intro x hx
      obtain ⟨hxB, hxS⟩ := Finset.mem_sdiff.1 hx
      by_cases hxC : x ∈ τ.2.2.erase j
      · exact Finset.mem_union_right _ hxC
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hxB, fun hx' => ?_⟩)
        rcases Finset.mem_union.1 hx' with hxF | hxC'
        · exact hxS (Finset.mem_insert_of_mem (hFS hxF))
        · exact hxC hxC'
    have hC' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hj] at hC'
    have hC1 : 1 ≤ τ.2.2.card := Finset.card_pos.2 ⟨j, hj⟩
    refine ⟨Finset.insert_subset_insert _ Finset.inter_subset_right, Finset.disjoint_sdiff,
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hS 1),
      fun _ => Finset.insert_nonempty _ _, ?_⟩
    change (B \ insert j τ.1).card ≤ 1 + (a + 1) * 2 ^ D
    rw [add_one_mul]
    omega

end SupportAsm

open SupportAsm in
theorem SupportAsmPiece_holds : SupportAsmPiece := by
  intro hd V _ _ P s p r D a τ h
  have key : ∀ (a : ℕ) (τ : Term V), mu P s p r D a τ ≠ 0 → Good D a τ := by
    intro a
    induction a with
    | zero =>
      intro τ h
      simp only [mu] at h
      split_ifs at h with hv
      · obtain ⟨v, rfl⟩ := hv
        simp [Good]
      · exact absurd rfl h
    | succ a ih =>
      intro τ' h
      rw [mu] at h
      obtain ⟨τ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact step_good hd P s p r D a τ τ' (ih τ (left_ne_zero_of_mul h)) (right_ne_zero_of_mul h)
  exact key a τ h

end Release
end StageB
end ArwLongrange
