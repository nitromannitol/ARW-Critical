import LongRange.StageBReleaseWalk

/-!
# The positions of the release tree sit at a given site with small probability

One address walks at least one step from the root site.  Two different addresses share some steps
and at least one of them walks on alone.
-/

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-- Two walks which split after `m` steps: each of the two ends costs a factor `ε`. -/
private lemma sum_split_le {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]
    {P : V → V → ℝ} {ε c : ℝ} (hK : Kernel P ε c) (hB : WalkBasic) (hA : WalkAtom)
    (m a b : ℕ) (hab : 1 ≤ a + b) (ha : 1 ≤ m + a) (hb : 1 ≤ m + b) (v x y : V) :
    ∑ z, walkPow P m v z * walkPow P a z x * walkPow P b z y ≤ ε ^ 2 := by
  obtain ⟨h0, -, -, hcomp, -⟩ := hB V P ε c hK
  have hε : 0 ≤ ε := by
    have := hK.le v v
    rwa [hK.diag] at this
  have key : ∀ a b : ℕ, 1 ≤ a → 1 ≤ m + b → ∀ x y : V,
      ∑ z, walkPow P m v z * walkPow P a z x * walkPow P b z y ≤ ε ^ 2 := by
    intro a b ha hb x y
    calc ∑ z, walkPow P m v z * walkPow P a z x * walkPow P b z y
        ≤ ∑ z, ε * (walkPow P m v z * walkPow P b z y) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [mul_right_comm, mul_comm ε]
          exact mul_le_mul_of_nonneg_left (hA V P ε c hK a ha z x)
            (mul_nonneg (h0 _ _ _) (h0 _ _ _))
      _ = ε * walkPow P (m + b) v y := by rw [← Finset.mul_sum, hcomp]
      _ ≤ ε ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hA V P ε c hK _ hb v y) hε
  rcases Nat.eq_zero_or_pos a with h | h
  · have := key b a (by omega) ha y x
    calc ∑ z, walkPow P m v z * walkPow P a z x * walkPow P b z y
        = ∑ z, walkPow P m v z * walkPow P b z y * walkPow P a z x :=
          Finset.sum_congr rfl fun z _ => mul_right_comm _ _ _
      _ ≤ ε ^ 2 := this
  · exact key a b h hb x y

/-- **The probabilities of the positions**, from the facts on the powers of the step law and the
law of the positions. -/
theorem SiteAsmPiece_holds : SiteAsmPiece := by
  intro hW hL q hq c hc
  obtain ⟨-, h1, h2, -⟩ := hL hW
  obtain ⟨hB, hA, hS2, -, hO, -⟩ := hW
  have h1c : (1 : ℝ) ≤ 1 + c := by linarith
  have hC1 : (1 : ℝ) ≤ (1 + c) ^ (2 * q) := one_le_pow₀ h1c
  refine ⟨(1 + c) ^ (2 * q), by linarith, fun V _ _ _ P ε hK j => ?_⟩
  have hε : 0 ≤ ε := by
    have := hK.le j j
    rwa [hK.diag] at this
  have hcC : c ≤ (1 + c) ^ (2 * q) :=
    le_trans (by linarith) (le_self_pow₀ h1c (by omega))
  have hsize : ∀ k ∈ Finset.Ico 1 (2 ^ (2 * q)), 1 ≤ Nat.size k ∧ Nat.size k ≤ 2 * q := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact ⟨Nat.size_pos.2 (by omega), Nat.size_le.2 hk.2⟩
  have hsq : ε ^ 2 ≤ (1 + c) ^ (2 * q) * ε ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hC1
  refine ⟨fun k hk a => ?_, fun k hk a => ?_, fun k hk l hl hkl a b => ?_⟩
  · obtain ⟨hs1, hs2⟩ := hsize k hk
    rw [h1 V P ε c hK (2 * q) j k (Finset.mem_Ico.1 hk).2 a]
    refine ⟨(hA V P ε c hK _ hs1 j a).trans (le_mul_of_one_le_left hε hC1), fun haj => ?_⟩
    exact (hO V P ε c hK hc _ j a haj.symm).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1c hs2) (hK.nonneg _ _))
  · rw [Finset.mem_Ico] at hk
    have hs : 2 ≤ Nat.size k := Nat.lt_size.2 (by simpa using hk.1)
    rw [h1 V P ε c hK (2 * q) j k hk.2 a]
    exact (hS2 V P ε c hK _ hs j a).trans (mul_le_mul_of_nonneg_right hcC (sq_nonneg _))
  · obtain ⟨m, a', b', hm1, hm2, hab, hlaw⟩ :=
      h2 V P ε c hK (2 * q) j k l (Finset.mem_Ico.1 hk).2 (Finset.mem_Ico.1 hl).2 hkl
    rw [hlaw a b]
    have hk1 := (hsize k hk).1
    have hl1 := (hsize l hl).1
    exact (sum_split_le hK hB hA m a' b' hab (by omega) (by omega) j a b).trans hsq

end Release
end StageB
end ArwLongrange

#print axioms ArwLongrange.StageB.Release.SiteAsmPiece_holds
