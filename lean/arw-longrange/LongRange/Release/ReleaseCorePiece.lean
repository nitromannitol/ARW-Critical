/-
The first instruction at the held particle and the truncated release (lines 213 and 215): at a
configuration with a particle held at `j`, the exact mean differs from the truncated release by at
most what a pending jump can still change.
-/
import LongRange.Release.ReleaseCoreLemmas
import LongRange.StepOne.StabUniqueAt
import LongRange.StepOne.StabMonoAt
import LongRange.StepOne.ValMono

open ArwMonotonicity ArwLongrange.StepOne

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ} {p lam : ℝ}

/-- The mean after one pending jump, with the flags expanded, as releases with killed
deliveries. -/
lemma core_jump (hLink : HeldLinkPiece) (hMean : HeldMeanPiece) (h : HeldChain P p lam)
    (r : ℝ) (S F C : Finset V) (hFS : F ⊆ S) (hSC : Disjoint S C) (ζ : Conf V)
    (hζ : StableAt (two S) Finset.univ ζ) (D n : ℕ) (q : List (V × ℕ)) :
    landing P (stabAt (chain P p lam) (two S) Finset.univ (obs r F C)) q ζ =
      ∑ E ∈ F.powerset, ((-1 : ℝ) ^ E.card *
        ∏ i ∈ E, if actives (ζ i) = 1 then (0 : ℝ) else 1) *
        val P (sOf lam) p D (wKill (sOf lam) S E)
          (fun a q => landing P (stabAt (chain P p lam) (two S) Finset.univ (obsE r E C)) q
            (ofPattern a)) n (bitsHeld S ζ) q := by
  have hN : Admissible (chain P p lam) := h.2.2.2.2.2
  have hstab : stabAt (chain P p lam) (two S) Finset.univ (obs r F C) =
      fun η => ∑ E ∈ F.powerset, (-1 : ℝ) ^ E.card *
        stabAt (chain P p lam) (two S) Finset.univ (obsE r E C) η := by
    rw [stabAt_congr_stable StabSpecAt_holds StabUniqueAt_holds hN (two_pos S)
      (fun η hη => core_expand r S F C hFS η hη)]
    funext η
    rw [stabAt_sum StabSpecAt_holds StabUniqueAt_holds hN (two_pos S)]
    exact Finset.sum_congr rfl fun E _ =>
      stabAt_smul StabSpecAt_holds StabUniqueAt_holds hN (two_pos S) _ _ η
  rw [hstab, landing_sum]
  refine Finset.sum_congr rfl fun E hE => ?_
  have hES : E ⊆ S := (Finset.mem_powerset.1 hE).trans hFS
  have hz := (hMean V (chain P p lam) hN).1 r S E C hES
  have hs := (hMean V (chain P p lam) hN).2.1 r S E C hES hSC
  have hl := hLink V P p lam h S E
    (stabAt (chain P p lam) (two S) Finset.univ (obsE r E C))
  by_cases hocc : ∀ i ∈ E, actives (ζ i) = 0
  · have hprod : (∏ i ∈ E, if actives (ζ i) = 1 then (0 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hocc i hi]
    have hharm : HarmonicAt (chain P p lam) (two S) Finset.univ
        (stabAt (chain P p lam) (two S) Finset.univ (obsE r E C)) :=
      (StabSpecAt_holds V (chain P p lam) hN (two S) (two_pos S) Finset.univ (obsE r E C)).1
    rw [hprod, mul_one, core_same S E _ ((hl.1 q).2 hs) ζ hζ hocc,
      hl.2 hharm hz hs D n (bitsHeld S ζ) q]
  · push Not at hocc
    obtain ⟨i, hi, hne⟩ := hocc
    have h2 : actives (ζ i) < 2 := by
      simpa [two, hES hi] using hζ i (Finset.mem_univ i)
    have h1 : actives (ζ i) = 1 := by omega
    have hprod : (∏ i ∈ E, if actives (ζ i) = 1 then (0 : ℝ) else 1) = 0 :=
      Finset.prod_eq_zero hi (by simp [h1])
    rw [hprod, (hl.1 q).1 hz ζ i hi (Nat.pos_of_ne_zero hne)]
    ring

/-- The probability that a pending jump reaches a site, run to any length, is not negative. -/
lemma core_val_nonneg (h : HeldChain P p lam) (S : Finset V) (x : V) (D n : ℕ) (a : V → Bool)
    (q : List (V × ℕ)) :
    0 ≤ val P (sOf lam) p D (wHeld (sOf lam) S) (gAt (chain P p lam) (two S) P x) n a q := by
  obtain ⟨h0, -, hp, hp1, hlam, hN⟩ := h
  have hs0 : 0 ≤ sOf lam := div_nonneg hlam.le (by linarith)
  have hs1 : sOf lam ≤ 1 := by
    unfold sOf; rw [div_le_one (by linarith)]; linarith
  have hw : ∀ y b, 0 ≤ wHeld (sOf lam) S y b := fun y b => by
    unfold wHeld
    split
    · split
      · exact inv_nonneg.2 hs0
      · exact le_rfl
    · exact zero_le_one
  have hv : ∀ η, 0 ≤ visAt (chain P p lam) (two S) x η := fun η => by
    have := StabMonoAt_holds V _ hN _ (two_pos S) (Finset.univ.erase x) (fun _ => 0)
      (fun ζ => if 0 < actives (ζ x) then (1 : ℝ) else 0) (fun ζ => by split <;> norm_num) η
    rwa [stabAt_zero StabSpecAt_holds StabUniqueAt_holds hN (two_pos S)] at this
  have hg : ∀ a q, 0 ≤ gAt (chain P p lam) (two S) P x a q := fun a q => by
    have hle := landing_mono h0 (H := fun _ => 0) hv q (ofPattern a)
    have hz : ∀ (q : List (V × ℕ)) (η : Conf V), landing P (fun _ => (0 : ℝ)) q η = 0 := by
      intro q
      induction q with
      | nil => intro η; rfl
      | cons e q ih => intro η; simp only [landing, ih, mul_zero, Finset.sum_const_zero]
    rwa [hz] at hle
  exact (ValMono_holds V P (sOf lam) p D h0 hs0 hs1 hp.le hp1.le _ _ _ _
    (fun y b => ⟨hw y b, le_rfl⟩) (fun a q => ⟨hg a q, le_rfl⟩) n a q).1

theorem ReleaseCorePiece_holds : ReleaseCorePiece := by
  intro hLink hMean hErr V _ _ P p lam h r hr0 hr1 S F C j hj hFS hSC ζ hζ h1 D
  have hp : 0 < p := h.2.2.1
  have hlam : 0 < lam := h.2.2.2.2.1
  have hs1 : sOf lam ≤ 1 := by
    unfold sOf; rw [div_le_one (by linarith)]; linarith
  have hu : 0 ≤ (1 - sOf lam) * p := mul_nonneg (by linarith) hp.le
  set c : Finset V → ℝ := fun E => (-1 : ℝ) ^ E.card *
    ∏ i ∈ E, if actives (ζ i) = 1 then (0 : ℝ) else 1 with hc
  have hflag : ∀ o : Option ℕ, ∀ E ∈ F.powerset, ((-1 : ℝ) ^ E.card *
      ∏ i ∈ E, if actives (Function.update ζ j o i) = 1 then (0 : ℝ) else 1) = c E := by
    intro o E hE
    refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
    have hij : i ≠ j := fun hij => hj (hij ▸ hFS (Finset.mem_powerset.1 hE hi))
    rw [Function.update_of_ne hij]
  have hbit : ∀ (o : Option ℕ) (t : Bool), actives o = 0 → o.isNone = t →
      bitsHeld S (Function.update ζ j o) = Function.update (bitsHeld S ζ) j t := by
    intro o t ho ht
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp [bitsHeld, hj, ht]
    · simp [bitsHeld, Function.update_of_ne hi]
  have hobs : ∀ (o : Option ℕ) (t : Bool), actives o = 0 → o.isNone = t →
      obs r F C (Function.update ζ j o) =
        (∑ E ∈ F.powerset, c E) * bitsProd r C (Function.update (bitsHeld S ζ) j t) := by
    intro o t ho ht
    rw [core_flags r S F C hSC, hbit o t ho ht, Finset.sum_congr rfl (hflag o)]
  have hland := core_jump hLink hMean h r S F C hFS hSC (Function.update ζ j (some 0))
    (core_stable S j ζ hζ (some 0) rfl) D (2 ^ D - 1) [(j, 1)]
  rw [hbit (some 0) false rfl rfl] at hland
  rw [Finset.sum_congr rfl (fun E hE => by rw [hflag (some 0) E hE])] at hland
  set a := Function.update (bitsHeld S ζ) j false with ha
  set X : Finset V → ℝ := fun E => val P (sOf lam) p D (wKill (sOf lam) S E)
    (fun a q => landing P (stabAt (chain P p lam) (two S) Finset.univ (obsE r E C)) q
      (ofPattern a)) (2 ^ D - 1) a [(j, 1)] with hX
  set Y : Finset V → ℝ := fun E => val P (sOf lam) p D (wKill (sOf lam) S E)
    (fun b _ => bitsProd r C b) (2 ^ D - 1) a [(j, 1)] with hY
  set B : V → ℝ := fun x => val P (sOf lam) p D (wHeld (sOf lam) S)
    (gAt (chain P p lam) (two S) P x) (2 ^ D - 1) a [(j, 1)] with hB
  have hrel : relSum P (sOf lam) p D S F j (bitsProd r C) ζ =
      ∑ E ∈ F.powerset, c E * (sOf lam * bitsProd r C (Function.update (bitsHeld S ζ) j true) +
        (1 - sOf lam) * (1 - p) * bitsProd r C a + (1 - sOf lam) * p * Y E) := by
    unfold relSum
    refine Finset.sum_congr rfl fun E _ => ?_
    unfold relTrunc
    rw [hY, ha]
  have hdiff : stabAt (chain P p lam) (two S) Finset.univ (obs r F C) ζ -
      relSum P (sOf lam) p D S F j (bitsProd r C) ζ =
      (1 - sOf lam) * p * ∑ E ∈ F.powerset, c E * (X E - Y E) := by
    rw [core_first h r S F C j hj ζ hζ h1, hobs none true rfl rfl, hobs (some 0) false rfl rfl,
      hland, hrel]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun E _ => by simp only [hX]; ring
  have hterm : ∀ E ∈ F.powerset, |c E * (X E - Y E)| ≤ 2 * ∑ x ∈ F ∪ C, B x := by
    intro E hE
    have hEF := Finset.mem_powerset.1 hE
    have hcE : |c E| ≤ 1 := by
      simp only [hc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by split <;> norm_num
    have herr : |X E - Y E| ≤ 2 * ∑ x ∈ E ∪ C, B x :=
      hErr V P p lam h r hr0 hr1 S E C (hEF.trans hFS) hSC D (2 ^ D - 1) a [(j, 1)]
    have hmono : ∑ x ∈ E ∪ C, B x ≤ ∑ x ∈ F ∪ C, B x :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.union_subset_union hEF (Finset.Subset.refl C))
        fun x _ _ => core_val_nonneg h S x D _ _ _
    rw [abs_mul]
    calc |c E| * |X E - Y E| ≤ 1 * |X E - Y E| :=
          mul_le_mul_of_nonneg_right hcE (abs_nonneg _)
      _ ≤ 2 * ∑ x ∈ F ∪ C, B x := by rw [one_mul]; linarith
  rw [hdiff, abs_mul, abs_of_nonneg hu]
  calc (1 - sOf lam) * p * |∑ E ∈ F.powerset, c E * (X E - Y E)|
      ≤ (1 - sOf lam) * p * ∑ E ∈ F.powerset, 2 * ∑ x ∈ F ∪ C, B x :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) hu
    _ = 2 ^ (F.card + 1) * ∑ x ∈ F ∪ C, (1 - sOf lam) * p * B x := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, ← Finset.mul_sum]
        push_cast
        ring

end Release
end StageB
end ArwLongrange
