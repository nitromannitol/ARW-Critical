/-
`FirstReleaseSumPiece` (lines 307-313 of the text): the sum over the roots of the torus of the
bound at one root. The errors of the single roots are at least `s / 2` times `Z_vv`, and the costs
of releasing one more site are at most `C (eps^3 T + eps Z)`, so the signed error of the first
release absorbs them when `eps` is small.
-/
import LongRange.StageBReleaseFirst
import LongRange.StageBReleaseRoot

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-- The sum over the roots and the released sites of the costs, weighted by `P(v,i)^2`. -/
private lemma root_errSum {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]
    (P : V → V → ℝ) (ε c K L : ℝ) (hk : Kernel P ε c) (hε1 : ε ≤ 1) (hK : 0 ≤ K)
    (T : V → ℝ) (Y : V → V → V → ℝ) (Z : V → V → ℝ) (hT : ∀ i, 0 ≤ T i) (hZ : ∀ i x, 0 ≤ Z i x)
    (hY : ∀ v i, v ≠ i → ∀ x, Y i v x ≤ K * Z i x)
    (hL : ∀ j, ∑ x ∈ Finset.univ.erase j, P j x * Z j x ≤ L * Z j j) :
    ∑ v, ∑ i, P v i ^ 2 * ((P v i + ε ^ 2) * T i + Y i v v + Y i v i) ≤
      2 * c * ε ^ 3 * (∑ i, T i) + K * (L * ε + c * ε ^ 2) * ∑ i, Z i i := by
  have hε : 0 ≤ ε := (hk.nonneg 0 0).trans (hk.le 0 0)
  have hsq : ∀ i, ∑ x, P i x ^ 2 ≤ c * ε ^ 2 := fun i => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hk.sup i i)
    rw [sq, hk.symm x i]
  have hsq' : ∀ i, ∑ v, P v i ^ 2 ≤ c * ε ^ 2 := fun i =>
    le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => by rw [hk.symm v i])) (hsq i)
  have hc : 0 ≤ c * ε ^ 2 := (Finset.sum_nonneg fun x _ => sq_nonneg (P 0 x)).trans (hsq 0)
  have hterm : ∀ v i : V, P v i ^ 2 * ((P v i + ε ^ 2) * T i + Y i v v + Y i v i) ≤
      (P v i + ε ^ 2) * P v i ^ 2 * T i + K * (P i v ^ 2 * Z i v) + K * (P v i ^ 2 * Z i i) := by
    intro v i
    by_cases h : v = i
    · subst h
      simp [hk.diag]
    · have h1 := mul_le_mul_of_nonneg_left (add_le_add (hY v i h v) (hY v i h i))
        (sq_nonneg (P v i))
      rw [hk.symm i v]
      nlinarith [h1]
  have h1 : ∑ v, ∑ i, (P v i + ε ^ 2) * P v i ^ 2 * T i ≤ 2 * c * ε ^ 3 * ∑ i, T i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hT i)
    have h2 : ∑ v, (P v i + ε ^ 2) * P v i ^ 2 ≤ (ε + ε ^ 2) * (c * ε ^ 2) := by
      refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
        (add_le_add (hk.le v i) le_rfl) (sq_nonneg (P v i))) ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsq' i) (add_nonneg hε (sq_nonneg _))
    have h3 : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add (le_refl ε) h3) hc]
  have h2 : ∑ v, ∑ i, K * (P i v ^ 2 * Z i v) ≤ K * (L * ε) * ∑ i, Z i i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, mul_assoc K]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have h3 : ∑ x, P i x ^ 2 * Z i x ≤ ε * ∑ x ∈ Finset.univ.erase i, P i x * Z i x := by
      rw [← Finset.sum_erase (s := Finset.univ) (a := i) (f := fun x => P i x ^ 2 * Z i x)
        (by simp [hk.diag]), Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hk.le i x) (mul_nonneg (hk.nonneg i x) (hZ i x))
    refine h3.trans (le_trans (mul_le_mul_of_nonneg_left (hL i) hε) (le_of_eq ?_))
    ring
  have h3 : ∑ v, ∑ i, K * (P v i ^ 2 * Z i i) ≤ K * (c * ε ^ 2) * ∑ i, Z i i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc K]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsq' i) (hZ i i)) hK
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ => hterm v i).trans ?_
  simp only [Finset.sum_add_distrib]
  refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
  ring

theorem FirstReleaseSumPiece_holds : FirstReleaseSumPiece := by
  intro hroot hinterp hfirst hheld herr hlate hmodel hkernel hsup hbridge hmass htorus d hd lam
    hlam
  obtain ⟨c₁, hc₁, hk⟩ := hkernel hmass htorus d hd
  obtain ⟨c₂, α₂, _, hα₂, h3⟩ := hsup hmass htorus d hd
  set c := max c₁ c₂ with hcdef
  have hc : 1 ≤ c := hc₁.trans (le_max_left _ _)
  obtain ⟨C₁, hC₁, hR⟩ := hroot lam hlam 4 le_rfl c hc
  have hs : 0 < sOf lam := div_pos hlam (by linarith)
  set K : ℝ := (lam / (1 + lam))⁻¹ ^ (1 + (2 ^ (2 * 4) - 1)) with hKdef
  have hKpos : 0 < K := by
    have : 0 < lam / (1 + lam) := hs
    positivity
  set L : ℝ := 1 + 16 * (1 + lam) with hLdef
  have hLpos : 0 < L := by rw [hLdef]; linarith
  have hden : 0 < C₁ * K * (L + c) :=
    mul_pos (mul_pos hC₁ hKpos) (by linarith)
  set ε₀ : ℝ := min 1 (sOf lam / 2 / (C₁ * K * (L + c))) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min one_pos (div_pos (half_pos hs) hden)
  obtain ⟨α₁, hα₁, hα₁4, hk'⟩ := hk ε₀ hε₀
  obtain ⟨α₃, hα₃, herr'⟩ := herr d hd lam hlam (2 * 4)
  refine ⟨C₁ * (1 + 2 * c), min α₁ (min α₂ α₃), mul_pos hC₁ (by linarith),
    lt_min hα₁ (lt_min hα₂ hα₃), fun α hα => ?_⟩
  have hαa : α ≤ α₁ := hα.2.trans (min_le_left _ _)
  have hαb : α ≤ α₂ := hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαc : α ≤ α₃ := hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N₁, hN₁⟩ := hk' α ⟨hα.1, hαa⟩
  obtain ⟨N₂, hN₂⟩ := h3 α ⟨hα.1, hαb⟩
  obtain ⟨N₃, hN₃⟩ := herr' α ⟨hα.1, hαc⟩
  obtain ⟨N₄, hN₄⟩ := hlate d hd lam hlam (2 * 4) α ⟨hα.1, hαa.trans hα₁4⟩
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N _ hN hodd p hp r hr hlo hhi β _ => ?_⟩
  obtain ⟨hεle, hsum1, hK₁, hadm⟩ := hN₁ N
    ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) hodd
  have h3' := hN₂ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) hodd
  have herrN := hN₃ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) hodd p hp
  have hlateN := hN₄ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) hodd p hp
  set P : Torus d N → Torus d N → ℝ := fun x y => torusStep α (y - x) with hP
  set ε := torusEps d N α with hεdef
  have hε : 0 ≤ ε := (hK₁.nonneg 0 0).trans (hK₁.le 0 0)
  have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have hcc : c₁ ≤ c := le_max_left _ _
  have hker : Kernel P ε c :=
    ⟨hK₁.nonneg, hK₁.shift, hK₁.symm, hK₁.sum, hK₁.diag, hK₁.le,
      fun x y h => (hK₁.conv x y h).trans (mul_le_mul_of_nonneg_right hcc (hK₁.nonneg _ _)),
      fun x y => (hK₁.sup x y).trans (mul_le_mul_of_nonneg_right hcc (sq_nonneg _)),
      fun x y h => (hK₁.sq x y h).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcc (sq_nonneg _)) (hK₁.nonneg _ _))⟩
  have hsup3 : Sup3 P ε c := fun x y =>
    (h3' x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hε 3))
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hp1 : p < 1 := hp.2
  have hadm' := hadm p lam hp0 hp1 hlam
  have hnet : Net P p lam := ⟨hK₁.nonneg, hK₁.sum, hK₁.symm, hadm'⟩
  have habs : |r - sOf lam| ≤ 2 * ε := by
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨hex, hreach⟩ := hmodel hbridge d N lam α r p hlam hr.1 hr.2 hp0.le hp1 hsum1 β
  have hT : reachMean d N lam α r p β = ∑ v, reach (StepOne.chain P p lam) r β {v} :=
    Finset.sum_congr rfl fun v _ => (hreach {v}).symm
  have hQ : ∀ v, 0 ≤ reach (StepOne.chain P p lam) r β {v} := fun v => by
    have e : reach (StepOne.chain P p lam) r β {v} = reachProb d N lam α r p β {v} := hreach {v}
    rw [e]
    exact MeasureTheory.measureReal_nonneg
  -- the signed error of the first release
  have hErr : ∀ v, sOf lam / 2 * bigZ P p lam (2 * 4) r β v ∅ v ≤
      err P p lam r (2 * 4) β (∅, ∅, {v}) := by
    intro v
    rw [hfirst hinterp lam hlam (2 * 4) _ P p r β hnet hp0 hp1 hr v]
    unfold bigZ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (herrN v (initConf β a)).2.1 (patWeight_nonneg' hr a)
  have hZ : ∀ i x, 0 ≤ bigZ P p lam (2 * 4) r β i ∅ x := fun i x =>
    bigZ_nonneg hnet ⟨hp0.le, hp1.le⟩ hlam hr _ β i x
  have hHeld : ∀ v i : Torus d N, v ≠ i → ∀ x,
      bigZ P p lam (2 * 4) r β i {v} x ≤ K * bigZ P p lam (2 * 4) r β i ∅ x := by
    intro v i hvi x
    unfold bigZ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_left_comm K]
    refine mul_le_mul_of_nonneg_left ?_ (patWeight_nonneg' hr a)
    have h := hheld _ P p lam (2 * 4) i hK₁.nonneg hK₁.sum hp0 hp1 hlam hadm' {v}
      (by simpa using hvi.symm) x (initConf β a)
    rwa [Finset.card_singleton] at h
  have hLate : ∀ j, ∑ x ∈ Finset.univ.erase j, P j x * bigZ P p lam (2 * 4) r β j ∅ x ≤
      L * bigZ P p lam (2 * 4) r β j ∅ j := by
    intro j
    unfold bigZ
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := mul_le_mul_of_nonneg_left (hlateN j (initConf β a)) (patWeight_nonneg' hr a)
    rw [Finset.mul_sum, mul_left_comm] at h
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _)) h
  have hsum := root_errSum P ε c K L hker hε1 hKpos.le
    (fun i => reach (StepOne.chain P p lam) r β {i})
    (fun i v x => bigZ P p lam (2 * 4) r β i {v} x)
    (fun i x => bigZ P p lam (2 * 4) r β i ∅ x) hQ hZ hHeld hLate
  have hlead : ∀ v : Torus d N, lead (sOf lam) p r P v ∅ =
      aZero lam p r (torusStep (d := d) (N := N) α) := by
    intro v
    have h0 : ∑ i : Torus d N, (if (∅ : Finset (Torus d N)) = {i}
        then sOf lam * (1 - sOf lam) * p ^ 2 * P v i ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (Finset.singleton_ne_empty i).symm
    have h1 : ∑ i, P v i ^ 2 = ∑ x : Torus d N, torusStep α x ^ 2 :=
      Fintype.sum_equiv (Equiv.subRight v) _ _ fun i => rfl
    unfold lead aZero uOf
    rw [ite_eq_left rfl, h0, add_zero, h1]
  have hroots := Finset.sum_le_sum (s := Finset.univ) fun v (_ : v ∈ Finset.univ) =>
    hR _ P ε p r β hker hsup3 hnet hp hr habs hhi v
  simp only [hlead, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    at hroots
  have hErrSum := Finset.sum_le_sum (s := Finset.univ) fun v (_ : v ∈ Finset.univ) => hErr v
  rw [← Finset.mul_sum] at hErrSum
  -- the costs are absorbed
  have habsorb : C₁ * (K * (L * ε + c * ε ^ 2)) ≤ sOf lam / 2 := by
    have h1 : ε ^ 2 ≤ ε := by nlinarith
    have h2 : L * ε + c * ε ^ 2 ≤ (L + c) * ε₀ := by
      have h4 : c * ε ^ 2 ≤ c * ε := mul_le_mul_of_nonneg_left h1 (by linarith)
      have h5 : (L + c) * ε ≤ (L + c) * ε₀ := mul_le_mul_of_nonneg_left hεle (by linarith)
      linarith
    have h3 : ε₀ * (C₁ * K * (L + c)) ≤ sOf lam / 2 :=
      (le_div_iff₀ hden).1 (min_le_right _ _)
    have h6 := mul_le_mul_of_nonneg_left h2 (mul_pos hC₁ hKpos).le
    linear_combination h6 + h3
  have hZsum : 0 ≤ ∑ i, bigZ P p lam (2 * 4) r β i ∅ i := Finset.sum_nonneg fun i _ => hZ i i
  have h7 := mul_le_mul_of_nonneg_right habsorb hZsum
  have h8 := mul_le_mul_of_nonneg_left hsum hC₁.le
  have hex' : excess d N lam α r p β = ∑ v, bigD (StepOne.chain P p lam) r β ∅ ∅ {v} := hex
  rw [hT, hex']
  linear_combination hroots + hErrSum + h7 + h8

end Release
end StageB
end ArwLongrange
