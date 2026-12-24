/-
`eq:pair` and `eq:pairerr` for the first two releases, from the facts on the first and on the second
release. A coefficient through `v` and `w` is nonzero only at `{v, w}`, where it is the sum of the
two orders of release; in each order the term `C = {w}` gives `b_* P^3`.

Text: lines 190-198 and 235.
-/
import LongRange.StageBReleasePair

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-- The constant of `Kernel` and of `Sup3` may be increased. -/
private lemma kernel_mono {V : Type} [Fintype V] [AddCommGroup V] {P : V → V → ℝ} {ε c c' : ℝ}
    (h : Kernel P ε c) (hc : c ≤ c') : Kernel P ε c' ∧ (Sup3 P ε c → Sup3 P ε c') := by
  have hε : 0 ≤ ε := (h.nonneg 0 0).trans (h.le 0 0)
  refine ⟨⟨h.nonneg, h.shift, h.symm, h.sum, h.diag, h.le, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x y hxy => (h.conv x y hxy).trans (mul_le_mul_of_nonneg_right hc (h.nonneg x y))
  · exact fun x y => (h.sup x y).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  · exact fun x y hxy => (h.sq x y hxy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (h.nonneg x y))
  · exact fun h3 x y => (h3 x y).trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hε _))

/-- The leading coefficient at a set through `w` is that of `{w}`. -/
private lemma lead_pair {V : Type} [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p r : ℝ)
    (v w : V) : lead s p r P v {w} = s * (1 - s) * p ^ 2 * P v w ^ 2 ∧
      ∀ C : Finset V, w ∈ C → C ≠ {w} → lead s p r P v C = 0 := by
  constructor
  · simp [lead, Finset.singleton_inj]
  · intro C hw hC
    have h0 : C ≠ ∅ := Finset.ne_empty_of_mem hw
    have h1 : ∀ i : V, C ≠ {i} := by
      intro i hi
      rw [hi, Finset.mem_singleton] at hw
      exact hC (hw ▸ hi)
    simp [lead, h0, h1]

/-- A sum which is close to one term. -/
private lemma pair_sum {ι : Type} [DecidableEq ι] (I : Finset ι) (c₀ : ι) (h₀ : c₀ ∈ I)
    (μ φ n : ι → ℝ) (m ld A B₁ B₂ : ℝ) (hB₂ : 0 ≤ B₂)
    (hμ : |μ c₀ - m| + ∑ i ∈ I.erase c₀, |μ i| ≤ A) (h₁ : |φ c₀ - ld| ≤ B₁)
    (h₂ : ∀ i ∈ I.erase c₀, |φ i| ≤ B₂) (hn₀ : n c₀ = 1) (hn : ∀ i ∈ I, 1 ≤ n i) :
    |∑ i ∈ I, (n i)⁻¹ * μ i * φ i - m * ld| ≤ |m| * B₁ + A * (|ld| + B₁ + B₂) := by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans h₁
  have hrest : |∑ i ∈ I.erase c₀, (n i)⁻¹ * μ i * φ i| ≤ (∑ i ∈ I.erase c₀, |μ i|) * B₂ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hni := hn i (Finset.mem_of_mem_erase hi)
    have h1 : |(n i)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (inv_nonneg.2 (zero_le_one.trans hni))]
      exact inv_le_one_of_one_le₀ hni
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) h1) (h₂ i hi) (abs_nonneg _)
      (abs_nonneg _)
  have hφ : |φ c₀| ≤ |ld| + B₁ := by
    have := abs_add_le (φ c₀ - ld) ld
    rw [sub_add_cancel] at this
    linarith
  have key : ∑ i ∈ I, (n i)⁻¹ * μ i * φ i - m * ld =
      (μ c₀ - m) * φ c₀ + m * (φ c₀ - ld) + ∑ i ∈ I.erase c₀, (n i)⁻¹ * μ i * φ i := by
    rw [← Finset.add_sum_erase I _ h₀, hn₀]
    ring
  have h3 : |(μ c₀ - m) * φ c₀| ≤ |μ c₀ - m| * (|ld| + B₁ + B₂) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h4 : |m * (φ c₀ - ld)| ≤ |m| * B₁ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
  have h5 : (∑ i ∈ I.erase c₀, |μ i|) * B₂ ≤ (∑ i ∈ I.erase c₀, |μ i|) * (|ld| + B₁ + B₂) :=
    mul_le_mul_of_nonneg_left (by have := abs_nonneg ld; linarith)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h6 := mul_le_mul_of_nonneg_right hμ
    (show 0 ≤ |ld| + B₁ + B₂ by have := abs_nonneg ld; linarith)
  rw [key]
  refine (abs_add_three _ _ _).trans ?_
  rw [add_mul] at h6
  linarith

/-- In one order of release `pairT` is `b_* P^3`. -/
private lemma pairT_bound (h2 : FactTwo) (h3 : FactThree) (h4 : FactFour) (lam : ℝ) (hlam : 0 < lam)
    (q : ℕ) (hq : 4 ≤ q) (c : ℝ) (hc : 1 ≤ c) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
    Kernel P ε c → Sup3 P ε c → ε ≤ 1 → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    |r - sOf lam| ≤ C₀ * ε ^ 2 → |r - sOf lam| ≤ 2 * ε → ∀ v w : V, v ≠ w →
      |pairT P (sOf lam) p r (2 * q) v w - bStar lam p r * P v w ^ 3|
        ≤ K * ε ^ 2 * P v w * (P v w + ε ^ 2) := by
  obtain ⟨c2, hc2, H2⟩ := h2 lam hlam q hq c hc
  obtain ⟨c3, hc3, H3⟩ := h3 lam hlam q hq c hc
  obtain ⟨c4, hc4, H4⟩ := h4 lam hlam q hq c hc
  set M := max 1 (C₀ + c3 + c4) with hM
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hMc : C₀ + c3 + c4 ≤ M := le_max_right _ _
  refine ⟨C₀ + c3 + c2 * M, by have := mul_pos hc2 (zero_lt_one.trans_le hM1); linarith, ?_⟩
  intro V _ _ _ P ε p r hK h3' hε1 hp hr hr2 hr1 v w hvw
  have hs0 : 0 < sOf lam := div_pos hlam (by linarith)
  have hs1 : sOf lam < 1 := by
    rw [sOf, div_lt_one (by linarith)]; linarith
  set s := sOf lam with hs
  set t := P v w with ht
  have ht0 : 0 ≤ t := hK.nonneg v w
  have hε : 0 ≤ ε := ht0.trans (hK.le v w)
  have ht1 : t ≤ 1 := (hK.le v w).trans hε1
  set I := Finset.univ.filter (fun C : Finset V => w ∈ C ∧ v ∉ C) with hI
  have h₀ : ({w} : Finset V) ∈ I := by simp [hI, hvw]
  set μ : Finset V → ℝ := fun C => mu P s p r (2 * q) 1 ({v}, {v}, C) with hμdef
  set m := s * (1 - s) * p ^ 2 * t ^ 2 with hm
  set ld := r * (1 - s) * p * t with hld
  have hlp := lead_pair P s p r v w
  have hA : |μ {w} - m| + ∑ C ∈ I.erase {w}, |μ C| ≤ c2 * ε ^ 2 * t := by
    refine le_trans ?_ (H2 V P ε p r hK h3' hp hr hr1 v w hvw)
    set J := Finset.univ.filter (fun B : Finset V => w ∈ B) with hJ
    have hw : ({w} : Finset V) ∈ J := by simp [hJ]
    rw [← Finset.add_sum_erase J _ hw, hlp.1]
    refine add_le_add le_rfl ?_
    have hsub : I.erase {w} ⊆ J.erase {w} := by
      refine Finset.erase_subset_erase _ fun C hC => ?_
      simp only [hI, hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      exact hC.1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun C hC => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _)
    have hC' := Finset.mem_erase.1 (hsub hC)
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hC'
    rw [hlp.2 C hC'.2 hC'.1, sub_zero]
  have hφ0 : |val2 P s p r (2 * q) v w {w} - ld| ≤ (C₀ + c3) * ε ^ 2 := by
    have h := H3 V P ε p r hK hp hr v w hvw
    have h' : |s - r| ≤ C₀ * ε ^ 2 := by rwa [abs_sub_comm]
    have e : val2 P s p r (2 * q) v w {w} - ld =
        (val2 P s p r (2 * q) v w {w} - (s - r) - r * (1 - s) * p * t) + (s - r) := by
      rw [hld]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hφ1 : ∀ C ∈ I.erase {w}, |val2 P s p r (2 * q) v w C| ≤ c4 * ε ^ 2 := by
    intro C hC
    obtain ⟨hne, hC⟩ := Finset.mem_erase.1 hC
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    refine H4 V P ε p r hK hp hr hr1 v w C hvw hC.1 hC.2 ?_
    by_contra hlt
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1
      (le_antisymm (by omega) (Finset.card_pos.2 ⟨w, hC.1⟩) : C.card = 1)
    have : w = a := by simpa [ha] using hC.1
    exact hne (this ▸ ha)
  have hsum := pair_sum I {w} h₀ μ (fun C => val2 P s p r (2 * q) v w C) (fun C => (C.card : ℝ)) m ld
    (c2 * ε ^ 2 * t) ((C₀ + c3) * ε ^ 2) (c4 * ε ^ 2) (mul_nonneg hc4.le (sq_nonneg _)) hA hφ0 hφ1
    (by simp) (fun C hC => by
      simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      exact_mod_cast Finset.card_pos.2 ⟨w, hC.1⟩)
  have hb : bStar lam p r * t ^ 3 = m * ld := by
    rw [hm, hld, bStar, uOf, ← hs]; ring
  have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp.1 hp.2
  have hsu : s * (1 - s) ≤ 1 := (mul_le_of_le_one_left (by linarith)
        hs1.le).trans (by linarith)
  have hsu0 : 0 ≤ s * (1 - s) := mul_nonneg hs0.le (by linarith)
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg hsu0 (sq_nonneg _)) (sq_nonneg _)
  have hm1 : |m| ≤ t ^ 2 := by
    rw [abs_of_nonneg hm0]
    exact mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left (sq_nonneg _)
        hsu).trans hp2)
  have hld0 : 0 ≤ ld :=
    mul_nonneg (mul_nonneg (mul_nonneg hr.1 (by linarith)) hp.1) ht0
  have hld1 : |ld| ≤ t := by
    rw [abs_of_nonneg hld0]
    exact mul_le_of_le_one_left ht0
      ((mul_le_of_le_one_left hp.1
        ((mul_le_of_le_one_left (by linarith)
        hr.2).trans (by linarith))).trans hp.2)
  have hlin : |ld| + (C₀ + c3) * ε ^ 2 + c4 * ε ^ 2 ≤ M * (t + ε ^ 2) := by
    have h7 := mul_le_mul_of_nonneg_right hMc (sq_nonneg ε)
    have h8 := le_mul_of_one_le_left ht0 hM1
    linarith
  have h9 := mul_le_mul_of_nonneg_right hm1
    (show 0 ≤ (C₀ + c3) * ε ^ 2 from mul_nonneg (by linarith) (sq_nonneg _))
  have h10 := mul_le_mul_of_nonneg_left hlin
    (show 0 ≤ c2 * ε ^ 2 * t from mul_nonneg (mul_nonneg hc2.le (sq_nonneg _)) ht0)
  have h11 : 0 ≤ (C₀ + c3) * ε ^ 2 * t * ε ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) ht0) (sq_nonneg _)
  rw [hb]
  refine le_trans hsum ?_
  nlinarith [h9, h10, h11]

/-- The sum over the sets through `v` and `w` is the one term `{v, w}`. -/
private lemma pair_coef_sum (h1 : LevelOnePiece) (h2 : LevelTwoPiece) (V : Type) [Fintype V]
    [DecidableEq V] (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (v w : V) (hvw : v ≠ w) (b : ℝ) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset V => v ∈ A ∧ w ∈ A),
      |coef 3 P s p r D A - (if A = {v, w} then b else 0)|
        = |pairT P s p r D v w + pairT P s p r D w v - b| := by
  obtain ⟨hmu, hcoef⟩ := h2 h1 V P s p r D v w hvw
  rw [Finset.sum_eq_single ({v, w} : Finset V)]
  · rw [hcoef {v, w} (by simp) (by simp), ite_eq_left rfl, ite_eq_left rfl, hmu]
  · intro A hA hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rw [hcoef A hA.1 hA.2, ite_eq_right hne, ite_eq_right hne, sub_zero, abs_zero]
  · exact fun h => absurd (by simp) h

theorem PairAsmPiece_holds : PairAsmPiece := by
  intro h2 h3 h4 h1 hL hker hsup hwm hwt d hd lam hlam q hq C₀ hC₀
  obtain ⟨c1, hc1, HK⟩ := hker hwm hwt d hd
  obtain ⟨c2, α2, -, hα2, HS⟩ := hsup hwm hwt d hd
  set c := max c1 c2 with hc
  obtain ⟨K, hK0, HT⟩ := pairT_bound h2 h3 h4 lam hlam q hq c (hc1.trans (le_max_left _ _)) C₀ hC₀
  obtain ⟨α1, hα1, -, HK'⟩ := HK (min 1 (2 / C₀)) (lt_min one_pos (div_pos two_pos hC₀))
  refine ⟨2 * K, min α1 α2, mul_pos two_pos hK0, lt_min hα1 hα2, fun α hα => ?_⟩
  obtain ⟨N1, H1⟩ := HK' α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  obtain ⟨N2, H2⟩ := HS α ⟨hα.1, hα.2.trans (min_le_right _ _)⟩
  refine ⟨max N1 N2, fun N _ hN hodd p hp r hr hrs v w hvw => ?_⟩
  obtain ⟨hε, -, hker', -⟩ := H1 N ((le_max_left _ _).trans hN) hodd
  have hsup' := H2 N ((le_max_right _ _).trans hN) hodd
  have hK1 := (kernel_mono hker' (le_max_left c1 c2)).1
  set P : Torus d N → Torus d N → ℝ := fun x y => torusStep α (y - x) with hP
  set ε := torusEps d N α with hεdef
  have hε0 : 0 ≤ ε := (hker'.nonneg 0 0).trans (hker'.le 0 0)
  have hε1 : ε ≤ 1 := hε.trans (min_le_left _ _)
  have hS1 : Sup3 P ε c := fun x y =>
    (hsup' x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hε0 _))
  have hr1 : |r - sOf lam| ≤ 2 * ε := by
    have h5 : C₀ * ε ≤ 2 := by
      have := (le_div_iff₀ hC₀).1 (hε.trans (min_le_right _ _))
      rwa [mul_comm]
    refine hrs.trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h5 hε0
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hp.1, hp.2.le⟩
  have hvw1 : P v w = torusStep α (v - w) := by
    rw [hK1.symm v w]
  have hwv1 : P w v = torusStep α (v - w) := rfl
  have A1 := HT (Torus d N) P ε p r hK1 hS1 hε1 hp' hr hrs hr1 v w hvw
  have A2 := HT (Torus d N) P ε p r hK1 hS1 hε1 hp' hr hrs hr1 w v hvw.symm
  rw [hvw1] at A1
  rw [hwv1] at A2
  rw [pair_coef_sum h1 hL (Torus d N) P (sOf lam) p r (2 * q) v w hvw]
  have e : pairT P (sOf lam) p r (2 * q) v w + pairT P (sOf lam) p r (2 * q) w v
        - 2 * bStar lam p r * torusStep α (v - w) ^ 3 =
      (pairT P (sOf lam) p r (2 * q) v w - bStar lam p r * torusStep α (v - w) ^ 3) +
        (pairT P (sOf lam) p r (2 * q) w v - bStar lam p r * torusStep α (v - w) ^ 3) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add A1 A2).trans (le_of_eq ?_))
  ring

end Release
end StageB
end ArwLongrange
