import Threshold.Pieces

/-!
Random self-avoiding paths of every length with small mean overlap: the choice of the constants,
and the sum over the directions of the steps which end the segments.
-/

open ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace Paths

variable {b k ℓ : ℕ}

/-- The mean over the paths of a function of the directions. -/
lemma sum_paths (hk : 1 ≤ k) (hmass : ∑ s : Seg b k ℓ, segWeight b k ℓ s = 1) (M : ℕ)
    (f : (Fin M → Fin k) → ℝ) :
    ∑ x : Fin M → Seg b k ℓ, pathProb x * f (fun i => (x i).2)
      = (∑ σ, f σ) / (k : ℝ) ^ M := by
  classical
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let W : (Σ n : (Finset.Ico ℓ (2 * ℓ) : Finset ℕ), (Fin n.1 → Fin b × Bool)) → ℝ := fun s =>
    (if GoodSeg s.2 then 1 else 0) / (2 * b) ^ (s.1.1) / (ℓ * goodMass b ℓ)
  have hW : ∀ s j, segWeight b k ℓ (s, j) = W s / k := fun s j => rfl
  have hW1 : ∑ s, W s = 1 := by
    rw [← hmass, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [← (Equiv.arrowProdEquivProdArrow (Fin M) (fun _ => _) fun _ => Fin k).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, pathProb, hW,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun (_ : Fin M) s => W s)]
  simp [hW1]

/-- The number of agreements is the number of times at which the two walks of the directions are
at the same point. -/
lemma agreeCount_ofFn {M : ℕ} (x : Fin M → Seg b k ℓ) (τ : Fin M → Fin k) (e : Fin k → ℤ) :
    agreeCount (List.ofFn fun i => (x i, τ i)) e
      = ((Finset.range M).filter fun n => ∀ i : Fin k,
          e i + ((Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ τ j = i).card : ℤ)
            = (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ (x j).2 = i).card).card := by
  classical
  induction M generalizing e with
  | zero => simp [agreeCount]
  | succ M ih =>
    have key : ∀ (σ : Fin (M + 1) → Fin k) (n : ℕ) (i : Fin k),
        (Finset.univ.filter fun j : Fin (M + 1) => (j : ℕ) < n + 1 ∧ σ j = i).card
          = (if σ 0 = i then 1 else 0)
            + (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ σ j.succ = i).card := by
      intro σ n i
      rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
      simp
    rw [List.ofFn_succ, agreeCount, ih, Finset.card_filter, Finset.card_filter,
      Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      refine if_congr (forall_congr' fun i => ?_) rfl rfl
      rw [key τ, key fun j => (x j).2]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, eq_comm (a := i)]
      push_cast
      omega
    · refine if_congr ?_ rfl rfl
      simp [funext_iff]

end Paths

open Paths in
theorem PathsStep_holds : PathsStep := by
  intro hBuild hOver hValue hHeat hShort hSeg hOr lam hlam
  classical
  obtain ⟨ε, C0, hε, hε4, hC0, b₀, hS⟩ := hShort hHeat
  obtain ⟨C1, hC1, hSeg'⟩ := hSeg ε C0 hε hε4 hC0
  obtain ⟨k, hk, B, hB⟩ := hOr (max 1 (4 * C1)) (le_max_left _ _)
  set K : ℝ := 16 * C0 + 8 * k + 2 with hKdef
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hK : 0 < K := by positivity
  refine ⟨K, 2 * max B 1, hK, by positivity, k + max b₀ (max k (⌈1 / ε⌉₊ + 1)), ?_⟩
  intro d hd δ hδK hδu M
  obtain ⟨b, rfl⟩ : ∃ b, d = b + k := ⟨d - k, by omega⟩
  have hb₀ : b₀ ≤ b := by omega
  have hkb : k ≤ b := by omega
  have hb : 1 ≤ b := by omega
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hkbR : (k : ℝ) ≤ b := by exact_mod_cast hkb
  have hεb : 1 ≤ ε * b := by
    have h : 1 / ε ≤ (b : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ b))
    rwa [div_le_iff₀' hε] at h
  set ℓ := ⌊ε * b⌋₊ with hℓdef
  have hℓ : 1 ≤ ℓ := Nat.le_floor (by simpa using hεb)
  have hℓle : (ℓ : ℝ) ≤ ε * b := Nat.floor_le (by positivity)
  have hℓge : ε * b / 2 ≤ ℓ := by
    have h1 : ε * b < ℓ + 1 := Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  obtain ⟨hgood, hbounds⟩ := hS b hb₀ ℓ hℓ hℓge hℓle
  have hZ : 1 / 2 ≤ goodMass b ℓ := hgood
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hδK
  have hu1 : uOf lam ≤ 1 := by
    unfold uOf sOf
    have : 0 ≤ lam / (1 + lam) := by positivity
    linarith
  have hδ1 : δ ≤ 1 := hδu.trans hu1
  set h : ℝ := 1 / δ with hhdef
  have hh1 : 1 ≤ h := by rw [hhdef, le_div_iff₀ hδ]; simpa using hδ1
  have hKd : K ≤ δ * (b + k : ℕ) := by
    rwa [div_le_iff₀ (by exact_mod_cast (by omega : 0 < b + k))] at hδK
  have hKb : K ≤ 2 * (δ * b) := by
    refine hKd.trans ?_
    push_cast
    nlinarith
  have hC0b : 8 * h * C0 ≤ b := by
    rw [hhdef, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hδ]
    nlinarith
  have hhb : h ≤ b := by
    rw [hhdef, div_le_iff₀ hδ]
    nlinarith
  set c : ℝ := 2 * (b + k : ℕ) / (1 + δ) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc4 : c ≤ 4 * b := by
    rw [hcdef, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have ha : c / (2 * b) ≤ 1 - 1 / (4 * h) := by
    have e : c / (2 * b) = (b + k) / (b * (1 + δ)) := by
      rw [hcdef]
      push_cast
      field_simp
    have e' : 1 - 1 / (4 * h) = 1 - δ / 4 := by
      rw [hhdef]
      field_simp
    rw [e, e', div_le_iff₀ (by positivity)]
    have h4k : 4 * (k : ℝ) ≤ δ * b := by linarith
    have : δ * (δ * b) ≤ 1 * (δ * b) := mul_le_mul_of_nonneg_right hδ1 (by positivity)
    nlinarith
  have hb4 : 2 * h * C0 ≤ (b : ℝ) ^ 4 := by
    have : (b : ℝ) ≤ (b : ℝ) ^ 4 := le_self_pow₀ hbR (by norm_num)
    nlinarith
  obtain ⟨hw0, hmass, -, hpath⟩ := hBuild b k ℓ M hb hk hℓ (by linarith)
  have hp0 : ∀ x : Fin M → Seg b k ℓ, 0 ≤ pathProb x := fun x =>
    Finset.prod_nonneg fun i _ => hw0 _
  set T := Finset.univ.filter fun x : Fin M → Seg b k ℓ => ∀ i, GoodSeg (x i).1.2 with hT
  have hzero : ∀ x : Fin M → Seg b k ℓ, x ∉ T → pathProb x = 0 := by
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, ¬GoodSeg (x i).1.2 := by simpa [hT] using hx
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [segWeight, hi]
  have hTsum : ∀ F : (Fin M → Seg b k ℓ) → ℝ,
      ∑ x ∈ T, pathProb x * F x = ∑ x, pathProb x * F x := fun F =>
    Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [hzero x hx, zero_mul]
  set wt : List (Fin (b + k) × Bool) → ℝ :=
    fun X => ∑ x ∈ T.filter (fun x => pathLetters x = X), pathProb x with hwt
  have hpush : ∀ F : List (Fin (b + k) × Bool) → ℝ,
      ∑ X ∈ T.image pathLetters, wt X * F X
        = ∑ x : Fin M → Seg b k ℓ, pathProb x * F (pathLetters x) := by
    intro F
    rw [← hTsum, ← Finset.sum_fiberwise_of_maps_to
      (fun x hx => Finset.mem_image_of_mem pathLetters hx)]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [hwt, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  refine ⟨T.image pathLetters, wt, fun X hX => ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hX
    exact ⟨Finset.sum_nonneg fun x _ => hp0 x, hpath x (Finset.mem_filter.1 hx).2⟩
  · have h1 := hpush fun _ => 1
    have h2 := sum_paths hk hmass M fun _ => 1
    simp only [mul_one] at h1 h2
    rw [h1, h2]
    simp [hk0.ne']
  · have hone : ∀ x ∈ T, ∑ y : Fin M → Seg b k ℓ,
          pathProb y * overlap lam (sOf lam + δ) (pathLetters x) (pathLetters y)
        ≤ (∑ τ : Fin M → Fin k, (1 + h) * max 1 (4 * C1) ^ ((Finset.range M).filter fun n =>
            ∀ i : Fin k,
              (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ (x j).2 = i).card
                = (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ τ j = i).card).card)
          / (k : ℝ) ^ M := by
      intro x hx
      have hxg := (Finset.mem_filter.1 hx).2
      refine (hOver lam (sOf lam + δ) b k ℓ M hlam (by linarith) hb hk hℓ (by linarith) x
        hxg).trans ?_
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ _ => ?_) (by positivity)
      have ec : 2 * (b + k : ℕ) / (1 + (sOf lam + δ) - sOf lam) = c := by
        rw [hcdef]
        ring
      rw [ec]
      refine (hValue b k ℓ c h C0 C1 hb hk hℓ hZ hc0 hh1 hC0 hC1 hb4 hbounds ?_ _ ?_).trans_eq ?_
      · intro q w S' hq1 hq2 hw hS' hcard y
        exact hSeg' b ℓ q w S' _ c h hb hℓ hℓge hℓle hq1 hq2 hw
          (hbounds q (Finset.mem_Ico.2 ⟨hq1, hq2⟩) w hw) hS' hcard hh1 hhb hC0b
          (by positivity) ha hc0 hc4 y
      · intro z hz
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
        exact hxg i
      · rw [agreeCount_ofFn]
        simp only [Pi.zero_apply, zero_add, Nat.cast_inj, eq_comm]
    have houter : ∑ X ∈ T.image pathLetters, ∑ Y ∈ T.image pathLetters,
          wt X * wt Y * overlap lam (sOf lam + δ) X Y
        = ∑ x : Fin M → Seg b k ℓ, pathProb x * ∑ y : Fin M → Seg b k ℓ, pathProb y
            * overlap lam (sOf lam + δ) (pathLetters x) (pathLetters y) := by
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [hpush fun X => ∑ Y ∈ T.image pathLetters, wt Y * overlap lam (sOf lam + δ) X Y]
      simp only [hpush]
    rw [houter, ← hTsum]
    refine (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hone x hx) (hp0 x)).trans ?_
    rw [hTsum fun x => (∑ τ : Fin M → Fin k, (1 + h) * max 1 (4 * C1) ^ ((Finset.range M).filter
        fun n => ∀ i : Fin k,
          (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ (x j).2 = i).card
            = (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ τ j = i).card).card)
        / (k : ℝ) ^ M,
      sum_paths hk hmass M fun σ => (∑ τ : Fin M → Fin k, (1 + h) *
        max 1 (4 * C1) ^ ((Finset.range M).filter fun n => ∀ i : Fin k,
          (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ σ j = i).card
            = (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ τ j = i).card).card)
        / (k : ℝ) ^ M]
    simp only [← Finset.sum_div, ← Finset.mul_sum]
    rw [div_div, ← pow_add, ← two_mul, mul_div_assoc]
    have h1h : 1 + h ≤ 2 / δ := by
      have : 2 / δ = h + h := by rw [hhdef]; ring
      linarith
    set Q : ℝ := (∑ σ : Fin M → Fin k, ∑ τ : Fin M → Fin k,
        max 1 (4 * C1) ^ ((Finset.range M).filter fun n => ∀ i : Fin k,
          (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ σ j = i).card
            = (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ τ j = i).card).card)
        / (k : ℝ) ^ (2 * M) with hQ
    have hQ0 : 0 ≤ Q := div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (pow_nonneg hk0.le _)
    have hQB : Q ≤ max B 1 := by
      refine le_trans (le_of_eq ?_) ((hB M).trans (le_max_left B 1))
      rw [hQ]
    refine (mul_le_mul h1h hQB hQ0 (div_nonneg zero_le_two hδ.le)).trans_eq ?_
    ring

end ArwThreshold
