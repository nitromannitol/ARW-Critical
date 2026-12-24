import LongRange.StageBSeedLink
import LongRange.WalkMassPiece
import LongRange.MarkLaws

/-!
# Single seed: the probability of the local trial

At `r = r_h + δ` the eigenvalue of the tree with the long steps omitted is `1 + (1 + o(1)) δ`.
Hence that tree survives with probability at least `(1 - o(1)) δ / s`, and survival forces `L`
processed vertices; the coupling removes the difference between lookback `h` and lookback `L`.
-/

open MeasureTheory ArwMonotonicity

namespace ArwLongrange
namespace StageB

variable {d : ℕ}

/-- While the queue is not empty, one vertex is processed at every step. -/
lemma done_length_of_queue_ne (K : Set (Site d)) (h : ℕ) (ω : List (Fin 2) → Mark d) (n : ℕ)
    (hn : (after K h n ω).2 ≠ []) : (after K h n ω).1.length = n := by
  induction n with
  | zero => simp [after]
  | succ n ih =>
    have e : after K h (n + 1) ω = exploreKeep K h ω (after K h n ω) := by
      simp only [after, Function.iterate_succ_apply']
    rcases hc : after K h n ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rw [e, hc] at hn
      exact absurd rfl hn
    · rw [hc] at ih
      have h1 : done.length = n := ih (by simp)
      rw [e, hc]
      simp [exploreKeep, h1]

/-- The total variation distance to the conditioned step law is twice the omitted mass. -/
lemma tsum_abs_sub_condStep {α : ℝ} (h0 : ∀ x : Site d, 0 ≤ stepP α x)
    (h1 : HasSum (fun x : Site d => stepP α x) 1) {K : Set (Site d)}
    (hK : 0 < (stepLaw d α).real K) (hK1 : (stepLaw d α).real K ≤ 1)
    (hc : HasSum (condStep α K) 1) :
    ∑' x : Site d, |stepP α x - condStep α K x| ≤ 2 * (1 - (stepLaw d α).real K) := by
  classical
  set p : ℝ := (stepLaw d α).real K with hp
  have hpt : ∀ x : Site d,
      |stepP α x - condStep α K x| = stepP α x - condStep α K x + 2 * (1 - p) * condStep α K x := by
    intro x
    unfold condStep
    rw [← hp]
    split_ifs with hx
    · have hle : stepP α x ≤ stepP α x / p := by
        rw [le_div_iff₀ hK]
        nlinarith [h0 x]
      rw [abs_of_nonpos (by linarith)]
      field_simp
      ring
    · rw [sub_zero, abs_of_nonneg (h0 x)]
      ring
  have hs : HasSum (fun x : Site d => |stepP α x - condStep α K x|)
      (1 - 1 + 2 * (1 - p) * 1) := by
    simp only [hpt]
    exact (h1.sub hc).add (hc.mul_left (2 * (1 - p)))
  rw [hs.tsum_eq]
  linarith

theorem LocalStep_holds : LocalStep := by
  intro couple link seed shell spec groot perturb crit d hd lam hlam k h hk hh η hη
  have h1 : 1 ≤ h := by omega
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = sOf lam := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs_def]
    exact div_pos hlam (by linarith)
  have hs1 : s < 1 := by
    rw [hs_def]
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  -- the loss which is proved
  set η₀ : ℝ := min η (1 / 2) with hη₀_def
  have hη₀ : 0 < η₀ := lt_min hη (by norm_num)
  have hη₀le : η₀ ≤ 1 / 2 := min_le_right _ _
  -- the constants of the premises
  obtain ⟨δ₁s, ρ₁, C₀, hδ₁s, hρ₁, hC₀, Hspec⟩ := spec h h1 lam hlam
  obtain ⟨δg, ρg, Cg, hδg, hρg, hCg, Hgroot⟩ := groot h h1 lam hlam C₀ hC₀
  obtain ⟨δp, ρp, Cp, hδp, hρp, hCp, Hpert⟩ := perturb h h1 lam hlam C₀ hC₀
  obtain ⟨δs, ρs, g₀, hδs, hρs, hg₀, Hseed⟩ :=
    seed h h1 lam hlam C₀ (η₀ / 4) hC₀ (by positivity)
  obtain ⟨αc, hαc, Hcouple⟩ := couple d hd lam hlam k h hk hh
  obtain ⟨αl, Cl, hαl, -, Hlink⟩ := link d hd lam hlam h h1
  obtain ⟨Csh, αsh, hCsh, hαsh, Hshell⟩ := shell d hd k hk
  obtain ⟨αcr, Ccr, hαcr, hCcr, Hcrit⟩ := crit d hd lam hlam h h1
  obtain ⟨-, c, C, hc, hcC, hW⟩ := WalkMassPiece_holds d hd
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  rw [← hs_def] at Hspec Hgroot Hpert Hseed
  -- the radius in `r` and `p`, and the bound on `ε`
  set ρ : ℝ := min ρ₁ (min ρg (min ρp (min ρs (min s (1 - s))))) with hρ_def
  have hρ : 0 < ρ :=
    lt_min hρ₁ (lt_min hρg (lt_min hρp (lt_min hρs (lt_min hs0 (by linarith)))))
  have hρ_1 : ρ ≤ ρ₁ := min_le_left _ _
  have hρ_g : ρ ≤ ρg := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_p : ρ ≤ ρp :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_s : ρ ≤ ρs := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_lo : ρ ≤ s := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_hi : ρ ≤ 1 - s := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  set D : ℝ := 2 * Cg + 3 * Cp * Csh + 1 with hD_def
  have hD : 0 < D := by positivity
  set e : ℝ := min 1 (min (δ₁s / 2) (min (δg / 2) (min (δp / 2) (min (δs / 2)
    (min (1 / (2 * Csh)) (min (ρ / Csh) (min (ρ / (2 * Ccr)) (min (η₀ / 4 / D) (η₀ / 2)))))))))
    with he_def
  have he : 0 < e := by
    refine lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))))
  set δ₁ : ℝ := min (ρ / 2) (min (g₀ / 2) 1) with hδ₁_def
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (lt_min (by positivity) one_pos)
  refine ⟨min αc (min αl (min αsh (min αcr (min (1 / 4) (e / C))))), δ₁,
    lt_min hαc (lt_min hαl (lt_min hαsh (lt_min hαcr (lt_min (by norm_num) (div_pos he hC))))),
    hδ₁, fun α hα δ hδ => ?_⟩
  obtain ⟨hα0, hαle⟩ := hα
  obtain ⟨hδlo, hδhi⟩ := hδ
  simp only [le_min_iff] at hαle
  obtain ⟨hac, hal, hash, hacr, ha4, haC⟩ := hαle
  obtain ⟨hlo, hhi, hstep, hsum⟩ := hW α ⟨hα0, ha4⟩
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = eps d α := ⟨_, rfl⟩
  rw [← hε_def] at hlo hhi hstep hδlo
  have hε : 0 < ε := lt_of_lt_of_le (mul_pos hc hα0) hlo
  have hεe : ε ≤ e := by
    refine hhi.trans ?_
    rw [le_div_iff₀ hC] at haC
    linarith
  simp only [he_def, le_min_iff] at hεe
  obtain ⟨he1, hes, heg, hep, hed, hesh, heshρ, hecr, heD, heη⟩ := hεe
  have hδ0 : 0 < δ := lt_of_lt_of_le (pow_pos hε k) hδlo
  simp only [hδ₁_def, le_min_iff] at hδhi
  obtain ⟨hδρ, hδg₀, hδ1⟩ := hδhi
  clear_value ρ D
  -- the critical density and the density of the trial
  obtain ⟨hcr, hA⟩ := Hcrit α ⟨hα0, hacr⟩
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀ : ℝ, r₀ = rCrit d lam α h := ⟨_, rfl⟩
  rw [← hr₀_def, ← hs_def] at hcr hA
  rw [← hε_def] at hcr
  rw [← hr₀_def]
  have hcrρ : |r₀ - s| ≤ ρ / 2 := by
    refine hcr.trans ?_
    rw [le_div_iff₀ (by positivity)] at hecr
    linarith
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = r₀ + δ := ⟨_, rfl⟩
  rw [← hr_def, ← hs_def]
  have hrρ : |r - s| ≤ ρ := by
    have h2 := abs_le.mp hcrρ
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2]
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h2 := abs_le.mp hrρ
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  -- the omitted mass
  obtain ⟨K, hK_def⟩ : ∃ K : Set (Site d), K = shortSteps d k α := ⟨_, rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = (stepLaw d α).real K := ⟨_, rfl⟩
  have hsh : 1 - p ≤ Csh * ε ^ (4 * k + 10) := by
    rw [hp_def, hK_def, hε_def]
    exact Hshell α ⟨hα0, hash⟩
  have hpow : ε ^ (4 * k + 10) ≤ ε := pow_le_of_le_one hε.le he1 (by omega)
  have hshε : 1 - p ≤ Csh * ε := hsh.trans (mul_le_mul_of_nonneg_left hpow hCsh.le)
  have hhalf : 1 / 2 ≤ p := by
    rw [le_div_iff₀ (by positivity)] at hesh
    linarith
  have hpρ : 1 - ρ ≤ p := by
    rw [le_div_iff₀ hCsh] at heshρ
    linarith
  have hp0 : 0 < p := by linarith
  -- the two step laws
  have hP : IsStepLaw (fun x : Site d => stepP α x) ε :=
    ⟨fun x => (hstep x).1, hsum, fun x => (hstep x).2.1⟩
  have hP2 : IsStepLaw (fun x : Site d => stepP α x) (2 * ε) :=
    ⟨hP.1, hP.2.1, fun x => (hP.2.2 x).trans (by linarith)⟩
  obtain ⟨hQ, hp1⟩ := condStep_isStepLaw (K := K) hP (hp_def ▸ hp0)
  rw [← hp_def] at hQ hp1
  have hQ2 : IsStepLaw (condStep α K) (2 * ε) := by
    refine ⟨hQ.1, hQ.2.1, fun x => (hQ.2.2 x).trans ?_⟩
    rw [div_le_iff₀ hp0]
    nlinarith only [hε, hhalf]
  have hpIcc : ∀ ρ' : ℝ, ρ ≤ ρ' → p ∈ Set.Icc (1 - ρ') 1 := fun ρ' h' => ⟨by linarith, hp1⟩
  have h1Icc : ∀ ρ' : ℝ, ρ ≤ ρ' → (1 : ℝ) ∈ Set.Icc (1 - ρ') 1 :=
    fun ρ' h' => ⟨by linarith, le_rfl⟩
  -- the eigenvalues
  obtain ⟨γ, V, l, hspec⟩ := Hspec (Site d) _ _ hP2 (by linarith) r 1 (hrρ.trans hρ_1)
    (h1Icc _ hρ_1)
  obtain ⟨γ', V', l', hspec'⟩ := Hspec (Site d) _ _ hQ2 (by linarith) r p (hrρ.trans hρ_1)
    (hpIcc _ hρ_1)
  have hγ : |γ - 1 - (r - r₀)| ≤ Cg * (2 * ε) * |r - r₀| :=
    Hgroot (Site d) _ _ hP2 (by linarith) r r₀ γ (hrρ.trans hρ_g)
      (hcrρ.trans (by linarith)) hA V l hspec
  have hrr : r - r₀ = δ := by rw [hr_def]; ring
  rw [hrr, abs_of_pos hδ0] at hγ
  have htv : ∑' x : Site d, |stepP α x - condStep α K x| ≤ 2 * (1 - p) :=
    by
    have h2 := tsum_abs_sub_condStep (K := K) hP.1 hsum (hp_def ▸ hp0) (hp_def ▸ hp1) hQ.2.1
    rwa [← hp_def] at h2
  have hγγ : |γ - γ'| ≤ Cp * (2 * (1 - p) + |1 - p|) :=
    (Hpert (Site d) _ _ (2 * ε) _ hP2 hQ2 (by linarith) htv r 1 p (hrρ.trans hρ_p)
      (h1Icc _ hρ_p) (hpIcc _ hρ_p)).2 γ γ' V l V' l' hspec hspec'
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - p)] at hγγ
  have hδε : ε ^ (4 * k + 10) ≤ δ * ε := by
    have h2 : ε ^ (4 * k + 10) ≤ ε ^ (k + 1) := pow_le_pow_of_le_one hε.le he1 (by omega)
    rw [pow_succ] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hδlo hε.le)
  have hγγ' : |γ - γ'| ≤ 3 * Cp * Csh * (δ * ε) := by
    have h2 : 1 - p ≤ Csh * (δ * ε) := hsh.trans (mul_le_mul_of_nonneg_left hδε hCsh.le)
    have h3 := mul_le_mul_of_nonneg_left h2 hCp.le
    linarith
  have hclose : |γ' - 1 - δ| ≤ η₀ / 4 * δ := by
    have h2 := abs_le.mp hγ
    have h3 := abs_le.mp hγγ'
    have h4 : D * ε ≤ η₀ / 4 := by
      rw [le_div_iff₀ hD] at heD
      linarith
    have h5 : (2 * Cg + 3 * Cp * Csh) * ε * δ ≤ η₀ / 4 * δ := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h4) hδ0.le
      rw [hD_def]
      nlinarith only [hε]
    rw [abs_le]
    have h6 : Cg * (2 * ε) * δ + 3 * Cp * Csh * (δ * ε) = (2 * Cg + 3 * Cp * Csh) * ε * δ := by
      ring
    constructor <;> linarith only [h2.1, h2.2, h3.1, h3.2, h5, h6]
  have hc2 := abs_le.mp hclose
  have hηδ : η₀ / 4 * δ ≤ δ / 2 := by nlinarith only [hη₀le, hδ0]
  have hγpos : 0 < γ' - 1 := by linarith [hc2.1]
  have hγg : γ' - 1 ≤ g₀ := by linarith [hc2.2]
  -- survival of the tree with the long steps omitted
  have hseed := Hseed (Site d) _ _ hQ2 (by linarith) r p (hrρ.trans hρ_s) (hpIcc _ hρ_s)
    γ' V' l' hspec' hγpos hγg
  have hlink := (Hlink α ⟨hα0, hal⟩ r hr01 K (hp_def ▸ hhalf)).1
  rw [← hp_def, ← hs_def] at hlink
  rw [hlink] at hseed
  have hcouple := (Hcouple α ⟨hα0, hac⟩ r hr01 K (hp_def ▸ hhalf)).2
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = seedL d k α := ⟨_, rfl⟩
  rw [← hL, ← hε_def] at hcouple
  have : IsProbabilityMeasure (stepLaw d α) :=
    Short.StepLawFacts.prob α (fun y => (hstep y).1) hsum
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr01.1 hr01.2
  have : IsProbabilityMeasure (coin s) := Short.MarkLaws.coin_prob hs0.le hs1.le
  have : IsProbabilityMeasure (markLaw d lam α r) := by
    unfold markLaw
    rw [← hs_def]
    infer_instance
  have hsub : {ω | ∀ n, (after K h n (rootZero ω)).2 ≠ []}
      ⊆ localSuccess d k α
        ∪ {ω | after K h L (rootZero ω) ≠ after K L L (rootZero ω)} := by
    intro ω hω
    by_cases he' : after K h L (rootZero ω) = after K L L (rootZero ω)
    · refine Or.inl ?_
      show seedL d k α
        ≤ (after (shortSteps d k α) (seedL d k α) (seedL d k α) (rootZero ω)).1.length
      rw [← hK_def, ← hL]
      rw [← he', done_length_of_queue_ne K h _ L (hω L)]
    · exact Or.inr he'
  have hun := (measureReal_mono (μ := markLaw d lam α r) hsub).trans (measureReal_union_le _ _)
  -- the arithmetic
  obtain ⟨q, hq⟩ : ∃ q : ℝ,
      q = (markLaw d lam α r).real {ω | ∀ n, (after K h n (rootZero ω)).2 ≠ []} := ⟨_, rfl⟩
  rw [← hq] at hseed hun
  have hq1 : (1 - η₀ / 4) * (γ' - 1) / s ≤ q := by
    have h2 := (abs_le.mp hseed).1
    have h3 : η₀ / 4 * (γ' - 1) ≤ η₀ / 4 * (γ' - 1) / s := by
      rw [le_div_iff₀ hs0]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) hγpos.le) hs1.le
    have h4 : (1 - η₀ / 4) * (γ' - 1) / s = (γ' - 1) / s - η₀ / 4 * (γ' - 1) / s := by ring
    linarith
  have hq2 : (1 - η₀ / 2) * δ / s ≤ q := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hs0.le) hq1
    have h2 : (1 - η₀ / 4) * δ ≤ γ' - 1 := by linarith [hc2.1]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - η₀ / 4)
    have h4 : 0 ≤ (η₀ / 4) ^ 2 * δ := by positivity
    nlinarith only [h3, h4]
  have hbad : ε ^ (2 * k + 1) ≤ η₀ / 2 * δ / s := by
    have h2 : ε ^ (2 * k + 1) ≤ ε ^ (k + 1) := pow_le_pow_of_le_one hε.le he1 (by omega)
    rw [pow_succ] at h2
    have h3 : ε ^ k * ε ≤ δ * (η₀ / 2) := mul_le_mul hδlo heη hε.le hδ0.le
    refine h2.trans (h3.trans ?_)
    rw [le_div_iff₀ hs0, mul_comm δ]
    exact mul_le_of_le_one_right (by positivity) hs1.le
  have hfin : (1 - η₀) * δ / s ≤ (markLaw d lam α r).real (localSuccess d k α) := by
    have h2 : (1 - η₀) * δ / s = (1 - η₀ / 2) * δ / s - η₀ / 2 * δ / s := by ring
    linarith
  refine le_trans (div_le_div_of_nonneg_right ?_ hs0.le) hfin
  exact mul_le_mul_of_nonneg_right (by linarith [min_le_left η (1 / 2)]) hδ0.le

end StageB
end ArwLongrange
