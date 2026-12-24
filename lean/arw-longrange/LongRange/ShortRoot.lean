/-
`BelowOneStatement` from the pieces of the proof by repeated boxes.
-/
import LongRange.ShortPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

/-- Every box of the origin has the origin's index `0`. -/
theorem boxAt_zero (d : ℕ) (sc : Scale) : ∀ n, boxAt d sc n (0 : Site d) = 0
  | 0 => rfl
  | n + 1 => by
    funext i
    have h : 0 < side d sc (n + 1) := by unfold side; omega
    simp only [boxAt, boxAt_zero d sc n, Pi.zero_apply, zero_add]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- The origin is central at every level. -/
theorem central_zero (d : ℕ) (sc : Scale) (n : ℕ) : Central d sc n (0 : Site d) := by
  intro m _ _ i
  simp [offset, boxAt_zero]

theorem belowOne_of_shortPieces (hmass : WalkMassPiece) (htail : WalkTailPiece)
    (hsmall : SmallPiece) (hsplit : SplitPiece) (henv : EnvPiece) (hland : LandPiece)
    (hent : EntrancePiece) (hgrow : GrowthPiece) (hpot : PotentialPiece)
    (hmeasT : TrialMeasurablePiece) (hconf1 : ConfineOnePiece) (hconfup : ConfineUpPiece)
    (hloc1 : LocalOnePiece) (hlocup : LocalUpPiece) (hsurv : SurvivePiece)
    (hcount : LevelOneCountPiece) (hbox : BoxesPiece) (hboxc : BoxesCountPiece)
    (harr : ArrivalPiece) (hhit : HitPiece) (hrun1 : RunOnePiece) (hrunup : RunUpPiece)
    (hend : EndPiece) : BelowOneStatement := by
  intro d hd lam hlam
  -- the constants of the walk
  obtain ⟨hsum, c₁, C₁, hc₁, _, hm⟩ := hmass d hd
  obtain ⟨c₂, C₂, hc₂, _, ht⟩ := htail hmass d hd
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = min (min c₁ c₂) 1 := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C, C = max (max C₁ C₂) 1 := ⟨_, rfl⟩
  have hW : WalkConst d c₀ C₀ := by
    have h1 : c₀ ≤ c₁ := hc₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
    have h2 : c₀ ≤ c₂ := hc₀ ▸ (min_le_left _ _).trans (min_le_right _ _)
    have h3 : C₁ ≤ C₀ := hC₀ ▸ (le_max_left C₁ C₂).trans (le_max_left _ _)
    have h4 : C₂ ≤ C₀ := hC₀ ▸ (le_max_right C₁ C₂).trans (le_max_left _ _)
    refine ⟨hc₀ ▸ lt_min (lt_min hc₁ hc₂) one_pos, hc₀ ▸ min_le_right _ _,
      hC₀ ▸ le_max_right _ _, fun α hα => ?_⟩
    obtain ⟨hlo, hhi, hP, hPs⟩ := hm α hα
    refine ⟨hsum α hα.1, hPs, ?_, ?_, fun y => ⟨(hP y).1, (hP y).2.1⟩, fun ρ hρ => ?_⟩
    · exact (mul_le_mul_of_nonneg_right h1 hα.1.le).trans hlo
    · exact hhi.trans (mul_le_mul_of_nonneg_right h3 hα.1.le)
    · have hρ' : 0 ≤ ρ ^ (-α) := Real.rpow_nonneg (by linarith) _
      exact ⟨(mul_le_mul_of_nonneg_right h2 hρ').trans (ht α hα ρ hρ).1,
        (ht α hα ρ hρ).2.trans (mul_le_mul_of_nonneg_right h4 hρ')⟩
  obtain ⟨α₀, hα₀, hS⟩ := hsmall d hd lam hlam c₀ C₀ hW
  refine ⟨α₀, hα₀, fun α hα => ?_⟩
  have hSm := hS α hα
  have S : Setting d lam c₀ C₀ α := ⟨hd, hlam, hW, hSm⟩
  obtain ⟨hαq, _, hηε, _, _, _, _, hΘ, _, hser⟩ := hSm
  obtain ⟨sc, hsc⟩ : ∃ sc, sc = scaleOf d lam c₀ α := ⟨_, rfl⟩
  have hlocal : ∀ n, 1 ≤ n → LocalClaim d sc n := by
    intro n hn
    subst hsc
    induction n, hn using Nat.le_induction with
    | base => exact hloc1 hconf1 d lam c₀ C₀ α S
    | succ n hn ih => exact hlocup hent hconfup d lam c₀ C₀ α S n hn ih
  have henvS : ∀ N, IsProbabilityMeasure (marksLaw d lam sc) ∧ Measurable (envOf d sc N) ∧
      (marksLaw d lam sc).map (envOf d sc N) = law d lam α (rOf lam) ∧
      ∀ᵐ ξ ∂marksLaw d lam sc, Good d sc ξ := by
    subst hsc
    exact henv hsplit d lam c₀ C₀ α S
  have := (henvS 1).1
  -- signs
  have hs0 : 0 < sOf lam := div_pos hlam (by linarith)
  have hs1 : sOf lam < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hu0 : 0 < uOf lam := by unfold uOf; linarith
  have hu1 : uOf lam < 1 := by unfold uOf; linarith
  have he1 : Real.exp (-(gOf lam / 2)) < 1 :=
    Real.exp_lt_one_iff.2 (by unfold gOf; linarith)
  have he0 := Real.exp_pos (-(gOf lam / 2))
  have ha0 : 0 < aOf lam := by
    have := mul_pos hu0 (sub_pos.2 he1)
    unfold aOf; linarith
  have ha1 : aOf lam ≤ 1 := by
    have : uOf lam * (1 - Real.exp (-(gOf lam / 2))) ≤ 1 * 1 :=
      mul_le_mul hu1.le (by linarith) (by linarith) zero_le_one
    unfold aOf; linarith
  have hq0 : 0 < qOf lam := by unfold qOf; linarith
  have hq1 : qOf lam ≤ 1 := by unfold qOf; linarith
  have hK : 1 ≤ bigK d lam c₀ α := by
    unfold bigK
    exact Nat.le_floor (by push_cast; linarith [(le_max_left (2 : ℝ) (kOf lam)).trans hηε])
  have hJ : 1 ≤ jStar d lam c₀ α := by
    unfold jStar
    refine le_min ?_ hK
    have h1 : (2 : ℝ) ≤ (⌈bigTheta d lam c₀ α / 4⌉₊ : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      have : (0 : ℝ) ≤ kOf lam := Nat.cast_nonneg _
      linarith
    have h2 : 2 ≤ ⌈bigTheta d lam c₀ α / 4⌉₊ := by exact_mod_cast h1
    omega
  -- the errors and their sum
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, δ = fun i : ℕ =>
      3 * Real.exp (-(qOf lam * jStar d lam c₀ α * ((i : ℝ) + 1) / 8)) := ⟨_, rfl⟩
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => by rw [hδ]; positivity
  have hsummable : Summable fun n : ℕ =>
      Real.exp (-(qOf lam * jStar d lam c₀ α * ((n : ℝ) + 1) / 8)) := by
    have hc : 0 < qOf lam * jStar d lam c₀ α / 8 := by
      have : (0 : ℝ) < jStar d lam c₀ α := by exact_mod_cast hJ
      positivity
    have hr : Real.exp (-(qOf lam * jStar d lam c₀ α / 8)) < 1 :=
      Real.exp_lt_one_iff.2 (by linarith)
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
      (Real.exp (-(qOf lam * jStar d lam c₀ α / 8)))).congr fun n => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hsumδ : ∀ n, ∑ i ∈ Finset.range n, δ i ≤ 1 / 3 := by
    intro n
    rw [hδ, ← Finset.mul_sum]
    refine le_trans ?_ hser
    exact mul_le_mul_of_nonneg_left
      (hsummable.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le) (by norm_num)
  -- level one
  have h1 : ∀ e : Site d, 3 * aOf lam / 2 ≤ piN d lam sc 1 e := by
    intro e
    have hf : 15 * aOf lam / 8 ≤ (marksLaw d lam sc).real (Full1 sc e) := by
      subst hsc
      exact hsurv hsplit hpot d lam c₀ C₀ α S e
    have hsh : (marksLaw d lam sc).real (Short1 sc e) ≤ 3 * aOf lam / 8 := by
      subst hsc
      exact hcount hsplit hpot d lam c₀ C₀ α S e
    have hsub : Full1 sc e ⊆ {ξ | (trial d sc ξ 1 e).isSome} ∪ Short1 sc e := by
      intro ξ hξ
      by_cases h : mOut d sc 1 ≤ (long1 sc ξ (run1 sc ξ e)).length
      · left
        show (trial1 sc ξ e).isSome
        unfold trial1
        rw [ite_eq_left ⟨hξ, h⟩]
        rfl
      · exact Or.inr ⟨hξ, not_le.1 h⟩
    have := (measureReal_mono (μ := marksLaw d lam sc) hsub).trans (measureReal_union_le _ _)
    unfold piN
    linarith
  -- one level up
  have hstep : ∀ n, 1 ≤ n → (∀ e' : Site d, Central d sc n e' → aOf lam ≤ piN d lam sc n e') →
      ∀ e : Site d, Central d sc (n + 1) e →
      piN d lam sc n e * (1 - 3 * Real.exp (-(qOf lam * jStar d lam c₀ α * 2 ^ (n - 1) / 8)))
        ≤ piN d lam sc (n + 1) e := by
    intro n hn hpa e he
    have hen : Central d sc n e := fun m h1 h2 => he m h1 (by omega)
    have hf : piN d lam sc n e * (1 - 2 * Real.exp (-(qOf lam * rootUse d sc n / 8)))
        ≤ (marksLaw d lam sc).real (FullUp sc n e) := by
      subst hsc
      exact hbox henv hsplit hmeasT hpot hgrow d lam c₀ C₀ α S hlocal n hn hpa e hen
    have hsh : (marksLaw d lam sc).real (ShortUp sc n e) ≤ piN d lam sc n e *
        Real.exp (-((kn sc (n + 1) : ℝ) * (mOut d sc n : ℝ) * omegaN d sc (n + 1) / 16)) := by
      subst hsc
      exact hboxc henv hsplit hmeasT hpot hgrow d lam c₀ C₀ α S hlocal n hn e hen
    have hg : 2 ^ (n - 1) * jStar d lam c₀ α ≤ rootUse d sc n ∧
        (2 : ℝ) ^ (n - 1) * (jStar d lam c₀ α : ℝ)
          ≤ (kn sc (n + 1) : ℝ) * (mOut d sc n : ℝ) * omegaN d sc (n + 1) / 16 := by
      subst hsc
      exact ((hgrow hsplit d lam c₀ C₀ α S).2 n hn).2.2
    have hsub : FullUp sc n e ⊆ {ξ | (trial d sc ξ (n + 1) e).isSome} ∪ ShortUp sc n e := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rintro ξ ⟨L₀, h0, hlen⟩
      by_cases h : mOut d sc (m + 2) ≤
          (longUp sc ξ (m + 1) (runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀)).length
      · left
        show ((trial d sc ξ (m + 1) e).bind _).isSome
        rw [h0, Option.bind_some, ite_eq_left ⟨hlen, h⟩]
        rfl
      · exact Or.inr ⟨L₀, h0, hlen, not_le.1 h⟩
    have h2 := (measureReal_mono (μ := marksLaw d lam sc) hsub).trans (measureReal_union_le _ _)
    have h3 : piN d lam sc (n + 1) e
        = (marksLaw d lam sc).real {ξ | (trial d sc ξ (n + 1) e).isSome} := rfl
    have hπ0 : 0 ≤ piN d lam sc n e := measureReal_nonneg
    have hJ' : (jStar d lam c₀ α : ℝ) * 2 ^ (n - 1) ≤ (rootUse d sc n : ℝ) := by
      rw [mul_comm]
      exact_mod_cast hg.1
    have hA : Real.exp (-(qOf lam * rootUse d sc n / 8))
        ≤ Real.exp (-(qOf lam * jStar d lam c₀ α * 2 ^ (n - 1) / 8)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hJ' hq0.le
      linarith
    have hB : Real.exp (-((kn sc (n + 1) : ℝ) * (mOut d sc n : ℝ) * omegaN d sc (n + 1) / 16))
        ≤ Real.exp (-(qOf lam * jStar d lam c₀ α * 2 ^ (n - 1) / 8)) := by
      refine Real.exp_le_exp.2 ?_
      have h0 : (0 : ℝ) ≤ (jStar d lam c₀ α : ℝ) * 2 ^ (n - 1) := by positivity
      have h5 := mul_le_mul_of_nonneg_right hq1 h0
      have h6 := hg.2
      rw [mul_comm] at h6
      linarith
    have h4 := mul_le_mul_of_nonneg_left hA hπ0
    have h5 := mul_le_mul_of_nonneg_left hB hπ0
    rw [h3]
    linarith
  -- all levels
  have hall : ∀ m, ∀ e : Site d, Central d sc (m + 1) e →
      3 * aOf lam / 2 * (1 - ∑ i ∈ Finset.range m, δ i) ≤ piN d lam sc (m + 1) e := by
    intro m
    induction m with
    | zero => intro e _; simpa using h1 e
    | succ m ih =>
      intro e he
      have hpa : ∀ e' : Site d, Central d sc (m + 1) e' → aOf lam ≤ piN d lam sc (m + 1) e' := by
        intro e' he'
        have := mul_le_mul_of_nonneg_left (show (2 : ℝ) / 3 ≤ 1 - ∑ i ∈ Finset.range m, δ i by
          linarith [hsumδ m]) (show 0 ≤ 3 * aOf lam / 2 by linarith)
        linarith [ih e' he']
      have h := hstep (m + 1) (by omega) hpa e he
      rw [Nat.add_sub_cancel] at h
      have hd1 : 3 * Real.exp (-(qOf lam * jStar d lam c₀ α * 2 ^ m / 8)) ≤ δ m := by
        rw [hδ]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
        have h2 : (m : ℝ) + 1 ≤ 2 ^ m := by
          exact_mod_cast (Nat.lt_two_pow_self (n := m))
        have := mul_le_mul_of_nonneg_left h2
          (show 0 ≤ qOf lam * jStar d lam c₀ α by positivity)
        linarith
      have hd3 : δ m ≤ 1 / 3 :=
        (Finset.single_le_sum (fun i _ => hδ0 i) (Finset.self_mem_range_succ m)).trans
          (hsumδ (m + 1))
      have hS0 : 0 ≤ ∑ i ∈ Finset.range m, δ i := Finset.sum_nonneg fun i _ => hδ0 i
      have hπ0 : 0 ≤ piN d lam sc (m + 1) e := measureReal_nonneg
      calc 3 * aOf lam / 2 * (1 - ∑ i ∈ Finset.range (m + 1), δ i)
          ≤ 3 * aOf lam / 2 * (1 - ∑ i ∈ Finset.range m, δ i) * (1 - δ m) := by
            rw [Finset.sum_range_succ, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            nlinarith [mul_nonneg hS0 (hδ0 m)]
        _ ≤ piN d lam sc (m + 1) e * (1 - δ m) := mul_le_mul_of_nonneg_right (ih e fun k h1 h2 => he k h1 (by omega)) (by linarith)
        _ ≤ piN d lam sc (m + 1) e
              * (1 - 3 * Real.exp (-(qOf lam * jStar d lam c₀ α * 2 ^ m / 8))) :=
            mul_le_mul_of_nonneg_left (by linarith) hπ0
        _ ≤ piN d lam sc (m + 1 + 1) e := h
  have hπa : ∀ m, aOf lam ≤ piN d lam sc (m + 1) 0 := by
    intro m
    have := mul_le_mul_of_nonneg_left (show (2 : ℝ) / 3 ≤ 1 - ∑ i ∈ Finset.range m, δ i by
      linarith [hsumδ m]) (show 0 ≤ 3 * aOf lam / 2 by linarith)
    linarith [hall m 0 (central_zero _ _ _)]
  -- the end
  have hr : rOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold rOf; constructor <;> linarith
  have hr1 : rOf lam < 1 := by unfold rOf; linarith
  have he := hend hmass d hd lam hlam α hαq (rOf lam) hr
  have hθ : aOf lam ≤ theta d lam α (rOf lam) := by
    refine he.2 _ fun K₀ => ?_
    have hscK : sc.K = bigK d lam c₀ α := by rw [hsc]; rfl
    refine ⟨kn sc (K₀ + 1), ?_, ?_⟩
    · have h2 : K₀ < 2 ^ K₀ := Nat.lt_two_pow_self
      have h3 : 2 ^ K₀ * 1 ≤ 2 ^ K₀ * sc.K := Nat.mul_le_mul_left _ (hscK ▸ hK)
      unfold kn
      rw [Nat.add_sub_cancel]
      omega
    have hrun : ∀ n, 1 ≤ n → n ≤ K₀ + 1 → RunClaim d sc (K₀ + 1) n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        intro h
        subst hsc
        exact hrun1 harr hland hhit hconf1 d lam c₀ C₀ α S _ h
      | succ n hn ih =>
        intro h
        have h' := ih (by omega)
        have hl := hlocal n hn
        subst hsc
        exact hrunup harr hland hent hhit hconfup d lam c₀ C₀ α S _ n hn h hl h'
    obtain ⟨_, hmeas, hmap, hgood⟩ := henvS (K₀ + 1)
    rw [← hmap, map_measureReal_apply hmeas (he.1 _)]
    refine (hπa K₀).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [hgood] with ξ hG
    intro (hs : (trial d sc ξ (K₀ + 1) 0).isSome)
    obtain ⟨l', hlegal, _, hout⟩ :=
      hrun (K₀ + 1) (by omega) le_rfl ξ hG 0 (central_zero _ _ _) (fun _ => rfl) []
        (fun k h => by simp at h) (by simp [run, seedInit, actives]) (fun x _ => by simp)
    obtain ⟨out, ho⟩ := Option.isSome_iff_exists.1 hs
    have hcard := (hout out ho).2
    rw [List.nil_append] at hlegal
    show (kn sc (K₀ + 1) : ℕ∞) ≤ R (envOf d sc (K₀ + 1) ξ)
    have hsub : (l'.toFinset : Set (Site d)) ⊆
        {x | ∃ l, Legal (seedInit ξ.1) (envOf d sc (K₀ + 1) ξ).2 l ∧
          0 < actives ((run (seedInit ξ.1) (envOf d sc (K₀ + 1) ξ).2 l).1 x)} := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 (Finset.mem_coe.1 hx))
      refine ⟨l'.take i, fun k hk => ?_, hlegal i hi⟩
      rw [List.length_take] at hk
      have hki : k ≤ i := by omega
      rw [List.take_take, min_eq_left hki, List.getElem_take]
      exact hlegal k (by omega)
    have hmap' : (l'.map (boxAt d sc (K₀ + 1 - 1))).toFinset
        = l'.toFinset.image (boxAt d sc (K₀ + 1 - 1)) := by
      ext; simp
    calc (kn sc (K₀ + 1) : ℕ∞) ≤ (l'.toFinset.card : ℕ∞) := by
          exact_mod_cast hcard.trans (hmap' ▸ Finset.card_image_le)
      _ = (l'.toFinset : Set (Site d)).encard := (Set.encard_coe_eq_coe_finsetCard _).symm
      _ ≤ R (envOf d sc (K₀ + 1) ξ) := Set.encard_le_encard hsub
  have hpos : 0 < theta d lam α (rOf lam) := lt_of_lt_of_le ha0 hθ
  refine ⟨?_, rOf lam, ⟨hr.1, hr1⟩, hpos⟩
  have hle : rhoStar d lam α ≤ rOf lam := csInf_le ⟨0, fun y hy => hy.1.1⟩ ⟨hr, hpos⟩
  exact lt_of_le_of_lt hle hr1

end Short
end ArwLongrange

#print axioms ArwLongrange.Short.belowOne_of_shortPieces
