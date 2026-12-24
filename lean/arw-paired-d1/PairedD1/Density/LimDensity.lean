/-
l.344: where the limit `U` is positive, the limiting occupation density is `ρ`. The window is cut
into blocks of length `⌊R/(k+1)⌋`. A block which meets the support of a test function carries the
odometer of the window, with the particles which jump into it, so its test applies to it.
-/
import PairedD1.Density.Dichotomy
import PairedD1.Density.WinBalance

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical ContDiff

namespace ArwPaired

/-- A block of a window, with the particles which jump into it, stabilizes as inside the window. -/
private lemma block (F : ArwSOdo.SOdoFacts 1) (OB : OdoBasic) (OR : OdoRestrict)
    (w : Win) (om : SStacks 1) (L : ℤ) (h : ℕ) (hok : w.Ok L h) (hb : w.Bounded om h)
    (c : ℤ) (m : ℕ) (_hm : 1 ≤ m) (h1 : w.lo ≤ c) (h2 : c + m - 1 ≤ w.hi) :
    ∃ v : Win, v.lo = c ∧ v.hi = c + m - 1 ∧ v.inL ≤ h ∧ v.inR ≤ h ∧ v.Bounded om h ∧
      ∀ k, c ≤ k → k ≤ c + m - 1 → v.odo om k = w.odo om k ∧ v.occ om k = w.occ om k := by
  set d := w.data om with hd
  have hfin : ∀ x, sOdoV 1 w.sites d x ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top (ENat.natCast_ne_top h) (hb x)
  set u : Site 1 → ℕ := fun y => (sOdoV 1 w.sites d y).toNat with hu
  have hule : ∀ y, u y ≤ h := fun y => ENat.toNat_le_of_le_natCast (hb y)
  have hsites : ∀ k, pt k ∈ w.sites ↔ w.lo ≤ k ∧ k ≤ w.hi := fun k => WinBalance_mem _ _ _
  have huout : ∀ k, ¬ (w.lo ≤ k ∧ k ≤ w.hi) → u (pt k) = 0 := by
    intro k hk
    show (sOdoV 1 w.sites d (pt k)).toNat = 0
    rw [F.outside w.sites d (pt k) (mt (hsites k).1 hk)]
    rfl
  set cL : ℕ := ((Finset.range (u (pt (c - 1)))).filter fun j =>
    (om.2 (pt (c - 1)) j).2 = true).card with hcL
  set cR : ℕ := ((Finset.range (u (pt (c + m - 1 + 1)))).filter fun j =>
    ¬ (om.2 (pt (c + m - 1 + 1)) j).2 = true).card with hcR
  set inL : ℕ := (if c = w.lo then w.inL else 0) + cL with hinL
  set inR : ℕ := (if c + m - 1 = w.hi then w.inR else 0) + cR with hinR
  set v : Win := ⟨c, c + m - 1, inL, inR, w.qlo, w.qlen⟩ with hv
  have hvs : ∀ k, pt k ∈ v.sites ↔ c ≤ k ∧ k ≤ c + m - 1 := fun k => WinBalance_mem _ _ _
  have hsite : ∀ x ∈ v.sites, ∃ k, x = pt k ∧ c ≤ k ∧ k ≤ c + m - 1 := by
    intro x hx
    have e : pt (x 0) = x := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    rw [← e] at hx
    exact ⟨x 0, e.symm, (hvs _).1 hx⟩
  have hsub : (↑v.sites : Set (Site 1)) ⊆ ↑w.sites := by
    intro x hx
    obtain ⟨k, rfl, h3, h4⟩ := hsite x hx
    exact (hsites k).2 ⟨by omega, by omega⟩
  have hcLle : cL ≤ u (pt (c - 1)) := by
    rw [hcL]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hcRle : cR ≤ u (pt (c + m - 1 + 1)) := by
    rw [hcR]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hinLle : inL ≤ h := by
    by_cases hc : c = w.lo
    · have h0 := huout (c - 1) (by omega)
      have h3 : w.inL ≤ h := hok.2.2.2.2.1
      rw [hinL, ite_eq_left hc]
      omega
    · rw [hinL, ite_eq_right hc, zero_add]
      exact hcLle.trans (hule _)
  have hinRle : inR ≤ h := by
    by_cases hc : c + m - 1 = w.hi
    · have h0 := huout (c + m - 1 + 1) (by omega)
      have h3 : w.inR ≤ h := hok.2.2.2.2.2.1
      rw [hinR, ite_eq_left hc]
      omega
    · rw [hinR, ite_eq_right hc, zero_add]
      exact hcRle.trans (hule _)
  have hOu : (fun y => (odoOn ↑w.sites d y).toNat) = u := by
    funext y
    rw [OB.2.1]
  have hdata : ∀ x ∈ v.sites, (v.data om).1 x
      = d.1 x + arrivals d.2 u ((nbrs x).filter fun y => y ∉ v.sites) x := by
    intro x hx
    obtain ⟨k, rfl, h3, h4⟩ := hsite x hx
    have hne : pt (k - 1) ≠ pt (k + 1) := by
      rw [Ne, WinBalance_pt_inj]; omega
    have harr : arrivals d.2 u ((nbrs (pt k)).filter fun y => y ∉ v.sites) (pt k)
        = (if k = c then cL else 0) + (if k = c + m - 1 then cR else 0) := by
      have ha : d.2 = om.2 := rfl
      unfold arrivals
      rw [Finset.sum_filter, WinBalance_nbrs, Finset.sum_pair hne, WinBalance_fromLeft,
        WinBalance_fromRight, ha]
      congr 1
      · by_cases h : k = c
        · rw [ite_eq_left (by rw [hvs]; omega), ite_eq_left h, hcL, h]
        · rw [ite_eq_right (by rw [hvs]; omega), ite_eq_right h]
      · by_cases h : k = c + m - 1
        · rw [ite_eq_left (by rw [hvs]; omega), ite_eq_left h, hcR, h]
        · rw [ite_eq_right (by rw [hvs]; omega), ite_eq_right h]
    rw [harr]
    show (addTwo (lineIcc w.qlo (w.qlo + w.qlen - 1)) om).1 (pt k)
        + (if pt k = pt c then inL else 0) + (if pt k = pt (c + m - 1) then inR else 0)
      = (addTwo (lineIcc w.qlo (w.qlo + w.qlen - 1)) om).1 (pt k)
        + (if pt k = pt w.lo then w.inL else 0) + (if pt k = pt w.hi then w.inR else 0)
        + ((if k = c then cL else 0) + (if k = c + m - 1 then cR else 0))
    have eL : (if pt k = pt c then inL else 0)
        = (if pt k = pt w.lo then w.inL else 0) + (if k = c then cL else 0) := by
      simp only [WinBalance_pt_inj, hinL]
      split_ifs <;> omega
    have eR : (if pt k = pt (c + m - 1) then inR else 0)
        = (if pt k = pt w.hi then w.inR else 0) + (if k = c + m - 1 then cR else 0) := by
      simp only [WinBalance_pt_inj, hinR]
      split_ifs <;> omega
    rw [eL, eR]
    ring
  have hfin' : ∀ x, odoOn ↑w.sites d x ≠ ⊤ := fun x => by rw [OB.2.1]; exact hfin x
  have hres := OR ↑w.sites v.sites d hsub hfin'
  simp only [hOu] at hres
  have hodo : ∀ x, sOdoV 1 v.sites (v.data om) x
      = sOdoV 1 v.sites (fun z => d.1 z
          + arrivals d.2 u ((nbrs z).filter fun y => y ∉ v.sites) z, d.2) x :=
    fun x => Dichotomy_congr om.2 v.sites _ _ hdata x
  have hodo' : ∀ x ∈ v.sites, sOdoV 1 v.sites (v.data om) x = sOdoV 1 w.sites d x := by
    intro x hx
    rw [hodo x, (hres x hx).1, OB.2.1]
  refine ⟨v, rfl, rfl, hinLle, hinRle, ?_, fun k hk1 hk2 => ?_⟩
  · intro y
    by_cases hy : y ∈ v.sites
    · rw [hodo' y hy]
      exact hb y
    · rw [F.outside v.sites (v.data om) y hy]
      exact zero_le
  · have hk : pt k ∈ v.sites := (hvs k).2 ⟨hk1, hk2⟩
    constructor
    · show (sOdoV 1 v.sites (v.data om) (pt k)).toNat = (sOdoV 1 w.sites d (pt k)).toNat
      rw [hodo' _ hk]
    · show etaOn ↑v.sites (v.data om) (pt k) = etaOn ↑w.sites d (pt k)
      rw [← (hres _ hk).2]
      have e : (fun y => (odoOn ↑v.sites (v.data om) y).toNat)
          = fun y => (odoOn ↑v.sites ((fun z => d.1 z
              + arrivals d.2 u ((nbrs z).filter fun y => y ∉ v.sites) z, d.2) : SStacks 1) y).toNat := by
        funext y
        rw [OB.2.1, OB.2.1, hodo y]
      unfold etaOn
      rw [e]
      unfold endConf
      dsimp only
      rw [hdata _ hk]
      rfl

/-- A sum over `N` consecutive blocks of length `m` is at most `N` times a bound for one block. -/
private lemma sum_blocks (f : ℕ → ℝ) (m : ℕ) (B : ℝ) (N : ℕ)
    (h : ∀ t < N, |∑ i ∈ Finset.range m, f (t * m + i)| ≤ B) :
    |∑ n ∈ Finset.range (N * m), f n| ≤ N * B := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add]
    refine (abs_add_le _ _).trans ?_
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add (ih fun t ht => h t (Nat.lt_succ_of_lt ht)) (h N (Nat.lt_succ_self N))

private lemma sum_Icc_shift (f : ℤ → ℝ) (lo hi : ℤ) :
    ∑ z ∈ Finset.Icc lo hi, f z = ∑ n ∈ Finset.range (hi + 1 - lo).toNat, f (lo + n) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  rfl

/-- The Riemann sum of `g` with mesh `1/R` is the integral of `g(⌊R x⌋/R)`. -/
private lemma riemann_eq (g : ℝ → ℝ) (R : ℕ) (hR : 1 ≤ R) (lo hi : ℤ)
    (hs : ∀ z : ℤ, g ((z : ℝ) / R) ≠ 0 → lo ≤ z ∧ z ≤ hi) :
    ∫ x, g ((⌊(R : ℝ) * x⌋ : ℝ) / R) = (∑ z ∈ Finset.Icc lo hi, g ((z : ℝ) / R)) / R := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hfl : ∀ (z : ℤ) (x : ℝ),
      x ∈ Set.Ico ((z : ℝ) / R) (((z : ℝ) + 1) / R) ↔ ⌊(R : ℝ) * x⌋ = z := by
    intro z x
    rw [Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀ hR0, lt_div_iff₀ hR0, mul_comm x]
  have e : (fun x => g ((⌊(R : ℝ) * x⌋ : ℝ) / R))
      = fun x => ∑ z ∈ Finset.Icc lo hi,
          Set.indicator (Set.Ico ((z : ℝ) / R) (((z : ℝ) + 1) / R)) (fun _ => g ((z : ℝ) / R)) x := by
    funext x
    simp only [Set.indicator_apply, hfl, Finset.sum_ite_eq, Finset.mem_Icc]
    split_ifs with h
    · rfl
    · by_contra h0
      exact h (hs _ h0)
  have hint : ∀ z ∈ Finset.Icc lo hi, Integrable
      (Set.indicator (Set.Ico ((z : ℝ) / R) (((z : ℝ) + 1) / R)) (fun _ => g ((z : ℝ) / R))) := by
    intro z _
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  rw [e, integral_finsetSum _ hint, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le
    (div_le_div_of_nonneg_right (by linarith) hR0.le), smul_eq_mul]
  ring

theorem LimDensity_holds : LimDensity := by
  intro F OB OR ρ A M _ _ s l hl hblock
  set O : Set ℝ := Set.Ioo (-(A : ℝ)) A ∩ l.U ⁻¹' Set.Ioi 0 with hOdef
  have hO : IsOpen O := hl.cont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hOab : O ⊆ Set.Ioo l.a l.b := fun x hx => hl.pos x hx.1 hx.2
  have hhρ : ∀ x, ‖l.h x - ρ‖ ≤ 1 + |ρ| := by
    intro x
    have := hl.dens x
    refine (norm_sub_le _ _).trans (add_le_add ?_ (Real.norm_eq_abs ρ).le)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  suffices key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ O →
      ∫ x, g x • (l.h x - ρ) = 0 by
    have hloc : LocallyIntegrable (fun x => l.h x - ρ) volume :=
      (locallyIntegrable_const (1 + |ρ|)).mono (hl.meas.sub_const ρ).aestronglyMeasurable
        (Eventually.of_forall fun x => (hhρ x).trans (le_abs_self _))
    have h := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc.locallyIntegrableOn O) key
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h] with x hx hxA hU
    exact sub_eq_zero.1 (hx ⟨hxA, hU⟩)
  intro g hg hgc hgO
  set K : Set ℝ := tsupport g with hKdef
  have hK : IsCompact K := hgc
  have hg0 : ∀ x, g x ≠ 0 → x ∈ K := fun x hx => subset_tsupport g hx
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · have : ∀ x, g x = 0 := fun x => by
      by_contra h
      have := hg0 x h
      rw [hKe] at this
      exact this
    simp [this]
  obtain ⟨r, hr, hrO⟩ := hK.exists_cthickening_subset_open hO hgO
  set K' : Set ℝ := Metric.cthickening r K with hK'def
  have hK' : IsCompact K' := hK.cthickening
  have hKK' : K ⊆ K' := Metric.self_subset_cthickening K
  have hK'ne : K'.Nonempty := hKne.mono hKK'
  obtain ⟨Cg, hCg⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  obtain ⟨Lg, hLg⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by simp)
  -- the ends of `K'`
  set a' := sInf K' with ha'
  set b' := sSup K' with hb'
  have ha'm : a' ∈ K' := hK'.sInf_mem hK'ne
  have hb'm : b' ∈ K' := hK'.sSup_mem hK'ne
  have hK'I : ∀ x ∈ K', a' ≤ x ∧ x ≤ b' := fun x hx =>
    ⟨csInf_le hK'.bddBelow hx, le_csSup hK'.bddAbove hx⟩
  have ha1 : l.a < a' := (hOab (hrO ha'm)).1
  have hb1 : b' < l.b := (hOab (hrO hb'm)).2
  have ha2 : -(A : ℝ) < a' := (hrO ha'm).1.1
  have hb2 : b' < A := (hrO hb'm).1.2
  -- the lower bound of `U` on `K'`
  obtain ⟨x0, hx0, hmin⟩ := hK'.exists_isMinOn hK'ne (hl.cont.mono fun x hx => (hrO hx).1)
  set β := l.U x0 with hβ
  have hβ0 : 0 < β := (hrO hx0).2
  have hβm : ∀ x ∈ K', β ≤ l.U x := fun x hx => hmin hx
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (half_pos hβ0)
  set Rj : ℕ → ℕ := fun j => s.R (l.φ j) with hRj
  have hRtop : Tendsto Rj atTop atTop := s.R_top.comp hl.mono.tendsto_atTop
  have hR1 : ∀ j, 1 ≤ Rj j := fun j => s.R_pos _
  set wj : ℕ → Win := fun j => s.w (l.φ j) with hwj
  -- eventual facts
  have E1 : ∀ᶠ j in atTop, ∀ z : ℤ, (z : ℝ) / Rj j ∈ K' → (wj j).lo ≤ z ∧ z ≤ (wj j).hi := by
    filter_upwards [hl.lo_lim.eventually_lt_const ha1, hl.hi_lim.eventually_const_lt hb1]
      with j h1 h2 z hz
    have hR0 : (0 : ℝ) < Rj j := by exact_mod_cast hR1 j
    have h3 := (div_lt_div_iff_of_pos_right hR0).1 (h1.trans_le (hK'I _ hz).1)
    have h4 := (div_lt_div_iff_of_pos_right hR0).1 ((hK'I _ hz).2.trans_lt h2)
    exact ⟨(by exact_mod_cast h3.le), (by exact_mod_cast h4.le)⟩
  have E2 : ∀ᶠ j in atTop, ((wj j).hi : ℝ) / Rj j ∉ K' := by
    filter_upwards [hl.hi_lim.eventually_const_lt hb1] with j h2 h
    exact absurd (hK'I _ h).2 (not_le.2 h2)
  have E3 : ∀ᶠ j in atTop, ∀ z : ℤ, (z : ℝ) / Rj j ∈ K' →
      β / 2 * (Rj j : ℝ) ^ 2 ≤ ((wj j).odo (s.ω (l.φ j)) z : ℝ) := by
    set κ := min ((A : ℝ) + a') (A - b') with hκ
    have hκ0 : 0 < κ := lt_min (by linarith) (by linarith)
    filter_upwards [hl.unif κ hκ0 (β / 2) (half_pos hβ0)] with j h z hz
    have hR0 : (0 : ℝ) < Rj j := by exact_mod_cast hR1 j
    have hx : (z : ℝ) / Rj j ∈ Set.Icc (-((A : ℝ) - κ)) ((A : ℝ) - κ) := by
      have h1 := hK'I _ hz
      have h2 : κ ≤ (A : ℝ) + a' := min_le_left _ _
      have h3 : κ ≤ (A : ℝ) - b' := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have h1 := h _ hx
    have h2 : ⌊(s.R (l.φ j) : ℝ) * ((z : ℝ) / Rj j)⌋ = z := by
      rw [show (s.R (l.φ j) : ℝ) = (Rj j : ℝ) from rfl, mul_div_cancel₀ _ hR0.ne',
        Int.floor_intCast]
    rw [h2] at h1
    have h3 := (abs_le.1 h1).1
    have h4 : β / 2 ≤ (s.u (l.φ j) z : ℝ) / (Rj j : ℝ) ^ 2 := by
      have := hβm _ hz
      change -(β / 2) ≤ (s.u (l.φ j) z : ℝ) / (Rj j : ℝ) ^ 2 - l.U ((z : ℝ) / Rj j) at h3
      linarith
    exact (le_div_iff₀ (by positivity)).1 h4
  -- the Riemann sums
  set T : ℕ → ℝ := fun j =>
    (∑ z ∈ Finset.Icc (wj j).lo (wj j).hi, g ((z : ℝ) / Rj j)) / Rj j with hT
  have hTlim : Tendsto T atTop (𝓝 (∫ x, g x)) := by
    have hdct : Tendsto (fun j => ∫ x, g ((⌊(Rj j : ℝ) * x⌋ : ℝ) / Rj j)) atTop
        (𝓝 (∫ x, g x)) := by
      refine tendsto_integral_of_dominated_convergence
        (Set.indicator (Set.Icc (-((A : ℝ) + 1)) ((A : ℝ) + 1)) fun _ => Cg) ?_ ?_ ?_ ?_
      · intro j
        exact (hg.continuous.measurable.comp ((measurable_from_top.comp
          (Int.measurable_floor.comp (measurable_const_mul _))).div_const _)).aestronglyMeasurable
      · rw [integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      · intro j
        refine Eventually.of_forall fun x => ?_
        by_cases h0 : g ((⌊(Rj j : ℝ) * x⌋ : ℝ) / Rj j) = 0
        · rw [h0, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => hCg0) x
        · have hR0 : (0 : ℝ) < Rj j := by exact_mod_cast hR1 j
          have hR1' : (1 : ℝ) ≤ Rj j := by exact_mod_cast hR1 j
          have h1 := (hgO (hg0 _ h0)).1
          have h2 : (⌊(Rj j : ℝ) * x⌋ : ℝ) / Rj j ≤ x := by
            rw [div_le_iff₀ hR0, mul_comm x]
            exact Int.floor_le _
          have h3 : x ≤ (⌊(Rj j : ℝ) * x⌋ : ℝ) / Rj j + 1 := by
            rw [div_add_one hR0.ne', le_div_iff₀ hR0, mul_comm x]
            linarith [Int.lt_floor_add_one ((Rj j : ℝ) * x)]
          rw [Set.indicator_of_mem (show x ∈ Set.Icc (-((A : ℝ) + 1)) ((A : ℝ) + 1) from
            ⟨by linarith [h1.1], by linarith [h1.2]⟩)]
          exact hCg _
      · refine Eventually.of_forall fun x => (hg.continuous.tendsto x).comp ?_
        have h0 : Tendsto (fun j => 1 / (Rj j : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_atTop_nhds_zero_nat.comp hRtop
        have h1 : Tendsto (fun j => x - 1 / (Rj j : ℝ)) atTop (𝓝 x) := by
          simpa using (tendsto_const_nhds (x := x)).sub h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun j => ?_)
          fun j => ?_
        · have hR0 : (0 : ℝ) < Rj j := by exact_mod_cast hR1 j
          show x - 1 / (Rj j : ℝ) ≤ (⌊(Rj j : ℝ) * x⌋ : ℝ) / Rj j
          rw [le_div_iff₀ hR0, sub_mul, one_div_mul_cancel hR0.ne', mul_comm x]
          linarith [Int.lt_floor_add_one ((Rj j : ℝ) * x)]
        · have hR0 : (0 : ℝ) < Rj j := by exact_mod_cast hR1 j
          show (⌊(Rj j : ℝ) * x⌋ : ℝ) / Rj j ≤ x
          rw [div_le_iff₀ hR0, mul_comm x]
          exact Int.floor_le _
    refine hdct.congr' ?_
    filter_upwards [E1] with j h1
    exact riemann_eq g (Rj j) (hR1 j) _ _ fun z hz => h1 z (hKK' (hg0 _ hz))
  -- the occupation sums
  set S : ℕ → ℝ := fun j => (∑ z ∈ Finset.Icc (wj j).lo (wj j).hi,
    ((wj j).occ (s.ω (l.φ j)) z : ℝ) * g ((z : ℝ) / Rj j)) / Rj j with hS
  have hSlim : Tendsto S atTop (𝓝 (∫ x in Set.Ioo l.a l.b, l.h x * g x)) :=
    hl.occ_lim g hg.continuous hgc
  have hD : Tendsto (fun j => S j - ρ * T j) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hA0 : (0 : ℝ) ≤ 2 * A := by positivity
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * (A : ℝ) * Cg * (1 / ((n : ℝ) + 1)) < ε / 2 := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * (A : ℝ) * Cg)
      rw [mul_zero] at h
      exact (h.eventually_lt_const (half_pos hε)).exists
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (2 * (A : ℝ) * ((1 + |ρ|) * Lg))
    rw [mul_zero] at h1
    obtain ⟨k, hk, hkr, hkε⟩ := ((hblock i n).and
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hr).and
        (h1.eventually_lt_const (half_pos hε)))).exists
    have hk' := hl.mono.tendsto_atTop.eventually hk
    filter_upwards [hk', hRtop.eventually_ge_atTop (k + 1), E1, E2, E3] with j hB hRk h1 h2 h3
    set R := Rj j with hR
    set w := wj j with hw
    set om := s.ω (l.φ j) with hom
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1 j
    set m := R / (k + 1) with hm
    have hm1 : 1 ≤ m := (Nat.one_le_div_iff (Nat.succ_pos k)).2 hRk
    have hmR : (m : ℝ) / R ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ hR0 (by positivity), one_mul]
      exact_mod_cast Nat.div_mul_le_self R (k + 1)
    have hok : w.Ok (radius A R) (M * R ^ 2) := s.ok (l.φ j)
    have hbdd : w.Bounded om (M * R ^ 2) := s.bdd (l.φ j)
    have hfin : ∀ v, sOdoV 1 w.sites (w.data om) v ≠ ⊤ := fun v =>
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hbdd v)
    set f : ℤ → ℝ := fun z => ((w.occ om z : ℝ) - ρ) * g ((z : ℝ) / R) with hf
    have hDj : S j - ρ * T j = (∑ z ∈ Finset.Icc w.lo w.hi, f z) / R := by
      simp only [hS, hT, hf, sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hw, ← hR, ← hom]
      ring
    set len := (w.hi + 1 - w.lo).toNat with hlen
    set N := len / m with hN
    have hNm : N * m ≤ len := Nat.div_mul_le_self len m
    have hlen2 : (len : ℝ) ≤ 2 * A * R := by
      have h4 : -radius A R ≤ w.lo := hok.1
      have h5 : w.hi ≤ radius A R := hok.2.2.2.1
      have h6 : (len : ℤ) ≤ 2 * A * R := by
        unfold radius at h4 h5
        have : (0 : ℤ) ≤ 2 * A * R := by positivity
        rw [hlen]
        rcases le_total 0 (w.hi + 1 - w.lo) with h7 | h7
        · rw [Int.toNat_of_nonneg h7]
          linarith
        · rw [Int.toNat_of_nonpos h7]
          exact_mod_cast this
      exact_mod_cast h6
    -- the remainder does not meet the support
    have hrest : ∑ n ∈ Finset.range len, f (w.lo + n)
        = ∑ n ∈ Finset.range (N * m), f (w.lo + n) := by
      refine (Finset.sum_subset (Finset.range_subset_range.2 hNm) fun p hp hp' => ?_).symm
      rw [Finset.mem_range] at hp hp'
      have h0 : g (((w.lo + p : ℤ) : ℝ) / R) = 0 := by
        by_contra h0
        refine h2 (Metric.mem_cthickening_of_dist_le _ (((w.lo + p : ℤ) : ℝ) / R) r K
          (hg0 _ h0) ?_)
        have h4 : len < N * m + m := by
          have := Nat.mod_add_div len m
          have h5 := Nat.mod_lt len (show 0 < m by omega)
          rw [hN, mul_comm]
          omega
        have h5 : w.lo + p ≤ w.hi := by omega
        have h6 : w.hi ≤ w.lo + p + m := by omega
        rw [Real.dist_eq, ← sub_div, abs_of_nonneg (div_nonneg
          (sub_nonneg.2 (by exact_mod_cast h5)) hR0.le)]
        refine le_trans ?_ (hmR.trans hkr.le)
        refine div_le_div_of_nonneg_right ?_ hR0.le
        rw [sub_le_iff_le_add']
        exact_mod_cast h6
      simp only [hf, h0, mul_zero]
    -- one block
    set Bd : ℝ := (m : ℝ) * (Cg * (1 / ((n : ℝ) + 1)) + (1 + |ρ|) * Lg * (1 / ((k : ℝ) + 1)))
      with hBd
    have hBd0 : 0 ≤ Bd := by positivity
    have hblk : ∀ t < N, |∑ p ∈ Finset.range m, f (w.lo + ((t * m + p : ℕ) : ℤ))| ≤ Bd := by
      intro t ht
      set c : ℤ := w.lo + ((t * m : ℕ) : ℤ) with hc
      have hcp : ∀ p : ℕ, w.lo + ((t * m + p : ℕ) : ℤ) = c + p := fun p => by
        rw [hc]; push_cast; ring
      simp only [hcp]
      by_cases h0 : ∀ p < m, g (((c + p : ℤ) : ℝ) / R) = 0
      · rw [Finset.sum_eq_zero fun p hp => by
          simp only [hf, h0 p (Finset.mem_range.1 hp), mul_zero], abs_zero]
        exact hBd0
      push Not at h0
      obtain ⟨p0, hp0, hg1⟩ := h0
      set y : ℝ := ((c + p0 : ℤ) : ℝ) / R with hy
      have hyK : y ∈ K := hg0 _ hg1
      have hclose : ∀ p < m, dist (((c + p : ℤ) : ℝ) / R) y ≤ 1 / ((k : ℝ) + 1) := by
        intro p hp
        refine le_trans ?_ hmR
        rw [Real.dist_eq, hy, ← sub_div, abs_div, abs_of_pos hR0]
        refine div_le_div_of_nonneg_right ?_ hR0.le
        have h4 : |((c + p : ℤ)) - (c + p0)| ≤ (m : ℤ) := by
          rw [abs_le]; omega
        exact_mod_cast h4
      have hinK' : ∀ p < m, ((c + p : ℤ) : ℝ) / R ∈ K' := fun p hp =>
        Metric.mem_cthickening_of_dist_le _ y r K hyK ((hclose p hp).trans hkr.le)
      have htm : t * m + m ≤ len := by
        have h4 := Nat.mul_le_mul_right m (Nat.succ_le_of_lt ht)
        rw [Nat.succ_mul] at h4
        exact h4.trans hNm
      have hc1 : w.lo ≤ c := by
        rw [hc]; exact le_add_of_nonneg_right (Int.natCast_nonneg _)
      have hc2 : c + m - 1 ≤ w.hi := by
        rw [hc]; omega
      obtain ⟨v, hv1, hv2, hv3, hv4, hv5, hv6⟩ :=
        block F OB OR w om _ _ hok hbdd c m hm1 hc1 hc2
      have hBk : |(∑ z ∈ Finset.Icc v.lo v.hi, (v.occ om z : ℝ)) / (m : ℝ) - ρ|
          ≤ 1 / ((n : ℝ) + 1) := by
        have h4 : -radius A R ≤ w.lo := hok.1
        have h5 : w.hi ≤ radius A R := hok.2.2.2.1
        unfold radius at h4 h5
        refine hB hm1 v (by rw [hv1]; linarith) (by rw [hv2]; linarith) (by rw [hv1, hv2, ← hm]; ring)
          hv3 hv4 hv5 fun z hz => ?_
        rw [hv1, hv2, Finset.mem_Icc] at hz
        obtain ⟨p, rfl⟩ : ∃ p : ℕ, z = c + p := ⟨(z - c).toNat, by omega⟩
        have h6 := h3 _ (hinK' p (by omega))
        rw [(hv6 _ hz.1 hz.2).1]
        refine le_trans (mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)) h6
      have hsum : ∑ z ∈ Finset.Icc v.lo v.hi, (v.occ om z : ℝ)
          = ∑ p ∈ Finset.range m, (w.occ om (c + p) : ℝ) := by
        rw [sum_Icc_shift, hv1, hv2, show (c + (m : ℤ) - 1 + 1 - c).toNat = m by omega]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_range] at hp
        rw [(hv6 (c + p) (by omega) (by omega)).2]
      rw [hsum] at hBk
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hdev : |∑ p ∈ Finset.range m, ((w.occ om (c + p) : ℝ) - ρ)|
          ≤ 1 / ((n : ℝ) + 1) * m := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [div_sub' hm0.ne', abs_div, abs_of_pos hm0, div_le_iff₀ hm0] at hBk
        exact hBk
      have hsplit : ∑ p ∈ Finset.range m, f (c + p)
          = (∑ p ∈ Finset.range m, ((w.occ om (c + p) : ℝ) - ρ)) * g y
            + ∑ p ∈ Finset.range m, ((w.occ om (c + p) : ℝ) - ρ)
                * (g (((c + p : ℤ) : ℝ) / R) - g y) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [hf]
        ring
      have hA1 : |(∑ p ∈ Finset.range m, ((w.occ om (c + p) : ℝ) - ρ)) * g y|
          ≤ (m : ℝ) * (Cg * (1 / ((n : ℝ) + 1))) := by
        rw [abs_mul]
        refine (mul_le_mul hdev ((Real.norm_eq_abs _).symm.le.trans (hCg y)) (abs_nonneg _)
          (by positivity)).trans_eq ?_
        ring
      have hA2 : |∑ p ∈ Finset.range m, ((w.occ om (c + p) : ℝ) - ρ)
            * (g (((c + p : ℤ) : ℝ) / R) - g y)|
          ≤ (m : ℝ) * ((1 + |ρ|) * Lg * (1 / ((k : ℝ) + 1))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((1 + |ρ|) * Lg * (1 / ((k : ℝ) + 1)))
          fun p hp => ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
        rw [Finset.mem_range] at hp
        have hocc : w.occ om (c + p) ≤ 1 :=
          (WinBalance_holds F OB w om hfin (c + p) (by omega) (by omega)).1
        have h4 : |(w.occ om (c + p) : ℝ) - ρ| ≤ 1 + |ρ| := by
          refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
          rw [Nat.abs_cast]
          exact_mod_cast hocc
        have h5 : |g (((c + p : ℤ) : ℝ) / R) - g y| ≤ Lg * (1 / ((k : ℝ) + 1)) := by
          rw [← Real.dist_eq]
          exact (hLg.dist_le_mul _ _).trans
            (mul_le_mul_of_nonneg_left (hclose p hp) Lg.coe_nonneg)
        rw [abs_mul, mul_assoc (1 + |ρ|)]
        exact mul_le_mul h4 h5 (abs_nonneg _) (by positivity)
      rw [hsplit, hBd, mul_add]
      exact (abs_add_le _ _).trans (add_le_add hA1 hA2)
    have htot := sum_blocks (fun p => f (w.lo + (p : ℤ))) m Bd N hblk
    rw [Real.dist_eq, sub_zero, hDj, sum_Icc_shift, ← hlen, hrest, abs_div, abs_of_pos hR0,
      div_lt_iff₀ hR0]
    refine htot.trans_lt ?_
    have h4 : (N : ℝ) * m ≤ 2 * A * R := le_trans (by exact_mod_cast hNm) hlen2
    set E : ℝ := Cg * (1 / ((n : ℝ) + 1)) + (1 + |ρ|) * Lg * (1 / ((k : ℝ) + 1)) with hE
    have hE0 : 0 ≤ E := by positivity
    have h5 : 2 * (A : ℝ) * E < ε := by
      have e : 2 * (A : ℝ) * E = 2 * A * Cg * (1 / ((n : ℝ) + 1))
          + 2 * A * ((1 + |ρ|) * Lg) * (1 / ((k : ℝ) + 1)) := by
        rw [hE]; ring
      rw [e]
      linarith
    calc (N : ℝ) * Bd = (N : ℝ) * m * E := by rw [hBd]; ring
      _ ≤ 2 * A * R * E := mul_le_mul_of_nonneg_right h4 hE0
      _ = 2 * A * E * R := by ring
      _ < ε * R := mul_lt_mul_of_pos_right h5 hR0
  -- conclusion
  have hlim : (∫ x in Set.Ioo l.a l.b, l.h x * g x) - ρ * ∫ x, g x = 0 :=
    tendsto_nhds_unique (hSlim.sub (hTlim.const_mul ρ)) hD
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have hhg : Integrable fun x => l.h x * g x := by
    refine hgi.bdd_mul (c := 1) hl.meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hl.dens x).1]
    exact (hl.dens x).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    have : g x = 0 := by
      by_contra h
      exact hx (hOab (hgO (hg0 x h)))
    rw [this, mul_zero], ← integral_const_mul, ← integral_sub hhg (hgi.const_mul ρ)] at hlim
  rw [← hlim]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  ring

end ArwPaired
