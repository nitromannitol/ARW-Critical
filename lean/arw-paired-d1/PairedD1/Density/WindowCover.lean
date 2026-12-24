/-
l.311: a tall piece of any interval gives a tall window. The odometer at the origin is positive,
so the origin lies in the interval, and by the dichotomy the odometer is finite everywhere. The
window is the part of the interval within distance `A R - 1`; the particles which jump in from
outside are counted at its ends, and there are at most `M R²` of them.
-/
import PairedD1.Density.Dichotomy
import PairedD1.Density.WinBalance

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

lemma WindowCover_eta (x : Site 1) : pt (x 0) = x := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

lemma WindowCover_box (n : ℕ) (k : ℤ) (h1 : -(n : ℤ) ≤ k) (h2 : k ≤ n) : pt k ∈ box 1 n :=
  Fintype.mem_piFinset.2 fun _ => Finset.mem_Icc.2 ⟨h1, h2⟩

/-- The added source, restricted to the window, as an interval of the form used by `Win`. -/
lemma WindowCover_source (S : Finset (Site 1)) (hS : IsInterval ↑S) (lo hi : ℤ) :
    ∃ (qlo : ℤ) (qlen : ℕ),
      (∀ k, lo ≤ k → k ≤ hi → (pt k ∈ lineIcc qlo (qlo + qlen - 1) ↔ pt k ∈ S)) ∧
      (qlen ≠ 0 → lo ≤ qlo ∧ qlo + qlen ≤ hi + 1) ∧ (S = ∅ → qlen = 0) := by
  set Q : Finset ℤ := (Finset.Icc lo hi).filter fun k => pt k ∈ S with hQ
  rcases Q.eq_empty_or_nonempty with h | h
  · refine ⟨0, 0, fun k h1 h2 => ?_, fun h0 => absurd rfl h0, fun _ => rfl⟩
    rw [WinBalance_mem]
    constructor
    · intro hk
      push_cast at hk
      omega
    · intro hk
      have : k ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hk⟩
      rw [h] at this
      simp at this
  · have hQm : ∀ k ∈ Q, (lo ≤ k ∧ k ≤ hi) ∧ pt k ∈ S := by
      intro k hk
      rw [hQ, Finset.mem_filter, Finset.mem_Icc] at hk
      exact hk
    have hmin := hQm _ (Q.min'_mem h)
    have hmax := hQm _ (Q.max'_mem h)
    have hle : Q.min' h ≤ Q.max' h := Q.min'_le _ (Q.max'_mem h)
    have hlen : ((Q.max' h - Q.min' h + 1).toNat : ℤ) = Q.max' h - Q.min' h + 1 := by omega
    refine ⟨Q.min' h, (Q.max' h - Q.min' h + 1).toNat, fun k h1 h2 => ?_, fun _ => ?_, fun h0 => ?_⟩
    · rw [WinBalance_mem, hlen]
      constructor
      · intro hk
        exact hS (pt (Q.min' h)) hmin.2 (pt (Q.max' h)) hmax.2 (pt k) hk.1 (by
          show k ≤ Q.max' h
          omega)
      · intro hk
        have : k ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hk⟩
        have h3 := Q.min'_le _ this
        have h4 := Q.le_max' _ this
        omega
    · rw [hlen]
      omega
    · have h5 := hmin.2
      rw [h0] at h5
      simp at h5

/-- The particles which jump into an interval from outside arrive at its two ends. -/
lemma WindowCover_outside (a : Site 1 → ℕ → Fin 1 × Bool) (u : Site 1 → ℕ) (lo hi k : ℤ)
    (h1 : lo ≤ k) (h2 : k ≤ hi) :
    arrivals a u ((nbrs (pt k)).filter fun y => y ∉ lineIcc lo hi) (pt k)
      = (if k = lo then ((Finset.range (u (pt (lo - 1)))).filter fun j =>
          (a (pt (lo - 1)) j).2 = true).card else 0)
        + (if k = hi then ((Finset.range (u (pt (hi + 1)))).filter fun j =>
          ¬ (a (pt (hi + 1)) j).2 = true).card else 0) := by
  have hne : pt (k - 1) ≠ pt (k + 1) := by
    rw [Ne, WinBalance_pt_inj]; omega
  have hL : pt (k - 1) ∉ lineIcc lo hi ↔ k = lo := by rw [WinBalance_mem]; omega
  have hR : pt (k + 1) ∉ lineIcc lo hi ↔ k = hi := by rw [WinBalance_mem]; omega
  unfold arrivals
  rw [Finset.sum_filter, WinBalance_nbrs, Finset.sum_pair hne, WinBalance_fromLeft,
    WinBalance_fromRight]
  simp only [hL, hR]
  refine congrArg₂ (· + ·) ?_ ?_
  · split_ifs with h
    · rw [h]
    · rfl
  · split_ifs with h
    · rw [h]
    · rfl

/-- The window of a tall piece. -/
lemma WindowCover_win (F : ArwSOdo.SOdoFacts 1) (OB : OdoBasic) (OR : OdoRestrict) (A M R : ℕ)
    (hA : 1 ≤ A) (hR : 1 ≤ R) (ω : SStacks 1) (S : Finset (Site 1)) (hS : IsInterval ↑S)
    (V : Set (Site 1)) (hV : IsInterval V)
    (hD : ∀ (ν : Site 1 → ℕ) (x y : Site 1), x ∈ V → y ∈ V →
      odoOn V (ν, ω.2) x = ⊤ → odoOn V (ν, ω.2) y = ⊤)
    (hT : Tall (odoOn V (addTwo S ω)) A M R) :
    ∃ w : Win, w.Ok (radius A R) (M * R ^ 2) ∧ w.Bounded ω (M * R ^ 2) ∧
      ((R ^ 2 : ℕ) : ℕ∞) ≤ sOdoV 1 w.sites (w.data ω) (pt 0) ∧ (S = ∅ → w.qlen = 0) ∧
      ((∀ k, -radius A R ≤ k → k ≤ radius A R → pt k ∈ V) →
        w.lo = -radius A R ∧ w.hi = radius A R) := by
  set L : ℤ := radius A R with hL
  have hAR : 1 ≤ A * R := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hL' : L = ((A * R : ℕ) : ℤ) - 1 := by
    rw [hL]; unfold radius; push_cast; ring
  have hL0 : 0 ≤ L := by omega
  set ω' := addTwo S ω with hω'
  obtain ⟨htall, hbound⟩ := hT
  have e0 : pt 0 = (0 : Site 1) := rfl
  rw [← e0] at htall
  -- the origin lies in `V` and the odometer is finite everywhere
  have h0V : pt 0 ∈ V := by
    by_contra h
    rw [OB.2.2.2 V ω' _ h] at htall
    have : R ^ 2 = 0 := by exact_mod_cast le_antisymm htall bot_le
    exact absurd this (pow_ne_zero _ (by omega))
  have hfin : ∀ x, odoOn V ω' x ≠ ⊤ := by
    intro x hx
    by_cases hxV : x ∈ V
    · have h1 := hD ω'.1 x (pt 0) hxV h0V hx
      have h2 := hbound (pt 0) (WindowCover_box _ _ (by omega) (by omega))
      rw [show (ω'.1, ω.2) = ω' from rfl] at h1
      rw [h1] at h2
      exact absurd (top_le_iff.1 h2) (ENat.natCast_ne_top _)
    · rw [OB.2.2.2 V ω' x hxV] at hx
      exact ENat.zero_ne_top hx
  -- the window
  set W : Finset ℤ := (Finset.Icc (-L) L).filter fun k => pt k ∈ V with hW
  have h0W : (0 : ℤ) ∈ W :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hL0⟩, h0V⟩
  have hne : W.Nonempty := ⟨0, h0W⟩
  obtain ⟨lo, hlo⟩ : ∃ l, l = W.min' hne := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ l, l = W.max' hne := ⟨_, rfl⟩
  have hlo0 : lo ≤ 0 := hlo ▸ W.min'_le _ h0W
  have hhi0 : 0 ≤ hi := hhi ▸ W.le_max' _ h0W
  have hWm : ∀ k ∈ W, (-L ≤ k ∧ k ≤ L) ∧ pt k ∈ V := by
    intro k hk
    rw [hW, Finset.mem_filter, Finset.mem_Icc] at hk
    exact hk
  have hlomem : (-L ≤ lo ∧ lo ≤ L) ∧ pt lo ∈ V := hWm _ (hlo ▸ W.min'_mem hne)
  have hhimem : (-L ≤ hi ∧ hi ≤ L) ∧ pt hi ∈ V := hWm _ (hhi ▸ W.max'_mem hne)
  have hmemV : ∀ k, lo ≤ k → k ≤ hi → pt k ∈ V := fun k h1 h2 =>
    hV (pt lo) hlomem.2 (pt hi) hhimem.2 (pt k) h1 h2
  have hinW : ∀ k, -L ≤ k → k ≤ L → pt k ∈ V → lo ≤ k ∧ k ≤ hi := by
    intro k h1 h2 h3
    have : k ∈ W := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, h3⟩
    exact ⟨hlo ▸ W.min'_le _ this, hhi ▸ W.le_max' _ this⟩
  obtain ⟨qlo, qlen, hq1, hq2, hq3⟩ := WindowCover_source S hS lo hi
  obtain ⟨u, hu⟩ : ∃ u : Site 1 → ℕ, u = fun y => (odoOn V ω' y).toNat := ⟨_, rfl⟩
  have huv : ∀ y, u y = (odoOn V ω' y).toNat := fun y => congrFun hu y
  obtain ⟨inL, hinL⟩ : ∃ n : ℕ, n = ((Finset.range (u (pt (lo - 1)))).filter fun j =>
    (ω.2 (pt (lo - 1)) j).2 = true).card := ⟨_, rfl⟩
  obtain ⟨inR, hinR⟩ : ∃ n : ℕ, n = ((Finset.range (u (pt (hi + 1)))).filter fun j =>
    ¬ (ω.2 (pt (hi + 1)) j).2 = true).card := ⟨_, rfl⟩
  set w : Win := ⟨lo, hi, inL, inR, qlo, qlen⟩ with hw
  have hsites : ∀ k, pt k ∈ w.sites ↔ lo ≤ k ∧ k ≤ hi := fun k => WinBalance_mem _ _ _
  have hsite : ∀ x ∈ w.sites, ∃ k, x = pt k ∧ lo ≤ k ∧ k ≤ hi := by
    intro x hx
    rw [← WindowCover_eta x] at hx
    exact ⟨x 0, (WindowCover_eta x).symm, (hsites _).1 hx⟩
  have hsub : (↑w.sites : Set (Site 1)) ⊆ V := by
    intro x hx
    obtain ⟨k, rfl, h1, h2⟩ := hsite x hx
    exact hmemV k h1 h2
  -- the particles which enter are bounded, and there are none inside `[-L, L]`
  have hout : ∀ m : ℤ, -L ≤ m → m ≤ L → ¬ (lo ≤ m ∧ m ≤ hi) → u (pt m) = 0 := by
    intro m h1 h2 h3
    rw [huv, OB.2.2.2 V ω' _ (fun h => h3 (hinW m h1 h2 h))]
    rfl
  have hule : ∀ m : ℤ, -((A * R : ℕ) : ℤ) ≤ m → m ≤ (A * R : ℕ) → u (pt m) ≤ M * R ^ 2 := by
    intro m h1 h2
    have h3 := hbound (pt m) (WindowCover_box _ _ h1 h2)
    rw [← ENat.natCast_toNat (hfin _), ← huv] at h3
    exact_mod_cast h3
  have hinLle : inL ≤ u (pt (lo - 1)) := by
    rw [hinL]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hinRle : inR ≤ u (pt (hi + 1)) := by
    rw [hinR]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hok : w.Ok L (M * R ^ 2) := by
    refine ⟨hlomem.1.1, hlo0, hhi0, hhimem.1.2, ?_, ?_, ?_, ?_, hq2⟩
    · exact hinLle.trans (hule _ (by have := hlomem.1.1; omega) (by omega))
    · exact hinRle.trans (hule _ (by omega) (by have := hhimem.1.2; omega))
    · intro h
      change -L < lo at h
      have h0 := hout (lo - 1) (by omega) (by omega) (by omega)
      show inL = 0
      omega
    · intro h
      change hi < L at h
      have h0 := hout (hi + 1) (by omega) (by omega) (by omega)
      show inR = 0
      omega
  -- the window stabilizes as inside `V`
  have hdata : ∀ x ∈ w.sites, (w.data ω).1 x
      = ω'.1 x + arrivals ω'.2 u ((nbrs x).filter fun y => y ∉ w.sites) x := by
    intro x hx
    obtain ⟨k, rfl, h1, h2⟩ := hsite x hx
    have hsrc : (addTwo (lineIcc qlo (qlo + qlen - 1)) ω).1 (pt k) = ω'.1 (pt k) := by
      show ω.1 (pt k) + _ = ω.1 (pt k) + _
      simp only [hq1 k h1 h2]
    have ha : ω'.2 = ω.2 := rfl
    have hS' : w.sites = lineIcc lo hi := rfl
    have hd : (w.data ω).1 (pt k) = (addTwo (lineIcc qlo (qlo + qlen - 1)) ω).1 (pt k)
        + (if pt k = pt lo then inL else 0) + (if pt k = pt hi then inR else 0) := rfl
    rw [hd, hsrc, hS', ha, WindowCover_outside ω.2 u lo hi k h1 h2, ← hinL, ← hinR, ← add_assoc]
    simp only [WinBalance_pt_inj]
  have hodo : ∀ x ∈ w.sites, sOdoV 1 w.sites (w.data ω) x = odoOn V ω' x := by
    intro x hx
    have h1 := (OR V w.sites ω' hsub hfin x hx).1
    rw [← hu] at h1
    rw [← h1]
    exact Dichotomy_congr ω.2 w.sites _ _ hdata x
  refine ⟨w, hok, ?_, ?_, hq3, ?_⟩
  · intro v
    by_cases hv : v ∈ w.sites
    · rw [hodo v hv]
      obtain ⟨k, rfl, h1, h2⟩ := hsite v hv
      exact hbound _ (WindowCover_box _ _ (by have := hlomem.1.1; omega)
        (by have := hhimem.1.2; omega))
    · rw [F.outside w.sites (w.data ω) v hv]
      exact bot_le
  · rw [hodo _ ((hsites 0).2 ⟨hlo0, hhi0⟩)]
    exact htall
  · intro h
    have h1 := hinW (-L) le_rfl (by omega) (h _ le_rfl (by omega))
    have h2 := hinW L (by omega) le_rfl (h _ (by omega) le_rfl)
    exact ⟨le_antisymm h1.1 hlomem.1.1, le_antisymm hhimem.1.2 h2.2⟩

theorem WindowCover_holds : WindowCover := by
  intro F OB OR hDich r A M R hA _ hR
  have hae : ∀ᵐ ω ∂pileLaw r, ∀ V : Set (Site 1), IsInterval V → ∀ (ν : Site 1 → ℕ) (x y : Site 1),
      x ∈ V → y ∈ V → odoOn V (ν, ω.2) x = ⊤ → odoOn V (ν, ω.2) y = ⊤ :=
    Measure.quasiMeasurePreserving_snd.ae (hDich F OB)
  have hzero : ∀ ω : SStacks 1, addTwo ∅ ω = ω := by
    intro ω
    unfold addTwo
    simp
  have hempty : IsInterval (↑(∅ : Finset (Site 1)) : Set (Site 1)) := by
    intro x hx
    simp at hx
  constructor
  · refine measure_mono_ae ?_
    filter_upwards [hae] with ω h hω
    obtain ⟨V, hV, hT⟩ := hω
    obtain ⟨w, h1, h2, h3, h4, -⟩ := WindowCover_win F OB OR A M R hA hR ω ∅ hempty V hV
      (h V hV) (by rwa [hzero])
    exact ⟨w, h1, h2, h3, h4 rfl⟩
  · refine measure_mono_ae ?_
    filter_upwards [hae] with ω h hω
    obtain ⟨V, hV, hbox, S, hS, hT⟩ := hω
    obtain ⟨w, h1, h2, h3, -, h5⟩ := WindowCover_win F OB OR A M R hA hR ω S hS V hV (h V hV) hT
    have hL : radius A R ≤ (A * R : ℕ) := by
      unfold radius; push_cast; omega
    obtain ⟨h6, h7⟩ := h5 fun k hk1 hk2 =>
      hbox (WindowCover_box _ _ (by omega) (by omega))
    exact ⟨w, h1, h2, h3, h6, h7⟩

end ArwPaired
