/-
Activated random walk in dimension one: the box bound, lines 796-805, by induction on the length.

At a length of at least `2/γ` the estimate about zero follows from the moved estimate at the
length `⌊γ n⌋`, the anchors and the comparison with them. The bounded lengths are separate.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open MeasureTheory
open scoped ENNReal

namespace ArwHyper

theorem BoxBoundStmt_holds (𝓜 : Set Model) : BoxBoundStmt 𝓜 := by
  intro hmove hanchor hstep hsmallo hchange hcoarse hsolve hshift hcut hone lam b B hlam hb hbB hB
  have hc : Consts 𝓜 lam b B := ⟨hlam, hb, hbB, hB⟩
  obtain ⟨C1, hC1, hmv⟩ := hmove hchange lam b B hc
  obtain ⟨CA, hCA, hanc⟩ := hanchor hchange lam b B hc
  obtain ⟨γ, hγ, hγ8, hst⟩ := hstep hsolve hshift hcut hone lam b B hc C1 CA hC1 hCA
  have hγ1 : γ ≤ 1 := by linarith only [hγ8]
  set C0 : ℝ := γ ^ (-(b / 2)) with hC0def
  have hC0 : 1 ≤ C0 :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ hγ1 (by linarith only [hb])
  have hH : 1 ≤ γ ^ (-10 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ hγ1 (by norm_num)
  obtain ⟨Qs, hs⟩ := hst γ hγ le_rfl
  obtain ⟨Qa, ha⟩ := hanc γ hγ hγ8
  obtain ⟨Qm, hm⟩ := hmv (γ ^ (-10 : ℝ)) C0 hH hC0
  obtain ⟨Qb, hsm⟩ := hsmallo hcoarse lam b B hc ⌈2 / γ⌉₊ C0 hC0
  set Qmin : ℝ := max Qs (max Qa (max Qm Qb)) with hQmin
  have hind : ∀ (Q : ℕ → ℝ), Qmin ≤ Q 1 → ∀ n : ℕ, 1 ≤ n → ScalesUpTo lam b B Q n →
      BoxOriginAt lam Q n C0 := by
    intro Q hQ n
    have hQs : Qs ≤ Q 1 := (le_max_left _ _).trans hQ
    have hQa : Qa ≤ Q 1 := (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
    have hQm : Qm ≤ Q 1 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
    have hQb : Qb ≤ Q 1 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn1 hsc
      by_cases hn : 2 / γ ≤ (n : ℝ)
      · have hγn : 2 ≤ γ * n := by
          rw [div_le_iff₀ hγ] at hn
          linarith only [hn]
        have hr1 : 1 ≤ ⌊γ * n⌋₊ := Nat.le_floor (by push_cast; linarith only [hγn])
        have hrn : ⌊γ * n⌋₊ < n := by
          have h1 : (⌊γ * n⌋₊ : ℝ) ≤ γ * n := Nat.floor_le (by positivity)
          have h2 : γ * n ≤ 1 / 8 * n := mul_le_mul_of_nonneg_right hγ8 (by positivity)
          have h3 : (⌊γ * n⌋₊ : ℝ) < n := by linarith only [h1, h2, hγn]
          exact_mod_cast h3
        have hscr : ScalesUpTo lam b B Q ⌊γ * n⌋₊ :=
          ⟨fun m h1 h2 => hsc.pos m h1 (h2.trans hrn.le),
            fun i m h1 h2 h3 => hsc.ratio i m h1 h2 (h3.trans hrn.le),
            fun m h1 h2 θ => hsc.moment m h1 (h2.trans hrn.le) θ⟩
        have hmoved := hm _ Q hr1 hscr hQm (ih _ hrn hr1 hscr)
        intro θ t ht
        refine (hs n Q hn hsc hQs hmoved θ t ht).trans ?_
        refine (add_le_add (ha n Q hn hsc hQa θ t ht) le_rfl).trans (le_of_eq ?_)
        have he : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      · have hle : n ≤ ⌈2 / γ⌉₊ := by
          have : (n : ℝ) ≤ ⌈2 / γ⌉₊ := (not_le.1 hn).le.trans (Nat.le_ceil _)
          exact_mod_cast this
        exact hsm n Q hn1 hle hsc hQb
  refine ⟨C1 * C0, mul_pos hC1 (lt_of_lt_of_le one_pos hC0), fun H hH1 => ?_⟩
  obtain ⟨QH, hQH⟩ := hmv H C0 hH1 hC0
  refine ⟨max Qmin QH, fun n Q hn1 hsc hQ => ?_⟩
  exact hQH n Q hn1 hsc ((le_max_right _ _).trans hQ)
    (hind Q ((le_max_left _ _).trans hQ) n hn1 hsc)

end ArwHyper

#print axioms ArwHyper.BoxBoundStmt_holds
