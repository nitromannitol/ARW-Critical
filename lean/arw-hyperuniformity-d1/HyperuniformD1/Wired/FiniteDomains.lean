import HyperuniformD1.Wired.Statements
import HyperuniformD1.FirstBound.RestrictFinite

/-!
`AllDomains`: the count in an interval, in every finite domain.

The count differs from `m` by more than `a` only if it is above `m + a` or below `m - a`. The first
event is increasing, so under `π_V` it is at most as probable as under the limit. The second is
decreasing, so it is at most as probable as under the law on the interval itself, which does not
change when the interval is translated to `{1, ..., n}`.
-/

open Filter MeasureTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology

namespace ArwHyper.Wired

open P1RestrictFiniteAux (site mem_seg)

private lemma AllDomains_cnt_mono {n : ℕ} {u v : Fin n → Bool} (h : u ≤ v) : cnt u ≤ cnt v := by
  unfold cnt
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have := h i
  rw [hi] at this
  exact top_le_iff.1 this

/-- The count in `seg x n` of a pattern on a larger set, read along the interval. -/
private lemma AllDomains_countIn (V : Finset (Site 1)) (x : ℤ) (n : ℕ) (hV : seg x n ⊆ V)
    (y : V → Bool) :
    countIn V (seg x n) y
      = cnt (fun i : Fin n => y ⟨(site x n i : Site 1), hV (site x n i).2⟩) := by
  unfold countIn cnt
  symm
  refine Finset.card_bij (fun i _ => (⟨(site x n i : Site 1), hV (site x n i).2⟩ : V)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨(site x n i).2, hi⟩
  · intro i _ j _ h
    have := congrArg (fun v : V => (v : Site 1) 0) h
    change x + (i.1 : ℤ) = x + (j.1 : ℤ) at this
    exact Fin.ext (by omega)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hvI, hvy⟩ := hv
    rw [mem_seg] at hvI
    have hb : ((v : Site 1) 0 - x).toNat < n := by omega
    have e : (⟨(site x n ⟨_, hb⟩ : Site 1), hV (site x n ⟨_, hb⟩).2⟩ : V) = v := by
      apply Subtype.ext
      funext j
      rw [Subsingleton.elim j 0]
      show x + ((((v : Site 1) 0 - x).toNat : ℕ) : ℤ) = (v : Site 1) 0
      omega
    refine ⟨⟨_, hb⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e⟩
    show y ⟨(site x n ⟨_, hb⟩ : Site 1), hV (site x n ⟨_, hb⟩).2⟩ = true
    rw [e]
    exact hvy

private lemma AllDomains_countZ (x : ℤ) (n : ℕ) (ω : Site 1 → Bool) :
    countZ (seg x n) ω = cnt (fun i : Fin n => ω (site x n i : Site 1)) := by
  unfold countZ seg cnt
  rw [Finset.filter_map, Finset.card_map]
  symm
  refine Finset.card_bij (fun i _ => x + (i.1 : ℤ)) ?_ ?_ ?_
  · intro i hi
    have h2 := i.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_Ico, Function.comp_apply]
    exact ⟨⟨by omega, by omega⟩, hi⟩
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_Ico, Function.comp_apply] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    have hz' : x + ((z - x).toNat : ℤ) = z := by omega
    refine ⟨⟨(z - x).toNat, by omega⟩, ?_, hz'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show ω (fun _ => x + ((z - x).toNat : ℤ)) = true
    rw [hz']
    exact h3

theorem AllDomains_holds : AllDomains := by
  classical
  intro lam hlam μ hμ V x n hV m a
  have : IsProbabilityMeasure μ := hμ.1
  set B : Set (seg x n → Bool) := {z | m + a < (cnt (z ∘ site x n) : ℝ)} with hB
  set D : Set (Fin n → Bool) := {u | (cnt u : ℝ) < m - a} with hD
  have hcnt : ∀ u v : Fin n → Bool, u ≤ v → (cnt u : ℝ) ≤ cnt v := fun u v h => by
    exact_mod_cast AllDomains_cnt_mono h
  have hsplit : tailV lam V (seg x n) m a
      ≤ (∑ y : V → Bool, (if (y ∘ fun w : seg x n => (⟨w, hV w.2⟩ : V)) ∈ B then (1 : ℝ) else 0)
            * wired 1 lam V y)
        + ∑ y : V → Bool,
            (if (y ∘ fun w : seg x n => (⟨w, hV w.2⟩ : V)) ∘ site x n ∈ D then (1 : ℝ) else 0)
              * wired 1 lam V y := by
    unfold tailV
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have h0 : 0 ≤ wired 1 lam V y := (family_wired le_rfl hlam).nonneg V y
    have hind : ∀ (p : Prop) [Decidable p], 0 ≤ (if p then (1 : ℝ) else 0) * wired 1 lam V y :=
      fun p _ => mul_nonneg (by split_ifs <;> norm_num) h0
    have hc : countIn V (seg x n) y
        = cnt ((y ∘ fun w : seg x n => (⟨w, hV w.2⟩ : V)) ∘ site x n) :=
      AllDomains_countIn V x n hV y
    rw [hc]
    by_cases h : a < |(cnt ((y ∘ fun w : seg x n => (⟨w, hV w.2⟩ : V)) ∘ site x n) : ℝ) - m|
    · rw [ite_eq_left h]
      rcases lt_abs.1 h with h1 | h1
      · have hm : (y ∘ fun w : seg x n => (⟨w, hV w.2⟩ : V)) ∈ B := by
          show m + a < (cnt ((y ∘ fun w : seg x n => (⟨w, hV w.2⟩ : V)) ∘ site x n) : ℝ)
          linarith
        rw [ite_eq_left hm, one_mul]
        exact le_add_of_nonneg_right (hind _)
      · have hm : (y ∘ fun w : seg x n => (⟨w, hV w.2⟩ : V)) ∘ site x n ∈ D := by
          show (cnt ((y ∘ fun w : seg x n => (⟨w, hV w.2⟩ : V)) ∘ site x n) : ℝ) < m - a
          linarith
        rw [ite_eq_left hm, one_mul]
        exact le_add_of_nonneg_left (hind _)
    · rw [ite_eq_right h]
      exact add_nonneg (hind _) (hind _)
  -- the upper tail is below its probability under the limit
  have hup : (∑ y : V → Bool,
        (if (y ∘ fun w : seg x n => (⟨w, hV w.2⟩ : V)) ∈ B then (1 : ℝ) else 0) * wired 1 lam V y)
      ≤ tailZ μ (seg x n) m a := by
    have hBu : IsUpperSet B := fun z z' h hz =>
      lt_of_lt_of_le hz (hcnt _ _ fun i => h _)
    refine (P1RestrictFiniteAux.sum_le_limit hlam hμ hV B hBu).trans ?_
    unfold tailZ
    refine measureReal_mono fun ω hω => ?_
    have h : m + a < (countZ (seg x n) ω : ℝ) := by
      rw [AllDomains_countZ]
      exact hω
    show a < |(countZ (seg x n) ω : ℝ) - m|
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  -- the lower tail is below its probability on the interval, translated to `{1, ..., n}`
  have hlow : (∑ y : V → Bool,
        (if (y ∘ fun w : seg x n => (⟨w, hV w.2⟩ : V)) ∘ site x n ∈ D then (1 : ℝ) else 0)
          * wired 1 lam V y)
      ≤ tailV lam (seg 1 n) (seg 1 n) m a := by
    have hneg : Monotone fun z : seg x n → Bool =>
        -(if z ∘ site x n ∈ D then (1 : ℝ) else 0) := by
      intro z z' h
      have h1 : z' ∘ site x n ∈ D → z ∘ site x n ∈ D := fun hz =>
        lt_of_le_of_lt (hcnt _ _ fun i => h _) hz
      simp only [neg_le_neg_iff]
      split_ifs with h2 h3 <;> norm_num
      exact h3 (h1 h2)
    have hmono := P1RestrictFiniteAux.sum_mono hlam hV hneg
    simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hmono
    refine hmono.trans ?_
    refine (P1RestrictFiniteAux.sum_translate hlam x 1 n
      fun u => if u ∈ D then (1 : ℝ) else 0).le.trans ?_
    unfold tailV
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun y _ => ?_
    have h0 : 0 ≤ wired 1 lam (seg 1 n) y := (family_wired le_rfl hlam).nonneg _ y
    have hc : countIn (seg 1 n) (seg 1 n) y = cnt (y ∘ site 1 n) :=
      AllDomains_countIn (seg 1 n) 1 n subset_rfl y
    rw [hc]
    by_cases h : y ∘ site 1 n ∈ D
    · have h' : (cnt (y ∘ site 1 n) : ℝ) < m - a := h
      have h'' : a < |(cnt (y ∘ site 1 n) : ℝ) - m| :=
        lt_of_lt_of_le (by linarith) (neg_le_abs _)
      rw [ite_eq_left h, ite_eq_left h'', one_mul]
    · rw [ite_eq_right h, zero_mul]
      split_ifs
      exacts [h0, le_rfl]
  exact hsplit.trans (add_le_add hup hlow)

end ArwHyper.Wired
