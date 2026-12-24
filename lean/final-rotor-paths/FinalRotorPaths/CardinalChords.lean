/-
Proposition `prop:cardinal`, two steps of lattice convexity. The chords between two column tops stay below the top plus
one; from this and the interval property a set is lattice convex.
-/
import FinalRotorPaths.RowsCardinal

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor

/-! ### The chords -/

/-- The chord bound for the increments, by induction on the length. -/
private theorem chd_incr (lo hi : ℤ) (H : ℤ → ℤ)
    (h : ∀ i j p : ℤ, 0 < p → lo ≤ i → i < j → j + p ≤ hi → H (j + p) - H j ≤ H (i + p) - H i + 1) :
    ∀ (n : ℕ) (l m j : ℤ), lo ≤ l → l < m → m < j → j ≤ hi → j - l ≤ n →
      (m - l) * (H j - H m) - (j - m) * (H m - H l) ≤ j - l - 1 := by
  intro n
  induction n with
  | zero => intro l m j _ h1 h2 _ hn; omega
  | succ n ih =>
    intro l m j hl h1 h2 hj hn
    rcases le_or_gt (m - l) (j - m) with hpq | hpq
    · -- the last increment of length `m - l` against the first one
      rcases eq_or_lt_of_le hpq with he | hlt
      · have hc := h l m (m - l) (by omega) hl h1 (by omega)
        have h3 : m + (m - l) = j := by omega
        have h4 : l + (m - l) = m := by omega
        rw [h3, h4] at hc
        have h5 := mul_le_mul_of_nonneg_left hc (show 0 ≤ m - l by omega)
        rw [← he]
        have h6 : j - l = 2 * (m - l) := by omega
        rw [h6]
        have h7 : 0 < m - l := by omega
        nlinarith
      · have hc := h l (j - (m - l)) (m - l) (by omega) hl (by omega) (by omega)
        have h3 : j - (m - l) + (m - l) = j := by omega
        have h4 : l + (m - l) = m := by omega
        rw [h3, h4] at hc
        have h5 := mul_le_mul_of_nonneg_left hc (show 0 ≤ m - l by omega)
        have hr := ih l m (j - (m - l)) hl h1 (by omega) (by omega) (by omega)
        nlinarith
    · -- the first increment is shortened from the left
      have hc := h l m (j - m) (by omega) hl h1 (by omega)
      have h3 : m + (j - m) = j := by omega
      rw [h3] at hc
      have h5 := mul_le_mul_of_nonneg_left hc (show 0 ≤ j - m by omega)
      have hr := ih (l + (j - m)) m j (by omega) (by omega) h2 hj (by omega)
      nlinarith

/-- **C3.** The chords. -/
theorem rowC3_holds : rowC3 := by
  intro lo hi H h l m j hl h1 h2 hj
  have := chd_incr lo hi H h (j - l).toNat l m j hl h1 h2 hj (by omega)
  nlinarith

/-! ### From the chords to lattice convexity -/

private theorem chd_eta (s : Z2) : ![s 0, s 1] = s := by
  ext i; fin_cases i <;> rfl

/-- A column which meets a finite set has a top. -/
private theorem chd_colTop {S : Set Z2} (hS : S.Finite) {s : Z2} (hs : s ∈ S) :
    ∃ h, IsColTop S (s 0) h ∧ s 1 ≤ h := by
  have hfin : {h : ℤ | ![s 0, h] ∈ S}.Finite :=
    hS.preimage (fun a _ b _ hab => by simpa using congrFun hab 1)
  have hs' : s 1 ∈ {h : ℤ | ![s 0, h] ∈ S} := by
    show ![s 0, s 1] ∈ S
    rw [chd_eta]; exact hs
  obtain ⟨t, ht, hmax⟩ := Set.exists_max_image _ id hfin ⟨_, hs'⟩
  exact ⟨t, ⟨ht, fun h' hh' => hmax h' hh'⟩, hmax _ hs'⟩

/-- A point of the convex hull over a column lies below the top of that column. -/
private theorem chd_le_top (S : Set Z2) (hS : S.Finite) (hT : TopChords S) (c T : ℤ) (htop : IsColTop S c T)
    (z : Z2) (hzc : z 0 = c) (hz : toC z ∈ convexHull ℝ (toC '' S)) : z 1 ≤ T := by
  set R : Set ℝ := {r | ∃ j h : ℤ, c < j ∧ IsColTop S j h ∧ r = ((h : ℝ) - (T + 1)) / ((j : ℝ) - c)} with hR
  set L : Set ℝ := {r | ∃ l h : ℤ, l < c ∧ IsColTop S l h ∧ r = ((T : ℝ) + 1 - h) / ((c : ℝ) - l)} with hL
  have hRfin : R.Finite := by
    refine (hS.image fun s : Z2 => ((s 1 : ℝ) - (T + 1)) / ((s 0 : ℝ) - c)).subset ?_
    rintro r ⟨j, h, _, hj, rfl⟩
    exact ⟨![j, h], hj.1, by simp⟩
  have hLfin : L.Finite := by
    refine (hS.image fun s : Z2 => ((T : ℝ) + 1 - (s 1 : ℝ)) / ((c : ℝ) - s 0)).subset ?_
    rintro r ⟨l, h, _, hl, rfl⟩
    exact ⟨![l, h], hl.1, by simp⟩
  have hsep : ∀ x ∈ R, ∀ y ∈ L, x < y := by
    rintro x ⟨j, h2, hcj, hj, rfl⟩ y ⟨l, h1, hlc, hl, rfl⟩
    have h := hT l c j h1 T h2 hlc hcj hl htop hj
    have h' : ((c : ℝ) - l) * h2 + ((j : ℝ) - c) * h1 < ((j : ℝ) - l) * ((T : ℝ) + 1) := by exact_mod_cast h
    have hj0 : (0 : ℝ) < (j : ℝ) - c := by
      have : (c : ℝ) < j := by exact_mod_cast hcj
      linarith
    have hl0 : (0 : ℝ) < (c : ℝ) - l := by
      have : (l : ℝ) < c := by exact_mod_cast hlc
      linarith
    rw [div_lt_div_iff₀ hj0 hl0]
    nlinarith
  obtain ⟨σ, hσR, hσL⟩ := hRfin.exists_between' hLfin hsep
  have hbelow : ∀ s ∈ S, (s 1 : ℝ) - σ * ((s 0 : ℝ) - c) < (T : ℝ) + 1 := by
    intro s hs
    obtain ⟨h, hh, hsh⟩ := chd_colTop hS hs
    have hsh' : (s 1 : ℝ) ≤ h := by exact_mod_cast hsh
    rcases lt_trichotomy (s 0) c with hlt | heq | hgt
    · have h0 : (0 : ℝ) < (c : ℝ) - s 0 := by
        have : (s 0 : ℝ) < c := by exact_mod_cast hlt
        linarith
      have := hσL _ ⟨s 0, h, hlt, hh, rfl⟩
      rw [lt_div_iff₀ h0] at this
      nlinarith
    · have hs1 : s 1 ≤ T := by
        refine htop.2 (s 1) ?_
        rw [← heq, chd_eta]; exact hs
      have : (s 1 : ℝ) ≤ T := by exact_mod_cast hs1
      rw [heq, sub_self, mul_zero]
      linarith
    · have h0 : (0 : ℝ) < (s 0 : ℝ) - c := by
        have : (c : ℝ) < s 0 := by exact_mod_cast hgt
        linarith
      have := hσR _ ⟨s 0, h, hgt, hh, rfl⟩
      rw [div_lt_iff₀ h0] at this
      linarith
  have hne : ((fun s : Z2 => (s 1 : ℝ) - σ * ((s 0 : ℝ) - c)) '' S).Nonempty := ⟨_, _, htop.1, rfl⟩
  obtain ⟨t, ⟨s, hs, hst⟩, hmax⟩ := Set.exists_max_image _ id (hS.image _) hne
  have ht : t < (T : ℝ) + 1 := hst ▸ hbelow s hs
  have hconv : Convex ℝ {w : ℂ | (Complex.imLm - σ • Complex.reLm) w ≤ t - σ * c} :=
    convex_halfSpace_le (Complex.imLm - σ • Complex.reLm).isLinear _
  have hsub : toC '' S ⊆ {w : ℂ | (Complex.imLm - σ • Complex.reLm) w ≤ t - σ * c} := by
    rintro w ⟨x, hx, rfl⟩
    have h : (x 1 : ℝ) - σ * ((x 0 : ℝ) - c) ≤ t := hmax _ ⟨x, hx, rfl⟩
    show (x 1 : ℝ) - σ * (x 0 : ℝ) ≤ t - σ * c
    linarith
  have h : (z 1 : ℝ) - σ * (z 0 : ℝ) ≤ t - σ * c := convexHull_min hsub hconv hz
  rw [hzc] at h
  have h' : (z 1 : ℝ) < ((T + 1 : ℤ) : ℝ) := by push_cast; linarith
  have : z 1 < T + 1 := by exact_mod_cast h'
  omega

/-- **C4.** From the chords to lattice convexity -/
theorem rowC4_holds : rowC4 := by
  intro S hS hcol hrange hT hTm z hz
  have hleft : ∃ s ∈ S, s 0 ≤ z 0 := by
    by_contra hno
    have hsub : toC '' S ⊆ {w : ℂ | (z 0 : ℝ) + 1 ≤ Complex.reLm w} := by
      rintro w ⟨x, hx, rfl⟩
      have : z 0 + 1 ≤ x 0 := by
        by_contra hc
        exact hno ⟨x, hx, by omega⟩
      show (z 0 : ℝ) + 1 ≤ (x 0 : ℝ)
      exact_mod_cast this
    have h : (z 0 : ℝ) + 1 ≤ (z 0 : ℝ) := convexHull_min hsub (convex_halfSpace_ge Complex.reLm.isLinear _) hz
    linarith
  have hright : ∃ s ∈ S, z 0 ≤ s 0 := by
    by_contra hno
    have hsub : toC '' S ⊆ {w : ℂ | Complex.reLm w ≤ (z 0 : ℝ) - 1} := by
      rintro w ⟨x, hx, rfl⟩
      have : x 0 ≤ z 0 - 1 := by
        by_contra hc
        exact hno ⟨x, hx, by omega⟩
      show (x 0 : ℝ) ≤ (z 0 : ℝ) - 1
      exact_mod_cast this
    have h : (z 0 : ℝ) ≤ (z 0 : ℝ) - 1 := convexHull_min hsub (convex_halfSpace_le Complex.reLm.isLinear _) hz
    linarith
  obtain ⟨a, ha, haz⟩ := hleft
  obtain ⟨b, hb, hbz⟩ := hright
  obtain ⟨h0, hh0⟩ := hrange (a 0) (b 0) ⟨a 1, by rw [chd_eta]; exact ha⟩ ⟨b 1, by rw [chd_eta]; exact hb⟩
    (z 0) haz hbz
  obtain ⟨T, htop, -⟩ := chd_colTop hS hh0
  have hmem : ![z 0, -h0] ∈ mirror S := ⟨_, hh0, by simp⟩
  have hSm : (mirror S).Finite := hS.image _
  obtain ⟨B, hbot, -⟩ := chd_colTop hSm hmem
  simp only [Matrix.cons_val_zero] at htop hbot
  have hzT : z 1 ≤ T := chd_le_top S hS hT (z 0) T htop z rfl hz
  have hzm : toC ![z 0, -(z 1)] ∈ convexHull ℝ (toC '' mirror S) := by
    have himg : toC '' mirror S = Complex.conjAe.toLinearMap '' (toC '' S) := by
      have hc : ∀ x : Z2, toC ![x 0, -(x 1)] = Complex.conjAe.toLinearMap (toC x) := by
        intro x
        apply Complex.ext <;> simp [toC]
      rw [mirror, Set.image_image, Set.image_image]
      exact Set.image_congr fun x _ => hc x
    have hc : toC ![z 0, -(z 1)] = Complex.conjAe.toLinearMap (toC z) := by
      apply Complex.ext <;> simp [toC]
    rw [himg, ← LinearMap.image_convexHull, hc]
    exact ⟨_, hz, rfl⟩
  have hzB : -(z 1) ≤ B := by
    have := chd_le_top (mirror S) hSm hTm (z 0) B hbot ![z 0, -(z 1)] (by simp) hzm
    simpa using this
  have hBS : ![z 0, -B] ∈ S := by
    obtain ⟨x, hx, hxe⟩ := hbot.1
    have e0 : x 0 = z 0 := by simpa using congrFun hxe 0
    have e1 : -(x 1) = B := by simpa using congrFun hxe 1
    have : ![z 0, -B] = x := by
      rw [← e0, ← e1, neg_neg, chd_eta]
    rw [this]; exact hx
  have hstep : ∀ k : ℕ, ![z 0, -B] + k • step 1 = ![z 0, -B + (k : ℤ)] := by
    intro k
    ext i; fin_cases i <;> simp [step]
  have htopk : ![z 0, -B] + (T + B).toNat • step 1 ∈ S := by
    rw [hstep]
    have : -B + ((T + B).toNat : ℤ) = T := by omega
    rw [this]; exact htop.1
  have := hcol _ hBS (T + B).toNat htopk (z 1 + B).toNat (by omega)
  rw [hstep] at this
  have e : -B + ((z 1 + B).toNat : ℤ) = z 1 := by omega
  rw [e, chd_eta] at this
  exact this

end FinalRotors

#print axioms FinalRotors.rowC3_holds
#print axioms FinalRotors.rowC4_holds
