import ArwDensity.Apart
import ArwDensity.Means
import ArwDensity.Packing
/-!
The counts of the occupied sites in the boxes of a packing have the first two moments of
independent copies. With domain monotonicity and Chebyshev this gives the lower tail of the
density of a box under the wired law.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

/-- The count in a box of the packing is the number of occupied sites of the restriction. -/
private lemma boxCount_eq_occ {U : Finset (Site d)} {k : ℕ} {c : Site d}
    (hA : shift d c (box d k) ⊆ U) (y : U → Bool) :
    boxCount k c y = occ (fun a : shift d c (box d k) => y ⟨a, hA a.2⟩) := by
  unfold boxCount occ
  refine (Finset.card_bij
    (fun (a : shift d c (box d k)) _ => (⟨(a : Site d), hA a.2⟩ : U)) (fun a ha => ?_)
    (fun a _ b _ h => ?_) (fun u hu => ?_)).symm
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, (Finset.mem_filter.mp ha).2⟩
  · exact Subtype.ext (Subtype.mk.inj h)
  · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hu
    exact ⟨⟨(u : Site d), h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩

/-- The mean count does not change under a translation of the set. -/
private lemma meanCount_wired_shift (hd : 1 ≤ d) (hlam : 0 < lam) (c : Site d)
    (V : Finset (Site d)) :
    meanCount (wired d lam (shift d c V)) = meanCount (wired d lam V) := by
  let e : V ≃ shift d c V := (Equiv.addRight c).subtypeEquiv fun a => (Finset.mem_map' _).symm
  unfold meanCount
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun y => ?_
  have h1 : wired d lam (shift d c V) y
      = wired d lam V (Equiv.arrowCongr e.symm (Equiv.refl Bool) y) :=
    (family_wired (d := d) hd hlam).cov c V y
  have h2 : occ y = occ (Equiv.arrowCongr e.symm (Equiv.refl Bool) y) := by
    unfold occ
    refine Finset.card_equiv e.symm fun v => ?_
    simp [Equiv.arrowCongr]
  rw [h1, h2]

private lemma box_subset_packing {J k : ℕ} {c : Site d} (hc : c ∈ centres d J k) :
    shift d c (box d k) ⊆ packing d J k :=
  Finset.subset_biUnion_of_mem (fun c => shift d c (box d k)) hc

/-- A box of the packing has no neighbours in the rest of the packing. -/
private lemma box_no_neighbour {J k : ℕ} {c : Site d} (hc : c ∈ centres d J k) :
    ∀ x ∈ shift d c (box d k), ∀ y ∈ packing d J k, y ∉ shift d c (box d k) → ¬ Adj x y := by
  intro x hx y hy hyc
  obtain ⟨c', hc', hy'⟩ := Finset.mem_biUnion.mp hy
  have hne : c ≠ c' := fun h => hyc (h ▸ hy')
  exact (boxes_apart hc hc' hne hx hy').2

private lemma sum_wired_one (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) :
    ∑ a, wired d lam V a * (1 : ℝ) = 1 := by
  simp only [mul_one]
  exact (family_wired (d := d) hd hlam).sum_one V

lemma mean_boxCount (hd : 1 ≤ d) (hlam : 0 < lam) {J k : ℕ} {c : Site d} (hc : c ∈ centres d J k) :
    ∑ y, wired d lam (packing d J k) y * (boxCount k c y : ℝ)
      = meanCount (wired d lam (box d k)) := by
  have hA := box_subset_packing hc
  have h := wired_apart hd hlam (packing d J k) (shift d c (box d k)) ∅ hA
    (Finset.empty_subset _) (Finset.disjoint_empty_right _) (box_no_neighbour hc)
    (fun x hx => absurd hx (Finset.notMem_empty x)) (fun a => (occ a : ℝ)) (fun _ => 1)
  rw [sum_wired_one hd hlam, mul_one] at h
  simp only [mul_one] at h
  rw [← meanCount_wired_shift hd hlam c (box d k)]
  unfold meanCount
  rw [← h]
  exact Finset.sum_congr rfl fun y _ => by rw [boxCount_eq_occ hA]

lemma mean_boxCount_mul (hd : 1 ≤ d) (hlam : 0 < lam) {J k : ℕ} {c c' : Site d}
    (hc : c ∈ centres d J k) (hc' : c' ∈ centres d J k) (h : c ≠ c') :
    ∑ y, wired d lam (packing d J k) y * ((boxCount k c y : ℝ) * (boxCount k c' y : ℝ))
      = meanCount (wired d lam (box d k)) ^ 2 := by
  have hA := box_subset_packing hc
  have hB := box_subset_packing hc'
  have hdis : Disjoint (shift d c (box d k)) (shift d c' (box d k)) :=
    Finset.disjoint_left.mpr fun x hx hx' => (boxes_apart hc hc' h hx hx').1 rfl
  have e := wired_apart hd hlam (packing d J k) _ _ hA hB hdis (box_no_neighbour hc)
    (box_no_neighbour hc') (fun a => (occ a : ℝ)) (fun b => (occ b : ℝ))
  have m : ∀ c₀ : Site d, ∑ a, wired d lam (shift d c₀ (box d k)) a * (occ a : ℝ)
      = meanCount (wired d lam (box d k)) := fun c₀ =>
    meanCount_wired_shift hd hlam c₀ (box d k)
  rw [m c, m c', ← sq] at e
  rw [← e]
  exact Finset.sum_congr rfl fun y _ => by rw [boxCount_eq_occ hA, boxCount_eq_occ hB]

lemma lower_dom (hd : 1 ≤ d) (hlam : 0 < lam) {U V : Finset (Site d)} (h : U ⊆ V) (s : ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y : V → Bool => (occ y : ℝ) < s), wired d lam V y
      ≤ ∑ y ∈ Finset.univ.filter (fun y : U → Bool => (occ y : ℝ) < s), wired d lam U y := by
  have hF := family_wired (d := d) hd hlam
  set ι : U → V := fun u => ⟨u, h u.2⟩ with hι
  set f : (U → Bool) → ℝ := fun y => if (occ y : ℝ) < s then 0 else 1 with hf
  have hocc : ∀ y y' : U → Bool, y ≤ y' → occ y ≤ occ y' := by
    intro y y' hy
    refine Finset.card_le_card fun u hu => ?_
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, ?_⟩
    have := hy u
    rw [hu.2] at this
    exact top_le_iff.mp this
  have hmono : Monotone f := by
    intro y y' hy
    have hle : (occ y : ℝ) ≤ (occ y' : ℝ) := by exact_mod_cast hocc y y' hy
    simp only [hf]
    split_ifs with h1 h2 h2 <;> linarith
  have hres : ∀ x : V → Bool, occ (x ∘ ι) ≤ occ x := by
    intro x
    unfold occ
    refine Finset.card_le_card_of_injOn ι (fun u hu => ?_) (fun a _ b _ hab => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, hu.2⟩
    · exact Subtype.ext (Subtype.mk.inj hab)
  have hdom : ∑ y, f y * wired d lam U y ≤ ∑ y, f y * marginal ι (wired d lam V) y :=
    hF.mono U V h f hmono
  have hmarg : ∑ y, f y * marginal ι (wired d lam V) y = ∑ x, f (x ∘ ι) * wired d lam V x := by
    unfold marginal
    rw [← Finset.sum_fiberwise Finset.univ (fun x : V → Bool => x ∘ ι)
      (fun x => f (x ∘ ι) * wired d lam V x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  have hsplit : ∀ {W : Finset (Site d)} (g : (W → Bool) → ℝ),
      (∀ y, g y = if (occ y : ℝ) < s then 0 else 1) →
      ∑ y, g y * wired d lam W y
        = 1 - ∑ y ∈ Finset.univ.filter (fun y : W → Bool => (occ y : ℝ) < s),
            wired d lam W y := by
    intro W g hg
    rw [← hF.sum_one W, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hg]
    split_ifs <;> ring
  have hup : ∑ x, f (x ∘ ι) * wired d lam V x
      ≤ 1 - ∑ y ∈ Finset.univ.filter (fun y : V → Bool => (occ y : ℝ) < s), wired d lam V y := by
    rw [← hsplit (W := V) (fun x => if (occ x : ℝ) < s then 0 else 1) fun _ => rfl]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hF.nonneg _ _)
    have hle : (occ (x ∘ ι) : ℝ) ≤ (occ x : ℝ) := by exact_mod_cast hres x
    simp only [hf]
    split_ifs with h1 h2 h2 <;> linarith
  rw [hmarg, hsplit (W := U) f fun _ => rfl] at hdom
  linarith

lemma lower_tail (hd : 1 ≤ d) (hlam : 0 < lam) (m : ℝ)
    (hm : Tendsto (fun k => meanDens d lam (box d k)) atTop (𝓝 m)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ∑ y ∈ Finset.univ.filter (fun y : box d n → Bool =>
      (occ y : ℝ) / ((box d n).card : ℝ) < m - ε), wired d lam (box d n) y) atTop (𝓝 0) := by
  intro ε hε
  have hF := family_wired (d := d) hd hlam
  -- the radius of the small boxes
  have hθ : Tendsto (fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) ^ d) atTop
      (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp ?_
      exact tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow d
    rw [sub_zero, one_pow] at h1
    refine h1.congr fun k => ?_
    have : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    congr 1
    rw [eq_div_iff this, sub_mul, div_mul_cancel₀ _ this]
    push_cast
    ring
  have hprod := hθ.mul hm
  rw [one_mul] at hprod
  obtain ⟨k, hk⟩ := (hprod.eventually_const_lt (show m - ε / 2 < m by linarith)).exists
  set θ : ℝ := (((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) ^ d with hθk
  set M : ℝ := meanCount (wired d lam (box d k)) with hM
  set v : ℝ := ((box d k).card : ℝ) with hv
  have hvpos : 0 < v := by
    rw [hv]
    exact_mod_cast Finset.card_pos.mpr ⟨_, (origin d k).2⟩
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun y _ => mul_nonneg (hF.nonneg _ y) (Nat.cast_nonneg _)
  have hcard : ∀ n : ℕ, ((box d n).card : ℝ) = (2 * (n : ℝ) + 1) ^ d := fun n => by
    rw [card_box]
    push_cast
    rfl
  have hNpos : ∀ n : ℕ, (0 : ℝ) < (box d n).card := fun n => by
    rw [hcard]
    positivity
  -- the share of the big box which the packing fills
  set a : ℕ → ℝ := fun n => ((1 - ((4 * k + 3 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
    * (((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ))) ^ d with ha
  have htop : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  have hat : Tendsto a atTop (𝓝 θ) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (((4 * k + 3 : ℕ) : ℝ))).comp htop
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const
      (((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ))).pow d
    rw [sub_zero, one_mul] at h1
    exact h1
  have haM : ∀ᶠ n in atTop, m - 3 * ε / 4 < a n * (M / v) := by
    have h1 := hat.mul_const (M / v)
    refine h1.eventually_const_lt ?_
    have h2 : m - ε / 2 < θ * (M / v) := hk
    linarith
  -- the bound
  have hbound : ∀ᶠ n in atTop, ∑ y ∈ Finset.univ.filter (fun y : box d n → Bool =>
      (occ y : ℝ) / ((box d n).card : ℝ) < m - ε), wired d lam (box d n) y
        ≤ 16 * v / ε ^ 2 * (1 / ((box d n).card : ℝ)) := by
    filter_upwards [haM, eventually_ge_atTop (4 * k + 3)] with n hn hnk
    set J := (n - k) / (2 * k + 2) with hJ
    have hJn : J * (2 * k + 2) + k ≤ n := by
      have := Nat.div_mul_le_self (n - k) (2 * k + 2)
      rw [← hJ] at this
      omega
    have hJlow : 2 * n + 1 - (4 * k + 3) ≤ (2 * J + 1) * (2 * k + 2) := by
      have h1 := Nat.lt_div_mul_add (a := n - k) (b := 2 * k + 2) (by omega)
      rw [← hJ] at h1
      have h2 : (2 * J + 1) * (2 * k + 2) = 2 * (J * (2 * k + 2)) + (2 * k + 2) := by ring
      omega
    set N : ℝ := ((box d n).card : ℝ) with hN
    have hN0 : 0 < N := hNpos n
    set q : ℝ := ((centres d J k).card : ℝ) with hq
    have hq0 : 0 ≤ q := Nat.cast_nonneg _
    have hsub : packing d J k ⊆ box d n := packing_subset hJn
    have hqv : q * v ≤ N := by
      have h1 := Finset.card_le_card hsub
      rw [card_packing] at h1
      rw [hq, hv, hN, card_centres]
      exact_mod_cast h1
    have haqv : a n * N ≤ q * v := by
      have hb : (1 - ((4 * k + 3 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
            * (((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) * (2 * (n : ℝ) + 1)
          ≤ (2 * (J : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
        have h1 : ((2 * n + 1 - (4 * k + 3) : ℕ) : ℝ)
            ≤ (((2 * J + 1) * (2 * k + 2) : ℕ) : ℝ) := by exact_mod_cast hJlow
        rw [Nat.cast_sub (by omega)] at h1
        have h2 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
        have h3 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
        have h4 : (1 - ((4 * k + 3 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) * (2 * (n : ℝ) + 1)
            = ((2 * n + 1 : ℕ) : ℝ) - ((4 * k + 3 : ℕ) : ℝ) := by
          have e : (2 * (n : ℝ) + 1) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [e, sub_mul, one_mul, div_mul_cancel₀ _ h2.ne']
        rw [mul_right_comm, h4, ← mul_div_assoc, div_le_iff₀ h3]
        refine (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
        push_cast
        ring
      have hb0 : 0 ≤ (1 - ((4 * k + 3 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
          * (((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) * (2 * (n : ℝ) + 1) := by
        refine mul_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_))
          (by positivity)) (by positivity)
        exact_mod_cast (show 4 * k + 3 ≤ 2 * n + 1 by omega)
      have h5 := pow_le_pow_left₀ hb0 hb d
      rw [mul_pow, mul_pow (2 * (J : ℝ) + 1)] at h5
      have e1 : q = (2 * (J : ℝ) + 1) ^ d := by
        rw [hq, card_centres]
        push_cast
        rfl
      rw [e1, hv, hcard, hN, hcard]
      exact h5
    set t : ℝ := ε / 4 * N with ht
    have ht0 : 0 < t := by positivity
    have hthr : (m - ε) * N ≤ q * M - t := by
      have h1 : (m - 3 * ε / 4) * N ≤ a n * (M / v) * N := mul_le_mul_of_nonneg_right hn.le hN0.le
      have h2 : a n * (M / v) * N = (a n * N) * (M / v) := by ring
      have h3 : (a n * N) * (M / v) ≤ (q * v) * (M / v) :=
        mul_le_mul_of_nonneg_right haqv (div_nonneg hM0 hvpos.le)
      have h4 : (q * v) * (M / v) = q * M := by
        rw [mul_assoc, mul_div_cancel₀ _ hvpos.ne']
      have h5 : (m - ε) * N = (m - 3 * ε / 4) * N - t := by rw [ht]; ring
      linarith
    have hcheb := chebyshev_pairs (wired d lam (packing d J k)) (hF.nonneg _) (hF.sum_one _)
      (centres d J k) (fun c y => (boxCount k c y : ℝ)) M v t ht0
      (fun c _ y => ⟨Nat.cast_nonneg _, by
        rw [hv]
        exact_mod_cast boxCount_le k c y⟩)
      (fun c hc => mean_boxCount hd hlam hc)
      (fun c hc c' hc' h => mean_boxCount_mul hd hlam hc hc' h)
    have h1 : ∑ y ∈ Finset.univ.filter (fun y : box d n → Bool =>
          (occ y : ℝ) / N < m - ε), wired d lam (box d n) y
        = ∑ y ∈ Finset.univ.filter (fun y : box d n → Bool => (occ y : ℝ) < (m - ε) * N),
            wired d lam (box d n) y := by
      refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
      rw [div_lt_iff₀ hN0]
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : packing d J k → Bool => (occ y : ℝ) < (m - ε) * N),
          wired d lam (packing d J k) y
        ≤ ∑ y ∈ Finset.univ.filter (fun y : packing d J k → Bool =>
            ∑ c ∈ centres d J k, (boxCount k c y : ℝ) < (centres d J k).card * M - t),
          wired d lam (packing d J k) y := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hF.nonneg _ y
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have e : (occ y : ℝ) = ∑ c ∈ centres d J k, (boxCount k c y : ℝ) := by
        exact_mod_cast occ_packing J k y
      rw [← e, ← hq]
      exact hy.2.trans_le hthr
    have h3 : q * v ^ 2 / t ^ 2 ≤ 16 * v / ε ^ 2 * (1 / N) := by
      have e : 16 * v / ε ^ 2 * (1 / N) = N * v / t ^ 2 := by
        rw [ht]
        field_simp
        ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hqv hvpos.le
    rw [h1]
    exact (((lower_dom hd hlam hsub _).trans h2).trans hcheb).trans h3
  have hN : Tendsto (fun n => ((box d n).card : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [hcard]
    have h1 : (n : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    refine h1.trans (le_self_pow₀ ?_ (by omega))
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have h0 : Tendsto (fun n => 16 * v / ε ^ 2 * (1 / ((box d n).card : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := 16 * v / ε ^ 2)).mul
      (tendsto_inv_atTop_zero.comp hN)
    rw [mul_zero] at this
    exact this.congr fun n => by simp [one_div]
  exact squeeze_zero' (Eventually.of_forall fun n =>
    Finset.sum_nonneg fun y _ => hF.nonneg _ y) hbound h0

#print axioms mean_boxCount
#print axioms mean_boxCount_mul
#print axioms lower_dom
#print axioms lower_tail

end ArwDensity
