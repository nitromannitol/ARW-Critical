/-
Line 924: what small increases give. A function of two rationals with uniformly small
positive increases has a limit from strictly below at every real point, and the extension by these
limits is upper semicontinuous. No probability here.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory
open scoped Topology

namespace ArwHyper

private lemma L6a_basis (a c : ℝ) : (ratBelow a c).HasBasis (fun δ : ℝ => 0 < δ)
    (fun δ => {p : ℚ × ℚ | (a - δ < p.1 ∧ (p.1 : ℝ) < a) ∧ (c - δ < p.2 ∧ (p.2 : ℝ) < c)}) := by
  refine (Metric.nhdsWithin_basis_ball.comap _).congr (fun _ => Iff.rfl) fun δ _ => ?_
  ext p
  simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, Prod.dist_eq, max_lt_iff,
    Real.dist_eq, abs_lt, Set.mem_prod, Set.mem_Iio, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, h2, _⟩, h3, h4⟩
    exact ⟨⟨by linarith, h3⟩, by linarith, h4⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, h3, h4⟩

private lemma L6a_point (a c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℚ × ℚ, (a - δ < p.1 ∧ (p.1 : ℝ) < a) ∧ (c - δ < p.2 ∧ (p.2 : ℝ) < c) := by
  obtain ⟨u, h1, h2⟩ := exists_rat_btwn (sub_lt_self a hδ)
  obtain ⟨v, h3, h4⟩ := exists_rat_btwn (sub_lt_self c hδ)
  exact ⟨(u, v), ⟨h1, h2⟩, h3, h4⟩

private lemma L6a_neBot (a c : ℝ) : (ratBelow a c).NeBot :=
  (L6a_basis a c).neBot_iff.2 fun hδ => L6a_point a c hδ

private lemma L6a_lim (f : ℚ → ℚ → ℝ) (hf : SmallRise f) (a c : ℝ) :
    ∃ L : ℝ, Tendsto (fun p : ℚ × ℚ => f p.1 p.2) (ratBelow a c) (𝓝 L) := by
  have := L6a_neBot a c
  suffices Cauchy (map (fun p : ℚ × ℚ => f p.1 p.2) (ratBelow a c)) from
    CompleteSpace.complete this
  refine Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩
  obtain ⟨δ₀, hδ₀, h⟩ := hf (|a| + |c| + 2) (ε / 3) (by positivity)
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ0 : δ ≤ δ₀ := min_le_left _ _
  have ha := abs_le.1 (le_refl |a|)
  have hc := abs_le.1 (le_refl |c|)
  have hbd : ∀ (x t : ℝ), |t - x| ≤ 1 → |x| ≤ |a| + |c| → |t| ≤ |a| + |c| + 2 := by
    intro x t h1 h2
    have := abs_sub_abs_le_abs_sub t x
    linarith
  have hxa : |a| ≤ |a| + |c| := le_add_of_nonneg_right (abs_nonneg _)
  have hxc : |c| ≤ |a| + |c| := le_add_of_nonneg_left (abs_nonneg _)
  -- a rational point above `(a, c)` bounds `f` from below on a box under it
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show a < a + δ / 3 by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show c < c + δ / 3 by linarith)
  set B := {p : ℚ × ℚ | (a - δ / 3 < p.1 ∧ (p.1 : ℝ) < a) ∧ (c - δ / 3 < p.2 ∧ (p.2 : ℝ) < c)}
    with hB
  have hmem : ∀ p ∈ B, ∀ q : ℚ × ℚ, p ≤ q → (q.1 : ℝ) ≤ a + δ / 3 → (q.2 : ℝ) ≤ c + δ / 3 →
      f q.1 q.2 - f p.1 p.2 ≤ ε / 3 := by
    rintro p ⟨⟨h1, h2⟩, h3, h4⟩ q hpq hq1 hq2
    have hq1' : (p.1 : ℝ) ≤ q.1 := by exact_mod_cast hpq.1
    have hq2' : (p.2 : ℝ) ≤ q.2 := by exact_mod_cast hpq.2
    refine h p q (hbd a _ (abs_le.2 ⟨by linarith, by linarith⟩) hxa)
      (hbd c _ (abs_le.2 ⟨by linarith, by linarith⟩) hxc)
      (hbd a _ (abs_le.2 ⟨by linarith, by linarith⟩) hxa)
      (hbd c _ (abs_le.2 ⟨by linarith, by linarith⟩) hxc) hpq (by linarith) (by linarith)
  have hlow : BddBelow ((fun p : ℚ × ℚ => f p.1 p.2) '' B) := by
    refine ⟨f u v - ε / 3, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hpq : p ≤ (u, v) :=
      ⟨by exact_mod_cast (hp.1.2.trans hu1).le, by exact_mod_cast (hp.2.2.trans hv1).le⟩
    have := hmem p hp (u, v) hpq hu2.le hv2.le
    simp only at this ⊢
    linarith
  have hne : ((fun p : ℚ × ℚ => f p.1 p.2) '' B).Nonempty :=
    Set.Nonempty.image _ (L6a_point a c (by positivity))
  set m := sInf ((fun p : ℚ × ℚ => f p.1 p.2) '' B) with hm
  obtain ⟨_, ⟨p₀, hp₀, rfl⟩, hp₀m⟩ :=
    exists_lt_of_csInf_lt hne (show m < m + ε / 6 by linarith)
  set δ' := min (δ / 3) (min (a - p₀.1) (c - p₀.2)) with hδ'
  have hδ'0 : 0 < δ' :=
    lt_min (by positivity) (lt_min (sub_pos.2 hp₀.1.2) (sub_pos.2 hp₀.2.2))
  have h1 : δ' ≤ δ / 3 := min_le_left _ _
  have h2 : δ' ≤ a - p₀.1 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ' ≤ c - p₀.2 := (min_le_right _ _).trans (min_le_right _ _)
  set T := {p : ℚ × ℚ | (a - δ' < p.1 ∧ (p.1 : ℝ) < a) ∧ (c - δ' < p.2 ∧ (p.2 : ℝ) < c)} with hT
  have hTmem : T ∈ ratBelow a c := (L6a_basis a c).mem_of_mem hδ'0
  have hrange : ∀ p ∈ T, m ≤ f p.1 p.2 ∧ f p.1 p.2 < m + ε / 2 := by
    rintro p ⟨⟨k1, k2⟩, k3, k4⟩
    have hpB : p ∈ B := ⟨⟨by linarith, k2⟩, by linarith, k4⟩
    refine ⟨csInf_le hlow ⟨p, hpB, rfl⟩, ?_⟩
    have hle : p₀ ≤ p := ⟨by exact_mod_cast (show (p₀.1 : ℝ) ≤ p.1 by linarith),
      by exact_mod_cast (show (p₀.2 : ℝ) ≤ p.2 by linarith)⟩
    have := hmem p₀ hp₀ p hle (by linarith) (by linarith)
    simp only at hp₀m
    linarith
  refine ⟨_, image_mem_map hTmem, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  obtain ⟨k1, k2⟩ := hrange p hp
  obtain ⟨k3, k4⟩ := hrange q hq
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma L6a_dyad (a c : ℝ) :
    Tendsto (fun n => (((dyadBelow n a : ℚ) : ℝ), ((dyadBelow n c : ℚ) : ℝ))) atTop
      (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c)) := by
  rw [nhdsWithin_prod_eq]
  exact (tendsto_dyadBelow a).prodMk (tendsto_dyadBelow c)

private lemma L6a_seq (f : ℚ → ℚ → ℝ) (hf : SmallRise f) (a c : ℝ) :
    Tendsto (fun n => f (dyadBelow n a) (dyadBelow n c)) atTop (𝓝 (ext2 f a c)) ∧
    Tendsto (fun p : ℚ × ℚ => f p.1 p.2) (ratBelow a c) (𝓝 (ext2 f a c)) := by
  obtain ⟨L, hL⟩ := L6a_lim f hf a c
  have hq : Tendsto (fun n => (dyadBelow n a, dyadBelow n c)) atTop (ratBelow a c) :=
    tendsto_comap_iff.2 (L6a_dyad a c)
  have hs : Tendsto (fun n => f (dyadBelow n a) (dyadBelow n c)) atTop (𝓝 L) := hL.comp hq
  have : ext2 f a c = L := hs.limsup_eq
  rw [this]
  exact ⟨hs, hL⟩

-- otherwise the unifier unfolds `ext2` when a section of it is compared with a composition
attribute [local irreducible] ext2

private lemma L6a_below (f : ℚ → ℚ → ℝ) (hf : SmallRise f) (a c : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ext2 f p.1 p.2) (𝓝[Set.Iic a ×ˢ Set.Iic c] (a, c))
      (𝓝 (ext2 f a c)) := by
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
  have hev := (Metric.tendsto_nhds.1 (L6a_seq f hf a c).2) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, h⟩ := (L6a_basis a c).eventually_iff.1 hev
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨a', c'⟩ ⟨ha', hc'⟩ hd
  simp only [Set.mem_Iic] at ha' hc'
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hd
  obtain ⟨⟨d1, _⟩, d2, _⟩ := hd
  have := L6a_neBot a' c'
  have hbox : ∀ᶠ p : ℚ × ℚ in ratBelow a' c', dist (f p.1 p.2) (ext2 f a c) ≤ ε / 2 := by
    have hη : 0 < min (a' - (a - δ)) (c' - (c - δ)) :=
      lt_min (by simp only at d1; linarith) (by simp only at d2; linarith)
    refine (L6a_basis a' c').eventually_iff.2 ⟨_, hη, ?_⟩
    rintro p ⟨⟨k1, k2⟩, k3, k4⟩
    have m1 := min_le_left (a' - (a - δ)) (c' - (c - δ))
    have m2 := min_le_right (a' - (a - δ)) (c' - (c - δ))
    exact (h ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩).le
  have hlim := (L6a_seq f hf a' c').2.dist (tendsto_const_nhds (x := ext2 f a c))
  exact lt_of_le_of_lt (le_of_tendsto hlim hbox) (half_lt_self hε)

private lemma L6a_usc (f : ℚ → ℚ → ℝ) (hf : SmallRise f) :
    UpperSemicontinuous (fun p : ℝ × ℝ => ext2 f p.1 p.2) := by
  rintro ⟨a, c⟩ y hy
  simp only at hy ⊢
  set L := ext2 f a c with hL
  set ε := (y - L) / 3 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨δ₀, hδ₀, h⟩ := hf (|a| + |c| + 2) ε hε0
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ0 : δ ≤ δ₀ := min_le_left _ _
  have hbd : ∀ (x t : ℝ), |t - x| ≤ 1 → |x| ≤ |a| + |c| → |t| ≤ |a| + |c| + 2 := by
    intro x t h1 h2
    have := abs_sub_abs_le_abs_sub t x
    linarith
  have hxa : |a| ≤ |a| + |c| := le_add_of_nonneg_right (abs_nonneg _)
  have hxc : |c| ≤ |a| + |c| := le_add_of_nonneg_left (abs_nonneg _)
  have := L6a_neBot a c
  have hev := (Metric.tendsto_nhds.1 (L6a_seq f hf a c).2) ε hε0
  have hbox : ∀ᶠ p : ℚ × ℚ in ratBelow a c,
      (a - δ / 3 < p.1 ∧ (p.1 : ℝ) < a) ∧ (c - δ / 3 < p.2 ∧ (p.2 : ℝ) < c) :=
    (L6a_basis a c).mem_of_mem (by positivity : (0:ℝ) < δ / 3)
  obtain ⟨p, hp, ⟨p1, p2⟩, p3, p4⟩ := (hev.and hbox).exists
  rw [Real.dist_eq, abs_lt] at hp
  have hnear : ∀ᶠ x : ℝ × ℝ in 𝓝 (a, c),
      ((p.1 : ℝ) < x.1 ∧ x.1 < a + δ / 3) ∧ ((p.2 : ℝ) < x.2 ∧ x.2 < c + δ / 3) :=
    (continuous_fst.tendsto (a, c) |>.eventually (Ioo_mem_nhds p2 (by linarith))).and
      (continuous_snd.tendsto (a, c) |>.eventually (Ioo_mem_nhds p4 (by linarith)))
  refine hnear.mono ?_
  rintro ⟨a', c'⟩ ⟨⟨k1, k2⟩, k3, k4⟩
  simp only at k1 k2 k3 k4 ⊢
  have := L6a_neBot a' c'
  have hle : ∀ᶠ q : ℚ × ℚ in ratBelow a' c', f q.1 q.2 ≤ f p.1 p.2 + ε := by
    have hη : 0 < min (a' - p.1) (c' - p.2) := lt_min (sub_pos.2 k1) (sub_pos.2 k3)
    refine (L6a_basis a' c').eventually_iff.2 ⟨_, hη, ?_⟩
    rintro q ⟨⟨q1, q2⟩, q3, q4⟩
    have m1 := min_le_left (a' - p.1) (c' - p.2)
    have m2 := min_le_right (a' - p.1) (c' - p.2)
    have hpq : p ≤ q := ⟨by exact_mod_cast (show (p.1 : ℝ) ≤ q.1 by linarith),
      by exact_mod_cast (show (p.2 : ℝ) ≤ q.2 by linarith)⟩
    have hq1 : (p.1 : ℝ) ≤ q.1 := by exact_mod_cast hpq.1
    have hq2 : (p.2 : ℝ) ≤ q.2 := by exact_mod_cast hpq.2
    have := h p q (hbd a _ (abs_le.2 ⟨by linarith, by linarith⟩) hxa)
      (hbd c _ (abs_le.2 ⟨by linarith, by linarith⟩) hxc)
      (hbd a _ (abs_le.2 ⟨by linarith, by linarith⟩) hxa)
      (hbd c _ (abs_le.2 ⟨by linarith, by linarith⟩) hxc) hpq (by linarith) (by linarith)
    linarith
  have := le_of_tendsto (L6a_seq f hf a' c').2 hle
  linarith [hp.2]

private lemma L6a_uniform (f : ℚ → ℚ → ℝ) (hf : SmallRise f) (M ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p p' : ℝ × ℝ, |p.1| ≤ M → |p.2| ≤ M → |p'.1| ≤ M → |p'.2| ≤ M → p ≤ p' →
      p'.1 - p.1 ≤ δ → p'.2 - p.2 ≤ δ → ext2 f p'.1 p'.2 - ext2 f p.1 p.2 ≤ ε := by
  obtain ⟨δ₀, hδ₀, h⟩ := hf (M + 1) ε hε
  refine ⟨δ₀ / 2, half_pos hδ₀, fun p p' h1 h2 h3 h4 hle hd1 hd2 => ?_⟩
  have hlim : ∀ x : ℝ, Tendsto (fun n => ((dyadBelow n x : ℚ) : ℝ)) atTop (𝓝 x) :=
    fun x => (tendsto_dyadBelow x).mono_right nhdsWithin_le_nhds
  have hmono : ∀ (n : ℕ) {x y : ℝ}, x ≤ y → dyadBelow n x ≤ dyadBelow n y := by
    intro n x y hxy
    unfold dyadBelow
    gcongr
  have habs : ∀ x : ℝ, |x| ≤ M → ∀ᶠ n in atTop, |((dyadBelow n x : ℚ) : ℝ)| ≤ M + 1 :=
    fun x hx => (hlim x).abs.eventually (eventually_le_nhds (by linarith))
  have hdiff : ∀ x y : ℝ, y - x ≤ δ₀ / 2 → ∀ᶠ n in atTop,
      ((dyadBelow n y : ℚ) : ℝ) - ((dyadBelow n x : ℚ) : ℝ) ≤ δ₀ :=
    fun x y hxy => ((hlim y).sub (hlim x)).eventually (eventually_le_nhds (by linarith))
  refine le_of_tendsto ((L6a_seq f hf p'.1 p'.2).1.sub (L6a_seq f hf p.1 p.2).1) ?_
  filter_upwards [habs _ h1, habs _ h2, habs _ h3, habs _ h4, hdiff _ _ hd1, hdiff _ _ hd2]
    with n k1 k2 k3 k4 k5 k6
  exact h (dyadBelow n p.1, dyadBelow n p.2) (dyadBelow n p'.1, dyadBelow n p'.2) k1 k2 k3 k4
    ⟨hmono n hle.1, hmono n hle.2⟩ k5 k6

private lemma L6a_strict (f : ℚ → ℚ → ℝ) (hf : SmallRise f) (a c : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ext2 f p.1 p.2) (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c))
      (𝓝 (ext2 f a c)) :=
  (L6a_below f hf a c).mono_left
    (nhdsWithin_mono _ (Set.prod_mono Set.Iio_subset_Iic_self Set.Iio_subset_Iic_self))

private lemma L6a_right (f : ℚ → ℚ → ℝ) (hf : SmallRise f) (a c : ℝ) :
    Tendsto (fun c' => ext2 f a c') (𝓝[<] c) (𝓝 (ext2 f a c)) := by
  have hm : Tendsto (fun c' : ℝ => (a, c')) (𝓝[<] c) (𝓝[Set.Iic a ×ˢ Set.Iic c] (a, c)) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds),
        eventually_nhdsWithin_of_forall fun x hx =>
          Set.mk_mem_prod Set.self_mem_Iic (Set.Iio_subset_Iic_self hx)⟩
  exact (L6a_below f hf a c).comp hm

private lemma L6a_left (f : ℚ → ℚ → ℝ) (hf : SmallRise f) (a c : ℝ) :
    Tendsto (fun a' => ext2 f a' c) (𝓝[<] a) (𝓝 (ext2 f a c)) := by
  have hm : Tendsto (fun a' : ℝ => (a', c)) (𝓝[<] a) (𝓝[Set.Iic a ×ˢ Set.Iic c] (a, c)) :=
    tendsto_nhdsWithin_iff.2
      ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,
        eventually_nhdsWithin_of_forall fun x hx =>
          Set.mk_mem_prod (Set.Iio_subset_Iic_self hx) Set.self_mem_Iic⟩
  exact (L6a_below f hf a c).comp hm

private lemma L6a_dyadMono (n : ℕ) {x y : ℝ} (hxy : x ≤ y) : dyadBelow n x ≤ dyadBelow n y := by
  unfold dyadBelow
  gcongr

private lemma L6a_antiRight (f : ℚ → ℚ → ℝ) (hf : SmallRise f)
    (hanti : ∀ a : ℚ, Antitone fun c : ℚ => f a c) (a : ℝ) : Antitone fun c => ext2 f a c :=
  fun c c' hcc => le_of_tendsto_of_tendsto' (L6a_seq f hf a c').1 (L6a_seq f hf a c).1
    fun n => hanti _ (L6a_dyadMono n hcc)

private lemma L6a_antiLeft (f : ℚ → ℚ → ℝ) (hf : SmallRise f)
    (hanti : ∀ c : ℚ, Antitone fun a : ℚ => f a c) (c : ℝ) : Antitone fun a => ext2 f a c :=
  fun a a' haa => le_of_tendsto_of_tendsto' (L6a_seq f hf a' c).1 (L6a_seq f hf a c).1
    fun n => hanti _ (L6a_dyadMono n haa)

theorem L6a_holds : L6a := fun f hf =>
  ⟨fun a c => (L6a_seq f hf a c).2, L6a_strict f hf, L6a_usc f hf, L6a_uniform f hf,
    L6a_right f hf, L6a_left f hf, L6a_antiRight f hf, L6a_antiLeft f hf⟩

end ArwHyper

#print axioms ArwHyper.L6a_holds
