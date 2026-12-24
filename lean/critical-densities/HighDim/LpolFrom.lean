/-
The truncation of the logarithm. At a walk of retention `p` every term of the expansion of the
logarithm is a monomial in `p` times a bit probability. The terms of degree at most `ℓ` form the
Taylor polynomial, and the counting bound controls its coefficients and what is left.
-/
import HighDim.Pieces
import HighDim.Shared
import ArwMonotonicity.Grid

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

section

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

/-- Inclusion and exclusion over the events to be avoided. -/
private lemma avoid_expand (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (x : Matrix V V ℝ) (t : ℝ) (G F : Finset (Spec V ℓ)) :
    (mu β x t (inter F ∩ avoid G)).toReal
      = ∑ I ∈ G.powerset, (-1 : ℝ) ^ I.card * probI β x t (F ∪ I) := by
  have := isProbability_mu β x t
  induction G using Finset.induction_on generalizing F with
  | empty => simp [avoid, probI]
  | insert A G hA ih =>
    have hav : inter F ∩ avoid (insert A G) = (inter F ∩ avoid G) \ Elem A := by
      unfold avoid
      rw [Finset.set_biInter_insert, Set.sdiff_eq, Set.inter_comm (Elem A)ᶜ, Set.inter_assoc]
    have hin : (inter F ∩ avoid G) ∩ Elem A = inter (insert A F) ∩ avoid G := by
      unfold inter
      rw [Finset.set_biInter_insert, Set.inter_comm (Elem A), Set.inter_right_comm]
    have h := measureReal_inter_add_sdiff (μ := mu β x t) (s := inter F ∩ avoid G)
      (measurableSet_Elem A)
    rw [hin, ← hav] at h
    simp only [measureReal_def] at h
    have h2 : ∑ I ∈ G.powerset, (-1 : ℝ) ^ (insert A I).card * probI β x t (F ∪ insert A I)
        = -∑ I ∈ G.powerset, (-1 : ℝ) ^ I.card * probI β x t (insert A F ∪ I) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hAI : A ∉ I := fun h => hA (Finset.mem_powerset.1 hI h)
      rw [Finset.card_insert_of_notMem hAI, pow_succ, Finset.union_insert, Finset.insert_union]
      ring
    rw [Finset.sum_powerset_insert hA, h2, ← ih F, ← ih (insert A F)]
    linarith

private lemma avoid_all (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (x : Matrix V V ℝ) (t : ℝ) :
    (mu β x t (avoid (Finset.univ : Finset (Spec V ℓ)))).toReal
      = ∑ I ∈ (Finset.univ : Finset (Spec V ℓ)).powerset, (-1 : ℝ) ^ I.card * probI β x t I := by
  have h := avoid_expand β x t (Finset.univ : Finset (Spec V ℓ)) ∅
  have h0 : inter (∅ : Finset (Spec V ℓ)) = Set.univ := by simp [inter]
  simpa only [h0, Set.univ_inter, Finset.empty_union] using h

/-- The weight of the arrows of a family; zero if two arrows share a slot. -/
private noncomputable def wF (W : Matrix V V ℝ) (F : Finset (Spec V ℓ)) : ℝ :=
  if ∀ a ∈ slots F, ∀ b ∈ slots F, a.1 = b.1 → a.2.1 = b.2.1 → a.2.2 = b.2.2
  then ∏ a ∈ slots F, W a.1 a.2.2 else 0

private lemma tval_smul (hFa : Factorization) (β : ℝ → Measure (ℤ → Bool))
    [∀ t, IsProbabilityMeasure (β t)] (W : Matrix V V ℝ) (p t : ℝ) (hx : Sub (p • W))
    (τ : List (Finset (Spec V ℓ))) :
    tval β (p • W) t τ
      = p ^ tslots τ * ((τ.map (wF W)).prod * (τ.map fun F => bitP β F t).prod) := by
  have h1 : ∀ F : Finset (Spec V ℓ),
      probI β (p • W) t F = p ^ (slots F).card * (wF W F * bitP β F t) := by
    intro F
    rw [(hFa β V (p • W) hx t ℓ).1 F]
    unfold wF
    split_ifs
    · simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
      ring
    · simp
  induction τ with
  | nil => simp [tval, tslots]
  | cons F τ ih =>
    simp only [tval, tslots, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    rw [ih, h1 F, pow_add]
    ring

private lemma bitP_mem (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (F : Finset (Spec V ℓ)) (t : ℝ) : 0 ≤ bitP β F t ∧ bitP β F t ≤ 1 := by
  have : IsProbabilityMeasure (bitsT (V := V) β t) := by
    unfold bitsT
    infer_instance
  exact ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩

private lemma prod_bitP_mem (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (L : List (Finset (Spec V ℓ))) (t : ℝ) :
    0 ≤ (L.map fun F => bitP β F t).prod ∧ (L.map fun F => bitP β F t).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons F L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg (bitP_mem β F t).1 ih.1,
      (mul_le_mul (bitP_mem β F t).2 ih.2 ih.1 zero_le_one).trans_eq (one_mul 1)⟩

/-- Two derivatives, bounded by `A` for tilts in `[-1, 1]`. -/
private def Bdd2 (f : ℝ → ℝ) (A : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ k ≤ 2, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv k f t| ≤ A

private lemma bdd2_mul {f g : ℝ → ℝ} {A B : ℝ} (hf : Bdd2 f A) (hg : Bdd2 g B) :
    Bdd2 (fun t => f t * g t) (4 * A * B) := by
  refine ⟨hf.1.mul hg.1, fun k hk t ht => ?_⟩
  have f0 := hf.2 0 (by omega) t ht
  have f1 := hf.2 1 (by omega) t ht
  have f2 := hf.2 2 le_rfl t ht
  have g0 := hg.2 0 (by omega) t ht
  have g1 := hg.2 1 (by omega) t ht
  have g2 := hg.2 2 le_rfl t ht
  rw [iteratedDeriv_zero] at f0 g0
  rw [iteratedDeriv_one] at f1 g1
  rw [iteratedDeriv_succ, iteratedDeriv_one] at f2 g2
  have hA : 0 ≤ A := (abs_nonneg _).trans f0
  have hB : 0 ≤ B := (abs_nonneg _).trans g0
  have hm : ∀ a b : ℝ, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun a b ha hb => by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hA
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have two : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → Differentiable ℝ u ∧ Differentiable ℝ (deriv u) := by
    intro u hu
    have h : ContDiff ℝ (1 + 1) u := by
      rwa [one_add_one_eq_two]
    exact ⟨hu.differentiable two_ne_zero,
      (contDiff_succ_iff_deriv.1 h).2.2.differentiable one_ne_zero⟩
  obtain ⟨df, df'⟩ := two f hf.1
  obtain ⟨dg, dg'⟩ := two g hg.1
  have h1 : deriv (fun s => f s * g s) = fun s => deriv f s * g s + f s * deriv g s :=
    funext fun s => deriv_fun_mul (df s) (dg s)
  interval_cases k
  · rw [iteratedDeriv_zero]
    linarith [hm _ _ f0 g0]
  · rw [iteratedDeriv_one, h1]
    refine (abs_add_le _ _).trans ?_
    linarith [hm _ _ f1 g0, hm _ _ f0 g1]
  · have h2 : deriv (fun s => deriv f s * g s + f s * deriv g s) t
        = deriv (deriv f) t * g t + deriv f t * deriv g t
          + (deriv f t * deriv g t + f t * deriv (deriv g) t) := by
      rw [deriv_fun_add ((df' t).fun_mul (dg t)) ((df t).fun_mul (dg' t)),
        deriv_fun_mul (df' t) (dg t), deriv_fun_mul (df t) (dg' t)]
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
    linarith [hm _ _ f2 g0, hm _ _ f1 g1, hm _ _ f0 g2]

private lemma bdd2_prod (β : ℝ → Measure (ℤ → Bool)) (A : ℝ)
    (L : List (Finset (Spec V ℓ))) (h : ∀ F ∈ L, Bdd2 (bitP β F) A) :
    Bdd2 (fun t => (L.map fun F => bitP β F t).prod) ((4 * A) ^ L.length) := by
  induction L with
  | nil =>
    refine ⟨by simpa using contDiff_const, fun k _ t _ => ?_⟩
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, iteratedDeriv_const]
    split_ifs <;> simp
  | cons F L ih =>
    have := bdd2_mul (h F List.mem_cons_self) (ih fun G hG => h G (List.mem_cons_of_mem _ hG))
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [pow_succ']
    exact this

end

/-- A function which is within `O(p ^ (ℓ + 1))` of a polynomial of degree `ℓ` on `[0, 1]` and
agrees there with an analytic function has the coefficients of that polynomial. -/
private lemma coef_of_close {f Q : ℝ → ℝ} (a : ℕ → ℝ) (ℓ : ℕ) (B : ℝ) (hQ : AnalyticAt ℝ Q 0)
    (hfQ : ∀ p ∈ Set.Icc (0 : ℝ) 1, f p = Q p)
    (hB : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      |f p - ∑ n ∈ Finset.range (ℓ + 1), a n * p ^ n| ≤ B * p ^ (ℓ + 1))
    (n : ℕ) (hn : n ≤ ℓ) : coef f n = a n := by
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → ℝ, P = fun p => ∑ n ∈ Finset.range (ℓ + 1), a n * p ^ n :=
    ⟨_, rfl⟩
  have hPan : AnalyticAt ℝ P 0 := by
    rw [hPdef]
    fun_prop
  have hg : AnalyticAt ℝ (fun p => Q p - P p) 0 := hQ.sub hPan
  have hord : ((ℓ + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun p => Q p - P p) 0 := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨m, hm⟩ : ∃ m : ℕ, analyticOrderAt (fun p => Q p - P p) 0 = m :=
      ⟨_, (ENat.natCast_toNat (ne_top_of_lt hlt)).symm⟩
    rw [hm, Nat.cast_lt] at hlt
    obtain ⟨h, hh, h0, hev⟩ := hg.analyticOrderAt_eq_natCast.1 hm
    apply h0
    have hB0 : 0 ≤ B := by
      have := (abs_nonneg _).trans (hB 1 ⟨zero_le_one, le_rfl⟩)
      rwa [one_pow, mul_one] at this
    have hsmall : ∀ᶠ p in 𝓝[>] (0 : ℝ), |h p| ≤ B * p := by
      have h1 : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
      filter_upwards [h1, hev.filter_mono nhdsWithin_le_nhds] with p hp he
      have hpI : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
      have h2 := hB p hpI
      have h4 : f p - ∑ n ∈ Finset.range (ℓ + 1), a n * p ^ n = p ^ m * h p := by
        rw [hfQ p hpI]
        rw [sub_zero, smul_eq_mul, hPdef] at he
        exact he
      rw [h4, abs_mul, abs_of_pos (pow_pos hp.1 m)] at h2
      have h3 : p ^ (ℓ + 1) ≤ p ^ m * p := by
        rw [← pow_succ]
        exact pow_le_pow_of_le_one hp.1.le hp.2.le (by omega)
      have : p ^ m * |h p| ≤ p ^ m * (B * p) :=
        h2.trans (by nlinarith [mul_le_mul_of_nonneg_left h3 hB0])
      exact le_of_mul_le_mul_left this (pow_pos hp.1 m)
    have h1 : Tendsto (fun p => |h p|) (𝓝[>] 0) (𝓝 |h 0|) :=
      hh.continuousAt.abs.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun p : ℝ => B * p) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun p : ℝ => B * p) (𝓝 0) (𝓝 (B * 0)) := tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact abs_nonpos_iff.1 (le_of_tendsto_of_tendsto h1 h2 hsmall)
  have hder := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).1 hord n (by omega)
  have hsub : iteratedDeriv n (fun p => Q p - P p) 0 = iteratedDeriv n Q 0 - iteratedDeriv n P 0 :=
    iteratedDeriv_sub hQ.contDiffAt hPan.contDiffAt
  have hPn : iteratedDeriv n P 0 = n.factorial * a n := by
    rw [hPdef, iteratedDeriv_fun_sum fun i _ => by fun_prop]
    simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    rw [Finset.sum_eq_single n]
    · rw [ite_eq_left rfl, mul_comm]
    · intro i _ hi
      rw [ite_eq_right (Ne.symm hi), Nat.cast_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  have hQn : iteratedDeriv n Q 0 = n.factorial * a n := by
    rw [hsub, hPn] at hder
    linarith
  have hev : f =ᶠ[𝓝[Set.Ici 0] 0] Q := by
    have : Set.Iic (1 : ℝ) ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)
    filter_upwards [this, self_mem_nhdsWithin] with p h1 h0 using hfQ p ⟨h0, h1⟩
  unfold coef
  rw [hev.iteratedDerivWithin_eq (hfQ 0 ⟨le_rfl, zero_le_one⟩),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hQ.contDiffAt Set.self_mem_Ici, hQn]
  have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [mul_div_cancel_left₀ _ this]

private lemma sub_walk (d : ℕ) (hd : 1 ≤ d) (V : Finset (Site d)) (p : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : Sub (p • walkM d V) := by
  have hW : ∀ i j : V, walkM d V i j = if Adj (i : Site d) j then 1 / (2 * (d : ℝ)) else 0 :=
    fun _ _ => rfl
  have h0 : ∀ i j : V, 0 ≤ walkM d V i j := fun i j => by
    rw [hW]
    split <;> positivity
  refine ⟨fun i j => mul_nonneg hp.1 (h0 i j), fun i => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  refine (mul_le_mul hp.2 ?_ (Finset.sum_nonneg fun j _ => h0 i j) zero_le_one).trans_eq
    (one_mul 1)
  have hcard : (Finset.univ.filter fun j : V => Adj (i : Site d) j).card ≤ 2 * d := by
    have h : (Finset.univ.filter fun j : V => Adj (i : Site d) j).card
        ≤ (Finset.univ.image (nbr (i : Site d))).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun j hj => ?_) Subtype.val_injective.injOn
      obtain ⟨q, hq⟩ := exists_nbr_of_adj (Finset.mem_filter.1 hj).2
      exact Finset.mem_image.2 ⟨q, Finset.mem_univ _, hq.symm⟩
    refine h.trans (Finset.card_image_le.trans ?_)
    simp [mul_comm]
  have hd0 : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp only [hW]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one hd0]
  exact_mod_cast hcard

theorem LpolFrom_holds : LpolFrom := by
  intro β _ hSm hVi hFa hCo hWS hBon hOne hAlg hStep hCond hLog ℓ hℓ
  obtain ⟨M, C, hL⟩ := hLog hVi hFa hOne hBon hAlg hStep hCond ℓ hℓ
  obtain ⟨d0, hd0⟩ := hWS hFa hCo ℓ M
  obtain ⟨Cc, hCc⟩ := hCo ℓ M
  obtain ⟨Cb, hCb⟩ := hSm ℓ M
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = max Cb 1 := ⟨_, rfl⟩
  have hA01 : 1 ≤ A0 := hA0 ▸ le_max_right _ _
  have hA0b : Cb ≤ A0 := hA0 ▸ le_max_left _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (4 * A0) ^ M := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ one_le_pow₀ (by linarith)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = M * (M * ℓ) := ⟨_, rfl⟩
  refine ⟨(2 * (N : ℝ) + 1) * |C| * A * |Cc|, max d0 1, fun d hd V => ?_⟩
  have hd1 : 1 ≤ d := (le_max_right _ _).trans hd
  have h2d : (1 : ℝ) ≤ 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have h2d0 : (0 : ℝ) < 2 * (d : ℝ) := lt_of_lt_of_le one_pos h2d
  obtain ⟨T, R, c, r, hbdd0, hcr, hlong, han⟩ := hL V
  have hbdd : ∀ τ ∈ T ∪ R, Bounded M τ ∧ (tunion τ).Nonempty := fun τ hτ =>
    hbdd0 τ (by convert hτ)
  have hsmall : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, Small β ℓ M (p • walkM d V) t :=
    fun p hp t => hd0 d ((le_max_left _ _).trans hd) β V p t hp.1 hp.2
  obtain ⟨Wt, hWt⟩ : ∃ Wt : List (Finset (Spec V ℓ)) → ℝ,
      ∀ τ, Wt τ = (τ.map (wF (walkM d V))).prod := ⟨_, fun _ => rfl⟩
  have hWnn : ∀ i j : V, 0 ≤ walkM d V i j := fun i j => by
    have h := (sub_walk d hd1 V 1 ⟨zero_le_one, le_rfl⟩).1 i j
    rwa [one_smul] at h
  have hwF : ∀ F : Finset (Spec V ℓ), 0 ≤ wF (walkM d V) F ∧
      wF (walkM d V) F ≤ ∏ a ∈ slots F, walkM d V a.1 a.2.2 := by
    intro F
    have h : 0 ≤ ∏ a ∈ slots F, walkM d V a.1 a.2.2 := Finset.prod_nonneg fun a _ => hWnn _ _
    unfold wF
    split_ifs
    · exact ⟨h, le_rfl⟩
    · exact ⟨le_rfl, h⟩
  have hWt0 : ∀ τ, 0 ≤ Wt τ := fun τ => by
    rw [hWt]
    refine List.prod_nonneg fun y hy => ?_
    obtain ⟨F, -, rfl⟩ := List.mem_map.1 hy
    exact (hwF F).1
  have hWle : ∀ τ : List (Finset (Spec V ℓ)),
      Wt τ ≤ (τ.map fun F => ∏ a ∈ slots F, walkM d V a.1 a.2.2).prod := by
    intro τ
    rw [hWt]
    induction τ with
    | nil => simp
    | cons F τ ih =>
      simp only [List.map_cons, List.prod_cons]
      refine mul_le_mul (hwF F).2 ih ?_ (Finset.prod_nonneg fun a _ => hWnn _ _)
      rw [← hWt]
      exact hWt0 τ
  have hslots : ∀ τ ∈ T ∪ R, tslots τ ≤ N := by
    intro τ hτ
    obtain ⟨h1, h2, -⟩ := (hbdd τ hτ).1
    have h3 : ∀ n ∈ τ.map (fun F => (slots F).card), n ≤ M * ℓ := by
      intro n hn
      obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hn
      refine Finset.card_biUnion_le.trans
        ((Finset.sum_le_card_nsmul F _ ℓ fun S _ => S.2.card_le).trans ?_)
      exact Nat.mul_le_mul_right _ (h2 F hF)
    unfold tslots
    refine (List.sum_le_length_nsmul _ _ h3).trans ?_
    rw [List.length_map, smul_eq_mul, hN]
    exact Nat.mul_le_mul_right _ h1
  -- the counting bound, summed over the root
  have hcount : ∀ (n : ℕ) (S : Finset (List (Finset (Spec V ℓ)))), S ⊆ T ∪ R →
      (∀ τ ∈ S, tslots τ = n) →
      ∑ τ ∈ S, Wt τ ≤ V.card * (|Cc| / (2 * (d : ℝ)) ^ ((n + 1) / 2)) := by
    intro n S hS hSn
    have h1 : ∀ τ ∈ S, Wt τ ≤ ∑ v : V, if v ∈ fverts (tunion τ) then Wt τ else 0 := by
      intro τ hτ
      obtain ⟨S0, hS0⟩ := (hbdd τ (hS hτ)).2
      obtain ⟨a, ha⟩ := S0.2.nonempty
      have hv : a.1 ∈ fverts (tunion τ) :=
        Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨S0, hS0, ha⟩))
      have h := Finset.single_le_sum
        (f := fun v : V => if v ∈ fverts (tunion τ) then Wt τ else 0) (s := Finset.univ)
        (fun v _ => by split <;> [exact hWt0 τ; exact le_rfl]) (Finset.mem_univ a.1)
      simpa only [ite_eq_left hv] using h
    have h2 : ∀ v : V, ∑ τ ∈ S.filter (fun τ => v ∈ fverts (tunion τ)), Wt τ
        ≤ |Cc| / (2 * (d : ℝ)) ^ ((n + 1) / 2) := by
      intro v
      have h := hCc d hd1 V v n (S.filter fun τ => v ∈ fverts (tunion τ)) fun τ hτ => by
        obtain ⟨hτS, hv⟩ := Finset.mem_filter.1 hτ
        exact ⟨(hbdd τ (hS hτS)).1, hv, hSn τ hτS⟩
      refine (Finset.sum_le_sum fun τ _ => hWle τ).trans (h.trans ?_)
      exact div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg h2d0.le _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_filter]
    refine (Finset.sum_le_sum fun v _ => h2 v).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = V.card * (|Cc| / (2 * (d : ℝ)) ^ ((ℓ + 2) / 2)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  -- the terms of degree above `ℓ`
  have hlongsum : ∀ (S : Finset (List (Finset (Spec V ℓ)))), S ⊆ T ∪ R →
      (∀ τ ∈ S, ℓ < tslots τ) → ∑ τ ∈ S, Wt τ ≤ (N : ℝ) * E := by
    intro S hS hSl
    rw [← Finset.sum_fiberwise_of_maps_to (g := tslots) (t := Finset.Ioc ℓ N)
      (fun τ hτ => Finset.mem_Ioc.2 ⟨hSl τ hτ, hslots τ (hS hτ)⟩)]
    have h1 : ∀ n ∈ Finset.Ioc ℓ N, ∑ τ ∈ S.filter (fun τ => tslots τ = n), Wt τ ≤ E := by
      intro n hn
      have h := hcount n (S.filter fun τ => tslots τ = n)
        ((Finset.filter_subset _ _).trans hS) fun τ hτ => (Finset.mem_filter.1 hτ).2
      refine h.trans ?_
      rw [hE]
      have h2 : (ℓ + 2) / 2 ≤ (n + 1) / 2 := by
        have := (Finset.mem_Ioc.1 hn).1
        omega
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos h2d0 _) (pow_le_pow_right₀ h2d h2)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) hE0
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ → ℝ, ∀ n t, a n t
      = ∑ τ ∈ T.filter (fun τ => tslots τ = n),
        c τ * Wt τ * (τ.map fun F => bitP β F t).prod := ⟨_, fun _ _ => rfl⟩
  have hest : ∀ t : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < Phic β ℓ (p • walkM d V) t ∧
      |Real.log (Phic β ℓ (p • walkM d V) t) - ∑ n ∈ Finset.range (ℓ + 1), a n t * p ^ n|
        ≤ 2 * (N : ℝ) * |C| * E * p ^ (ℓ + 1) := by
    intro t p hp
    have hsub := sub_walk d hd1 V p hp
    obtain ⟨hpos, hb⟩ := han β (p • walkM d V) t hsub (hsmall p hp t)
    refine ⟨hpos, ?_⟩
    have htv : ∀ τ : List (Finset (Spec V ℓ)), tval β (p • walkM d V) t τ
        = p ^ tslots τ * (Wt τ * (τ.map fun F => bitP β F t).prod) := fun τ => by
      rw [hWt]
      exact tval_smul hFa β (walkM d V) p t hsub τ
    have htv0 : ∀ τ : List (Finset (Spec V ℓ)), 0 ≤ tval β (p • walkM d V) t τ := fun τ => by
      rw [htv]
      exact mul_nonneg (pow_nonneg hp.1 _) (mul_nonneg (hWt0 τ) (prod_bitP_mem β τ t).1)
    have hsum : ∑ n ∈ Finset.range (ℓ + 1), a n t * p ^ n
        = ∑ τ ∈ T.filter (fun τ => tslots τ ≤ ℓ), c τ * tval β (p • walkM d V) t τ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := tslots) (t := Finset.range (ℓ + 1))
        (fun τ hτ => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hτ).2))]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [ha, Finset.sum_mul, Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun τ _ => ?_) fun τ hτ => ?_
      · exact ⟨fun h => ⟨h ▸ Nat.lt_succ_iff.1 (Finset.mem_range.1 hn), h⟩, fun h => h.2⟩
      · rw [htv, (Finset.mem_filter.1 hτ).2.2]
        ring
    have hbig : ∀ S : Finset (List (Finset (Spec V ℓ))), S ⊆ T ∪ R →
        (∀ τ ∈ S, ℓ < tslots τ) → ∀ k : List (Finset (Spec V ℓ)) → ℝ, (∀ τ ∈ S, |k τ| ≤ |C|) →
        ∑ τ ∈ S, |k τ * tval β (p • walkM d V) t τ| ≤ (N : ℝ) * |C| * E * p ^ (ℓ + 1) := by
      intro S hS hSl k hk
      have h1 : ∀ τ ∈ S, |k τ * tval β (p • walkM d V) t τ| ≤ |C| * p ^ (ℓ + 1) * Wt τ := by
        intro τ hτ
        rw [abs_mul, abs_of_nonneg (htv0 τ), mul_assoc]
        refine mul_le_mul (hk τ hτ) ?_ (htv0 τ) (abs_nonneg _)
        rw [htv]
        refine mul_le_mul (pow_le_pow_of_le_one hp.1 hp.2 (hSl τ hτ)) ?_
          (mul_nonneg (hWt0 τ) (prod_bitP_mem β τ t).1) (pow_nonneg hp.1 _)
        exact mul_le_of_le_one_right (hWt0 τ) (prod_bitP_mem β τ t).2
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (hlongsum S hS hSl)
        (mul_nonneg (abs_nonneg _) (pow_nonneg hp.1 _))).trans (le_of_eq ?_)
      ring
    have h1 := hbig (T.filter fun τ => ¬ tslots τ ≤ ℓ)
      ((Finset.filter_subset _ _).trans Finset.subset_union_left)
      (fun τ hτ => not_le.1 (Finset.mem_filter.1 hτ).2) c
      (fun τ _ => (hcr τ).1.trans (le_abs_self _))
    have h2 := hbig R Finset.subset_union_right hlong r fun τ _ => by
      rw [abs_of_nonneg (hcr τ).2.1]
      exact (hcr τ).2.2.trans (le_abs_self _)
    have h3 : ∑ τ ∈ R, r τ * tval β (p • walkM d V) t τ ≤ (N : ℝ) * |C| * E * p ^ (ℓ + 1) :=
      (Finset.sum_le_sum fun τ _ => le_abs_self _).trans h2
    have h4 := (Finset.abs_sum_le_sum_abs (fun τ => c τ * tval β (p • walkM d V) t τ) _).trans h1
    have h5 := Finset.sum_filter_add_sum_filter_not T (fun τ => tslots τ ≤ ℓ)
      (fun τ => c τ * tval β (p • walkM d V) t τ)
    rw [hsum]
    obtain ⟨h6, h7⟩ := abs_le.1 (hb.trans h3)
    obtain ⟨h8, h9⟩ := abs_le.1 h4
    rw [abs_le]
    constructor <;> linarith
  have hcoef : ∀ t : ℝ, ∀ n ≤ ℓ, pcoef β ℓ d V n t = a n t := by
    intro t n hn
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, ∀ p, Q p
        = ∑ I ∈ (Finset.univ : Finset (Spec V ℓ)).powerset, ((-1 : ℝ) ^ I.card
          * (wF (walkM d V) I * bitP β I t)) * p ^ (slots I).card := ⟨_, fun _ => rfl⟩
    have hPQ : ∀ p ∈ Set.Icc (0 : ℝ) 1, Phic β ℓ (p • walkM d V) t = Q p := by
      intro p hp
      have hsub := sub_walk d hd1 V p hp
      have h := avoid_all β (p • walkM d V) t (ℓ := ℓ)
      rw [← hVi V (p • walkM d V) ℓ] at h
      unfold Phic
      rw [h, hQ]
      refine Finset.sum_congr rfl fun I _ => ?_
      have h1 := tval_smul hFa β (walkM d V) p t hsub [I]
      simp only [tval, tslots, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero] at h1
      rw [h1]
      ring
    have hQan : AnalyticAt ℝ Q 0 := by
      rw [funext hQ]
      fun_prop
    have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hQ0 : 0 < Q 0 := hPQ 0 h00 ▸ (hest t 0 h00).1
    unfold pcoef
    refine coef_of_close (Q := fun p => Real.log (Q p)) (fun n => a n t) ℓ _
      ((analyticAt_log hQ0).comp hQan) (fun p hp => by rw [hPQ p hp])
      (fun p hp => (hest t p hp).2) n hn
  have hfinal : ∀ (n : ℕ), 2 * (N : ℝ) * |C| * (V.card * (|Cc| / (2 * (d : ℝ)) ^ n))
      ≤ (2 * (N : ℝ) + 1) * |C| * A * |Cc| * V.card / (2 * (d : ℝ)) ^ n ∧
      |C| * A * (V.card * (|Cc| / (2 * (d : ℝ)) ^ n))
      ≤ (2 * (N : ℝ) + 1) * |C| * A * |Cc| * V.card / (2 * (d : ℝ)) ^ n := by
    intro n
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = |C| * (V.card * (|Cc| / (2 * (d : ℝ)) ^ n)) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      rw [hX]
      positivity
    have h1 : (2 * (N : ℝ) + 1) * |C| * A * |Cc| * V.card / (2 * (d : ℝ)) ^ n
        = (2 * (N : ℝ) + 1) * A * X := by
      rw [hX]
      ring
    have h2 : 2 * (N : ℝ) * |C| * (V.card * (|Cc| / (2 * (d : ℝ)) ^ n)) = 2 * (N : ℝ) * X := by
      rw [hX]
      ring
    have h3 : |C| * A * (V.card * (|Cc| / (2 * (d : ℝ)) ^ n)) = A * X := by
      rw [hX]
      ring
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    rw [h1, h2, h3]
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ hX0
      nlinarith
    · refine mul_le_mul_of_nonneg_right ?_ hX0
      nlinarith
  refine ⟨fun t _ p hp => ?_, fun n hn => ?_⟩
  · obtain ⟨h1, h2⟩ := hest t p hp
    refine ⟨h1, ?_⟩
    rw [Finset.sum_congr rfl fun n hn => by
      rw [hcoef t n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]]
    refine h2.trans ((mul_le_of_le_one_right ?_ (pow_le_one₀ hp.1 hp.2)).trans ?_)
    · exact mul_nonneg (by positivity) hE0
    · rw [hE]
      exact (hfinal _).1
  · have hfun : pcoef β ℓ d V n = a n := funext fun t => hcoef t n hn
    rw [hfun, funext (ha n)]
    have hTS : T.filter (fun τ => tslots τ = n) ⊆ T ∪ R :=
      (Finset.filter_subset _ _).trans Finset.subset_union_left
    have hD : ∀ τ ∈ T.filter (fun τ => tslots τ = n),
        Bdd2 (fun t => (τ.map fun F => bitP β F t).prod) A := by
      intro τ hτ
      have hb := (hbdd τ (hTS hτ)).1
      have h := bdd2_prod β A0 τ fun F hF =>
        ⟨(hCb V F (hb.2.1 F hF)).1,
          fun k hk s hs => ((hCb V F (hb.2.1 F hF)).2 k hk s hs).trans hA0b⟩
      exact ⟨h.1, fun k hk s hs =>
        (h.2 k hk s hs).trans (hA ▸ pow_le_pow_right₀ (by linarith) hb.1)⟩
    refine ⟨ContDiff.sum fun τ hτ => contDiff_const.mul (hD τ hτ).1, fun k hk t ht => ?_⟩
    have h1 : iteratedDeriv k (fun t => ∑ τ ∈ T.filter (fun τ => tslots τ = n),
          c τ * Wt τ * (τ.map fun F => bitP β F t).prod) t
        = ∑ τ ∈ T.filter (fun τ => tslots τ = n),
          c τ * Wt τ * iteratedDeriv k (fun t => (τ.map fun F => bitP β F t).prod) t := by
      rw [iteratedDeriv_fun_sum fun τ hτ => ?_]
      · exact Finset.sum_congr rfl fun τ _ => iteratedDeriv_const_mul_field _ _
      · exact (contDiff_const.mul (hD τ hτ).1).contDiffAt.of_le (by exact_mod_cast hk)
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ τ ∈ T.filter (fun τ => tslots τ = n),
        |c τ * Wt τ * iteratedDeriv k (fun t => (τ.map fun F => bitP β F t).prod) t|
          ≤ |C| * A * Wt τ := by
      intro τ hτ
      rw [abs_mul, abs_mul, abs_of_nonneg (hWt0 τ), mul_right_comm |C|]
      refine mul_le_mul (mul_le_mul_of_nonneg_right ((hcr τ).1.trans (le_abs_self _)) (hWt0 τ))
        ((hD τ hτ).2 k hk t ht) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hWt0 τ))
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    have h3 := hcount n (T.filter fun τ => tslots τ = n) hTS
      fun τ hτ => (Finset.mem_filter.1 hτ).2
    exact (mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg _) (by linarith))).trans
      (hfinal _).2

end ArwHighDim
