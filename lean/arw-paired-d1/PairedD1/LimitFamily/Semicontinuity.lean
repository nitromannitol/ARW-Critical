/-
Lines 925-927: the rises of the copies are upper semicontinuous against the
extension of the limit from below. Monotonicity on the lattice bounds a value at an input by the
value at a rational input just below plus the largest rise over one mesh.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics
import ArwStacks.AllMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The number of sites of `(x, y]` at level `j`. -/
private noncomputable def L6b2_m (S : Scales) (j : ℕ) (x y : ℚ) : ℕ :=
  (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋).toNat

private lemma L6b2_sites (S : Scales) (j : ℕ) (x y : ℚ) (h : x < y) :
    (S.n j : ℝ) * ((y : ℝ) - x) - 1 ≤ L6b2_m S j x y ∧
      (L6b2_m S j x y : ℝ) ≤ (S.n j : ℝ) * ((y : ℝ) - x) + 1 := by
  have hmono : ⌊(S.n j : ℚ) * x⌋ ≤ ⌊(S.n j : ℚ) * y⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _))
  have hm : (L6b2_m S j x y : ℤ) = ⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋ :=
    Int.toNat_of_nonneg (by omega)
  have hm' : (L6b2_m S j x y : ℝ)
      = (⌊(S.n j : ℚ) * y⌋ : ℝ) - (⌊(S.n j : ℚ) * x⌋ : ℝ) := by exact_mod_cast hm
  have key : ∀ z : ℚ, (S.n j : ℝ) * z - 1 ≤ (⌊(S.n j : ℚ) * z⌋ : ℝ) ∧
      (⌊(S.n j : ℚ) * z⌋ : ℝ) ≤ (S.n j : ℝ) * z := by
    intro z
    have h1 : (S.n j : ℚ) * z - 1 ≤ (⌊(S.n j : ℚ) * z⌋ : ℚ) := (Int.sub_one_lt_floor _).le
    have h2 : (⌊(S.n j : ℚ) * z⌋ : ℚ) ≤ (S.n j : ℚ) * z := Int.floor_le _
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨hx1, hx2⟩ := key x
  obtain ⟨hy1, hy2⟩ := key y
  constructor <;> rw [hm'] <;> linarith

/-- The scales along the subsequence for a macroscopic interval. -/
private lemma L6b2_scales (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (x y : ℚ) (hxy : x < y) :
    Tendsto (fun j => (L6b2_m S (φ j) x y : ℝ) / S.n (φ j)) atTop (𝓝 ((y : ℝ) - x)) ∧
    Tendsto (fun j => L6b2_m S (φ j) x y) atTop atTop ∧
    Tendsto (fun j => (S.n (φ j) : ℝ)) atTop atTop ∧
    Tendsto (fun j => S.unit (φ j)) atTop atTop ∧ 0 < q ((y : ℝ) - x) ∧
    Tendsto (fun j => S.Q (φ j) (L6b2_m S (φ j) x y) / S.unit (φ j)) atTop
      (𝓝 (q ((y : ℝ) - x))) := by
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  set l : ℝ := (y : ℝ) - x with hldef
  have hB : 0 ≤ B := hS.b_pos.le.trans hS.b_le
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have hn1 : ∀ᶠ j in atTop, (1 : ℝ) ≤ S.n j := hn.eventually_ge_atTop 1
  have hratio : Tendsto (fun j => (L6b2_m S j x y : ℝ) / S.n j) atTop (𝓝 l) := by
    have h0 : Tendsto (fun j => ((S.n j : ℝ))⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
    have h1 := (tendsto_const_nhds (x := l)).sub h0
    have h2 := (tendsto_const_nhds (x := l)).add h0
    rw [sub_zero] at h1
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [hn1] with j hj
      have hpos : (0 : ℝ) < S.n j := one_pos.trans_le hj
      have h := (L6b2_sites S j x y hxy).1
      rw [← hldef] at h
      rw [le_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']
      linarith
    · filter_upwards [hn1] with j hj
      have hpos : (0 : ℝ) < S.n j := one_pos.trans_le hj
      have h := (L6b2_sites S j x y hxy).2
      rw [← hldef] at h
      rw [div_le_iff₀ hpos, add_mul, inv_mul_cancel₀ hpos.ne']
      linarith
  have hm : Tendsto (fun j => L6b2_m S j x y) atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun j => (L6b2_sites S j x y hxy).1) ?_)
    exact tendsto_atTop_add_const_right _ _ (hn.atTop_mul_const hl)
  have hu : Tendsto (fun j => S.unit j) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hS.low_top
    filter_upwards [hS.n_top.eventually_ge_atTop 1] with j hj
    have hpos : (0 : ℝ) < S.n j := by exact_mod_cast hj
    have h := (hS.ratio j 1 (S.n j) le_rfl hj).2
    have h1 : (((1 : ℕ) : ℝ) / S.n j) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
      rw [div_le_one hpos]
      exact_mod_cast hj
    exact (div_le_one (hS.pos j _ hj)).1 (h.trans h1)
  have hconv : Tendsto (fun j => S.Q j (L6b2_m S j x y) / S.unit j) atTop (𝓝 (q l)) :=
    hS.conv (fun j => L6b2_m S j x y) l hl hratio
  have hq : 0 < q l := by
    have hmin : 0 < min (l / 2) 1 := lt_min (by linarith) one_pos
    refine (Real.rpow_pos_of_pos hmin B).trans_le (ge_of_tendsto hconv ?_)
    filter_upwards [hm.eventually_ge_atTop 1, hS.n_top.eventually_ge_atTop 1,
      hratio.eventually (lt_mem_nhds (half_lt_self hl))] with j hm1 hnj hhalf
    have hnpos : (0 : ℝ) < S.n j := by exact_mod_cast hnj
    have hmpos : (0 : ℝ) < L6b2_m S j x y := by exact_mod_cast hm1
    have hQn : 0 < S.unit j := hS.pos j _ hnj
    rcases le_total (L6b2_m S j x y) (S.n j) with h | h
    · refine le_trans ?_ (hS.ratio j _ _ hm1 h).1
      exact Real.rpow_le_rpow hmin.le ((min_le_left _ _).trans hhalf.le) hB
    · have h1 := (hS.ratio j _ _ hnj h).2
      have h2 : ((S.n j : ℝ) / L6b2_m S j x y) ^ b ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
        rw [div_le_one hmpos]
        exact_mod_cast h
      have h3 : S.unit j ≤ S.Q j (L6b2_m S j x y) :=
        (div_le_one (hS.pos j _ hm1)).1 (h1.trans h2)
      refine (Real.rpow_le_one hmin.le (min_le_right _ _) hB).trans ?_
      rwa [one_le_div hQn]
  exact ⟨hratio.comp hφ.tendsto_atTop, hm.comp hφ.tendsto_atTop, hn.comp hφ.tendsto_atTop,
    hu.comp hφ.tendsto_atTop, hq, hconv.comp hφ.tendsto_atTop⟩

private lemma L6b2_floor (D : ℕ → ℝ) (hD : Tendsto D atTop atTop) (z : ℝ) :
    Tendsto (fun j => (⌊D j * z⌋ : ℝ) / D j) atTop (𝓝 z) := by
  have h0 : Tendsto (fun j => (D j)⁻¹) atTop (𝓝 0) := hD.inv_tendsto_atTop
  have h1 := (tendsto_const_nhds (x := z)).sub h0
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm z]
    exact Int.floor_le _

private lemma L6b2_ratIn (D : ℝ) (hD : 0 < D) (z : ℤ) : ⌊D * (ratIn D z : ℝ)⌋ = z := by
  have hex : ∃ a' : ℚ, ⌊D * a'⌋ = z := by
    obtain ⟨w, hw1, hw2⟩ := exists_rat_btwn (show (z : ℝ) / D < ((z : ℝ) + 1) / D from
      div_lt_div_of_pos_right (lt_add_one _) hD)
    refine ⟨w, Int.floor_eq_iff.2 ⟨?_, ?_⟩⟩
    · rw [div_lt_iff₀ hD, mul_comm] at hw1
      exact hw1.le
    · rwa [lt_div_iff₀ hD, mul_comm] at hw2
  unfold ratIn
  rw [dite_eq_left hex]
  exact hex.choose_spec

private lemma L6b2_coord (lam : Model) (S : Scales) (j : ℕ) (x y : ℚ) (hxy : x < y) (a c : ℚ)
    (s : Bool) (ω : LineEnv) :
    coord lam S j ω (vc x y a c s)
      = pick s (discAt lam (S.θ j) S j x y ⌊S.inUnit j * a⌋ ⌊S.inUnit j * c⌋ ω) := by
  change (if x < y then _ else _) = _
  rw [ite_eq_left hxy]

private lemma L6b2_m_restr (u : ℤ) (m : ℕ) : Measurable (restr u m) := by
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply _).comp measurable_fst)
  · exact Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply _).comp measurable_snd)

private lemma L6b2_m_sol (lam : Model) (θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    Measurable fun ω => sol lam θ ω u m a c := by
  have hy : ∀ t : Fin m → ℤ, Measurable fun e : Env (fun _ : Fin m => Bool) =>
      (lineZ m).ysol e t := by
    intro t
    have hF : Measurable fun p : (Fin m → ℤ) × Env (fun _ : Fin m => Bool) => dep p.2.2 p.1 :=
      measurable_from_prod_countable_right fun z => AllMeas.measurable_dep z
    exact hF.comp ((AllMeas.measurable_zsol (lineZ m) t).prodMk measurable_id)
  exact (hy _).comp (L6b2_m_restr u m)

attribute [local irreducible] ArwStacks.count in
/-- A signed count of the letters of a stack, up to a measurable height. -/
private lemma L6b2_m_count {α : Type*} [MeasurableSpace α] (s : α → ℤ → Bool)
    (hs : ∀ k, Measurable fun a => s a k) (S : Set Bool) (l : α → ℤ) (hl : Measurable l) :
    Measurable fun a => count (s a) S (l a) := by
  have hS : MeasurableSet S := S.toFinite.measurableSet
  have hn : ∀ n : ℤ, Measurable fun a => count (s a) S n := fun n =>
    AllMeas.measurable_count s hs S hS n
  refine measurable_to_countable' fun z => ?_
  have e : (fun a => count (s a) S (l a)) ⁻¹' {z}
      = ⋃ n : ℤ, l ⁻¹' {n} ∩ (fun a => count (s a) S n) ⁻¹' {z} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      exists_eq_left']
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (hl (measurableSet_singleton n)).inter (hn n (measurableSet_singleton z))

/-- The same for the arrows of one site of the line. -/
private lemma L6b2_m_arrows (i : ℤ) (S : Set Bool) (l : LineEnv → ℤ) (hl : Measurable l) :
    Measurable fun ω : LineEnv => count (ω.1 i) S (l ω) :=
  L6b2_m_count (fun ω : LineEnv => ω.1 i)
    (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)) S l hl

private lemma L6b2_m_fold {ι : Type*} (s : Finset ι) (f : ι → LineEnv → ℝ)
    (hf : ∀ i, Measurable (f i)) : Measurable fun ω => s.fold max 0 fun i => f i ω := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.fold_cons]
    exact (hf a).max ih

private lemma L6b2_m_resp (lam : Model) (θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    Measurable fun ω => resp lam θ ω u m a c := by
  unfold resp
  split_ifs with h
  · have hy := L6b2_m_sol lam θ u m a c
    have hs := L6b2_m_arrows (u + 1) {false} _ ((measurable_pi_apply (⟨0, h⟩ : Fin m)).comp hy)
    have hr := L6b2_m_arrows (u + m) {true} _
      ((measurable_pi_apply (⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ : Fin m)).comp hy)
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_of_countable fun z : ℤ => (z : ℝ)).comp (measurable_const.sub hs)
    · exact (measurable_of_countable fun z : ℤ => (z : ℝ)).comp (measurable_const.sub hr)
  · exact measurable_const

private lemma L6b2_m_coord (lam : Model) (S : Scales) (j : ℕ) :
    Measurable fun ω => coord lam S j ω := by
  have hresp := L6b2_m_resp lam
  have hdisc : ∀ (θ : ℝ) (x y : ℚ) (a c : ℤ),
      Measurable fun ω => discAt lam θ S j x y a c ω := by
    intro θ x y a c
    exact (((measurable_fst.comp (hresp θ _ _ a c)).div_const _)).prodMk
      ((measurable_snd.comp (hresp θ _ _ a c)).div_const _)
  refine Measurable.of_eval fun i => ?_
  rcases i with ⟨x, y, a, c, s⟩ | ⟨x, y, K, k⟩ | ⟨x, w, y, a, c, s⟩
  · change Measurable fun ω => if x < y then
      pick s (discAt lam (S.θ j) S j x y ⌊S.inUnit j * a⌋ ⌊S.inUnit j * c⌋ ω) else 0
    split_ifs
    · cases s
      · exact measurable_fst.comp (hdisc _ _ _ _ _)
      · exact measurable_snd.comp (hdisc _ _ _ _ _)
    · exact measurable_const
  · change Measurable fun ω => if x < y then riseSup lam (S.θ j) S j x y K k ω else 0
    split_ifs
    · refine L6b2_m_fold _ _ fun p => ?_
      split_ifs
      · exact ((measurable_fst.comp (hdisc _ _ _ _ _)).sub
            (measurable_fst.comp (hdisc _ _ _ _ _))).max
          ((measurable_snd.comp (hdisc _ _ _ _ _)).sub
            (measurable_snd.comp (hdisc _ _ _ _ _)))
      · exact measurable_const
    · exact measurable_const
  · change Measurable fun ω => if h : x < w ∧ w < y then
      pick s (discCut lam (S.θ j) S j ⟨x, w, y, h.1, h.2, a, c⟩ ω) else 0
    split_ifs with h
    · have hcut : Measurable fun ω =>
          discCut lam (S.θ j) S j ⟨x, w, y, h.1, h.2, a, c⟩ ω := by
        unfold discCut
        dsimp only
        split_ifs with hk
        · have hy := L6b2_m_sol lam (S.θ j) ⌊(S.n j : ℚ) * x⌋
            (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋).toNat ⌊S.inUnit j * a⌋ ⌊S.inUnit j * c⌋
          have hs := L6b2_m_arrows
            (⌊(S.n j : ℚ) * x⌋ + ((⌊(S.n j : ℚ) * w⌋ - ⌊(S.n j : ℚ) * x⌋).toNat : ℕ) + 1) {false}
            _ ((measurable_pi_apply (⟨_, hk.2⟩ : Fin _)).comp hy)
          have hr := L6b2_m_arrows
            (⌊(S.n j : ℚ) * x⌋ + ((⌊(S.n j : ℚ) * w⌋ - ⌊(S.n j : ℚ) * x⌋).toNat : ℕ)) {true}
            _ ((measurable_pi_apply (⟨_, lt_of_le_of_lt (Nat.sub_le _ 1) hk.2⟩ : Fin _)).comp hy)
          refine Measurable.prodMk ?_ ?_
          · exact ((measurable_of_countable fun z : ℤ => (z : ℝ)).comp hs).div_const _
          · exact ((measurable_of_countable fun z : ℤ => (z : ℝ)).comp (hs.sub hr)).div_const _
        · exact measurable_const
      cases s
      · exact measurable_fst.comp hcut
      · exact measurable_snd.comp hcut
    · exact measurable_const

/-- A property that holds for every value of the discrete family holds for the copies. -/
private lemma L6b2_law {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ) (j : ℕ)
    (E : Set (Coord → ℝ)) (hE : MeasurableSet E)
    (h : ∀ ω : LineEnv, coord lam S (φ j) ω ∈ E) : ∀ᵐ ω ∂r.P, r.Yd j ω ∈ E := by
  have hcoord : AEMeasurable (fun ω => coord lam S (φ j) ω) (lawLeft lam) :=
    (L6b2_m_coord lam S (φ j)).aemeasurable
  refine ae_of_ae_map (r.meas_d j).aemeasurable (p := fun z => z ∈ E) ?_
  rw [r.law j]
  exact (ae_map_iff hcoord hE).2 (ae_of_all _ h)

private lemma L6b2_le_fold {ι : Type*} (s : Finset ι) (f : ι → ℝ) (i : ι) (hi : i ∈ s) :
    f i ≤ s.fold max 0 f :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i, hi, le_rfl⟩)

/-- One rise inside the box of side `K` over a mesh `2^{-k}` is at most the largest one. -/
private lemma L6b2_rise (lam : Model) (S : Scales) (j : ℕ) (x y : ℚ) (hxy : x < y) (K k : ℕ)
    (p1 p2 p1' p2' : ℤ) (ω : LineEnv)
    (hbox : ∀ z ∈ [p1, p2, p1', p2'], |z| ≤ ⌊(K : ℝ) * S.inUnit j⌋)
    (h1 : p1 ≤ p1') (h2 : p2 ≤ p2')
    (d1 : ((p1' - p1 : ℤ) : ℝ) ≤ S.inUnit j / 2 ^ k)
    (d2 : ((p2' - p2 : ℤ) : ℝ) ≤ S.inUnit j / 2 ^ k) (s : Bool) :
    pick s (discAt lam (S.θ j) S j x y p1' p2' ω)
      ≤ pick s (discAt lam (S.θ j) S j x y p1 p2 ω) + coord lam S j ω (rc x y K k) := by
  have hr : coord lam S j ω (rc x y K k) = riseSup lam (S.θ j) S j x y K k ω := by
    change (if x < y then _ else _) = _
    rw [ite_eq_left hxy]
  have hmem : ∀ z ∈ [p1, p2, p1', p2'],
      z ∈ Finset.Icc (-⌊(K : ℝ) * S.inUnit j⌋) ⌊(K : ℝ) * S.inUnit j⌋ :=
    fun z hz => Finset.mem_Icc.2 (abs_le.1 (hbox z hz))
  have hle : max ((discAt lam (S.θ j) S j x y p1' p2' ω).1
        - (discAt lam (S.θ j) S j x y p1 p2 ω).1)
      ((discAt lam (S.θ j) S j x y p1' p2' ω).2 - (discAt lam (S.θ j) S j x y p1 p2 ω).2)
        ≤ riseSup lam (S.θ j) S j x y K k ω := by
    unfold riseSup
    refine le_trans (le_of_eq ?_) (L6b2_le_fold _ _ ((p1, p2), (p1', p2')) ?_)
    · exact (ite_eq_left (And.intro h1 (And.intro h2 (And.intro d1 d2)))).symm
    · simp only [Finset.mem_product]
      exact ⟨⟨hmem _ (by simp), hmem _ (by simp)⟩, hmem _ (by simp), hmem _ (by simp)⟩
  rw [hr]
  cases s
  · have h := (le_max_left _ _).trans hle
    simp only [pick, Bool.false_eq_true, ite_false]
    linarith
  · have h := (le_max_right _ _).trans hle
    simp only [pick, ite_true]
    linarith

private lemma L6b2_neBot (a c : ℝ) : (ratBelow a c).NeBot := by
  refine comap_neBot fun t ht => ?_
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 ht
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self a hε)
  obtain ⟨p', hp1', hp2'⟩ := exists_rat_btwn (sub_lt_self c hε)
  refine ⟨(p, p'), h ⟨?_, hp2, hp2'⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith

theorem L6b2_holds (𝓜 : Set Model) : L6b2 𝓜 := by
  intro ext small lam b B κ q S hS φ hφ r x y hxy
  obtain ⟨-, -, hntop, hutop, -, -⟩ := L6b2_scales 𝓜 hS φ hφ x y hxy
  have hDtop : Tendsto (fun j => S.inUnit (φ j)) atTop atTop := hntop.atTop_mul_atTop₀ hutop
  let D : ℕ → ℝ := fun j => S.inUnit (φ j)
  -- the copies depend on the input only through its lattice point
  have hrep : ∀ᵐ ω ∂r.P, ∀ j : ℕ, 0 < D j → ∀ (w : ℚ × ℚ) (s : Bool),
      r.Yd j ω (vc x y w.1 w.2 s)
        = r.Yd j ω (vc x y (ratIn (D j) ⌊D j * w.1⌋) (ratIn (D j) ⌊D j * w.2⌋) s) := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hD : 0 < D j
    · have h : ∀ᵐ ω ∂r.P, ∀ (w : ℚ × ℚ) (s : Bool), r.Yd j ω (vc x y w.1 w.2 s)
          = r.Yd j ω (vc x y (ratIn (D j) ⌊D j * w.1⌋) (ratIn (D j) ⌊D j * w.2⌋) s) := by
        refine ae_all_iff.2 fun w => ae_all_iff.2 fun s => ?_
        refine L6b2_law r j {z : Coord → ℝ | z (vc x y w.1 w.2 s)
          = z (vc x y (ratIn (D j) ⌊D j * w.1⌋) (ratIn (D j) ⌊D j * w.2⌋) s)}
          (measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)) fun ω => ?_
        change coord lam S (φ j) ω _ = coord lam S (φ j) ω _
        rw [L6b2_coord _ _ _ _ _ hxy, L6b2_coord _ _ _ _ _ hxy, L6b2_ratIn (D j) hD,
          L6b2_ratIn (D j) hD]
      exact h.mono fun ω h _ => h
    · exact ae_of_all _ fun ω h => absurd h hD
  -- the rise bound for the copies
  have hrise : ∀ᵐ ω ∂r.P, ∀ (j K k : ℕ), 0 < D j → ∀ (p1 p2 p1' p2' : ℤ) (s : Bool),
      (∀ z ∈ [p1, p2, p1', p2'], |z| ≤ ⌊(K : ℝ) * D j⌋) → p1 ≤ p1' → p2 ≤ p2' →
      ((p1' - p1 : ℤ) : ℝ) ≤ D j / 2 ^ k → ((p2' - p2 : ℤ) : ℝ) ≤ D j / 2 ^ k →
      r.Yd j ω (vc x y (ratIn (D j) p1') (ratIn (D j) p2') s)
        ≤ r.Yd j ω (vc x y (ratIn (D j) p1) (ratIn (D j) p2) s) + r.Yd j ω (rc x y K k) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun K => ae_all_iff.2 fun k => ?_
    by_cases hD : 0 < D j
    swap
    · exact ae_of_all _ fun ω h => absurd h hD
    have h : ∀ᵐ ω ∂r.P, ∀ (p1 p2 p1' p2' : ℤ) (s : Bool),
        (∀ z ∈ [p1, p2, p1', p2'], |z| ≤ ⌊(K : ℝ) * D j⌋) → p1 ≤ p1' → p2 ≤ p2' →
        ((p1' - p1 : ℤ) : ℝ) ≤ D j / 2 ^ k → ((p2' - p2 : ℤ) : ℝ) ≤ D j / 2 ^ k →
        r.Yd j ω (vc x y (ratIn (D j) p1') (ratIn (D j) p2') s)
          ≤ r.Yd j ω (vc x y (ratIn (D j) p1) (ratIn (D j) p2) s)
            + r.Yd j ω (rc x y K k) := by
      refine ae_all_iff.2 fun p1 => ae_all_iff.2 fun p2 => ae_all_iff.2 fun p1' =>
        ae_all_iff.2 fun p2' => ae_all_iff.2 fun s => ?_
      by_cases hc : (∀ z ∈ [p1, p2, p1', p2'], |z| ≤ ⌊(K : ℝ) * D j⌋) ∧ p1 ≤ p1' ∧ p2 ≤ p2' ∧
          ((p1' - p1 : ℤ) : ℝ) ≤ D j / 2 ^ k ∧ ((p2' - p2 : ℤ) : ℝ) ≤ D j / 2 ^ k
      swap
      · exact ae_of_all _ fun ω h1 h2 h3 h4 h5 => absurd ⟨h1, h2, h3, h4, h5⟩ hc
      obtain ⟨c1, c2, c3, c4, c5⟩ := hc
      have h := L6b2_law r j {z : Coord → ℝ | z (vc x y (ratIn (D j) p1') (ratIn (D j) p2') s)
          ≤ z (vc x y (ratIn (D j) p1) (ratIn (D j) p2) s) + z (rc x y K k)}
        (measurableSet_le (measurable_pi_apply _)
          (Measurable.add (measurable_pi_apply (vc x y (ratIn (D j) p1) (ratIn (D j) p2) s))
            (measurable_pi_apply (rc x y K k)))) (fun ω => by
          change coord lam S (φ j) ω _ ≤ coord lam S (φ j) ω _ + _
          rw [L6b2_coord _ _ _ _ _ hxy, L6b2_coord _ _ _ _ _ hxy, L6b2_ratIn (D j) hD,
            L6b2_ratIn (D j) hD, L6b2_ratIn (D j) hD, L6b2_ratIn (D j) hD]
          exact L6b2_rise lam S (φ j) x y hxy K k p1 p2 p1' p2' ω c1 c2 c3 c4 c5 s)
      exact h.mono fun ω h _ _ _ _ _ => h
    exact h.mono fun ω h _ => h
  filter_upwards [hrep, hrise, r.conv, small lam b B κ q S hS φ hφ r x y hxy] with ω h1 h2 hc hs
  intro a c α γ ha hc' ε hε
  have htend : ∀ i : Coord, Tendsto (fun j => r.Yd j ω i) atTop (𝓝 (r.Y ω i)) :=
    fun i => tendsto_pi_nhds.1 hc i
  obtain ⟨K, hK⟩ := exists_nat_gt (max |α| |γ| + 2)
  have hα : |α| + 2 < K := by linarith [le_max_left |α| |γ|]
  have hγ : |γ| + 2 < K := by linarith [le_max_right |α| |γ|]
  obtain ⟨k, hk⟩ := ((hs.2.2.2.2 K).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by
    positivity))).exists
  set η : ℝ := (1 / 2) ^ (k + 1) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hη2 : 2 * η = 1 / 2 ^ k := by rw [hη, pow_succ, one_div, inv_pow]; ring
  -- a rational input just below `(α, γ)` with values close to the extension
  have hw : ∃ w : ℚ × ℚ, α - η < w.1 ∧ (w.1 : ℝ) < α ∧ γ - η < w.2 ∧ (w.2 : ℝ) < γ ∧
      r.Y ω (vc x y w.1 w.2 false) < limF r x y α γ ω + ε / 3 ∧
      r.Y ω (vc x y w.1 w.2 true) < limG r x y α γ ω + ε / 3 := by
    have := L6b2_neBot α γ
    have hF : Tendsto (fun w : ℚ × ℚ => r.Y ω (vc x y w.1 w.2 false)) (ratBelow α γ)
        (𝓝 (limF r x y α γ ω)) := (ext _ hs.1).1 α γ
    have hG : Tendsto (fun w : ℚ × ℚ => r.Y ω (vc x y w.1 w.2 true)) (ratBelow α γ)
        (𝓝 (limG r x y α γ ω)) := (ext _ hs.2.1).1 α γ
    have h3 : Tendsto (fun w : ℚ × ℚ => ((w.1 : ℝ), (w.2 : ℝ))) (ratBelow α γ)
        (𝓝[Set.Iio α ×ˢ Set.Iio γ] (α, γ)) := tendsto_comap
    have h4 := h3.mono_right nhdsWithin_le_nhds
    have e1 := h4.fst_nhds.eventually (lt_mem_nhds (sub_lt_self α hη0))
    have e2 := h4.snd_nhds.eventually (lt_mem_nhds (sub_lt_self γ hη0))
    have e3 := h3.eventually (eventually_mem_nhdsWithin)
    have e4 := hF.eventually (gt_mem_nhds (show limF r x y α γ ω < limF r x y α γ ω + ε / 3 by
      linarith))
    have e5 := hG.eventually (gt_mem_nhds (show limG r x y α γ ω < limG r x y α γ ω + ε / 3 by
      linarith))
    obtain ⟨w, f1, f2, f3, f4, f5⟩ := (e1.and (e2.and (e3.and (e4.and e5)))).exists
    exact ⟨w, f1, f3.1, f2, f3.2, f4, f5⟩
  obtain ⟨w, w1, w2, w3, w4, w5, w6⟩ := hw
  have hF := (htend (vc x y w.1 w.2 false)).eventually (gt_mem_nhds w5)
  have hG := (htend (vc x y w.1 w.2 true)).eventually (gt_mem_nhds w6)
  have hR := (htend (rc x y K k)).eventually (gt_mem_nhds hk)
  have hfl : ∀ z : ℝ, Tendsto (fun j => (⌊D j * z⌋ : ℝ) / D j) atTop (𝓝 z) :=
    fun z => L6b2_floor D hDtop z
  filter_upwards [hF, hG, hR, hDtop.eventually_gt_atTop 0, hDtop.eventually_ge_atTop 1,
    ha.eventually (lt_mem_nhds w2), hc'.eventually (lt_mem_nhds w4),
    ha.eventually (gt_mem_nhds (lt_add_of_pos_right α (half_pos hη0))),
    hc'.eventually (gt_mem_nhds (lt_add_of_pos_right γ (half_pos hη0))),
    (hfl w.1).eventually (lt_mem_nhds (show α - η < (w.1 : ℝ) from w1)),
    (hfl w.2).eventually (lt_mem_nhds (show γ - η < (w.2 : ℝ) from w3)),
    (hfl w.1).eventually (gt_mem_nhds w2), (hfl w.2).eventually (gt_mem_nhds w4),
    hDtop.eventually_ge_atTop (2 / η)]
    with j jF jG jR hD hD1 ja jc ja' jc' jw1 jw2 jw1' jw2' hDη
  have hD' : 0 < D j := hD
  set p1 : ℤ := ⌊D j * w.1⌋ with hp1
  set p2 : ℤ := ⌊D j * w.2⌋ with hp2
  have hle : ∀ (z : ℤ) (t : ℝ), t < (z : ℝ) / D j → ⌊D j * t⌋ ≤ z := by
    intro z t h
    have h' : D j * t < z := by rw [mul_comm]; exact (lt_div_iff₀ hD').1 h
    exact_mod_cast (Int.floor_le _).trans h'.le
  have hbox : ∀ (z : ℤ) (t : ℝ), |t| + 2 < K → |(z : ℝ) / D j - t| ≤ 1 →
      |z| ≤ ⌊(K : ℝ) * D j⌋ := by
    intro z t ht h
    refine Int.le_floor.2 ?_
    have h' : |(z : ℝ) / D j| ≤ K := by
      have := abs_sub_abs_le_abs_sub ((z : ℝ) / D j) t
      linarith
    rw [abs_div, abs_of_pos hD', div_le_iff₀ hD'] at h'
    exact_mod_cast h'
  have hdiff : ∀ (z z' : ℤ) (t : ℝ), t - η < (z : ℝ) / D j → (z' : ℝ) / D j < t + η / 2 →
      ((z' - z : ℤ) : ℝ) ≤ D j / 2 ^ k := by
    intro z z' t h h'
    rw [lt_div_iff₀ hD'] at h
    rw [div_lt_iff₀ hD'] at h'
    have e : D j / 2 ^ k = 2 * η * D j := by rw [hη2]; ring
    rw [e]
    push_cast
    have : 0 ≤ η / 2 * D j := by positivity
    linarith
  have hbounds : ∀ (z : ℤ) (t : ℝ), t - η < (z : ℝ) / D j → (z : ℝ) / D j < t + η / 2 →
      |(z : ℝ) / D j - t| ≤ 1 := by
    intro z t h h'
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have h_a : α - η < (a j : ℝ) / D j := lt_trans w1 ja
  have h_c : γ - η < (c j : ℝ) / D j := lt_trans w3 jc
  have b1 : |p1| ≤ ⌊(K : ℝ) * D j⌋ :=
    hbox p1 α hα (hbounds p1 α jw1 (lt_trans jw1' (by linarith)))
  have b2 : |p2| ≤ ⌊(K : ℝ) * D j⌋ :=
    hbox p2 γ hγ (hbounds p2 γ jw2 (lt_trans jw2' (by linarith)))
  have b3 : |a j| ≤ ⌊(K : ℝ) * D j⌋ := hbox (a j) α hα (hbounds (a j) α h_a ja')
  have b4 : |c j| ≤ ⌊(K : ℝ) * D j⌋ := hbox (c j) γ hγ (hbounds (c j) γ h_c jc')
  have hstep : ∀ s : Bool, r.Yd j ω (vc x y (ratIn (D j) (a j)) (ratIn (D j) (c j)) s)
      ≤ r.Yd j ω (vc x y w.1 w.2 s) + r.Yd j ω (rc x y K k) := by
    intro s
    rw [h1 j hD' w s]
    refine h2 j K k hD' p1 p2 (a j) (c j) s ?_ (hle _ _ ja) (hle _ _ jc)
      (hdiff p1 (a j) α jw1 ja') (hdiff p2 (c j) γ jw2 jc')
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have s0 := hstep false
  have s1 := hstep true
  change r.Yd j ω (vc x y (ratIn (D j) (a j)) (ratIn (D j) (c j)) false) ≤ _ ∧
    r.Yd j ω (vc x y (ratIn (D j) (a j)) (ratIn (D j) (c j)) true) ≤ _
  exact ⟨by linarith, by linarith⟩

end ArwHyper
