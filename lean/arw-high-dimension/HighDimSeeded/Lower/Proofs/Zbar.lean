/-
`ZbarStmt`: with strong killing late deliveries are rare. After the weak stabilization with `j`
held, the release of `j` runs on fresh instructions and coins, so it is the release tree. A
delivery to `j` of depth `k + 1` needs a retained line of `k + 1` addresses whose walk returns
to `j`.
-/
import HighDimSeeded.Lower.Proofs.HeldState
import HighDimSeeded.Lower.Proofs.Shift
import HighDimSeeded.Lower.Proofs.Shared.ReleaseTree
import HighDimSeeded.Lower.Proofs.Shared.OneDelivery
import HighDimSeeded.Lower.Proofs.Shared.TorusWalk

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open LowerCut

variable {d n : ℕ}

/-! ## One line of the release tree -/

/-- The line of the address `a` is retained and has the directions `w`. -/
private def lineEv {m : ℕ} (a : Fin m → Fin 2) (w : Fin m → Fin d × Bool) :
    Set (List (Fin 2) → TreeDatum d) :=
  {t | ∀ l : Fin m, (t ((List.ofFn a).take l)).2 (a l) = (w l, true)}

private lemma dirLaw_single (e : Fin d × Bool) : dirLaw d {e} = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← lintegral_indicator_one (MeasurableSet.singleton e), lintegral_dirLaw]
  simp [Set.indicator_apply]

private lemma tree_line_le (hd : 0 < d) {lam p : ℝ} (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (a : Fin m → Fin 2) (w : Fin m → Fin d × Bool) :
    treeLaw d lam p (lineEv a w)
      ≤ (((2 * d : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal p) ^ m := by
  classical
  have := prob_dirLaw hd
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold sOf
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  have := prob_coin hs
  have : IsProbabilityMeasure (drawLaw d lam p) := by unfold drawLaw; infer_instance
  let T : List (Fin 2) → Set (TreeDatum d) := fun v =>
    {D | ∀ h : v.length < m, D.2 (a ⟨v.length, h⟩) = (w ⟨v.length, h⟩, true)}
  have hlen : ∀ l : Fin m, ((List.ofFn a).take l).length = l.val := fun l => by
    simp [l.2.le]
  have hinj : Function.Injective fun l : Fin m => (List.ofFn a).take l.val := fun x y h => by
    have := congrArg List.length h
    simp only [hlen] at this
    exact Fin.ext this
  have key : ∀ (l : Fin m) (D : TreeDatum d), D ∈ T ((List.ofFn a).take l) ↔
      D.2 (a l) = (w l, true) := by
    intro l D
    have e : ∀ h : ((List.ofFn a).take l).length < m,
        (⟨((List.ofFn a).take l).length, h⟩ : Fin m) = l := fun h => Fin.ext (hlen l)
    constructor
    · intro hD
      have h : ((List.ofFn a).take l).length < m := by rw [hlen]; exact l.2
      have := hD h
      rwa [e h] at this
    · intro hD h
      rwa [e h]
  have hsub : lineEv a w ⊆ Set.pi
      ↑(Finset.univ.image fun l : Fin m => (List.ofFn a).take l.val) T := by
    intro t ht v hv
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hv
    obtain ⟨l, rfl⟩ := hv
    exact (key l _).2 (ht l)
  refine (measure_mono hsub).trans ?_
  change Measure.infinitePi (fun _ : List (Fin 2) => drawLaw d lam p) _ ≤ _
  rw [Measure.infinitePi_pi _ (fun v _ => (Set.toFinite _).measurableSet),
    Finset.prod_image hinj.injOn]
  refine (Finset.prod_le_prod fun l _ => ?_).trans_eq
    (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have h1 : T ((List.ofFn a).take l.val)
      ⊆ Set.univ ×ˢ
        ((fun g : Fin 2 → (Fin d × Bool) × Bool => g (a l)) ⁻¹' {(w l, true)}) := fun D hD =>
    ⟨trivial, (key l D).1 hD⟩
  refine (measure_mono h1).trans ?_
  have hc : coin01 p {true} = ENNReal.ofReal p := by
    rw [coin01, min_eq_left hp.2, max_eq_right hp.1, coin]
    simp
  unfold drawLaw
  rw [Measure.prod_prod, measure_univ, one_mul,
    (measurePreserving_eval (fun _ : Fin 2 => (dirLaw d).prod (coin01 p)) (a l)).measure_preimage
      (MeasurableSet.singleton _).nullMeasurableSet,
    ← Set.singleton_prod_singleton, Measure.prod_prod, dirLaw_single, hc]

private lemma siteOf_sum (t : List (Fin 2) → TreeDatum d) (j : Torus d n) (a : List (Fin 2)) :
    siteOf t j a = j + ∑ l ∈ Finset.range a.length, tvec ((t (a.take l)).2 (a.getD l 0)).1 := by
  induction a using List.reverseRecOn with
  | nil => simp [siteOf]
  | append_singleton a i ih =>
    have h : ∀ l ∈ Finset.range a.length,
        (tvec ((t ((a ++ [i]).take l)).2 ((a ++ [i]).getD l 0)).1 : Torus d n)
          = tvec ((t (a.take l)).2 (a.getD l 0)).1 := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [List.take_append_of_le_length hl.le, List.getD_append _ _ _ _ hl]
    rw [siteOf_snoc, tstep_eq_add, ih, List.length_append, List.length_singleton,
      Finset.sum_range_succ, Finset.sum_congr rfl h, add_assoc]
    simp

private lemma level_retained (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n))
    (j : Torus d n) (k : ℕ) : ∀ v ∈ (treeLevels t st j k).2,
      ∀ (l : ℕ) (h : l < v.2.length), ((t (v.2.take l)).2 v.2[l]).2 = true := by
  induction k with
  | zero =>
    intro v hv l h
    change v ∈ treeKids j [] (t []) _ at hv
    obtain ⟨i, _, h2, rfl⟩ := mem_treeKids.1 hv
    obtain rfl : l = 0 := by simpa using h
    simpa using h2
  | succ k ih =>
    intro v hv l h
    obtain ⟨x, hx, i, h2, rfl⟩ := mem_levels_succ hv
    simp only [List.length_append, List.length_singleton] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · simp only [List.take_append_of_le_length h.le, List.getElem_append_left h]
      exact ih x hx l h
    · simpa using h2

/-! ## The walk and one generation -/

private lemma hT_add_le (hd : 0 < d) (U : Finset (Torus d n)) (k : ℕ) {B : ℝ}
    (h : ∀ w, hT U k w ≤ B) (l : ℕ) : ∀ z, hT U (k + l) z ≤ B := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    intro z
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [← add_assoc, hT, div_le_iff₀ (by positivity)]
    refine (Finset.sum_le_sum fun e _ => ih _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring

private lemma level_le (hd : 0 < d) {lam p : ℝ} (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (st : Conf (Torus d n)) (j : Torus d n) (k : ℕ) :
    treeLaw d lam p {t | j ∈ (treeLevels t st j k).2.map Prod.fst}
      ≤ ENNReal.ofReal ((2 * p) ^ (k + 1) * hT {j} (k + 1) j) := by
  classical
  set W := Finset.univ.filter fun w : Fin (k + 1) → Fin d × Bool => j + ∑ l, tvec (w l) = j with hW
  have hsub : {t | j ∈ (treeLevels t st j k).2.map Prod.fst}
      ⊆ ⋃ a ∈ (Finset.univ : Finset (Fin (k + 1) → Fin 2)), ⋃ w ∈ W, lineEv a w := by
    intro t ht
    obtain ⟨v, hv, hvj⟩ := List.mem_map.1 ht
    have hlen := levels_length t st j k v hv
    let a : Fin (k + 1) → Fin 2 := fun l => v.2[l.val]'(by omega)
    have ha : List.ofFn a = v.2 :=
      List.ext_getElem (by simp [hlen]) fun i h1 _ => List.getElem_ofFn h1
    let w : Fin (k + 1) → Fin d × Bool := fun l => ((t (v.2.take l)).2 (a l)).1
    have hw : w ∈ W := by
      have hs := siteOf_sum t j v.2
      rw [← levels_site t st j k v hv, hvj, hlen, ← Fin.sum_univ_eq_sum_range] at hs
      rw [hW, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (Eq.trans ?_ hs.symm)⟩
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [List.getD_eq_getElem _ _ (by omega : l.val < v.2.length)]
    simp only [Set.mem_iUnion]
    refine ⟨a, Finset.mem_univ _, w, hw, fun l => ?_⟩
    rw [ha]
    exact Prod.ext rfl (level_retained t st j k v hv l (by omega))
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hbound : ∀ a : Fin (k + 1) → Fin 2, treeLaw d lam p (⋃ w ∈ W, lineEv a w)
      ≤ W.card * (((2 * d : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal p) ^ (k + 1) := fun a => by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun w _ => tree_line_le hd hlam hp a w).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun a _ => hbound a).trans_eq ?_
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h2d : ((2 * d : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 * (d : ℝ))⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hhT : hT {j} (k + 1) j = (W.card : ℝ) / (2 * (d : ℝ)) ^ (k + 1) := by
    rw [hT_eq_card, hW, Finset.card_filter]
    push_cast
    simp only [Finset.mem_singleton]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, h2d, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow
      (mul_nonneg (by positivity) hp.1), ← ENNReal.ofReal_natCast W.card,
    ← ENNReal.ofReal_natCast (2 ^ (k + 1)), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), hhT]
  congr 1
  push_cast
  rw [mul_pow, mul_pow (2 : ℝ) p, inv_pow]
  ring

/-! ## The release on fresh instructions -/

private lemma meas_late (j : Torus d n) (s : Conf (Torus d n) × (Torus d n → ℕ)) (k : ℕ) :
    MeasurableSet {κ : KEnvV (Torus d n) d | j ∈ (levelW tstep κ ∅ j s k).2} := by
  have h : {κ : KEnvV (Torus d n) d | j ∈ (levelW tstep κ ∅ j s k).2}
      = ⋃ w ∈ {w : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) | j ∈ w.2},
        {κ | levelW tstep κ ∅ j s k = w} := by
    ext κ
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun w _ => measurableSet_levelW tstep ∅ j s k w

/-- The release does not read the sleepers of the environment. -/
private lemma levelW_sleep (κ : KEnvV (Torus d n) d) (a : Torus d n → Bool) (H : Set (Torus d n))
    (j : Torus d n) (s : Conf (Torus d n) × (Torus d n → ℕ)) (k : ℕ) :
    levelW tstep ((a, κ.1.2), κ.2) H j s k = levelW tstep κ H j s k := by
  have he : emitW tstep ((a, κ.1.2), κ.2) = emitW tstep κ := rfl
  have hl : localW tstep ((a, κ.1.2), κ.2) = localW tstep κ := by
    funext H y s
    simp only [localW, he]
    rfl
  have hd : deliverW tstep ((a, κ.1.2), κ.2) = deliverW tstep κ := by
    funext H q y
    simp only [deliverW, hl]
  induction k with
  | zero => simp only [levelW, hl]
  | succ k ih => simp only [levelW, ih, hd]

private lemma late_le (read : TreeReadStmt) (hd : 0 < d) {lam r p : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp0 : 0 ≤ p) (hp8 : p < 1 / 8) (j : Torus d n)
    (c : Conf (Torus d n)) (hc1 : c j = some 1) (hc2 : ∀ x, x ≠ j → c x = some 0 ∨ c x = none)
    (b₀ q : ℕ) (hb : 2 * q ≤ b₀) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ w, hT {j} (2 * q) w ≤ B) :
    lawT d n lam r p {κ | ∃ k, b₀ ≤ k ∧ j ∈ (levelW tstep κ ∅ j (c, fun _ => 0) k).2}
      ≤ ENNReal.ofReal B := by
  have hpI : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have hsub : {κ : KEnvV (Torus d n) d |
        ∃ k, b₀ ≤ k ∧ j ∈ (levelW tstep κ ∅ j (c, fun _ => 0) k).2}
      ⊆ ⋃ k, {κ | b₀ ≤ k ∧ j ∈ (levelW tstep κ ∅ j (c, fun _ => 0) k).2} := fun κ h => by
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq] using h
  have hk : ∀ k, lawT d n lam r p
        {κ | b₀ ≤ k ∧ j ∈ (levelW tstep κ ∅ j (c, fun _ => 0) k).2}
      ≤ ENNReal.ofReal ((1 / 4) ^ (k + 1) * B) := by
    intro k
    by_cases h : b₀ ≤ k
    swap
    · simp [h]
    have h1 : lawT d n lam r p {κ | j ∈ (levelW tstep κ ∅ j (c, fun _ => 0) k).2}
        ≤ treeLaw d lam p {t | j ∈ (treeLevels t c j k).2.map Prod.fst} := by
      classical
      have hread := read d n lam r p hd hlam hr hpI c j hc1 hc2 k fun _ L => if j ∈ L then 1 else 0
      rw [← lintegral_indicator_one (meas_late j _ k)]
      refine le_of_eq_of_le (lintegral_congr fun κ => ?_) (hread.le.trans ?_)
      · simp [Set.indicator_apply]
      · refine le_trans (lintegral_mono fun t => ?_) (lintegral_indicator_one_le _)
        simp [Set.indicator_apply]
    refine (measure_mono fun κ hκ => hκ.2).trans (h1.trans ?_)
    refine (level_le hd hlam ⟨hp0, by linarith⟩ c j k).trans (ENNReal.ofReal_le_ofReal ?_)
    have hw : hT {j} (k + 1) j ≤ B := by
      have := hT_add_le hd {j} (2 * q) hB (k + 1 - 2 * q) j
      rwa [show 2 * q + (k + 1 - 2 * q) = k + 1 by omega] at this
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) hw (hT_nonneg _ _ _)
      (by positivity)
  have hsum : HasSum (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1) * B) (B / 3) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).mul_left (1 / 4 * B)
    have e1 : (fun k : ℕ => 1 / 4 * B * (1 / 4 : ℝ) ^ k) = fun k => (1 / 4 : ℝ) ^ (k + 1) * B := by
      funext k
      rw [pow_succ]
      ring
    have e2 : 1 / 4 * B * (1 - 1 / 4 : ℝ)⁻¹ = B / 3 := by
      norm_num
      ring
    rwa [e1, e2] at h
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum hk).trans ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) hB0) hsum.summable,
    hsum.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## The late deliveries -/

private lemma lateEv_le (least : LeastStmt) (meas : MeasStmt) (abel : AbelStmt) (fresh : FreshStmt)
    (read : TreeReadStmt) (hd : 0 < d) {lam r p : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp0 : 0 ≤ p) (hp8 : p < 1 / 8) (α : Torus d n →₀ ℕ)
    (j : Torus d n) (b₀ q : ℕ) (hb : 2 * q ≤ b₀) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w, hT {j} (2 * q) w ≤ B) :
    lawT d n lam r p (lateEv α b₀ ∅ j j)
      ≤ ENNReal.ofReal B * lawT d n lam r p (visT α ∅ j) := by
  classical
  have hpI : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  let vis : KEnvV (Torus d n) d → Torus d n → Bool := fun κ x => decide (κ ∈ visT α {j} x)
  let Good : Conf (Torus d n) → Prop := fun c =>
    c j = some 1 ∧ ∀ x, x ≠ j → c x = some 0 ∨ c x = none
  let env : Ins d n → KEnvV (Torus d n) d := fun i => ((fun _ => false, i.1), i.2)
  let L : Conf (Torus d n) → Set (Ins d n) := fun c =>
    {i | ∃ k, b₀ ≤ k ∧ j ∈ (levelW tstep (env i) ∅ j (c, fun _ => 0) k).2}
  let f : Conf (Torus d n) → (Torus d n → Bool) → Ins d n → ℝ≥0∞ := fun c v i =>
    if v j = true ∧ Good c then (L c).indicator 1 i else 0
  have henv : Measurable env :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hL : ∀ c, MeasurableSet (L c) := by
    intro c
    have h : L c = ⋃ k, ⋃ _ : b₀ ≤ k,
        env ⁻¹' {κ | j ∈ (levelW tstep κ ∅ j (c, fun _ => 0) k).2} := by
      ext i
      simp [L]
    rw [h]
    exact .iUnion fun k => .iUnion fun _ => henv (meas_late j _ k)
  have hfm : ∀ c v, Measurable fun i => f c v i := by
    intro c v
    by_cases h : v j = true ∧ Good c
    · simp only [f, ite_eq_left h]
      exact measurable_const.indicator (hL c)
    · simp only [f, ite_eq_right h]
      exact measurable_const
  have hstate := HeldStateStmt_holds least d n lam r p hd hlam hr hpI α {j}
  have habel := abel d n lam r p hd hlam hr hpI α ∅ j (Finset.notMem_empty j)
  have hins : insert j (∅ : Finset (Torus d n)) = {j} := by simp
  have h1 : lawT d n lam r p (lateEv α b₀ ∅ j j)
      ≤ ∫⁻ κ, f (holdT α {j} κ).1 (vis κ) (shiftK κ (holdT α {j} κ).2) ∂lawT d n lam r p := by
    rw [← lintegral_indicator_one (meas d n α b₀ ∅ j j).2.2.2.2.1]
    refine lintegral_mono_ae ?_
    filter_upwards [hstate] with κ hκ
    by_cases hl : κ ∈ lateEv α b₀ ∅ j j
    swap
    · rw [Set.indicator_of_notMem hl]
      exact bot_le
    rw [Set.indicator_of_mem hl, Pi.one_apply]
    obtain ⟨hv, k, hk, hmem⟩ := hl
    rw [hins] at hv
    unfold relT at hmem
    rw [hins, Finset.coe_empty] at hmem
    have hE : hitE α {j} κ = {j} := by
      unfold hitE
      rw [Finset.filter_singleton, ite_eq_left hv]
    have hgood : Good (holdT α {j} κ).1 := by
      rw [hκ, hE]
      refine ⟨by simp [hitState], fun x hx => ?_⟩
      unfold hitState
      rw [ite_eq_right (by simpa using hx)]
      split_ifs <;> simp
    have hshift := ShiftStmt_holds (Torus d n) d tstep κ ∅ j (holdT α {j} κ).1
      (holdT α {j} κ).2 (fun _ => false) k
    rw [show ((holdT α {j} κ).1, (holdT α {j} κ).2) = holdT α {j} κ from rfl] at hshift
    rw [hshift] at hmem
    have hm : shiftK κ (holdT α {j} κ).2 ∈ L (holdT α {j} κ).1 := ⟨k, hk, hmem⟩
    have hvj : vis κ j = true := decide_eq_true hv
    simp only [f, ite_eq_left (And.intro hvj hgood), Set.indicator_of_mem hm, Pi.one_apply, le_refl]
  have h2 := fresh d n lam r p hd hlam hr hpI α {j} f hfm vis (fun κ x => by simp [vis])
  have h3 : ∀ κ : KEnvV (Torus d n) d,
      (∫⁻ κ', f (holdT α {j} κ).1 (vis κ) (κ'.1.2, κ'.2) ∂lawT d n lam r p)
        ≤ (visT α {j} j).indicator (fun _ => ENNReal.ofReal B) κ := by
    intro κ
    by_cases h : vis κ j = true ∧ Good (holdT α {j} κ).1
    swap
    · simp [f, ite_eq_right h]
    have hv : κ ∈ visT α {j} j := of_decide_eq_true h.1
    rw [Set.indicator_of_mem hv]
    simp only [f, ite_eq_left h]
    have hm : Measurable fun κ' : KEnvV (Torus d n) d => ((κ'.1.2, κ'.2) : Ins d n) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hpre : (∫⁻ κ', (L (holdT α {j} κ).1).indicator 1 (κ'.1.2, κ'.2) ∂lawT d n lam r p)
        = lawT d n lam r p ((fun κ' : KEnvV (Torus d n) d => ((κ'.1.2, κ'.2) : Ins d n)) ⁻¹'
            L (holdT α {j} κ).1) := by
      rw [← lintegral_indicator_one (hm (hL _))]
      rfl
    have hset : (fun κ' : KEnvV (Torus d n) d => ((κ'.1.2, κ'.2) : Ins d n)) ⁻¹'
          L (holdT α {j} κ).1
        = {κ' | ∃ k, b₀ ≤ k ∧
            j ∈ (levelW tstep κ' ∅ j ((holdT α {j} κ).1, fun _ => 0) k).2} := by
      ext κ'
      simp only [Set.mem_preimage, L, env, Set.mem_ofPred_eq, levelW_sleep]
    rw [hpre, hset]
    exact late_le read hd hlam hr hp0 hp8 j _ h.2.1 h.2.2 b₀ q hb hB0 hB
  have h4 : lawT d n lam r p (visT α {j} j) ≤ lawT d n lam r p (visT α ∅ j) := by
    refine measure_mono_ae ?_
    filter_upwards [habel] with κ h hv
    change κ ∈ visT α {j} j at hv
    rw [hins] at h
    exact ((h.2 hv).2 j).2 (Or.inl hv)
  calc lawT d n lam r p (lateEv α b₀ ∅ j j)
      ≤ ∫⁻ κ, ∫⁻ κ', f (holdT α {j} κ).1 (vis κ) (κ'.1.2, κ'.2)
          ∂lawT d n lam r p ∂lawT d n lam r p := h1.trans_eq h2
    _ ≤ ∫⁻ κ, (visT α {j} j).indicator (fun _ => ENNReal.ofReal B) κ ∂lawT d n lam r p :=
        lintegral_mono h3
    _ ≤ ENNReal.ofReal B * lawT d n lam r p (visT α {j} j) := lintegral_indicator_const_le _ _
    _ ≤ ENNReal.ofReal B * lawT d n lam r p (visT α ∅ j) := mul_le_mul_right h4 _

theorem ZbarStmt_of (least : LeastStmt) (meas : MeasStmt) (abel : AbelStmt) (fresh : FreshStmt)
    (read : TreeReadStmt) : ZbarStmt := by
  classical
  intro lam hlam q b₀ hq hb p hp0 hp8
  obtain ⟨C, hC0, hC⟩ := hT_le q
  refine ⟨C * 2 ^ q, ⌈(1 + lam) / lam + (1 + lam)⌉₊ + 1,
    fun d hd => ⟨2 * q, fun n hn z hz α => ?_⟩⟩
  intro r
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hX : (1 + lam) / lam + (1 + lam) ≤ (d : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈(1 + lam) / lam + (1 + lam)⌉₊ ≤ d)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : 0 < (1 + lam) / lam := div_pos (by linarith) hlam
    have h1l : (0 : ℝ) < 1 + lam := by linarith
    have hs1 : 1 / (d : ℝ) ≤ sOf lam := by
      unfold sOf
      rw [div_le_div_iff₀ hdR h1l, one_mul]
      have h2 : (1 + lam) / lam ≤ (d : ℝ) := by linarith only [hX, h1l]
      have := (div_le_iff₀ hlam).1 h2
      linarith only [this]
    have hs2 : 1 / (d : ℝ) ≤ 1 - sOf lam := by
      have e : 1 - sOf lam = 1 / (1 + lam) := by
        unfold sOf
        rw [eq_div_iff h1l.ne', sub_mul, one_mul, div_mul_cancel₀ _ h1l.ne']
        ring
      rw [e]
      exact one_div_le_one_div_of_le h1l (by linarith)
    have hzt : |z * tauOf d| ≤ 1 / (d : ℝ) := by
      have ht : 0 ≤ tauOf d := by unfold tauOf; positivity
      rw [abs_mul, abs_of_nonneg ht]
      refine (mul_le_mul_of_nonneg_right hz ht).trans_eq ?_
      unfold tauOf
      field_simp
    have := abs_le.1 hzt
    change sOf lam + z * tauOf d ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by linarith, by linarith⟩
  have := prob_lawT (n := n) (p := p) hd0 hlam hr
  set B : ℝ := C / (d : ℝ) ^ q with hBdef
  have hB0 : 0 ≤ B := by positivity
  have key : ∀ j : Torus d n,
      Zj lam r p α b₀ j j ≤ B * (lawT d n lam r p).real (visT α ∅ j) := by
    intro j
    have hB : ∀ w, hT {j} (2 * q) w ≤ B := fun w => by
      simpa [hBdef] using hC d n (2 * q) hd0 le_rfl hn {j} w
    have hle := lateEv_le least meas abel fresh read hd0 hlam hr hp0.le hp8 α j b₀ q hb hB0 hB
    unfold Zj Measure.real
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0] at this
  have hTs : Tsum lam r p α = ∑ v : Torus d n, (lawT d n lam r p).real (visT α ∅ v) := by
    unfold Tsum Qf Lf
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← integral_indicator_one (meas d n α b₀ ∅ v v).1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
    simp [ind]
    rfl
  have hτ : B = C * 2 ^ q * tauOf d ^ q := by
    rw [hBdef]
    unfold tauOf
    rw [mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / (2 * (d : ℝ))) = 1 / d by field_simp,
      div_pow, one_pow, mul_one_div]
  calc Zbar lam r p α b₀ = ∑ j : Torus d n, Zj lam r p α b₀ j j := rfl
    _ ≤ ∑ j : Torus d n, B * (lawT d n lam r p).real (visT α ∅ j) :=
        Finset.sum_le_sum fun j _ => key j
    _ = C * 2 ^ q * tauOf d ^ q * Tsum lam r p α := by rw [← Finset.mul_sum, hTs, hτ]

end ArwHighDim.Seeded.Lower
