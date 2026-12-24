/-
The number of visits of the walk on independent fair signs: it ends almost surely, and the moments
of its visits to `j` are bounded by powers of `G_jj`.

The moments are bounded by induction on the number of steps: the expected number of sets of `k`
visits to `j` made by time `t` from `y` is at most `G_yj G_jj ^ (k - 1)`.
-/
import ArwInterface.WalkBasics

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArwInterface

/-- The number of visits to `j` made in the first `t` steps of the walk from `y`. -/
def cnt (n y j t : ℕ) (c : ℕ × ℕ → Bool) : ℕ := (walkPath n (coinSig c) y 0 t).2 j

/-- The coins which are left when `τ j` of them have been used at each `j`. -/
def shiftCoin (τ : ℕ → ℕ) (c : ℕ × ℕ → Bool) : ℕ × ℕ → Bool := fun p => c (p.1, p.2 + τ p.1)

lemma shiftSig_coinSig (τ : ℕ → ℕ) (c : ℕ × ℕ → Bool) :
    shiftSig τ (coinSig c) = coinSig (shiftCoin τ c) := rfl

lemma measurable_shiftCoin (τ : ℕ → ℕ) : Measurable (shiftCoin τ) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma cnt_zero (n y j : ℕ) (c : ℕ × ℕ → Bool) : cnt n y j 0 c = 0 := rfl

lemma cnt_outside (n j t : ℕ) {y : ℕ} (hy : y ∉ Finset.Icc 1 n) (c : ℕ × ℕ → Bool) :
    cnt n y j t c = 0 := by
  unfold cnt
  rw [walkPath_of_exit n (coinSig c) y 0 (T := 0) (by simpa [walkPath_zero] using hy)
    (Nat.zero_le t)]
  rfl

lemma measurableSet_coin (q : ℕ × ℕ) (b : Bool) :
    MeasurableSet {c : ℕ × ℕ → Bool | c q = b} :=
  (measurable_pi_apply q : Measurable fun c : ℕ × ℕ → Bool => c q) (measurableSet_singleton b)

/-- The first step. -/
lemma cnt_succ (n j t : ℕ) {y : ℕ} (hy : y ∈ Finset.Icc 1 n) (c : ℕ × ℕ → Bool) :
    cnt n y j (t + 1) c = (if y = j then 1 else 0)
      + cnt n (if c (y, 0) then y + 1 else y - 1) j t (shiftCoin (Pi.single y 1) c) := by
  have hy1 : 1 ≤ y := (Finset.mem_Icc.1 hy).1
  have hstep : walkStep n (coinSig c) (y, 0)
      = (if c (y, 0) then y + 1 else y - 1, Pi.single y 1) := by
    unfold walkStep
    rw [ite_eq_left hy]
    refine Prod.ext ?_ rfl
    simp only [coinSig, Pi.zero_apply]
    split_ifs <;> omega
  unfold cnt
  rw [walkPath_succ_first, hstep, walkPath_shift, shiftSig_coinSig]
  dsimp only
  rw [Pi.add_apply, Pi.single_apply]
  congr 1
  exact if_congr eq_comm rfl rfl

lemma measurable_cnt (n j t : ℕ) : ∀ y, Measurable (cnt n y j t) := by
  induction t with
  | zero =>
    intro y
    exact measurable_const
  | succ t ih =>
    intro y
    by_cases hy : y ∈ Finset.Icc 1 n
    · have h : cnt n y j (t + 1) = fun c => (if y = j then 1 else 0)
          + (if c (y, 0) = true then cnt n (y + 1) j t (shiftCoin (Pi.single y 1) c)
              else cnt n (y - 1) j t (shiftCoin (Pi.single y 1) c)) := by
        funext c
        rw [cnt_succ n j t hy]
        split_ifs <;> rfl
      rw [h]
      refine measurable_const.add (Measurable.ite ?_ ((ih _).comp (measurable_shiftCoin _))
        ((ih _).comp (measurable_shiftCoin _)))
      exact measurableSet_coin (y, 0) true
    · have h : cnt n y j (t + 1) = fun _ => 0 := funext fun c => cnt_outside n j (t + 1) hy c
      rw [h]
      exact measurable_const

/-! ### The coins -/

instance : IsProbabilityMeasure coinLaw := by
  unfold coinLaw
  infer_instance

/-- Reading independent fair coins at distinct places gives independent fair coins. -/
lemma coinLaw_map_reindex (f : ℕ × ℕ → ℕ × ℕ) (hf : Function.Injective f) :
    coinLaw.map (fun c p => c (f p)) = coinLaw := by
  classical
  have hm : Measurable fun (c : ℕ × ℕ → Bool) p => c (f p) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have h : (fun (c : ℕ × ℕ → Bool) p => c (f p)) ⁻¹' Set.pi s t
      = Set.pi (s.image f : Set (ℕ × ℕ)) fun q => t (Function.invFun f q) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_image, Set.forall_mem_image,
      Finset.mem_coe]
    exact forall₂_congr fun p _ => by rw [Function.leftInverse_invFun hf]
  rw [h, coinLaw, Measure.infinitePi_pi _ fun _ _ => ht _, Finset.prod_image hf.injOn]
  simp only [Function.leftInverse_invFun hf _]

lemma coin_singleton (b : Bool) : (PMF.uniformOfFintype Bool).toMeasure {b} = 2⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat]

/-- One coin is independent of the coins read at distinct other places. -/
lemma coinLaw_restrict_map (f : ℕ × ℕ → ℕ × ℕ) (hf : Function.Injective f) (q : ℕ × ℕ)
    (hq : q ∉ Set.range f) (b : Bool) :
    (coinLaw.restrict {c | c q = b}).map (fun c p => c (f p)) = (2 : ℝ≥0∞)⁻¹ • coinLaw := by
  classical
  have hm : Measurable fun (c : ℕ × ℕ → Bool) p => c (f p) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have key : (2 : ℝ≥0∞) • (coinLaw.restrict {c | c q = b}).map (fun c p => c (f p))
      = coinLaw := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have hS : MeasurableSet (Set.pi (s : Set (ℕ × ℕ)) t) :=
      MeasurableSet.pi s.countable_toSet fun i _ => ht i
    rw [Measure.smul_apply, Measure.map_apply hm hS, Measure.restrict_apply (hm hS)]
    have hqs : q ∉ s.image f := fun h => by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.1 h
      exact hq ⟨p, hp⟩
    have h : (fun (c : ℕ × ℕ → Bool) p => c (f p)) ⁻¹' Set.pi s t ∩ {c | c q = b}
        = Set.pi (insert q (s.image f) : Finset (ℕ × ℕ))
            (Function.update (fun r => t (Function.invFun f r)) q {b}) := by
      ext c
      rw [Finset.coe_insert, Set.insert_pi, Set.mem_inter_iff, Set.mem_inter_iff, and_comm]
      refine and_congr (by simp) ?_
      simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_image, Set.forall_mem_image,
        Finset.mem_coe]
      refine forall₂_congr fun p _ => ?_
      rw [Function.update_of_ne (fun e => hq ⟨p, e⟩), Function.leftInverse_invFun hf]
    have hmeas : ∀ r ∈ insert q (s.image f),
        MeasurableSet (Function.update (fun r => t (Function.invFun f r)) q {b} r) := by
      intro r _
      rcases eq_or_ne r q with e | e
      · subst e
        rw [Function.update_self]
        exact measurableSet_singleton _
      · rw [Function.update_of_ne e]
        exact ht _
    rw [h, coinLaw, Measure.infinitePi_pi _ hmeas, Finset.prod_insert hqs, Function.update_self,
      coin_singleton, Finset.prod_image hf.injOn, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Function.update_of_ne (fun e => hq ⟨p, e⟩), Function.leftInverse_invFun hf]
  conv_rhs => rw [← key]
  rw [smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]

/-- The first coin at `y` and the coins which are left after it. -/
lemma lintegral_first (y : ℕ) (H : Bool → (ℕ × ℕ → Bool) → ℝ≥0∞) (hH : ∀ b, Measurable (H b)) :
    ∫⁻ c, H (c (y, 0)) (shiftCoin (Pi.single y 1) c) ∂coinLaw
      = 2⁻¹ * (∫⁻ c, H true c ∂coinLaw + ∫⁻ c, H false c ∂coinLaw) := by
  have hf : Function.Injective fun p : ℕ × ℕ =>
      (p.1, p.2 + (Pi.single y 1 : ℕ → ℕ) p.1) := by
    rintro ⟨a, k⟩ ⟨a', k'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact Prod.ext rfl (Nat.add_right_cancel h)
  have hq : (y, 0) ∉ Set.range fun p : ℕ × ℕ =>
      (p.1, p.2 + (Pi.single y 1 : ℕ → ℕ) p.1) := by
    rintro ⟨⟨a, k⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [Pi.single_eq_same] at h
    omega
  have part : ∀ b, ∫⁻ c in {c : ℕ × ℕ → Bool | c (y, 0) = b},
        H (c (y, 0)) (shiftCoin (Pi.single y 1) c) ∂coinLaw
      = 2⁻¹ * ∫⁻ c, H b c ∂coinLaw := by
    intro b
    have hS := measurableSet_coin (y, 0) b
    rw [setLIntegral_congr_fun hS (g := fun c => H b (shiftCoin (Pi.single y 1) c))
        (fun c (hc : c (y, 0) = b) => by simp only [hc]),
      ← lintegral_map (hH b) (measurable_shiftCoin _)]
    unfold shiftCoin
    rw [coinLaw_restrict_map _ hf _ hq b, lintegral_smul_measure, smul_eq_mul]
  have hS := measurableSet_coin (y, 0) true
  have hc : {c : ℕ × ℕ → Bool | c (y, 0) = true}ᶜ = {c | c (y, 0) = false} := by
    ext c
    simp
  rw [← lintegral_add_compl _ hS, hc, part true, part false, mul_add]

/-! ### The Green function -/

lemma G_left (n j : ℕ) : G n 0 j = 0 := by
  simp [G]

lemma G_right (n j : ℕ) (hj : j ≤ n + 1) : G n (n + 1) j = 0 := by
  have h : (j : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
  simp [G, max_eq_left h]

lemma G_of_le (n : ℕ) {y j : ℕ} (h : y ≤ j) :
    G n y j = 2 * (y : ℝ) * ((n : ℝ) + 1 - j) / ((n : ℝ) + 1) := by
  have h' : (y : ℝ) ≤ j := by exact_mod_cast h
  rw [G, min_eq_left h', max_eq_right h']

lemma G_of_ge (n : ℕ) {y j : ℕ} (h : j ≤ y) :
    G n y j = 2 * (j : ℝ) * ((n : ℝ) + 1 - y) / ((n : ℝ) + 1) := by
  have h' : (j : ℝ) ≤ y := by exact_mod_cast h
  rw [G, min_eq_right h', max_eq_left h']

lemma G_step (n : ℕ) {y j : ℕ} (hy : 1 ≤ y) :
    G n y j = (if y = j then 1 else 0) + (G n (y - 1) j + G n (y + 1) j) / 2 := by
  have hL : (n : ℝ) + 1 ≠ 0 := by positivity
  rcases lt_trichotomy y j with h | h | h
  · rw [ite_eq_right h.ne, G_of_le n h.le, G_of_le n (show y - 1 ≤ j by omega),
      G_of_le n (show y + 1 ≤ j by omega), Nat.cast_sub hy]
    push_cast
    ring
  · subst h
    rw [ite_eq_left rfl, G_of_le n le_rfl, G_of_le n (show y - 1 ≤ y by omega),
      G_of_ge n (show y ≤ y + 1 by omega), Nat.cast_sub hy]
    push_cast
    field_simp
    ring
  · rw [ite_eq_right h.ne', G_of_ge n h.le, G_of_ge n (show j ≤ y - 1 by omega),
      G_of_ge n (show j ≤ y + 1 by omega), Nat.cast_sub hy]
    push_cast
    ring

lemma G_nonneg (n : ℕ) {y j : ℕ} (hy : y ≤ n + 1) (hj : j ≤ n + 1) : 0 ≤ G n y j := by
  have h1 : (y : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hy
  have h2 : (j : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
  have h3 : 0 ≤ (n : ℝ) + 1 - max (y : ℝ) j := sub_nonneg.2 (max_le h1 h2)
  unfold G
  positivity

lemma G_le_diag (n : ℕ) {y j : ℕ} (hy : y ≤ n + 1) (hj : j ≤ n + 1) : G n y j ≤ G n j j := by
  have h1 : (y : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hy
  have h2 : (j : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
  rcases le_total y j with h | h
  · have h' : (y : ℝ) ≤ j := by exact_mod_cast h
    rw [G_of_le n h, G_of_le n le_rfl]
    have : 0 ≤ (n : ℝ) + 1 - j := by linarith
    gcongr
  · have h' : (j : ℝ) ≤ y := by exact_mod_cast h
    rw [G_of_ge n h, G_of_le n le_rfl]
    gcongr

lemma one_le_G_diag (n : ℕ) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) : 1 ≤ G n j j := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have h2' : (j : ℝ) ≤ n := by exact_mod_cast h2
  have hL : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [G_of_le n le_rfl, le_div_iff₀ hL]
  nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2')]

/-! ### The moments -/

lemma half_add_le {A B : ℝ≥0∞} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : A ≤ ENNReal.ofReal a)
    (hB : B ≤ ENNReal.ofReal b) (h : (a + b) / 2 ≤ c) : 2⁻¹ * (A + B) ≤ ENNReal.ofReal c := by
  refine le_trans (mul_le_mul_right (add_le_add hA hB) _) ?_
  rw [← ENNReal.ofReal_add ha hb, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The expected number of sets of `m + 1` visits to `j` made by time `t` from `y`. -/
lemma lintegral_choose_cnt_le (n j : ℕ) (hj : j ∈ Finset.Icc 1 n) (t : ℕ) :
    ∀ y m, y ≤ n + 1 → ∫⁻ c, ((cnt n y j t c).choose (m + 1) : ℝ≥0∞) ∂coinLaw
      ≤ ENNReal.ofReal (G n y j * G n j j ^ m) := by
  have hjn : j ≤ n + 1 := by
    have := (Finset.mem_Icc.1 hj).2
    omega
  have hg : 1 ≤ G n j j := one_le_G_diag n hj
  induction t with
  | zero =>
    intro y m _
    simp [cnt_zero]
  | succ t ih =>
    intro y m hyn
    by_cases hy : y ∈ Finset.Icc 1 n
    swap
    · simp [cnt_outside n j (t + 1) hy]
    obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.1 hy
    have hu : y + 1 ≤ n + 1 := by omega
    have hd : y - 1 ≤ n + 1 := by omega
    have hG := G_step n (j := j) hy1
    have nu : 0 ≤ G n (y + 1) j := G_nonneg n hu hjn
    have nd : 0 ≤ G n (y - 1) j := G_nonneg n hd hjn
    have meas : ∀ (y' k : ℕ), Measurable fun c => ((cnt n y' j t c).choose k : ℝ≥0∞) :=
      fun y' k => (measurable_from_nat (f := fun N : ℕ => (N.choose k : ℝ≥0∞))).comp
        (measurable_cnt n j t y')
    let H : Bool → (ℕ × ℕ → Bool) → ℝ≥0∞ := fun b c =>
      (((if y = j then 1 else 0) + cnt n (if b then y + 1 else y - 1) j t c).choose (m + 1) :)
    have hH : ∀ b, Measurable (H b) := fun b =>
      (measurable_from_nat (f := fun N : ℕ =>
        ((((if y = j then 1 else 0) + N).choose (m + 1) : ℕ) : ℝ≥0∞))).comp
        (measurable_cnt n j t _)
    have e : ∫⁻ c, ((cnt n y j (t + 1) c).choose (m + 1) : ℝ≥0∞) ∂coinLaw
        = ∫⁻ c, H (c (y, 0)) (shiftCoin (Pi.single y 1) c) ∂coinLaw :=
      lintegral_congr fun c => by
        simp only [H]
        rw [cnt_succ n j t hy]
    rw [e, lintegral_first y H hH]
    by_cases h : y = j
    swap
    · rw [ite_eq_right h, zero_add] at hG
      simp only [H, ite_eq_right h, zero_add, ite_true, Bool.false_eq_true, ite_false]
      have gm : (0 : ℝ) ≤ G n j j ^ m := pow_nonneg (by linarith) m
      refine half_add_le (mul_nonneg nu gm) (mul_nonneg nd gm) (ih _ m hu) (ih _ m hd) ?_
      rw [hG]
      exact le_of_eq (by ring)
    rw [ite_eq_left h] at hG
    have hgy : G n y j = G n j j := by rw [h]
    rw [hgy] at hG ⊢
    have split : ∀ y', ∫⁻ c, (((1 + cnt n y' j t c).choose (m + 1) : ℕ) : ℝ≥0∞) ∂coinLaw
        = ∫⁻ c, ((cnt n y' j t c).choose m : ℝ≥0∞) ∂coinLaw
          + ∫⁻ c, ((cnt n y' j t c).choose (m + 1) : ℝ≥0∞) ∂coinLaw := by
      intro y'
      rw [← lintegral_add_left (meas y' m)]
      refine lintegral_congr fun c => ?_
      rw [Nat.add_comm 1, Nat.choose_succ_succ', Nat.cast_add]
    simp only [H, ite_eq_left h, ite_true, Bool.false_eq_true, ite_false]
    rw [split, split]
    cases m with
    | zero =>
      have one : ∀ y', ∫⁻ c, ((cnt n y' j t c).choose 0 : ℝ≥0∞) ∂coinLaw = 1 := by
        intro y'
        simp
      have bd : ∀ y', y' ≤ n + 1 → 0 ≤ G n y' j →
          ∫⁻ c, ((cnt n y' j t c).choose 0 : ℝ≥0∞) ∂coinLaw
            + ∫⁻ c, ((cnt n y' j t c).choose (0 + 1) : ℝ≥0∞) ∂coinLaw
          ≤ ENNReal.ofReal (1 + G n y' j) := by
        intro y' hy' h0
        rw [one, ENNReal.ofReal_add zero_le_one h0, ENNReal.ofReal_one]
        refine add_le_add le_rfl ((ih y' 0 hy').trans_eq ?_)
        rw [pow_zero, mul_one]
      refine half_add_le (by linarith) (by linarith) (bd _ hu nu) (bd _ hd nd) ?_
      rw [pow_zero, mul_one]
      linarith
    | succ k =>
      have gk : (0 : ℝ) ≤ G n j j ^ k := pow_nonneg (by linarith) k
      have gk1 : (0 : ℝ) ≤ G n j j ^ (k + 1) := pow_nonneg (by linarith) (k + 1)
      have bd : ∀ y', y' ≤ n + 1 → 0 ≤ G n y' j →
          ∫⁻ c, ((cnt n y' j t c).choose (k + 1) : ℝ≥0∞) ∂coinLaw
            + ∫⁻ c, ((cnt n y' j t c).choose (k + 1 + 1) : ℝ≥0∞) ∂coinLaw
          ≤ ENNReal.ofReal (G n y' j * G n j j ^ k + G n y' j * G n j j ^ (k + 1)) := by
        intro y' hy' h0
        rw [ENNReal.ofReal_add (mul_nonneg h0 gk) (mul_nonneg h0 gk1)]
        exact add_le_add (ih y' k hy') (ih y' (k + 1) hy')
      refine half_add_le (add_nonneg (mul_nonneg nu gk) (mul_nonneg nu gk1))
        (add_nonneg (mul_nonneg nd gk) (mul_nonneg nd gk1)) (bd _ hu nu) (bd _ hd nd) ?_
      have hs : (G n (y - 1) j + G n (y + 1) j) / 2 = G n j j - 1 := by linarith
      have e2 : (G n (y + 1) j * G n j j ^ k + G n (y + 1) j * G n j j ^ (k + 1)
            + (G n (y - 1) j * G n j j ^ k + G n (y - 1) j * G n j j ^ (k + 1))) / 2
          = (G n (y - 1) j + G n (y + 1) j) / 2 * (G n j j ^ k + G n j j ^ (k + 1)) := by ring
      rw [e2, hs, pow_succ (G n j j) k]
      nlinarith [gk]

/-! ### The walk ends -/

/-- While the particle is inside, every step is a visit to some site. -/
lemma sum_counts_eq (n : ℕ) (σ : ℕ → ℕ → ℤ) (y t : ℕ)
    (h : (walkPath n σ y 0 t).1 ∈ Finset.Icc 1 n) :
    ∑ j ∈ Finset.Icc 1 n, (walkPath n σ y 0 t).2 j = t := by
  induction t with
  | zero => simp [walkPath_zero]
  | succ t ih =>
    have h0 : (walkPath n σ y 0 t).1 ∈ Finset.Icc 1 n := by
      by_contra h0
      rw [walkPath_of_exit n σ y 0 h0 (Nat.le_succ t)] at h
      exact h0 h
    have ih := ih h0
    rw [walkPath_succ]
    revert h0 ih
    generalize walkPath n σ y 0 t = q
    obtain ⟨p, d⟩ := q
    intro h0 ih
    simp only at h0 ih
    have e : (walkStep n σ (p, d)).2 = d + Pi.single p 1 := by
      unfold walkStep
      rw [ite_eq_left h0]
      funext j
      by_cases hj : j = p
      · subst hj
        simp
      · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    simp only [e, Pi.add_apply]
    rw [Finset.sum_add_distrib, ih, Finset.sum_pi_single', ite_eq_left h0]

/-- The walk on fair coins leaves `{1, ..., n}` almost surely. -/
theorem ae_walkEnds (n y : ℕ) : ∀ᵐ c ∂coinLaw, WalkEnds n (coinSig c) y 0 := by
  by_cases hy : y ∈ Finset.Icc 1 n
  swap
  · exact ae_of_all _ fun c => ⟨0, by simpa [walkPath_zero] using hy⟩
  have hyn : y ≤ n + 1 := by
    have := (Finset.mem_Icc.1 hy).2
    omega
  rw [ae_iff]
  by_contra h0
  set M : ℝ≥0∞ := ∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (G n y j) with hM
  have hMtop : M ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  obtain ⟨t, ht⟩ := ENNReal.exists_nat_mul_gt h0 hMtop
  have meas : ∀ j, Measurable fun c => (cnt n y j t c : ℝ≥0∞) := fun j =>
    (measurable_from_nat (f := fun N : ℕ => (N : ℝ≥0∞))).comp (measurable_cnt n j t y)
  have hsub : {c : ℕ × ℕ → Bool | ¬ WalkEnds n (coinSig c) y 0}
      ⊆ {c | (t : ℝ≥0∞) ≤ ∑ j ∈ Finset.Icc 1 n, (cnt n y j t c : ℝ≥0∞)} := by
    intro c hc
    have hin : (walkPath n (coinSig c) y 0 t).1 ∈ Finset.Icc 1 n := by
      by_contra h
      exact hc ⟨t, h⟩
    have := sum_counts_eq n (coinSig c) y t hin
    simp only [Set.mem_ofPred_eq, cnt]
    rw [← Nat.cast_sum, this]
  have h1 : (t : ℝ≥0∞) * coinLaw {c | ¬ WalkEnds n (coinSig c) y 0} ≤ M := by
    refine le_trans (mul_le_mul_right (measure_mono hsub) _) ?_
    refine le_trans (mul_meas_ge_le_lintegral₀
      (Finset.aemeasurable_fun_sum _ fun j _ => (meas j).aemeasurable) _) ?_
    rw [lintegral_finsetSum _ fun j _ => meas j]
    refine Finset.sum_le_sum fun j hj => ?_
    have := lintegral_choose_cnt_le n j hj t y 0 hyn
    simpa only [zero_add, Nat.choose_one_right, pow_zero, mul_one] using this
  exact absurd (ht.trans_le h1) (lt_irrefl _)

/-! ### The visits -/

lemma ae_tendsto_cnt (n y j : ℕ) : ∀ᵐ c ∂coinLaw,
    Filter.Tendsto (fun t => cnt n y j t c) Filter.atTop
      (nhds (walkAfter n (coinSig c) y 0 j)) := by
  filter_upwards [ae_walkEnds n y] with c hc
  obtain ⟨T, hT⟩ := hc
  refine tendsto_atTop_of_eventually_const (i₀ := T) fun t ht => ?_
  rw [walkAfter_eq_of_exit n _ _ _ hT, cnt, walkPath_of_exit n _ _ _ hT ht]

lemma aemeasurable_visits (n y j : ℕ) :
    AEMeasurable (fun c => visits n (coinSig c) [y] 0 j) coinLaw := by
  simp only [visits_singleton]
  exact aemeasurable_of_tendsto_metrizable_ae Filter.atTop
    (fun t => (measurable_cnt n j t y).aemeasurable) (ae_tendsto_cnt n y j)

lemma lintegral_choose_visits_le (n y j : ℕ) (hj : j ∈ Finset.Icc 1 n) (hy : y ≤ n + 1) (m : ℕ) :
    ∫⁻ c, ((visits n (coinSig c) [y] 0 j).choose (m + 1) : ℝ≥0∞) ∂coinLaw
      ≤ ENNReal.ofReal (G n j j ^ (m + 1)) := by
  have hjn : j ≤ n + 1 := by
    have := (Finset.mem_Icc.1 hj).2
    omega
  have hg : 1 ≤ G n j j := one_le_G_diag n hj
  have meas : ∀ t, Measurable fun c => ((cnt n y j t c).choose (m + 1) : ℝ≥0∞) := fun t =>
    (measurable_from_nat (f := fun N : ℕ => (N.choose (m + 1) : ℝ≥0∞))).comp
      (measurable_cnt n j t y)
  have mono : Monotone fun (t : ℕ) (c : ℕ × ℕ → Bool) =>
      ((cnt n y j t c).choose (m + 1) : ℝ≥0∞) := fun s t h c =>
    Nat.cast_le.2 (Nat.choose_le_choose _ (walkPath_counts_mono n (coinSig c) y 0 h j))
  have h1 : ∫⁻ c, ((visits n (coinSig c) [y] 0 j).choose (m + 1) : ℝ≥0∞) ∂coinLaw
      ≤ ∫⁻ c, ⨆ t, ((cnt n y j t c).choose (m + 1) : ℝ≥0∞) ∂coinLaw := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_walkEnds n y] with c hc
    obtain ⟨T, hT⟩ := hc
    refine le_iSup_of_le T (le_of_eq ?_)
    rw [visits_singleton, walkAfter_eq_of_exit n _ _ _ hT, cnt]
  refine h1.trans ?_
  rw [lintegral_iSup meas mono]
  refine iSup_le fun t => (lintegral_choose_cnt_le n j hj t y m hy).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (G_le_diag n hy hjn) (pow_nonneg (by linarith) m)

lemma pow_le_choose_bound (N k : ℕ) : N ^ k ≤ k ^ k * (1 + k.factorial * N.choose k) := by
  rcases lt_or_ge N k with h | h
  · exact (Nat.pow_le_pow_left h.le k).trans (Nat.le_mul_of_pos_right _ (by omega))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h1 : N ≤ k * (N + 1 - k) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show k + d + 1 - k = d + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_comm (k * d)]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left d hk) k
  calc N ^ k ≤ (k * (N + 1 - k)) ^ k := Nat.pow_le_pow_left h1 k
    _ = k ^ k * (N + 1 - k) ^ k := mul_pow _ _ _
    _ ≤ k ^ k * (k.factorial * N.choose k) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N k)
    _ ≤ k ^ k * (1 + k.factorial * N.choose k) := Nat.mul_le_mul_left _ (by omega)

/-- **The visit moments**. -/
theorem visitMoments : VisitMoments := by
  intro p hp
  obtain ⟨m, hm⟩ : ∃ m, ⌈p⌉₊ = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (by linarith)).ne'
  have hpk : p ≤ ((m + 1 : ℕ) : ℝ) := hm ▸ Nat.le_ceil p
  set k := m + 1 with hk
  have hk0 : k ≠ 0 := by omega
  refine ⟨2 * (k : ℝ) * (k.factorial : ℝ), fun n x hx j hj => ?_⟩
  have hxn : x ≤ n + 1 := by
    have := (Finset.mem_Icc.1 hx).2
    omega
  have hg : 1 ≤ G n j j := one_le_G_diag n hj
  set B : ℝ := 2 * (k : ℝ) * (k.factorial : ℝ) * G n j j with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ G n j j := by linarith
    positivity
  set f : (ℕ × ℕ → Bool) → ℝ := fun c => (visits n (coinSig c) [x] 0 j : ℝ) with hf
  have hfm : AEStronglyMeasurable f coinLaw :=
    ((measurable_from_nat (f := fun N : ℕ => (N : ℝ))).comp_aemeasurable
      (aemeasurable_visits n x j)).aestronglyMeasurable
  -- the moment of the integer order `k`
  have hreal : (k : ℝ) ^ k * (1 + (k.factorial : ℝ) * G n j j ^ k) ≤ B ^ k := by
    have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
    have h2 : (1 : ℝ) ≤ G n j j ^ k := one_le_pow₀ hg
    have h3 : (1 : ℝ) ≤ (k.factorial : ℝ) * G n j j ^ k := one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : 2 * (k.factorial : ℝ) ≤ (2 * (k.factorial : ℝ)) ^ k :=
      le_self_pow₀ (by linarith) hk0
    have e : B ^ k = (k : ℝ) ^ k * ((2 * (k.factorial : ℝ)) ^ k * G n j j ^ k) := by
      rw [hB, ← mul_pow, ← mul_pow]
      congr 1
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc 1 + (k.factorial : ℝ) * G n j j ^ k ≤ 2 * (k.factorial : ℝ) * G n j j ^ k := by
          linarith
      _ ≤ (2 * (k.factorial : ℝ)) ^ k * G n j j ^ k :=
          mul_le_mul_of_nonneg_right h4 (by linarith)
  have hmom : ∫⁻ c, ‖f c‖ₑ ^ k ∂coinLaw ≤ ENNReal.ofReal B ^ k := by
    have hch : AEMeasurable
        (fun c => ((visits n (coinSig c) [x] 0 j).choose k : ℝ≥0∞)) coinLaw :=
      (measurable_from_nat (f := fun N : ℕ => (N.choose k : ℝ≥0∞))).comp_aemeasurable
        (aemeasurable_visits n x j)
    have h1 : ∫⁻ c, ‖f c‖ₑ ^ k ∂coinLaw
        ≤ ∫⁻ c, ((k ^ k : ℕ) : ℝ≥0∞)
          * (1 + (k.factorial : ℝ≥0∞) * ((visits n (coinSig c) [x] 0 j).choose k : ℝ≥0∞))
          ∂coinLaw := by
      refine lintegral_mono fun c => ?_
      simp only [hf, Real.enorm_natCast]
      exact_mod_cast pow_le_choose_bound (visits n (coinSig c) [x] 0 j) k
    refine h1.trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
      lintegral_add_left measurable_const, lintegral_const_mul'' _ hch, lintegral_one,
      measure_univ, ← ENNReal.ofReal_pow hB0]
    refine le_trans (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right
      (lintegral_choose_visits_le n x j hj hxn m) _)) _) ?_
    have e : ((k ^ k : ℕ) : ℝ≥0∞) * (1 + (k.factorial : ℝ≥0∞) * ENNReal.ofReal (G n j j ^ k))
        = ENNReal.ofReal ((k : ℝ) ^ k * (1 + (k.factorial : ℝ) * G n j j ^ k)) := by
      have g0 : (0 : ℝ) ≤ G n j j ^ k := pow_nonneg (by linarith) k
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, Nat.cast_pow]
    rw [← hk, e]
    exact ENNReal.ofReal_le_ofReal hreal
  have hnorm : eLpNorm f (k : ℝ≥0∞) coinLaw ≤ ENNReal.ofReal B := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (Nat.cast_ne_zero.2 hk0)
      (ENNReal.natCast_ne_top k) hfm, ENNReal.toReal_natCast]
    simp only [ENNReal.rpow_natCast, one_div]
    refine le_trans (ENNReal.rpow_le_rpow hmom (by positivity)) ?_
    rw [ENNReal.pow_rpow_inv_natCast hk0]
  have hle : eLpNorm f (ENNReal.ofReal p) coinLaw ≤ ENNReal.ofReal B := by
    have hpq : ENNReal.ofReal p ≤ (k : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hpk
    exact (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans hnorm
  exact ⟨ae_walkEnds n x, hle.trans_lt ENNReal.ofReal_lt_top, hle⟩

end ArwInterface
