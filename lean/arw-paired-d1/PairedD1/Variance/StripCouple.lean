/-
The coupling of the discrete maps for separated squares (lines 1587 to 1589).

The centre of copy `i` is `d i = floor (D α i)`. The shift identity reads the given stacks as
stacks `V i` centred there, the shared gap lists give independent stacks `W i` that agree with
`V i` on the gaps of bounded left-jump index, and the square bound for both forces the two least
solutions to be equal.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-! ### Signed counts and windows -/

lemma StripCouplePiece_pred (e : ℤ → Bool) (q : ℤ) :
    count e {false} q = count e {false} (q - 1) + (if e q = false then 1 else 0) := by
  unfold ArwStacks.count
  simp only [Set.mem_singleton_iff]
  rcases le_or_gt q 0 with hq | hq
  · have h1 : Finset.Ioc (q - 1) (0 : ℤ) = insert q (Finset.Ioc q 0) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.Ioc_eq_empty (by omega : ¬ (0 : ℤ) < q),
      Finset.Ioc_eq_empty (by omega : ¬ (0 : ℤ) < q - 1)]
    simp only [Finset.sum_empty]; ring
  · have h1 : Finset.Ioc (0 : ℤ) q = insert q (Finset.Ioc 0 (q - 1)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.Ioc_eq_empty (by omega : ¬ q < (0 : ℤ)),
      Finset.Ioc_eq_empty (by omega : ¬ q - 1 < (0 : ℤ))]
    simp only [Finset.sum_empty]; ring

lemma StripCouplePiece_mono (e : ℤ → Bool) : Monotone (count e {false}) := by
  apply monotone_int_of_le_succ
  intro n
  have := StripCouplePiece_pred e (n + 1)
  rw [add_sub_cancel_right] at this
  rw [this]
  split_ifs <;> omega

lemma StripCouplePiece_agree {α : Type*} (e e' : ℤ → α) (S : Set α) {lo hi y : ℤ}
    (hlo : lo ≤ 0) (hhi : 0 < hi) (h : ∀ k, lo ≤ k → k < hi → e' k = e k) (h1 : lo ≤ y)
    (h2 : y < hi) : count e' S y = count e S y := by
  unfold ArwStacks.count
  congr 1
  all_goals
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    rw [h k (by omega) (by omega)]

lemma StripCouplePiece_leftIdx {e : ℤ → Bool} {δ : ℤ}
    (he : ∃ q, e q = false ∧ count e {false} q = δ) :
    e (leftIdx e δ) = false ∧ count e {false} (leftIdx e δ) = δ := by
  unfold leftIdx
  rw [dite_eq_left he]
  exact he.choose_spec

/-- A position whose signed left count is at most `r - 1`, in either of two arrow lists that agree
between the left jumps `-r` and `r + 1` of the first one, lies in that window, with its successor,
and both lists count alike there. -/
lemma StripCouplePiece_window (e e' : ℤ → Bool)
    (he : ∀ δ : ℤ, ∃ q, e q = false ∧ count e {false} q = δ) (r y : ℤ) (hr : 1 ≤ r)
    (hag : ∀ k, leftIdx e (-r) ≤ k → k < leftIdx e (r + 1) → e' k = e k)
    (hy : |count e {false} y| ≤ r - 1 ∨ |count e' {false} y| ≤ r - 1) :
    (leftIdx e (-r) ≤ y ∧ y + 1 < leftIdx e (r + 1)) ∧
      (leftIdx e (-r) ≤ 0 ∧ 0 < leftIdx e (r + 1)) := by
  obtain ⟨hlof, hloc⟩ := StripCouplePiece_leftIdx (he (-r))
  obtain ⟨-, hhic⟩ := StripCouplePiece_leftIdx (he (r + 1))
  obtain ⟨-, hmc⟩ := StripCouplePiece_leftIdx (he r)
  set lo := leftIdx e (-r)
  set hi := leftIdx e (r + 1)
  set m := leftIdx e r
  have h0 : count e {false} 0 = 0 := by simp [ArwStacks.count]
  have lt_of : ∀ p q : ℤ, count e {false} p < count e {false} q → p < q := fun p q h =>
    lt_of_not_ge fun hge => absurd (StripCouplePiece_mono e hge) (not_le.2 h)
  have hlo : lo < 0 := lt_of lo 0 (by omega)
  have hhi : 0 < hi := lt_of 0 hi (by omega)
  have hlm : lo < m := lt_of lo m (by omega)
  have hmh : m < hi := lt_of m hi (by omega)
  refine ⟨?_, hlo.le, hhi⟩
  have key : ∀ f : ℤ → Bool, f lo = false → count f {false} lo = -r → count f {false} m = r →
      |count f {false} y| ≤ r - 1 → lo ≤ y ∧ y + 1 < hi := by
    intro f hflo hfl hfm hfy
    rw [abs_le] at hfy
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have h1 : y ≤ lo - 1 := by omega
      have h2 := StripCouplePiece_mono f h1
      have h3 := StripCouplePiece_pred f lo
      rw [ite_eq_left hflo] at h3
      omega
    · have : y < m := by
        by_contra hge
        have h2 := StripCouplePiece_mono f (not_lt.1 hge)
        omega
      omega
  rcases hy with hy | hy
  · exact key e hlof hloc hmc hy
  · have hag' : ∀ p, lo ≤ p → p < hi → count e' {false} p = count e {false} p := fun p h1 h2 =>
      StripCouplePiece_agree e e' _ hlo.le hhi hag h1 h2
    refine key e' ?_ ?_ ?_ hy
    · rw [hag lo le_rfl (by omega), hlof]
    · rw [hag' lo le_rfl (by omega), hloc]
    · rw [hag' m hlm.le hmh, hmc]

/-! ### Two environments that agree on the windows -/

lemma StripCouplePiece_least {V : Type*} {S : Set (V → ℤ)} (hS : ∃ z, IsLeast S z) :
    IsLeast S (ArwStacks.least S) := by
  unfold ArwStacks.least
  rw [dite_eq_left hS]
  exact hS.choose_spec

/-- If `ω'` agrees with `ω` on the windows of radius `r` at the sites `1, ..., n`, and the left
counts of both least solutions are at most `r - 1`, then the responses are equal. -/
lemma StripCouplePiece_equal (h : ℤ → ℤ) (ω ω' : LineEnv) (hω : GoodEnv ω) (hω' : GoodEnv ω')
    (n r : ℕ) (hr : 1 ≤ r) (a c : ℤ)
    (hag : ∀ i : Fin n, ∀ k : ℤ, leftIdx (ω.1 (0 + 1 + i.1)) (-(r : ℤ)) ≤ k →
      k < leftIdx (ω.1 (0 + 1 + i.1)) ((r : ℤ) + 1) →
      ω'.1 (0 + 1 + i.1) k = ω.1 (0 + 1 + i.1) k ∧ ω'.2 (0 + 1 + i.1) k = ω.2 (0 + 1 + i.1) k)
    (hb : ∀ i : Fin n, |count (ω.1 (0 + 1 + i.1)) {false} (ysolS h ω 0 n a c i)| ≤ (r : ℤ) - 1)
    (hb' : ∀ i : Fin n,
      |count (ω'.1 (0 + 1 + i.1)) {false} (ysolS h ω' 0 n a c i)| ≤ (r : ℤ) - 1) :
    respS h ω 0 n a c = respS h ω' 0 n a c := by
  have hrz : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hz := StripCouplePiece_least (hω.2.2 h 0 n a c)
  have hz' := StripCouplePiece_least (hω'.2.2 h 0 n a c)
  change IsLeast _ (zsolS h ω 0 n a c) at hz
  change IsLeast _ (zsolS h ω' 0 n a c) at hz'
  -- a vector with arrivals and departures in the windows solves both systems or neither
  have transfer : ∀ w : Fin n → ℤ, (∀ i : Fin n,
      (|count (ω.1 (0 + 1 + i.1)) {false} (dep (restr 0 n ω).2 w i)| ≤ (r : ℤ) - 1 ∨
        |count (ω'.1 (0 + 1 + i.1)) {false} (dep (restr 0 n ω).2 w i)| ≤ (r : ℤ) - 1) ∨
      |count (ω'.1 (0 + 1 + i.1)) {false} (dep (restr 0 n ω').2 w i)| ≤ (r : ℤ) - 1) →
      dep (restr 0 n ω').2 w = dep (restr 0 n ω).2 w ∧
      ∀ S : Fin n → Set Bool, ∀ i : Fin n,
        count (ω'.1 (0 + 1 + i.1)) (S i) (dep (restr 0 n ω).2 w i)
          = count (ω.1 (0 + 1 + i.1)) (S i) (dep (restr 0 n ω).2 w i) := by
    intro w hw
    have dval : ∀ (η : LineEnv) (i : Fin n), dep (restr 0 n η).2 w i
        = w i - if η.2 (0 + 1 + i.1) (w i) then 1 else 0 := fun η i => rfl
    have main : ∀ i : Fin n, dep (restr 0 n ω').2 w i = dep (restr 0 n ω).2 w i ∧
        ∀ T : Set Bool, count (ω'.1 (0 + 1 + i.1)) T (dep (restr 0 n ω).2 w i)
          = count (ω.1 (0 + 1 + i.1)) T (dep (restr 0 n ω).2 w i) := by
      intro i
      have hwin := StripCouplePiece_window (ω.1 (0 + 1 + i.1)) (ω'.1 (0 + 1 + i.1))
        (hω.2.1 _) r
      have hagi : ∀ k, leftIdx (ω.1 (0 + 1 + i.1)) (-(r : ℤ)) ≤ k →
          k < leftIdx (ω.1 (0 + 1 + i.1)) ((r : ℤ) + 1) →
          ω'.1 (0 + 1 + i.1) k = ω.1 (0 + 1 + i.1) k := fun k h1 h2 => (hag i k h1 h2).1
      have bits : ∀ y : ℤ, leftIdx (ω.1 (0 + 1 + i.1)) (-(r : ℤ)) ≤ y →
          y + 1 < leftIdx (ω.1 (0 + 1 + i.1)) ((r : ℤ) + 1) → ∀ q : ℤ, y ≤ q → q ≤ y + 1 →
          ω'.2 (0 + 1 + i.1) q = ω.2 (0 + 1 + i.1) q := fun y h1 h2 q h3 h4 =>
        (hag i q (by omega) (by omega)).2
      -- the departures computed with `ω` lie in the window and the bits agree there
      obtain ⟨y, hy, hwy1, hwy2, hyw⟩ : ∃ y : ℤ, y = dep (restr 0 n ω).2 w i ∧ y ≤ w i ∧
          w i ≤ y + 1 ∧ (leftIdx (ω.1 (0 + 1 + i.1)) (-(r : ℤ)) ≤ y ∧
            y + 1 < leftIdx (ω.1 (0 + 1 + i.1)) ((r : ℤ) + 1)) ∧
          (leftIdx (ω.1 (0 + 1 + i.1)) (-(r : ℤ)) ≤ 0 ∧
            0 < leftIdx (ω.1 (0 + 1 + i.1)) ((r : ℤ) + 1)) ∧
          ω'.2 (0 + 1 + i.1) (w i) = ω.2 (0 + 1 + i.1) (w i) := by
        rcases hw i with h1 | h1
        · refine ⟨_, rfl, ?_, ?_, ?_⟩
          · rw [dval]; split_ifs <;> omega
          · rw [dval]; split_ifs <;> omega
          · have H := hwin _ hrz hagi h1
            refine ⟨H.1, H.2, bits _ H.1.1 H.1.2 _ ?_ ?_⟩
            · rw [dval]; split_ifs <;> omega
            · rw [dval]; split_ifs <;> omega
        · have H := hwin (dep (restr 0 n ω').2 w i) hrz hagi (Or.inr h1)
          have e1 : dep (restr 0 n ω').2 w i ≤ w i := by rw [dval]; split_ifs <;> omega
          have e2 : w i ≤ dep (restr 0 n ω').2 w i + 1 := by rw [dval]; split_ifs <;> omega
          have eb := bits _ H.1.1 H.1.2 _ e1 e2
          have ed : dep (restr 0 n ω').2 w i = dep (restr 0 n ω).2 w i := by
            rw [dval, dval, eb]
          rw [ed] at H e1 e2
          exact ⟨_, rfl, e1, e2, H.1, H.2, eb⟩
      refine ⟨?_, fun T => ?_⟩
      · rw [dval, dval, hyw.2.2]
      · rw [← hy]
        exact StripCouplePiece_agree _ _ T hyw.2.1.1 hyw.2.1.2 hagi hyw.1.1 (by omega)
    exact ⟨funext fun i => (main i).1, fun S i => (main i).2 (S i)⟩
  have super : ∀ w : Fin n → ℤ, dep (restr 0 n ω').2 w = dep (restr 0 n ω).2 w →
      (∀ S : Fin n → Set Bool, ∀ i : Fin n,
        count (ω'.1 (0 + 1 + i.1)) (S i) (dep (restr 0 n ω).2 w i)
          = count (ω.1 (0 + 1 + i.1)) (S i) (dep (restr 0 n ω).2 w i)) →
      ((lineZ n).Super (restr 0 n ω') (srcAt h 0 n a c) w ↔
        (lineZ n).Super (restr 0 n ω) (srcAt h 0 n a c) w) := by
    intro w hd hc
    have ha : ∀ j : Fin n, (lineZ n).arr (restr 0 n ω').1 (dep (restr 0 n ω').2 w) j
        = (lineZ n).arr (restr 0 n ω).1 (dep (restr 0 n ω).2 w) j := by
      intro j
      rw [hd]
      unfold Net.arr
      exact Finset.sum_congr rfl fun i _ =>
        hc (fun i => {b | (lineZ n).head i b = some j}) i
    unfold Net.Super
    exact forall_congr' fun j => by rw [ha j]
  have le1 : zsolS h ω' 0 n a c ≤ zsolS h ω 0 n a c := by
    obtain ⟨hd, hc⟩ := transfer (zsolS h ω 0 n a c) fun i => Or.inl (Or.inl (hb i))
    exact hz'.2 ((super _ hd hc).2 hz.1)
  have le2 : zsolS h ω 0 n a c ≤ zsolS h ω' 0 n a c := by
    obtain ⟨hd, hc⟩ := transfer (zsolS h ω' 0 n a c) fun i => Or.inr (hb' i)
    exact hz.2 ((super _ hd hc).1 hz'.1)
  have ez : zsolS h ω' 0 n a c = zsolS h ω 0 n a c := le_antisymm le1 le2
  obtain ⟨hd, hc⟩ := transfer (zsolS h ω 0 n a c) fun i => Or.inl (Or.inl (hb i))
  have ey : ysolS h ω' 0 n a c = ysolS h ω 0 n a c := by
    change dep (restr 0 n ω').2 (zsolS h ω' 0 n a c) = dep (restr 0 n ω).2 (zsolS h ω 0 n a c)
    rw [ez, hd]
  have eo : outS h ω' 0 n a c = outS h ω 0 n a c := by
    unfold outS
    split_ifs with hn
    · rw [ey]
      refine Prod.ext ?_ ?_
      · have := hc (fun _ => {false}) ⟨0, hn⟩
        simp only [Nat.cast_zero, add_zero] at this
        exact this
      · have := hc (fun _ => {true}) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        have e : (0 : ℤ) + 1 + ((n - 1 : ℕ) : ℤ) = 0 + n := by omega
        simp only [e] at this
        exact this
    · rfl
  unfold respS
  rw [eo]

/-! ### The scales -/

lemma StripCouplePiece_len (S : Scales) (j : ℕ) {l : ℚ} (hl : 0 < l) :
    (S.n j : ℝ) * l - 1 < (lenAt S j l : ℝ) ∧ (lenAt S j l : ℝ) ≤ S.n j * l := by
  have h0 : 0 ≤ ⌊(S.n j : ℚ) * l⌋ := Int.floor_nonneg.2 (mul_nonneg (by positivity) hl.le)
  have e : ((lenAt S j l : ℕ) : ℤ) = ⌊(S.n j : ℚ) * l⌋ := Int.toNat_of_nonneg h0
  have e' : (lenAt S j l : ℝ) = ((⌊(S.n j : ℚ) * l⌋ : ℤ) : ℝ) := by exact_mod_cast e
  have h1 := (Rat.cast_lt (K := ℝ)).2 (Int.sub_one_lt_floor ((S.n j : ℚ) * l))
  have h2 := (Rat.cast_le (K := ℝ)).2 (Int.floor_le ((S.n j : ℚ) * l))
  push_cast at h1 h2
  rw [e']
  exact ⟨h1, h2⟩

lemma StripCouplePiece_ratio (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ Real.sqrt S)
    (hunit : Tendsto (fun j => S.unit j) atTop atTop) {l : ℚ} (hl : 0 < l) :
    Tendsto (fun j => bigD (S.Q j) (lenAt S j l) / S.inUnit j) atTop
      (𝓝 ((l : ℝ) ^ (3 / 2 : ℝ))) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hN : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have hinv : Tendsto (fun j => (S.n j : ℝ)⁻¹) atTop (𝓝 0) := hN.inv_tendsto_atTop
  have hm : Tendsto (fun j => (lenAt S j l : ℝ) / S.n j) atTop (𝓝 (l : ℝ)) := by
    have low : Tendsto (fun j => (l : ℝ) - (S.n j : ℝ)⁻¹) atTop (𝓝 (l : ℝ)) := by
      simpa using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
    · filter_upwards [hN.eventually_gt_atTop 0] with j hj
      have := (StripCouplePiece_len S j hl).1
      rw [le_div_iff₀ hj]
      have e : ((l : ℝ) - (S.n j : ℝ)⁻¹) * S.n j = S.n j * l - 1 := by
        rw [sub_mul, inv_mul_cancel₀ hj.ne']; ring
      rw [e]; exact this.le
    · filter_upwards [hN.eventually_gt_atTop 0] with j hj
      rw [div_le_iff₀ hj, mul_comm]
      exact (StripCouplePiece_len S j hl).2
  have hc := hS.conv (fun j => lenAt S j l) (l : ℝ) hl' hm
  have hp := (hm.add hinv).mul hc
  have eL : ((l : ℝ) + 0) * Real.sqrt l = (l : ℝ) ^ (3 / 2 : ℝ) := by
    rw [add_zero, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hl', Real.rpow_one]
  rw [eL] at hp
  refine hp.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0, hunit.eventually_gt_atTop 0] with j hj hj'
  unfold bigD Scales.inUnit
  field_simp

lemma StripCouplePiece_resp (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    resp lam θ ω u m a c = respS (balanced (lam.rho) θ) ω u m a c := by
  unfold resp respS outS
  split_ifs
  all_goals rfl

/-! ### The proof -/

theorem StripCouplePiece_holds (𝓜 : Set Model) : StripCouplePiece 𝓜 := by
  intro hSq hId hGood hSL hST hScale hRate hGap lam ε₀ S hrec
  have hlam := hrec.lam_mem
  have hSH := hScale lam ε₀ S hrec
  have hRH := hRate lam ε₀ S hrec
  obtain ⟨CS, hCS, hsq⟩ := hSq lam ε₀ S hrec
  obtain ⟨CT, hCT, htail⟩ := hST
  refine ⟨4 * CS + 4, 2 * CS, by positivity, by positivity, ?_⟩
  intro l hl u hu K α b hb hsep θ ε hε
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  set L : ℝ := (l : ℝ) ^ (3 / 2 : ℝ) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos hl' _
  set t : ℝ := max 1 (Real.log (4 * (K + 1) / ε)) with htdef
  have ht : 1 ≤ t := le_max_left _ _
  set ε1 : ℝ := ε / (4 * (K + 1)) with hε1def
  have hε1 : 0 < ε1 := by positivity
  have htexp : Real.exp (-t) ≤ ε1 := by
    have h1 : Real.log (4 * (K + 1) / ε) ≤ t := le_max_right _ _
    have h2 : Real.exp (-t) ≤ Real.exp (-Real.log (4 * (K + 1) / ε)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at h2
    exact h2
  set e' : ℝ := min (L / 4) (ε / 2) with he'def
  have he' : 0 < e' := lt_min (by positivity) (by positivity)
  -- the scales
  have hN : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hSH.n_top
  have hunit : Tendsto (fun j => S.unit j) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_rpow_atTop (y := 1 / 4) (by norm_num)).comp hN)
    filter_upwards [hRH (1 / 4) (by norm_num)] with j hj
    have := hj.1
    rwa [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] at this
  have hD : Tendsto (fun j => S.inUnit j) atTop atTop := hN.atTop_mul_atTop₀ hunit
  have hratio := StripCouplePiece_ratio 𝓜 hSH hunit hl
  rw [← hLdef] at hratio
  have htl : ∀ i : Fin K, ∀ᶠ j in atTop,
      CT * (Real.sqrt (l * t * (|α i| + 1) / S.unit j) + l * t / S.unit j) ≤ e' := by
    intro i
    have hinv : Tendsto (fun j => (S.unit j)⁻¹) atTop (𝓝 0) := hunit.inv_tendsto_atTop
    have h1 : Tendsto (fun j => l * t * (|α i| + 1) / S.unit j) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul (l * t * (|α i| + 1))
    have h2 : Tendsto (fun j => l * t / S.unit j) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul (l * t)
    have h3 := (h1.sqrt.add h2).const_mul CT
    rw [Real.sqrt_zero, add_zero, mul_zero] at h3
    exact h3.eventually_le_const he'
  have hsqev : ∀ i : Fin K, ∀ᶠ j in atTop,
      lawLeft lam {ω | ∃ a c : ℤ,
          |(a : ℝ)| ≤ (b i + L + L) * S.inUnit j ∧ |(c : ℝ)| ≤ (b i + L + L) * S.inUnit j ∧
          ∃ k < lenAt S j l,
            S.inUnit j * (b i + L) + CS * u * bigD (S.Q j) (lenAt S j l)
              < |(cutL (balanced (lam.rho) (θ j)) ω 0 (lenAt S j l) a c k : ℝ)|}
        ≤ ENNReal.ofReal (CS * Real.exp (-u) + ε1) := fun i =>
    hsq l hl (b i + L) u (add_nonneg (hb i) hL.le) hu θ ε1 hε1
  filter_upwards [eventually_all.2 htl, eventually_all.2 hsqev, hunit.eventually_ge_atTop 1,
    hD.eventually_ge_atTop (max 1 (max (8 / L) (2 / ε))),
    hratio.eventually_le_const (show L < 2 * L by linarith),
    hratio.eventually_const_le (show L / 2 < L by linarith)] with j htlj hsqj hU hDj hr2 hr1
  -- one level
  set n : ℕ := lenAt S j l with hndef
  set D : ℝ := S.inUnit j with hDdef
  set Dn : ℝ := bigD (S.Q j) n with hDndef
  set h : ℤ → ℤ := balanced (lam.rho) (θ j) with hhdef
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hDj
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD1
  have hLD : 8 ≤ L * D := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hDj
    rwa [div_le_iff₀ hL, mul_comm] at this
  have hεD : 2 ≤ ε * D := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hDj
    rwa [div_le_iff₀ hε, mul_comm] at this
  have hDn2 : Dn ≤ 2 * L * D := by rwa [div_le_iff₀ hD0] at hr2
  have hDn0 : 0 ≤ Dn := by
    rw [le_div_iff₀ hD0] at hr1
    exact le_trans (by positivity) hr1
  set d : Fin K → ℤ := fun i => ⌊D * α i⌋ with hddef
  have hdD : ∀ i, |(d i : ℝ) - D * α i| ≤ 1 := by
    intro i
    have h1 := Int.floor_le (D * α i)
    have h2 := Int.sub_one_lt_floor (D * α i)
    rw [abs_le]
    simp only [hddef]
    exact ⟨by linarith, by linarith⟩
  set M : Fin K → ℝ := fun i => D * (b i + L) + CS * u * Dn with hMdef
  have hM0 : ∀ i, 0 ≤ M i := fun i =>
    add_nonneg (mul_nonneg hD0.le (add_nonneg (hb i) hL.le))
      (mul_nonneg (mul_nonneg hCS.le (le_trans zero_le_one hu)) hDn0)
  set r : Fin K → ℕ := fun i => ⌈M i⌉₊ + 1 with hrdef
  set δ : Fin K → ℕ → LineEnv → ℤ := fun i s ω => dlt h h 0 (d i) 0 ω s with hδdef
  have hδm : ∀ i s, Measurable (δ i s) := fun i s => (hSL lam hlam h h 0 n (d i) 0).1 s
  have hδp : ∀ (i : Fin K) (s : ℕ) (ω ω' : LineEnv),
      (∀ x : ℤ, 1 ≤ x → x ≤ s → ω.1 x = ω'.1 x ∧ ω.2 x = ω'.2 x) → δ i s ω = δ i s ω' := by
    intro i s ω ω'
    simp only [hδdef]
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hag
      have e1 := ih fun x h1 h2 => hag x h1 (by push_cast; omega)
      have e2 := (hag (0 + (s : ℤ) + 1) (by omega) (by push_cast; omega)).1
      simp only [dlt, e1, e2]
  obtain ⟨Ω', mΩ, μ, ω₀, W, hprob, hω₀m, hWm, hmap, hWmap, hind, hae⟩ :=
    hGap lam hlam n K δ hδm hδp r
  have hdcm : ∀ i, Measurable fun w => dlt h h 0 (d i) 0 (ω₀ w) n := fun i =>
    (hδm i n).comp hω₀m
  refine ⟨Ω', mΩ, μ, ω₀, W, fun i _ => d i, fun i w => dlt h h 0 (d i) 0 (ω₀ w) n,
    fun _ _ => 0, hprob, hω₀m, hWm, fun _ => measurable_const, hdcm,
    fun _ => measurable_const, hmap, hWmap, hind, ?_⟩
  -- the bad events
  set T : Fin K → Set LineEnv := fun i => {ω | ∃ s ≤ n,
    CT * (Real.sqrt (n * t * |(d i : ℝ)|) + n * t)
      < |(dlt h h 0 (d i) 0 ω s : ℝ) - traj h h 0 (d i) 0 s|} with hTdef
  set Q : Fin K → Set LineEnv := fun i => {ω | ∃ a c : ℤ,
    |(a : ℝ)| ≤ (b i + L + L) * D ∧ |(c : ℝ)| ≤ (b i + L + L) * D ∧
    ∃ k < n, D * (b i + L) + CS * u * Dn < |(cutL h ω 0 n a c k : ℝ)|} with hQdef
  set V : Fin K → LineEnv → LineEnv := fun i => shiftEnv h h 0 n (d i) 0 with hVdef
  have hflux : ∀ s : ℕ, fluxAt h h 0 0 s = 0 := fun s => by simp [fluxAt]
  have htraj : ∀ (i : Fin K) (s : ℕ), traj h h 0 (d i) 0 s = d i := fun i s => by
    simp [traj, hflux]
  have hgood : ∀ᵐ w ∂μ, GoodEnv (ω₀ w) ∧ ∀ i, GoodEnv (W i w) := by
    have h1 : ∀ᵐ w ∂μ, GoodEnv (ω₀ w) :=
      ae_of_ae_map hω₀m.aemeasurable (by rw [hmap]; exact hGood lam hlam)
    have h2 : ∀ᵐ w ∂μ, ∀ i, GoodEnv (W i w) := ae_all_iff.2 fun i =>
      ae_of_ae_map (hWm i).aemeasurable (by rw [hWmap i]; exact hGood lam hlam)
    exact h1.and h2
  have hsub : ∀ᵐ w ∂μ, (∃ i : Fin K,
        ε < |((d i : ℤ) : ℝ) / D - α i| ∨
        ε < |(dlt h h 0 (d i) 0 (ω₀ w) n : ℝ) / D - α i| ∨
        ε < |(0 : ℝ × ℝ).1 / S.unit j - (α i - α i) / l| ∨
        ε < |(0 : ℝ × ℝ).2 / S.unit j - (α i - α i) / l| ∨
        ∃ a c : ℤ, |(a : ℝ) / D - α i| ≤ b i + L ∧ |(c : ℝ) / D - α i| ≤ b i + L ∧
          resp lam (θ j) (ω₀ w) 0 n a c
            ≠ resp lam (θ j) (W i w) 0 n (a - d i) (c - dlt h h 0 (d i) 0 (ω₀ w) n) + 0) →
      w ∈ ⋃ i, (ω₀ ⁻¹' T i ∪ ω₀ ⁻¹' (V i ⁻¹' Q i)) ∪ W i ⁻¹' Q i := by
    filter_upwards [hae, hgood] with w hw hg hbad
    by_contra hout
    simp only [Set.mem_iUnion, not_exists, Set.mem_union, not_or] at hout
    have hT : ∀ i, ∀ s ≤ n, |(dlt h h 0 (d i) 0 (ω₀ w) s : ℝ) - d i| ≤ e' * D := by
      intro i s hs
      have h1 : |(dlt h h 0 (d i) 0 (ω₀ w) s : ℝ) - d i|
          ≤ CT * (Real.sqrt (n * t * |(d i : ℝ)|) + n * t) := by
        by_contra hlt
        refine (hout i).1.1 ⟨s, hs, ?_⟩
        rw [htraj]
        exact not_le.1 hlt
      refine le_trans h1 ?_
      have hn : (n : ℝ) ≤ S.n j * l := (StripCouplePiece_len S j hl).2
      have hU0 : 0 < S.unit j := lt_of_lt_of_le one_pos hU
      have hDU : D = S.n j * S.unit j := rfl
      have hnt : (n : ℝ) * t ≤ D * (l * t / S.unit j) := by
        have e : D * (l * t / S.unit j) = S.n j * l * t := by
          rw [hDU]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right hn (le_trans zero_le_one ht)
      have hda : |(d i : ℝ)| ≤ (|α i| + 1) * D := by
        have h2 := abs_sub_abs_le_abs_sub (d i : ℝ) (D * α i)
        rw [abs_mul, abs_of_pos hD0] at h2
        have h3 := hdD i
        nlinarith only [h2, h3, hD1]
      have hsq2 : Real.sqrt (n * t * |(d i : ℝ)|)
          ≤ D * Real.sqrt (l * t * (|α i| + 1) / S.unit j) := by
        have h2 : (n : ℝ) * t * |(d i : ℝ)| ≤ D ^ 2 * (l * t * (|α i| + 1) / S.unit j) := by
          have h3 := mul_le_mul hnt hda (abs_nonneg _)
            (mul_nonneg hD0.le (div_nonneg (mul_nonneg hl'.le (le_trans zero_le_one ht))
              hU0.le))
          refine le_trans h3 (le_of_eq ?_)
          ring
        refine le_trans (Real.sqrt_le_sqrt h2) (le_of_eq ?_)
        rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD0.le]
      have h4 := mul_le_mul_of_nonneg_left (htlj i) hD0.le
      have h5 := mul_le_mul_of_nonneg_left (add_le_add hsq2 hnt) hCT.le
      refine le_trans h5 (le_trans (le_of_eq ?_) (le_trans h4 (le_of_eq (mul_comm _ _))))
      ring
    have he1 : e' * D ≤ L * D / 4 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (L / 4) (ε / 2)) hD0.le
      linarith
    have he2 : e' * D ≤ ε * D / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (L / 4) (ε / 2)) hD0.le
      linarith
    -- the centres are far apart
    have hfar : ∀ i i' : Fin K, i ≠ i' → b i + b i' + (4 * CS + 4) * u * L ≤ |α i - α i'| := by
      intro i i' hne
      have hpos : 0 < (4 * CS + 4) * u * L :=
        mul_pos (mul_pos (by positivity) (lt_of_lt_of_le one_pos hu)) hL
      have key : ∀ p q : Fin K, p ≠ q → α p ≤ α q →
          b p + b q + (4 * CS + 4) * u * L ≤ α q - α p := by
        intro p q hpq hle
        have hbp := hb p
        have hbq := hb q
        have hgap : b p + b q ≤ α q - α p := by
          by_contra hlt
          have h1 := hsep p q hpq (max (α p - b p) (α q - b q))
            ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
            (max (α p - b p) (α q - b q))
            ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
          rw [sub_self, abs_zero] at h1
          linarith
        have h1 := hsep p q hpq (α p + b p) ⟨by linarith, le_rfl⟩ (α q - b q)
          ⟨le_rfl, by linarith⟩
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h1
        linarith
      rcases le_total (α i) (α i') with hle | hle
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
        exact key i i' hne hle
      · rw [abs_of_nonneg (sub_nonneg.2 hle)]
        have := key i' i hne.symm hle
        linarith
    have hrM : ∀ i, (r i : ℝ) ≤ M i + 2 := by
      intro i
      have := (Nat.ceil_lt_add_one (hM0 i)).le
      simp only [hrdef]
      push_cast
      linarith
    have hdisj : ∀ s < n, ∀ i i', i ≠ i' →
        (r i : ℤ) + r i' < |δ i s (ω₀ w) - δ i' s (ω₀ w)| := by
      intro s hs i i' hne
      have h1 := hT i s hs.le
      have h2 := hT i' s hs.le
      have h3 := hdD i
      have h4 := hdD i'
      have h5 := mul_le_mul_of_nonneg_left (hfar i i' hne) hD0.le
      have h6 : D * |α i - α i'| = |D * α i - D * α i'| := by
        rw [← mul_sub, abs_mul, abs_of_pos hD0]
      have h7 : |D * α i - D * α i'|
          ≤ |(δ i s (ω₀ w) : ℝ) - δ i' s (ω₀ w)| + 2 * (e' * D) + 2 := by
        simp only [hδdef]
        rw [abs_le] at h1 h2 h3 h4
        have h8 := le_abs_self
          ((dlt h h 0 (d i) 0 (ω₀ w) s : ℝ) - dlt h h 0 (d i') 0 (ω₀ w) s)
        have h9 := neg_abs_le
          ((dlt h h 0 (d i) 0 (ω₀ w) s : ℝ) - dlt h h 0 (d i') 0 (ω₀ w) s)
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
      have h10 : (r i : ℝ) + r i' < |(δ i s (ω₀ w) : ℝ) - δ i' s (ω₀ w)| := by
        have h11 := hrM i
        have h12 := hrM i'
        have h13 : CS * u * Dn ≤ CS * u * (2 * L * D) :=
          mul_le_mul_of_nonneg_left hDn2 (mul_nonneg hCS.le (le_trans zero_le_one hu))
        have h14 : L * D ≤ u * (L * D) := le_mul_of_one_le_left (mul_nonneg hL.le hD0.le) hu
        have e : D * (b i + b i' + (4 * CS + 4) * u * L)
            = D * b i + D * b i' + 4 * (CS * u * (L * D)) + 4 * (u * (L * D)) := by ring
        have ei : M i = D * b i + L * D + CS * u * Dn := by simp only [hMdef]; ring
        have ei' : M i' = D * b i' + L * D + CS * u * Dn := by simp only [hMdef]; ring
        have e13 : CS * u * (2 * L * D) = 2 * (CS * u * (L * D)) := by ring
        linarith
      exact_mod_cast h10
    obtain ⟨i, hi⟩ := hbad
    rcases hi with hi | hi | hi | hi | ⟨a, c, ha, hc, hne⟩
    · have h1 : |(d i : ℝ) / D - α i| ≤ ε := by
        rw [div_sub' hD0.ne', abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
        exact le_trans (hdD i) (by linarith)
      exact absurd hi (not_lt.2 h1)
    · have h1 : |(dlt h h 0 (d i) 0 (ω₀ w) n : ℝ) / D - α i| ≤ ε := by
        rw [div_sub' hD0.ne', abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
        have h2 := abs_sub_le (dlt h h 0 (d i) 0 (ω₀ w) n : ℝ) (d i) (D * α i)
        have h3 := hT i n le_rfl
        have h4 := hdD i
        linarith
      exact absurd hi (not_lt.2 h1)
    · simp only [Prod.fst_zero, zero_div, sub_self, abs_zero] at hi
      exact absurd hi (not_lt.2 hε.le)
    · simp only [Prod.snd_zero, zero_div, sub_self, abs_zero] at hi
      exact absurd hi (not_lt.2 hε.le)
    · refine hne ?_
      rw [add_zero, StripCouplePiece_resp, StripCouplePiece_resp, ← hhdef]
      set δn : ℤ := dlt h h 0 (d i) 0 (ω₀ w) n with hδn
      obtain ⟨hVg, hVid⟩ := hId (ω₀ w) hg.1 h h 0 n (d i) 0
      have e1 : respS h (ω₀ w) 0 n a c = respS h (V i (ω₀ w)) 0 n (a - d i) (c - δn) := by
        have := hVid (a - d i) (c - δn)
        rw [show a - d i + d i - 0 = a by ring, ← hδn,
          show c - δn + δn = c by ring, hflux] at this
        rw [this]
        simp [hVdef, Prod.ext_iff]
      rw [e1]
      have habs : ∀ x : ℤ, |(x : ℝ) / D - α i| ≤ b i + L → |(x : ℝ) - D * α i| ≤ (b i + L) * D := by
        intro x hx
        rwa [div_sub' hD0.ne', abs_div, abs_of_pos hD0, div_le_iff₀ hD0] at hx
      have ha' : |((a - d i : ℤ) : ℝ)| ≤ (b i + L + L) * D := by
        have h1 := abs_sub_le (a : ℝ) (D * α i) (d i)
        rw [abs_sub_comm (D * α i)] at h1
        have h2 := habs a ha
        have h3 := hdD i
        push_cast
        linarith
      have hc' : |((c - δn : ℤ) : ℝ)| ≤ (b i + L + L) * D := by
        have h1 := abs_sub_le (c : ℝ) (D * α i) δn
        have h2 := abs_sub_le (D * α i) (d i : ℝ) δn
        rw [abs_sub_comm (D * α i) (d i : ℝ), abs_sub_comm (d i : ℝ) (δn : ℝ)] at h2
        have h3 := habs c hc
        have h4 := hdD i
        have h5 := hT i n le_rfl
        rw [← hδn] at h5
        push_cast
        linarith
      have bound : ∀ η : LineEnv, η ∉ Q i → ∀ k : Fin n,
          |count (η.1 (0 + 1 + k.1)) {false} (ysolS h η 0 n (a - d i) (c - δn) k)|
            ≤ (r i : ℤ) - 1 := by
        intro η hη k
        have h1 : |(cutL h η 0 n (a - d i) (c - δn) k.1 : ℝ)| ≤ M i := by
          by_contra hlt
          exact hη ⟨a - d i, c - δn, ha', hc', k.1, k.2, not_le.1 hlt⟩
        have h2 : |cutL h η 0 n (a - d i) (c - δn) k.1| ≤ (⌈M i⌉₊ : ℤ) := by
          have := le_trans h1 (Nat.le_ceil (M i))
          exact_mod_cast this
        have e2 : (r i : ℤ) - 1 = ⌈M i⌉₊ := by simp only [hrdef]; push_cast; ring
        have e3 : cutL h η 0 n (a - d i) (c - δn) k.1
            = count (η.1 (0 + 1 + k.1)) {false} (ysolS h η 0 n (a - d i) (c - δn) k) := by
          unfold cutL
          rw [dite_eq_left k.2, show (0 : ℤ) + k.1 + 1 = 0 + 1 + k.1 by ring]
        rw [e2, ← e3]
        exact h2
      refine StripCouplePiece_equal h (V i (ω₀ w)) (W i w) hVg (hg.2 i) n (r i)
        (by simp [hrdef]) _ _ ?_ (bound _ (hout i).1.2) (bound _ (hout i).2)
      intro s k hk1 hk2
      have hs := hw s.1 s.2 (fun i i' hii => hdisj s.1 s.2 i i' hii) i
      have eV : ∀ k : ℤ, (V i (ω₀ w)).1 (0 + 1 + s.1) k
            = (Paths.readFrom (ω₀ w) (s.1 + 1)
                (leftIdx ((ω₀ w).1 (s.1 + 1)) (δ i s.1 (ω₀ w)))).1 k ∧
          (V i (ω₀ w)).2 (0 + 1 + s.1) k
            = (Paths.readFrom (ω₀ w) (s.1 + 1)
                (leftIdx ((ω₀ w).1 (s.1 + 1)) (δ i s.1 (ω₀ w)))).2 k := by
        intro k
        have es : (0 : ℤ) + 1 + s.1 = s.1 + 1 := by ring
        have eq : shiftAt h h 0 n (d i) 0 (ω₀ w) (s.1 + 1)
            = leftIdx ((ω₀ w).1 (s.1 + 1)) (δ i s.1 (ω₀ w)) := by
          unfold shiftAt
          have hs2 := s.2
          rw [ite_eq_left (show (0 : ℤ) < s.1 + 1 ∧ (s.1 : ℤ) + 1 ≤ 0 + n by omega),
            show ((s.1 : ℤ) + 1 - 0 - 1).toNat = s.1 by omega]
        simp only [hVdef, shiftEnv, Paths.readFrom, es, eq, and_self]
      have e1 : (V i (ω₀ w)).1 (0 + 1 + s.1)
          = (Paths.readFrom (ω₀ w) (s.1 + 1)
              (leftIdx ((ω₀ w).1 (s.1 + 1)) (δ i s.1 (ω₀ w)))).1 := funext fun k => (eV k).1
      rw [e1] at hk1 hk2
      have := hs k hk1 hk2
      rw [show (0 : ℤ) + 1 + s.1 = s.1 + 1 by ring]
      have e2 := eV k
      rw [show (0 : ℤ) + 1 + s.1 = s.1 + 1 by ring] at e2
      rw [e2.1, e2.2]
      exact this
  refine le_trans (measure_mono_ae hsub) ?_
  have hone : ∀ i : Fin K, μ ((ω₀ ⁻¹' T i ∪ ω₀ ⁻¹' (V i ⁻¹' Q i)) ∪ W i ⁻¹' Q i)
      ≤ ENNReal.ofReal (2 * ε1 + 2 * (CS * Real.exp (-u) + ε1)) := by
    intro i
    have hQ : lawLeft lam (Q i) ≤ ENNReal.ofReal (CS * Real.exp (-u) + ε1) := hsqj i
    have hQ0 : 0 ≤ CS * Real.exp (-u) + ε1 :=
      add_nonneg (mul_nonneg hCS.le (Real.exp_pos _).le) hε1.le
    have h1 : μ (ω₀ ⁻¹' T i) ≤ ENNReal.ofReal (2 * ε1) := by
      refine le_trans (Measure.le_map_apply hω₀m.aemeasurable _) ?_
      rw [hmap]
      refine le_trans (htail lam hlam h h 0 n (d i) 0 |(d i : ℝ)| (fun s _ => ?_) t ht)
        (ENNReal.ofReal_le_ofReal (by linarith))
      rw [htraj]
    have h2 : μ (ω₀ ⁻¹' (V i ⁻¹' Q i)) ≤ ENNReal.ofReal (CS * Real.exp (-u) + ε1) := by
      refine le_trans (Measure.le_map_apply hω₀m.aemeasurable _) ?_
      rw [hmap]
      have hmp : MeasurePreserving (V i) (lawLeft lam) (lawLeft lam) :=
        (hSL lam hlam h h 0 n (d i) 0).2
      refine le_trans (Measure.le_map_apply hmp.measurable.aemeasurable _) ?_
      rw [hmp.map_eq]
      exact hQ
    have h3 : μ (W i ⁻¹' Q i) ≤ ENNReal.ofReal (CS * Real.exp (-u) + ε1) := by
      refine le_trans (Measure.le_map_apply (hWm i).aemeasurable _) ?_
      rw [hWmap i]
      exact hQ
    refine le_trans (measure_union_le _ _) (le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_)
    refine le_trans (add_le_add (add_le_add h1 h2) h3) (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) hQ0,
      ← ENNReal.ofReal_add (add_nonneg (by positivity) hQ0) hQ0]
    congr 1
    ring
  refine le_trans (measure_iUnion_fintype_le _ _)
    (le_trans (Finset.sum_le_sum fun i _ => hone i) ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK : (K : ℝ) * (4 * ε1) ≤ ε := by
    have e : (K : ℝ) * (4 * ε1) = ε * (K / (K + 1)) := by rw [hε1def]; field_simp
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hε.le) (mul_one ε).le
    rw [div_le_one (by positivity)]
    linarith
  linarith

end ArwHyper.Variance
