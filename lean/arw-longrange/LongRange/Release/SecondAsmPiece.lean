/-
The two facts on the second release, from the probabilities of the events on the positions of the
release tree: `val2` is the mean over the steps of `tval2`, which is bounded, is explicit off small
events when `w` is the only centred bit, and is small when there are further centred bits.

Text: line 235.
-/
import LongRange.StageBReleaseSecond

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-- The coefficient is linear in the function. -/
private lemma cf_sum {V : Type} [Fintype V] [DecidableEq V] {ι : Type} [Fintype ι] (ρ : V → ℝ)
    (a : ι → ℝ) (f : ι → (V → Bool) → ℝ) (B : Finset V) :
    cf ρ (fun x => ∑ i, a i * f i x) B = ∑ i, a i * cf ρ (f i) B := by
  simp only [cf, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- `val2` is the mean over the steps of `tval2`. -/
private lemma val2_mean (hQ : TreeQueuePiece) (hF : TreeFubiniPiece) {V : Type} [Fintype V]
    [DecidableEq V] [AddCommGroup V] {P : V → V → ℝ} {ε c : ℝ} (hK : Kernel P ε c) {s : ℝ}
    (hs : s ≠ 0) (p r : ℝ) (D : ℕ) {v w : V} (C : Finset V) (hvw : v ≠ w) (hvC : v ∉ C) :
    val2 P s p r D v w C =
      ∑ Y : Fin (2 ^ D) → V, pathW P D Y * tval2 s p r D v (posY D w Y) w C := by
  have h : phiOne P s p r D {v} {v} C w = fun x => ∑ Y : Fin (2 ^ D) → V,
      pathW P D Y * treeVal s p r D {v} (posY D w Y) w x (endProd r {v} C) := by
    funext x
    rw [phiOne, hQ V P s p r D {v} {v} C w hs (Finset.Subset.refl _)
      (by simpa using hvw.symm) (by simpa using hvC) x,
      hF V P s p r D {v} w x _ hK.shift hK.sum]
  rw [val2, h, cf_sum]
  rfl

/-- The tree value of a coefficient at one site is at most `2`. -/
private lemma tval2_le (hR : TreeReadsPiece) {V : Type} [Fintype V] [DecidableEq V] {s p r : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (D : ℕ) (v : V) (X : ℕ → V) (w : V) (C : Finset V) : |tval2 s p r D v X w C| ≤ 2 := by
  set g : V → Bool → ℝ := fun i b => if i = v then 1 else (if b then r else 1 - r) with hg
  have hsum : ∑ x : V → Bool, ∏ i, g i (x i) = 2 := by
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
      Finset.prod_eq_one]
    · simp [hg]
    · intro i hi
      simp [hg, Finset.ne_of_mem_erase hi]
  rw [tval2, cf, ← hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine le_trans (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    ((hR V s p r D {v} {v} C X w hs hp hr).1 x))
    (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
  simp only [hg, rho, Finset.mem_singleton]
  by_cases hi : i = v
  · simp only [ite_eq_left hi]
    split_ifs <;> simp
  · simp only [ite_eq_right hi]
    split_ifs
    exacts [abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.2 hr.2)]

open Classical in
/-- A mean of a function which is small off two events. -/
private lemma mean_two {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] {P : V → V → ℝ}
    (h0 : ∀ x y, 0 ≤ P x y) (D : ℕ) (f : (Fin (2 ^ D) → V) → ℝ)
    (E F : (Fin (2 ^ D) → V) → Prop) (a b : ℝ)
    (h : ∀ Y, |f Y| ≤ a * (if E Y then 1 else 0) + b * (if F Y then 1 else 0)) :
    |∑ Y, pathW P D Y * f Y| ≤ a * pathProb P D E + b * pathProb P D F := by
  have hw : ∀ Y : Fin (2 ^ D) → V, 0 ≤ pathW P D Y :=
    fun Y => Finset.prod_nonneg fun _ _ => h0 _ _
  rw [pathProb, pathProb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Y _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw Y)]
  refine (mul_le_mul_of_nonneg_left (h Y) (hw Y)).trans (le_of_eq ?_)
  ring

private lemma s_mem {lam : ℝ} (hlam : 0 < lam) : 0 < sOf lam ∧ sOf lam < 1 :=
  ⟨div_pos hlam (by linarith), by rw [sOf, div_lt_one (by linarith)]; linarith⟩

open Classical in
private lemma fact_three (hP : PathFacts) (hQ : TreeQueuePiece) (hF : TreeFubiniPiece)
    (hR : TreeReadsPiece) (hL : SecondLeadPiece) (hS : SitePiece) : FactThree := by
  intro lam hlam q hq c hc
  obtain ⟨C, hC, HS⟩ := hS q hq c hc
  refine ⟨8 * 2 ^ (2 * q) * C, mul_pos (mul_pos (by norm_num) (pow_pos two_pos _)) hC, ?_⟩
  intro V _ _ _ P ε p r hK hp hr v w hvw
  obtain ⟨htot, huni, hdiff, hvis⟩ := hP
  have hD : 1 ≤ 2 * q := by omega
  obtain ⟨hstep, -, hret, hfirst, -⟩ := hvis V P ε c hK C hC (2 * q) hD w (HS V P ε hK w)
  obtain ⟨hs0, hs1⟩ := s_mem hlam
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  set s := sOf lam
  set D := 2 * q with hDdef
  set k := r * (1 - s) * p with hk
  have hk0 : 0 ≤ k := mul_nonneg (mul_nonneg hr.1 (by linarith)) hp.1
  have hk1 : k ≤ 1 := (mul_le_of_le_one_left hp.1
    ((mul_le_of_le_one_left (by linarith) hr.2).trans (by linarith))).trans hp.2
  set g : (Fin (2 ^ D) → V) → ℝ := fun Y => (s - r) + k * (if posY D w Y 1 = v then 1 else 0)
    with hg
  have hmean : ∑ Y, pathW P D Y * g Y = (s - r) + k * P v w := by
    have h1 : pathProb P D (fun Y => posY D w Y 1 = v) = P v w := by
      rw [hstep v, hK.symm]
    have h2 : ∀ Y, pathW P D Y * g Y = (s - r) * pathW P D Y +
        k * (pathW P D Y * if posY D w Y 1 = v then 1 else 0) := fun Y => by
      simp only [hg]; ring
    rw [Finset.sum_congr rfl fun Y _ => h2 Y, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, htot V P D hK.sum, mul_one, ← h1, pathProb]
    congr!
  obtain ⟨E, hE⟩ : ∃ E : (Fin (2 ^ D) → V) → Prop, E = fun Y => Visits D (posY D w Y) w ∨
    (Visits D (posY D w Y) v ∧ posY D w Y 1 ≠ v) := ⟨_, rfl⟩
  have hpt : ∀ Y, |tval2 s p r D v (posY D w Y) w {w} - g Y| ≤ 4 * if E Y then 1 else 0 := by
    intro Y
    by_cases hY : E Y
    · rw [ite_eq_left hY, mul_one]
      have h1 := tval2_le hR hs hp hr D v (posY D w Y) w {w}
      have h2 : |g Y| ≤ 2 := by
        have h3 : |s - r| ≤ 1 := abs_sub_le_iff.2
          ⟨by linarith [hr.1], by linarith [hr.2, hs0]⟩
        have h4 : |k * (if posY D w Y 1 = v then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs
          · rwa [mul_one, abs_of_nonneg hk0]
          · simp
        simp only [hg]
        exact (abs_add_le _ _).trans (by linarith)
      exact (abs_sub _ _).trans (by linarith)
    · rw [ite_eq_right hY, mul_zero]
      simp only [hE, not_or] at hY
      have hlead := hL V s p r D hD (posY D w Y) v w hvw hY.1
      have : tval2 s p r D v (posY D w Y) w {w} = g Y := by
        simp only [hg]
        by_cases h1 : posY D w Y 1 = v
        · rw [hlead.2 h1, ite_eq_left h1, mul_one]
        · rw [hlead.1 fun h => hY.2 ⟨h, h1⟩, ite_eq_right h1, mul_zero, add_zero]
      rw [this, sub_self, abs_zero]
  have hsmall := hdiff V P D hK.nonneg _ g 4 E hpt
  have hE2 : pathProb P D E ≤ 2 ^ D * (C * ε ^ 2) + 2 ^ D * (C * ε ^ 2) := by
    rw [hE]
    exact ((huni V P D hK.nonneg).2.1 _ _).trans (add_le_add hret (hfirst v))
  rw [val2_mean hQ hF hK hs0.ne' p r D {w} hvw (by simpa using hvw)]
  rw [sub_sub, ← show ∑ Y, pathW P D Y * g Y = (s - r) + r * (1 - s) * p * P v w from hmean]
  refine hsmall.trans ((mul_le_mul_of_nonneg_left hE2 (by norm_num)).trans (le_of_eq ?_))
  rw [hDdef]
  ring

open Classical in
private lemma fact_four (hP : PathFacts) (hQ : TreeQueuePiece) (hF : TreeFubiniPiece)
    (hR : TreeReadsPiece) (hZ : SecondZeroPiece) (hS : SitePiece) : FactFour := by
  intro lam hlam q hq c hc
  obtain ⟨C, hC, HS⟩ := hS q hq c hc
  refine ⟨(2 * (4 ^ (2 * q) + 4 ^ (2 * q) + 2 ^ (2 * q)) + 2 * 2 ^ (2 * q)) * C,
    mul_pos (by positivity) hC, ?_⟩
  intro V _ _ _ P ε p r hK hp hr hrs v w C' hvw hw hv hcard
  obtain ⟨-, huni, -, hvis⟩ := hP
  have hD : 1 ≤ 2 * q := by omega
  obtain ⟨-, hone, hret, -, htwo⟩ := hvis V P ε c hK C hC (2 * q) hD w (HS V P ε hK w)
  obtain ⟨hs0, hs1⟩ := s_mem hlam
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  set s := sOf lam
  have hε : 0 ≤ ε := (hK.nonneg v w).trans (hK.le v w)
  have hsr : |s - r| ≤ 2 * ε := by rwa [abs_sub_comm]
  rw [val2_mean hQ hF hK hs0.ne' p r (2 * q) C' hvw hv]
  set D := 2 * q with hDdef
  have h2D : (0 : ℝ) ≤ 2 ^ D * (C * ε ^ 2) :=
    mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg hC.le (sq_nonneg _))
  have h4D : (0 : ℝ) ≤ 4 ^ D * (C * ε ^ 2) :=
    mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg hC.le (sq_nonneg _))
  set two : V → V → (Fin (2 ^ D) → V) → Prop := fun a b Y =>
    ∃ k ∈ Finset.Ico 1 (2 ^ D), ∃ l ∈ Finset.Ico 1 (2 ^ D),
      k ≠ l ∧ posY D w Y k = a ∧ posY D w Y l = b with htwodef
  have hdist : ∀ (Y : Fin (2 ^ D) → V) (a b : V), a ≠ b → Visits D (posY D w Y) a →
      Visits D (posY D w Y) b → two a b Y := by
    rintro Y a b hab ⟨k, hk, hka⟩ ⟨l, hl, hlb⟩
    refine ⟨k, hk, l, hl, fun h => hab ?_, hka, hlb⟩
    rw [← hka, ← hlb, h]
  -- the bound off the events, for each choice of steps
  have key : ∀ (E G : (Fin (2 ^ D) → V) → Prop),
      (∀ Y, |tval2 s p r D v (posY D w Y) w C'| ≤
        2 * (if E Y then 1 else 0) + 2 * ε * (if G Y then 1 else 0)) →
      pathProb P D E ≤ (4 ^ D + 4 ^ D + 2 ^ D) * (C * ε ^ 2) →
      pathProb P D G ≤ 2 ^ D * (C * ε) →
      |∑ Y, pathW P D Y * tval2 s p r D v (posY D w Y) w C'| ≤
        (2 * (4 ^ D + 4 ^ D + 2 ^ D) + 2 * 2 ^ D) * C * ε ^ 2 := by
    intro E G hpt hE hG
    refine (mean_two hK.nonneg D _ E G 2 (2 * ε) hpt).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hE zero_le_two)
      (mul_le_mul_of_nonneg_left hG (mul_nonneg zero_le_two hε))).trans (le_of_eq ?_)
    ring
  have hind : ∀ (Q : Prop) [Decidable Q], (0 : ℝ) ≤ if Q then 1 else 0 := fun Q _ => by
    split_ifs
    exacts [zero_le_one, le_rfl]
  have hw1 : 1 < C'.card := by omega
  obtain ⟨y, hy, hyw⟩ := Finset.exists_mem_ne hw1 w
  have hyv : v ≠ y := fun h => hv (h ▸ hy)
  by_cases h3 : ∃ z ∈ C', z ≠ w ∧ z ≠ y
  · obtain ⟨z, hz, hzw, hzy⟩ := h3
    refine key (two y z) (fun _ => False) (fun Y => ?_) ?_ ?_
    · rw [ite_eq_right not_false, mul_zero, add_zero]
      by_cases h : two y z Y
      · rw [ite_eq_left h, mul_one]
        exact tval2_le hR hs hp hr D v _ w C'
      · rw [ite_eq_right h, mul_zero]
        have hz0 := (hZ V s p r D hs hp hr (posY D w Y) v w C' hvw hw hv).1
        by_cases hvy : Visits D (posY D w Y) y
        · rw [hz0 ⟨z, hz, hzw, fun hvz => h (hdist Y y z hzy.symm hvy hvz)⟩, abs_zero]
        · rw [hz0 ⟨y, hy, hyw, hvy⟩, abs_zero]
    · refine (htwo y z).trans ?_
      rw [add_mul, add_mul]
      linarith
    · have : pathProb P D (fun _ : Fin (2 ^ D) → V => False) = 0 := by simp [pathProb]
      rw [this]
      exact mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg hC.le hε)
  · have hC' : C' = {w, y} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hz => ?_, fun h => h.elim (fun h => h ▸ hw) (fun h => h ▸ hy)⟩
      by_contra h
      rw [not_or] at h
      exact h3 ⟨z, hz, h.1, h.2⟩
    refine key (fun Y => two y y Y ∨ two v y Y ∨ Visits D (posY D w Y) w)
      (fun Y => Visits D (posY D w Y) y) (fun Y => ?_) ?_ (hone y)
    · have hz := hZ V s p r D hs hp hr (posY D w Y) v w C' hvw hw hv
      by_cases h : two y y Y ∨ two v y Y ∨ Visits D (posY D w Y) w
      · rw [ite_eq_left h, mul_one]
        refine (tval2_le hR hs hp hr D v _ w C').trans (le_add_of_nonneg_right ?_)
        exact mul_nonneg (mul_nonneg zero_le_two hε) (hind _)
      · rw [ite_eq_right h, mul_zero, zero_add]
        rw [not_or, not_or] at h
        by_cases hvy : Visits D (posY D w Y) y
        · rw [ite_eq_left hvy, mul_one]
          refine (hz.2 y hC' hyw (fun hvv => h.2.1 (hdist Y v y hyv hvv hvy)) h.2.2 ?_).trans hsr
          obtain ⟨k, hk, hky⟩ := hvy
          refine ⟨k, ⟨hk, hky⟩, fun l hl => ?_⟩
          by_contra hlk
          exact h.1 ⟨l, hl.1, k, hk, hlk, hl.2, hky⟩
        · rw [hz.1 ⟨y, hy, hyw, hvy⟩, abs_zero, ite_eq_right hvy, mul_zero]
    · have hu := (huni V P D hK.nonneg).2.1
      refine (hu _ _).trans ?_
      refine (add_le_add (htwo y y) ((hu _ _).trans (add_le_add (htwo v y) hret))).trans
        (le_of_eq ?_)
      ring

theorem SecondAsmPiece_holds : SecondAsmPiece :=
  fun hP hQ hF hR hL hZ hS =>
    ⟨fact_three hP hQ hF hR hL hS, fact_four hP hQ hF hR hZ hS⟩

end Release
end StageB
end ArwLongrange
