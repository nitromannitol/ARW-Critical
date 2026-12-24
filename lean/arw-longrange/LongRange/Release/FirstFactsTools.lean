/-
Tools for `FirstFactsPiece` (lines 223-233 of the text). The coefficient of a set after the first
release is the mean over the steps of the coefficient of the tree value, and `lead` is the same
mean of the coefficient of `mPath`. The difference of the two functions vanishes on paths without a
late hit, reads the visited sites only, and is bounded.
-/
import LongRange.StageBReleasePair

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

namespace FirstFacts

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The coefficients are linear in the function: a weighted sum. -/
lemma cf_sum {ι : Type} [Fintype ι] (ρ : V → ℝ) (w : ι → ℝ) (f : ι → (V → Bool) → ℝ)
    (B : Finset V) : cf ρ (fun x => ∑ i, w i * f i x) B = ∑ i, w i * cf ρ (f i) B := by
  simp only [cf, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The coefficients are linear in the function: a difference. -/
lemma cf_diff (ρ : V → ℝ) (f g : (V → Bool) → ℝ) (B : Finset V) :
    cf ρ (fun x => f x - g x) B = cf ρ f B - cf ρ g B := by
  simp only [cf, sub_mul, Finset.sum_sub_distrib]

/-- The released site is not among its own centred bits after its release. -/
lemma mu_self (h1 : LevelOnePiece) (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (v : V) (B : Finset V)
    (hv : v ∈ B) : mu P s p r D 1 ({v}, {v}, B) = 0 := by
  by_contra h
  obtain ⟨u, hu, _, hmem⟩ := (h1 V P s p r D).2 _ h
  simp only [Finset.singleton_inj] at hu
  subst hu
  exact hmem hv

/-- The leading coefficient vanishes on the sets through the released site. -/
lemma lead_self (s p r : ℝ) (P : V → V → ℝ) (v : V) (B : Finset V) (hP : P v v = 0)
    (hv : v ∈ B) : lead s p r P v B = 0 := by
  have hB : B ≠ ∅ := Finset.ne_empty_of_mem hv
  unfold lead
  rw [ite_eq_right hB, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h
  · have : v = i := by
      rw [h] at hv
      exact Finset.mem_singleton.1 hv
    rw [← this, hP]
    ring
  · rfl

omit [Fintype V] in
/-- The leading value is bounded by two. -/
lemma mPath_abs {s p r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (X : ℕ → V) (j : V) (x : V → Bool) :
    |mPath s p r X j x| ≤ 2 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hr0, hr1⟩ := hr
  unfold mPath
  set A : ℝ := (if X 2 = j then (1 - s) + s * (if x (X 1) then 1 else 0) else 0) with hA
  set B : ℝ := (if X 3 = j then (1 - s) * (if x (X 1) then 1 else 0) else 0) with hB
  have hA' : 0 ≤ A ∧ A ≤ 1 := by
    rw [hA]; split_ifs <;> constructor <;> linarith
  have hB' : 0 ≤ B ∧ B ≤ 1 := by
    rw [hB]; split_ifs <;> constructor <;> linarith
  have hk0 : 0 ≤ s * (1 - s) * p ^ 2 :=
    mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)
  have hk1 : s * (1 - s) * p ^ 2 ≤ 1 / 4 := by
    have h1 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have h2 : p ^ 2 ≤ 1 := by nlinarith
    calc s * (1 - s) * p ^ 2 ≤ 1 / 4 * 1 := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
      _ = 1 / 4 := by ring
  have hm0 : 0 ≤ s * (1 - s) * p ^ 2 * (A + B) := mul_nonneg hk0 (by linarith)
  have hm1 : s * (1 - s) * p ^ 2 * (A + B) ≤ 1 / 4 * 2 :=
    mul_le_mul hk1 (by linarith) (by linarith) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

open Classical in
/-- The coefficients of the difference between the tree value and the leading value: none without a
late hit, and only on visited sites. -/
lemma diff_coef (h3 : CubeCoefPiece) (h4 : TreeReadsPiece) (h5 : FirstPathPiece) {s p r : ℝ}
    {D : ℕ} (hD : 2 ≤ D) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (X : ℕ → V) (v : V) (hX : X 1 ≠ v) (g : (V → Bool) → ℝ)
    (hg : g = fun x => treeVal s p r D ∅ X v x (endProd r ∅ {v}) - mPath s p r X v x) :
    (∑ B : Finset V, |cf (fun _ => r) g B|
        ≤ 3 ^ (2 ^ D) * 3 * (if LateHit D X v then 1 else 0)) ∧
      ∀ w : V, ∑ B ∈ Finset.univ.filter (fun B : Finset V => w ∈ B), |cf (fun _ => r) g B|
        ≤ 3 ^ (2 ^ D) * 3 * (if LateHit D X v ∧ Visits D X w then 1 else 0) := by
  by_cases hL : LateHit D X v
  swap
  · have h0 : ∀ B : Finset V, cf (fun _ => r) g B = 0 := by
      intro B
      refine Finset.sum_eq_zero fun x _ => ?_
      have : g x = 0 := by
        rw [hg]
        exact sub_eq_zero.2 (h5 V s p r D hD X v hX hL x)
      rw [this, zero_mul]
    constructor
    · simp [h0, hL]
    · intro w
      simp [h0, hL]
  set T : Finset V := (Finset.Ico 1 (2 ^ D)).image X with hT
  have hmem : ∀ i : V, i ∈ T ↔ Visits D X i := fun i => by
    rw [hT, Finset.mem_image]; rfl
  have h14 : 1 < 2 ^ D := by
    have : 2 ^ 2 ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
    omega
  have hX1 : X 1 ∈ T := (hmem _).2 ⟨1, Finset.mem_Ico.2 ⟨le_rfl, h14⟩, rfl⟩
  have hreads : ∀ x x' : V → Bool, (∀ i ∈ T, x i = x' i) → g x = g x' := by
    intro x x' h
    have ht := (h4 V s p r D ∅ ∅ {v} X v hs hp hr).2 x x' (by
      intro i hi
      rcases hi with hi | ⟨hi, hne⟩ | hi
      · simp at hi
      · exact absurd (Finset.mem_singleton.1 hi) hne
      · exact h i ((hmem i).2 hi))
    have hm : mPath s p r X v x = mPath s p r X v x' := by
      unfold mPath
      rw [h _ hX1]
    rw [hg]
    simp only [ht, hm]
  have hbound : ∀ x, |g x| ≤ 3 := by
    intro x
    have ht := (h4 V s p r D ∅ ∅ {v} X v hs hp hr).1 x
    have hm := mPath_abs hs hp hr X v x
    rw [hg]
    refine (abs_sub _ _).trans ?_
    linarith
  obtain ⟨hout, hsum⟩ := h3 V (fun _ => r) g T 3 (fun _ => hr) hreads hbound
  have hcard : T.card ≤ 2 ^ D := by
    refine Finset.card_image_le.trans ?_
    simp
  have htot : ∑ B : Finset V, |cf (fun _ => r) g B| ≤ 3 ^ (2 ^ D) * 3 :=
    hsum.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard) (by norm_num))
  constructor
  · rw [ite_eq_left hL, mul_one]
    exact htot
  · intro w
    by_cases hw : Visits D X w
    · rw [ite_eq_left ⟨hL, hw⟩, mul_one]
      refine le_trans ?_ htot
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => abs_nonneg _)
    · rw [ite_eq_right (fun h => hw h.2), mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun B hB => ?_)
      have hwB : w ∈ B := (Finset.mem_filter.1 hB).2
      rw [hout B (fun h => hw ((hmem w).1 (h hwB))), abs_zero]

variable [AddCommGroup V]

omit [Fintype V] [DecidableEq V] in
/-- The first address is not at the root: the step of length zero has no weight. -/
lemma first_step_ne (P : V → V → ℝ) {D : ℕ} (hD : 2 ≤ D) (h0 : P 0 0 = 0) (v : V)
    (Y : Fin (2 ^ D) → V) (hY : pathW P D Y ≠ 0) : posY D v Y 1 ≠ v := by
  have h14 : 1 < 2 ^ D := by
    have : 2 ^ 2 ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
    omega
  intro h
  have e : posY D v Y 1 = v + Y ⟨1, h14⟩ := by
    simp [posY, heapPos, h14]
  rw [e, add_eq_left] at h
  refine hY (Finset.prod_eq_zero (Finset.mem_univ (⟨1, h14⟩ : Fin (2 ^ D))) ?_)
  rw [h, h0]

/-- The difference between a coefficient after one release and the leading coefficient. -/
lemma diff_lead (h1 : LevelOnePiece) (h2 : TreeQueuePiece) (hf : TreeFubiniPiece)
    (hm : MeanLeadPiece) (P : V → V → ℝ) (ε c s p r : ℝ) (D : ℕ) (hK : Kernel P ε c) (hD : 2 ≤ D)
    (hs : s ≠ 0) (v : V) (B : Finset V) :
    |mu P s p r D 1 ({v}, {v}, B) - lead s p r P v B| ≤
      ∑ Y : Fin (2 ^ D) → V, pathW P D Y * |cf (fun _ => r)
        (fun x => treeVal s p r D ∅ (posY D v Y) v x (endProd r ∅ {v}) -
          mPath s p r (posY D v Y) v x) B| := by
  have hw : ∀ Y : Fin (2 ^ D) → V, 0 ≤ pathW P D Y :=
    fun Y => Finset.prod_nonneg fun k _ => hK.nonneg _ _
  by_cases hv : v ∈ B
  · rw [mu_self h1 P s p r D v B hv, lead_self s p r P v B (hK.diag v) hv, sub_self, abs_zero]
    exact Finset.sum_nonneg fun Y _ => mul_nonneg (hw Y) (abs_nonneg _)
  have hphi : phiOne P s p r D ∅ ∅ {v} v = fun x => ∑ Y : Fin (2 ^ D) → V,
      pathW P D Y * treeVal s p r D ∅ (posY D v Y) v x (endProd r ∅ {v}) := by
    funext x
    unfold phiOne
    rw [h2 V P s p r D ∅ ∅ {v} v hs (Finset.Subset.refl _) (Finset.notMem_empty v)
      (Finset.disjoint_empty_left _) x]
    exact hf V P s p r D ∅ v x _ hK.shift hK.sum
  rw [(h1 V P s p r D).1 v B hv, ← hm V P ε c s p r D hK hD v B, hphi, cf_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun Y _ => ?_))
  rw [← mul_sub, ← cf_diff, abs_mul, abs_of_nonneg (hw Y)]

end FirstFacts

end Release
end StageB
end ArwLongrange
