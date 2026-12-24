/-
The first release alone, from below: `E[I_v η_i^{v}] - r Q(v)` is at least minus the probability of
a new visit times `Q(i)`, minus the late returns. The particle at `i` is released with `v` held;
along every choice of steps the value is at least minus the indicator of a visit to `v` or `i`.

Text: lines 307-311.
-/
import LongRange.StageBReleasePair
import LongRange.StageBStepOneEndRoot
import LongRange.StepOne.StabSpecAt
import LongRange.StepOne.StabUniqueAt
import LongRange.MarkLaws

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

section Path

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

omit [Fintype V] [DecidableEq V] in
lemma pathW_nonneg_of {P : V → V → ℝ} (h0 : ∀ x y, 0 ≤ P x y) (D : ℕ) (Y : Fin (2 ^ D) → V) :
    0 ≤ pathW P D Y :=
  Finset.prod_nonneg fun _ _ => h0 _ _

omit [DecidableEq V] in
/-- The union bound over the addresses, for two events at each address. -/
lemma pathProb_le_sum_two {P : V → V → ℝ} (h0 : ∀ x y, 0 ≤ P x y) {D : ℕ}
    (E : (Fin (2 ^ D) → V) → Prop) (F G : ℕ → (Fin (2 ^ D) → V) → Prop) (s : Finset ℕ)
    (h : ∀ Y, E Y → ∃ k ∈ s, F k Y ∨ G k Y) :
    pathProb P D E ≤ ∑ k ∈ s, (pathProb P D (F k) + pathProb P D (G k)) := by
  classical
  unfold pathProb
  simp only [← Finset.sum_add_distrib, ← mul_add]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pathW_nonneg_of h0 D Y)
  have hn : ∀ k ∈ s, (0 : ℝ) ≤ (if F k Y then 1 else 0) + if G k Y then 1 else 0 :=
    fun k _ => by split_ifs <;> norm_num
  split_ifs with hE
  · obtain ⟨k, hk, hFG⟩ := h Y hE
    refine le_trans ?_ (Finset.single_le_sum hn hk)
    rcases hFG with hF | hG
    · rw [ite_eq_left hF]
      split_ifs <;> norm_num
    · rw [ite_eq_left hG]
      split_ifs <;> norm_num
  · exact Finset.sum_nonneg hn

/-- The first step does not stay at the released site. -/
lemma pathProb_first_self {P : V → V → ℝ} (hd : ∀ x, P x x = 0) {D : ℕ} (hD : 1 ≤ D) (j : V) :
    pathProb P D (fun Y => posY D j Y 1 = j) = 0 := by
  unfold pathProb
  refine Finset.sum_eq_zero fun Y _ => ?_
  split_ifs with h
  swap
  · rw [mul_zero]
  have h1 : (1 : ℕ) < 2 ^ D := Nat.one_lt_two_pow (by omega)
  have hY : Y ⟨1, h1⟩ = 0 := by
    have e : posY D j Y 1 = j + Y ⟨1, h1⟩ := by
      rw [posY, heapPos]
      simp [heapPos, h1]
    exact add_left_cancel ((e.symm.trans h).trans (add_zero j).symm)
  have hw : pathW P D Y = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨1, h1⟩ : Fin (2 ^ D))) (by rw [hY, hd])
  rw [hw, zero_mul]

end Path

/-- A release from `i` visits `v` or `i` with probability at most `C (P(v,i) + ε²)`. -/
lemma visits_bound (hS : SitePiece) {q : ℕ} (hq : 4 ≤ q) {c : ℝ} (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V]
      (P : V → V → ℝ) (ε : ℝ), Kernel P ε c → ∀ v i : V, v ≠ i →
      pathProb P (2 * q) (fun Y => Visits (2 * q) (posY (2 * q) i Y) v ∨
        Visits (2 * q) (posY (2 * q) i Y) i) ≤ C * (P v i + ε ^ 2) := by
  obtain ⟨C0, hC0, H⟩ := hS q hq c hc
  refine ⟨C0 * (2 * 2 ^ (2 * q) + 1), by positivity, ?_⟩
  intro V _ _ _ P ε hker v i hvi
  obtain ⟨H1, H2, -⟩ := H V P ε hker i
  set I := Finset.Ico 1 (2 ^ (2 * q)) with hI
  have h1I : 1 ∈ I := Finset.mem_Ico.2 ⟨le_rfl, Nat.one_lt_two_pow (by omega)⟩
  have hcard : (I.card : ℝ) ≤ 2 ^ (2 * q) := by
    have : I.card ≤ 2 ^ (2 * q) := by
      rw [hI, Nat.card_Ico]
      exact Nat.sub_le _ _
    exact_mod_cast this
  have hterm : ∀ k ∈ I, pathProb P (2 * q) (fun Y => posY (2 * q) i Y k = v)
      + pathProb P (2 * q) (fun Y => posY (2 * q) i Y k = i)
        ≤ (if k = 1 then C0 * P v i else 0) + 2 * (C0 * ε ^ 2) := by
    intro k hk
    have hk' := Finset.mem_Ico.1 hk
    by_cases h1 : k = 1
    · subst h1
      have a := (H1 1 hk v).2 hvi
      have b := pathProb_first_self hker.diag (D := 2 * q) (by omega) i
      rw [hker.symm i v] at a
      rw [ite_eq_left rfl, b]
      nlinarith [mul_nonneg hC0.le (sq_nonneg ε)]
    · have hk2 : k ∈ Finset.Ico 2 (2 ^ (2 * q)) := Finset.mem_Ico.2 ⟨by omega, hk'.2⟩
      rw [ite_eq_right h1]
      linarith [H2 k hk2 v, H2 k hk2 i]
  have hu := pathProb_le_sum_two hker.nonneg
    (fun Y => Visits (2 * q) (posY (2 * q) i Y) v ∨ Visits (2 * q) (posY (2 * q) i Y) i)
    (fun k Y => posY (2 * q) i Y k = v) (fun k Y => posY (2 * q) i Y k = i) I
    (fun Y h => by
      rcases h with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
      exacts [⟨k, hk, Or.inl e⟩, ⟨k, hk, Or.inr e⟩])
  refine hu.trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' I 1, ite_eq_left h1I, Finset.sum_const,
    nsmul_eq_mul]
  have hP := hker.nonneg v i
  have h2 : (I.card : ℝ) * (2 * (C0 * ε ^ 2)) ≤ 2 ^ (2 * q) * (2 * (C0 * ε ^ 2)) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have h3 : 0 ≤ C0 * (2 * 2 ^ (2 * q)) * P v i := by positivity
  have h4 : 0 ≤ C0 * ε ^ 2 := by positivity
  nlinarith

/-- The function of the release of `i` with `v` held is at least minus the probability of a visit
to `v` or `i`. -/
lemma phi_low (hQ : TreeQueuePiece) (hF : TreeFubiniPiece) (hR : TreeReadsPiece)
    (hL : LowPathPiece) {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]
    {P : V → V → ℝ} {ε c s p r : ℝ} (D : ℕ) (hker : Kernel P ε c)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hrs : r ≤ s) {v i : V} (hvi : v ≠ i) (x : V → Bool) :
    -(pathProb P D (fun Y => Visits D (posY D i Y) v ∨ Visits D (posY D i Y) i))
      ≤ phiOne P s p r D {v} {v} {i} i x := by
  have e : phiOne P s p r D {v} {v} {i} i x
      = ∑ Y : Fin (2 ^ D) → V,
          pathW P D Y * treeVal s p r D {v} (posY D i Y) i x (endProd r {v} {i}) := by
    rw [phiOne, hQ V P s p r D {v} {v} {i} i (ne_of_gt hs.1) Finset.Subset.rfl
      (by simpa using hvi.symm) (by simpa using hvi) x]
    exact hF V P s p r D {v} i x _ hker.shift hker.sum
  rw [e, pathProb, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (pathW_nonneg_of hker.nonneg D Y)
  have h := hL hR V s p r D ⟨hs.1.le, hs.2⟩ hp hr hrs (posY D i Y) v i hvi x
  refine le_trans (le_of_eq ?_) h
  split_ifs <;> rfl

/-- Monotonicity: a release mean of a function which is at least `-M` is at least `-M Q(i)`. -/
lemma relMean_low (hM : StepOne.StabMonoAt.{0}) (hD : DBoundPiece)
    {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ} {p lam r : ℝ} (β : V → ℕ)
    (hnet : Net P p lam) (hp0 : 0 < p) (hp1 : p < 1) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (v i : V) (f : (V → Bool) → ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hf : ∀ x, -M ≤ f x) :
    -(M * reach (StepOne.chain P p lam) r β {i}) ≤
        relMean (StepOne.chain P p lam) r β {v} i f ∧
      0 ≤ reach (StepOne.chain P p lam) r β {i} := by
  have hN : Admissible (StepOne.chain P p lam) := hnet.2.2.2
  have hθ : ∀ k, 1 ≤ StepOne.two (insert i ({v} : Finset V)) k := fun k => by
    unfold StepOne.two
    split_ifs <;> omega
  have hd := hD V P p lam r β hnet hp0 hp1 hlam hr (insert i {v}) {i} ∅ (by simp) (by simp) i
    (Finset.mem_singleton_self i)
  refine ⟨?_, (abs_nonneg _).trans hd⟩
  have hmono : -M * bigD (StepOne.chain P p lam) r β (insert i {v}) {i} ∅
      ≤ relMean (StepOne.chain P p lam) r β {v} i f := by
    unfold bigD relMean pmean
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_left_comm, ← StepOne.stabAt_smul StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds
      hN hθ]
    have hw : 0 ≤ patWeight r a := Finset.prod_nonneg fun x _ => by
      split
      exacts [hr.1, sub_nonneg.2 hr.2]
    refine mul_le_mul_of_nonneg_left ?_ hw
    refine hM V _ hN _ hθ _ _ _ (fun ζ => ?_) _
    by_cases h : actives (ζ i) = 1
    · simp [obs, h, hf]
    · simp [obs, h]
  refine le_trans ?_ hmono
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) hM0

theorem LowAsmPiece_holds : LowAsmPiece := by
  intro hRel hD hQ hF hR hL hS hM lam hlam q hq c hc
  obtain ⟨K, hK, HR⟩ := hRel lam hlam q
  obtain ⟨C0, hC0, HV⟩ := visits_bound hS hq hc
  refine ⟨K + C0, by positivity, ?_⟩
  intro V _ _ _ P ε p r β hker hnet hp hr hrs v i hvi
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp.1
  have hs : sOf lam ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos hlam (by linarith), (Short.MarkLaws.sOf_lt_one hlam).le⟩
  have hrel := HR V P p r β hnet hp hr {v} {v} {i} Finset.Subset.rfl (by simpa using hvi)
    (by simpa using (by omega : 1 < q))
    (by
      rw [Finset.card_singleton]
      exact Nat.le_add_right _ _) i (Finset.mem_singleton_self i)
  have eS : insert i (({v} : Finset V) ∪ {i}) = {v, i} := by
    ext x
    simp [or_comm]
  rw [eS, Finset.sum_pair hvi] at hrel
  set Z := bigZ P p lam (2 * q) r β i {v} v + bigZ P p lam (2 * q) r β i {v} i with hZdef
  have hZ : 0 ≤ Z := by
    have := (abs_nonneg _).trans hrel
    exact (mul_nonneg_iff_of_pos_left hK).1 this
  have hB : 0 ≤ P v i + ε ^ 2 := add_nonneg (hker.nonneg v i) (sq_nonneg ε)
  have hlow := relMean_low hM hD β hnet hp0 hp.2 hlam hr v i
    (phiOne P (sOf lam) p r (2 * q) {v} {v} {i} i) (C0 * (P v i + ε ^ 2))
    (mul_nonneg hC0.le hB) (fun x =>
      (neg_le_neg (HV V P ε hker v i hvi)).trans
        (phi_low hQ hF hR hL (2 * q) hker hs ⟨hp0.le, hp.2.le⟩ hr hrs hvi x))
  obtain ⟨h1, h2⟩ := hlow
  have h3 := (abs_le.1 hrel).1
  have h4 : 0 ≤ K * ((P v i + ε ^ 2) * reach (StepOne.chain P p lam) r β {i}) :=
    mul_nonneg hK.le (mul_nonneg hB h2)
  have h5 : 0 ≤ C0 * Z := mul_nonneg hC0.le hZ
  have eZ : bigZ P p lam (2 * q) r β i {v} v + bigZ P p lam (2 * q) r β i {v} i = Z := hZdef.symm
  rw [add_assoc, eZ]
  nlinarith

end Release
end StageB
end ArwLongrange
