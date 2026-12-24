/-
The steps of a truncated release can be drawn first (`TreeFubiniPiece`, line 215 of the text): the
steps of different addresses are independent, so drawing the step of an address when it is processed
gives the same mean as drawing all steps at the start.

One induction along the addresses. The step of address `k` is read by no address after `k` except
through the site to which `k` delivers, so it can be drawn first.
-/
import LongRange.Release.TreeFubiniTools

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

section Targets

variable {V : Type} [AddCommGroup V]

/-- The targets when the addresses with parent below `k` start from `src`. -/
private def tgtFrom (k : ℕ) (src Y : ℕ → V) (a : ℕ) : V :=
  (if h : a / 2 < k ∨ a = 0 then src a else tgtFrom k src Y (a / 2)) + Y a
termination_by a
decreasing_by
  push Not at h
  omega

private lemma tgtFrom_low {k a : ℕ} (src Y : ℕ → V) (h : a / 2 < k ∨ a = 0) :
    tgtFrom k src Y a = src a + Y a := by
  rw [tgtFrom, dite_eq_left h]

private lemma tgtFrom_high {k a : ℕ} (src Y : ℕ → V) (h : ¬(a / 2 < k ∨ a = 0)) :
    tgtFrom k src Y a = tgtFrom k src Y (a / 2) + Y a := by
  rw [tgtFrom, dite_eq_right h]

/-- After `k` has delivered, its children start from its target. -/
private lemma tgtFrom_next {k : ℕ} (hk : 1 ≤ k) (src Y : ℕ → V) :
    tgtFrom (k + 1) (setSrc src k (src k + Y k)) Y = tgtFrom k src Y := by
  funext a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases h : a / 2 < k ∨ a = 0
    · rw [tgtFrom_low src Y h, tgtFrom_low _ Y (by omega), setSrc,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rw [tgtFrom_high src Y h]
    by_cases h' : a / 2 = k
    · have e : setSrc src k (src k + Y k) a = src k + Y k := by
        unfold setSrc
        rcases (by omega : a = 2 * k + 1 ∨ a = 2 * k) with rfl | rfl
        · simp
        · rw [Function.update_of_ne (by omega), Function.update_self]
      rw [tgtFrom_low _ Y (by omega), e, h', tgtFrom_low src Y (by omega)]
    · rw [tgtFrom_high _ Y (by omega), ih (a / 2) (by omega)]

/-- No target other than that of `k` reads the step of `k`. -/
private lemma tgtFrom_update {k a : ℕ} (hk : 1 ≤ k) (src Y : ℕ → V) (v : V) (ha : a ≠ k) :
    tgtFrom (k + 1) src (Function.update Y k v) a = tgtFrom (k + 1) src Y a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases h : a / 2 < k + 1 ∨ a = 0
    · rw [tgtFrom_low _ _ h, tgtFrom_low _ _ h, Function.update_of_ne ha]
    · rw [tgtFrom_high _ _ h, tgtFrom_high _ _ h, ih (a / 2) (by omega) (by omega),
        Function.update_of_ne ha]

/-- From the root the targets are `heapPos`. -/
private lemma tgtFrom_root (j : V) (Y : ℕ → V) (a : ℕ) (ha : 1 ≤ a) :
    tgtFrom 1 (fun _ => j) Y a = heapPos j Y a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    rw [heapPos]
    by_cases h : (m + 1) / 2 < 1 ∨ m + 1 = 0
    · rw [tgtFrom_low _ _ h, show (m + 1) / 2 = 0 by omega, heapPos]
    · rw [tgtFrom_high _ _ h, ih ((m + 1) / 2) (by omega) (by omega)]

end Targets

section Fubini

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

/-- The steps of the addresses below `2 ^ D`, extended by zero. -/
private def stepExt (D : ℕ) (Y : Fin (2 ^ D) → V) : ℕ → V :=
  fun k => if h : k < 2 ^ D then Y ⟨k, h⟩ else 0

omit [Fintype V] [DecidableEq V] in
private lemma stepExt_update (D : ℕ) (Y : Fin (2 ^ D) → V) (i : Fin (2 ^ D)) (v : V) :
    stepExt D (Function.update Y i v) = Function.update (stepExt D Y) i.val v := by
  funext a
  by_cases h : a = i.val
  · subst h
    simp [stepExt]
  rw [Function.update_of_ne h]
  unfold stepExt
  split_ifs with h2
  · exact Function.update_of_ne (fun e => h (congrArg Fin.val e)) _ _
  · rfl

omit [DecidableEq V] in
private lemma sum_pathW {P : V → V → ℝ} (hR : ∀ a, ∑ b, P a b = 1) (D : ℕ) :
    ∑ Y : Fin (2 ^ D) → V, pathW P D Y = 1 := by
  unfold pathW
  rw [← Fintype.prod_sum fun (_ : Fin (2 ^ D)) v => P 0 v]
  simp [hR]

omit [DecidableEq V] in
/-- The step of the address `i` can be drawn first, as a step from the site `z`. -/
private lemma draw_target {P : V → V → ℝ} (hT : ∀ a b z, P (a + z) (b + z) = P a b)
    (hR : ∀ a, ∑ b, P a b = 1) (D : ℕ) (i : Fin (2 ^ D)) (z : V)
    (F : V → (Fin (2 ^ D) → V) → ℝ) (hF : ∀ y Y v, F y (Function.update Y i v) = F y Y) :
    ∑ Y, pathW P D Y * F (z + Y i) Y = ∑ y, P z y * ∑ Y, pathW P D Y * F y Y := by
  have h := drawLater_holds (Fin (2 ^ D)) V (P 0) (hR 0) i (fun c Y => F (z + c) Y)
    (fun c Y v => hF _ Y v)
  unfold pathW
  rw [h, ← Equiv.sum_comp (Equiv.subRight z)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : P 0 (y - z) = P z y := by
    have := hT 0 (y - z) z
    rw [zero_add, sub_add_cancel] at this
    exact this.symm
  simp only [Equiv.subRight_apply, e, add_sub_cancel]

/-- The two runs agree from any address on. -/
private lemma fubiniRun {P : V → V → ℝ} (hT : ∀ a b z, P (a + z) (b + z) = P a b)
    (hR : ∀ a, ∑ b, P a b = 1) (s p r : ℝ) (D : ℕ) (H : Finset V) (g : TrSt V → ℝ)
    (n k : ℕ) (src : ℕ → V) (σ : TrSt V) (hk : 1 ≤ k) (hn : n + k ≤ 2 ^ D)
    (hσ : OccBelow k σ) :
    seqRun P s p r H g n k src σ =
      ∑ Y : Fin (2 ^ D) → V,
        pathW P D Y * treeRun s p r H (tgtFrom k src (stepExt D Y)) g n k σ := by
  induction n generalizing k src σ with
  | zero => simp only [seqRun, treeRun, ← Finset.sum_mul, sum_pathW hR, one_mul]
  | succ n ih =>
    have hk2 : k < 2 ^ D := by omega
    let i : Fin (2 ^ D) := ⟨k, hk2⟩
    have hstep : ∀ Y : Fin (2 ^ D) → V, stepExt D Y k = Y i := fun Y => dite_eq_left hk2
    have next : ∀ Y : Fin (2 ^ D) → V,
        tgtFrom (k + 1) (setSrc src k (src k + Y i)) (stepExt D Y)
          = tgtFrom k src (stepExt D Y) := fun Y => by
      rw [← hstep Y, tgtFrom_next hk]
    have self : ∀ Y : Fin (2 ^ D) → V, tgtFrom k src (stepExt D Y) k = src k + Y i := fun Y => by
      rw [tgtFrom_low _ _ (Or.inl (by omega)), hstep]
    have inv : ∀ (y : V) (Y : Fin (2 ^ D) → V) (v : V),
        treeRun s p r H (tgtFrom (k + 1) (setSrc src k y) (stepExt D (Function.update Y i v)))
            g n (k + 1)
          = treeRun s p r H (tgtFrom (k + 1) (setSrc src k y) (stepExt D Y)) g n (k + 1) :=
      fun y Y v => funext fun τ => treeRun_targets_congr s p r H _ _ g n (k + 1) τ fun a ha => by
        rw [stepExt_update]
        exact tgtFrom_update hk _ _ _ (by omega)
    by_cases hocc : k ∈ σ.occ
    · have e : ∀ y, trStep s p r H y k (seqRun P s p r H g n (k + 1) (setSrc src k y)) σ
          = ∑ Y : Fin (2 ^ D) → V, pathW P D Y * trStep s p r H y k
              (treeRun s p r H (tgtFrom (k + 1) (setSrc src k y) (stepExt D Y)) g n (k + 1)) σ := by
        intro y
        rw [← trStep_sum]
        unfold trStep
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
        rw [ih (k + 1) (setSrc src k y) _ (by omega) (by omega)
          (occNext_holds V H k σ y b z r₁ r₂ hk hσ)]
      have l : seqRun P s p r H g (n + 1) k src σ
          = ∑ y, P (src k) y * trStep s p r H y k
              (seqRun P s p r H g n (k + 1) (setSrc src k y)) σ := by
        simp only [seqRun, ite_eq_left hocc, setSrc]
      rw [l]
      simp only [e]
      rw [← draw_target hT hR D i (src k) (fun y Y => trStep s p r H y k
        (treeRun s p r H (tgtFrom (k + 1) (setSrc src k y) (stepExt D Y)) g n (k + 1)) σ)
        (fun y Y v => by rw [inv])]
      refine Finset.sum_congr rfl fun Y _ => ?_
      simp only [treeRun, ite_eq_left hocc, self]
      rw [next Y]
    · have hσ' : OccBelow (k + 1) σ := fun a ha => by
        have := hσ a ha
        omega
      have e : ∀ y, seqRun P s p r H g n (k + 1) src σ
          = ∑ Y : Fin (2 ^ D) → V, pathW P D Y
              * treeRun s p r H (tgtFrom (k + 1) (setSrc src k y) (stepExt D Y)) g n (k + 1) σ := by
        intro y
        rw [← ih (k + 1) (setSrc src k y) σ (by omega) (by omega) hσ']
        refine seqRun_sources_congr P s p r H g n (k + 1) _ _ σ fun a ha _ => ?_
        have := hσ a ha
        have : a ≠ k := fun h => hocc (h ▸ ha)
        rw [setSrc, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have l : seqRun P s p r H g (n + 1) k src σ
          = ∑ y, P (src k) y * seqRun P s p r H g n (k + 1) src σ := by
        simp only [seqRun, ite_eq_right hocc, ← Finset.sum_mul, hR, one_mul]
      rw [l, Finset.sum_congr rfl fun y _ => congrArg (P (src k) y * ·) (e y),
        ← draw_target hT hR D i (src k) (fun y Y =>
          treeRun s p r H (tgtFrom (k + 1) (setSrc src k y) (stepExt D Y)) g n (k + 1) σ)
          (fun y Y v => by rw [inv])]
      refine Finset.sum_congr rfl fun Y _ => ?_
      simp only [treeRun, ite_eq_right hocc]
      rw [next Y]

/-- **The steps can be drawn first.** -/
theorem TreeFubiniPiece_holds : TreeFubiniPiece := by
  intro V _ _ _ P s p r D H j x g hT hR
  have run : ∀ σ : TrSt V, OccBelow 1 σ →
      seqRun P s p r H g (2 ^ D - 1) 1 (fun _ => j) σ =
        ∑ Y : Fin (2 ^ D) → V,
          pathW P D Y * treeRun s p r H (posY D j Y) g (2 ^ D - 1) 1 σ := by
    intro σ hσ
    have := Nat.one_le_two_pow (n := D)
    rw [fubiniRun hT hR s p r D H g _ 1 _ σ le_rfl (by omega) hσ]
    refine Finset.sum_congr rfl fun Y _ => ?_
    congr 1
    exact treeRun_targets_congr s p r H _ _ g _ 1 σ fun a ha => tgtFrom_root j (stepExt D Y) a ha
  have start : ∀ b r₁ : Bool, OccBelow 1
      (⟨Function.update x j b, Function.update x j true,
        if !b && r₁ then {1} else ∅⟩ : TrSt V) := by
    intro b r₁ a ha
    dsimp only at ha
    split_ifs at ha
    · rw [Finset.mem_singleton] at ha
      omega
    · simp at ha
  unfold seqVal treeVal trStart
  simp only [Fintype.sum_bool]
  rw [run _ (start true true), run _ (start true false), run _ (start false true),
    run _ (start false false)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Y _ => by ring

end Fubini

end Release
end StageB
end ArwLongrange
