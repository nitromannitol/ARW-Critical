/-
A late hit together with a visit to another site `w` (lines 229-233): in every case one factor
costs `ε^2` and what is left composes to a walk from `v` to `w`, which costs one step.
-/
import LongRange.Release.PathOneAsmPiece

namespace ArwLongrange
namespace StageB
namespace Release

open PathBound

namespace PathBound

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] {P : V → V → ℝ} {D : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- A position reads the steps up to its own address only. -/
lemma heapPos_congr (j : V) {f g : ℕ → V} (k : ℕ) (h : ∀ i ≤ k, f i = g i) :
    heapPos j f k = heapPos j g k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [heapPos]
    | succ n =>
      rw [heapPos, heapPos, h (n + 1) le_rfl,
        ih ((n + 1) / 2) (by omega) fun i hi => h i (by omega)]

omit [Fintype V] [DecidableEq V] in
lemma posY_congr (j : V) {Y Y' : Fin (2 ^ D) → V} {l k : ℕ}
    (h : ∀ i : Fin (2 ^ D), (i : ℕ) < l → Y i = Y' i) (hk : k < l) :
    posY D j Y k = posY D j Y' k := by
  refine heapPos_congr j k fun i hi => ?_
  split_ifs with hD
  · exact h ⟨i, hD⟩ (lt_of_le_of_lt hi hk)
  · rfl

/-- One more address, when the event already fixes the position of its parent. -/
lemma prob_step {ε c : ℝ} (hstep : PathStepLaw) (h : Kernel P ε c) (v : V) {l : ℕ} (h1 : 1 ≤ l)
    (hl : l < 2 ^ D) (E : (Fin (2 ^ D) → V) → Prop)
    (hE : ∀ Y Y', (∀ i : Fin (2 ^ D), (i : ℕ) < l → Y i = Y' i) → (E Y ↔ E Y')) (u y : V)
    (hu : ∀ Y, E Y → posY D v Y (l / 2) = u) :
    pathProb P D (fun Y => E Y ∧ posY D v Y l = y) = pathProb P D E * P u y := by
  rw [hstep V P ε c h D v l h1 hl E hE y, Finset.sum_eq_single u]
  · rw [prob_congr (F := E) fun Y => ⟨And.left, fun a => ⟨a, hu Y a⟩⟩]
  · intro z _ hz
    rw [prob_congr (F := fun _ => False) fun Y =>
      ⟨fun a => hz (a.2.symm.trans (hu Y a.1)), False.elim⟩, prob_false, zero_mul]
  · exact fun a => absurd (Finset.mem_univ u) a

end PathBound

theorem PathTwoAsmPiece_holds : PathTwoAsmPiece := by
  intro hw hl q hq c hc
  obtain ⟨hstep, hone, htwo, hsib⟩ := hl hw
  set N : ℕ := 2 ^ (2 * q) with hNdef
  set K : ℝ := 2 * c * (1 + c) ^ (4 * q) with hKdef
  have hc0 : 0 < c := by linarith
  have hK : 0 < K := by positivity
  have hN8 : 4 < N :=
    lt_of_lt_of_le (by norm_num : 4 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨((N : ℝ) + N * N) * K, mul_pos (add_pos_of_pos_of_nonneg
    (Nat.cast_pos.2 (by omega)) (by positivity)) hK, ?_⟩
  intro V _ _ _ P ε h _ v w hvw
  obtain ⟨_, _, hsymm, hcomp, hstep1⟩ := hw.1 V P ε c h
  have hε : 0 ≤ ε := (h.nonneg v v).trans (h.le v v)
  have hP := h.nonneg v w
  set M : ℝ := K * ε ^ 2 * P v w with hMdef
  have hM : 0 ≤ M := by positivity
  -- every bound below is `a * ε^2 * P v w` with `a ≤ K`
  have hle : ∀ a : ℝ, a ≤ K → a * ε ^ 2 * P v w ≤ M := fun a ha =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg ε)) hP
  have hpow : ∀ n ≤ 4 * q, (1 + c) ^ n ≤ (1 + c) ^ (4 * q) := fun n hn =>
    pow_le_pow_right₀ (by linarith) hn
  have hoff : ∀ n, walkPow P n v w ≤ (1 + c) ^ n * P v w := fun n =>
    hw.2.2.2.2.1 V P ε c h hc n v w hvw
  have htail : ∀ n ≤ 4 * q, c * ε ^ 2 * walkPow P n v w ≤ M := by
    intro n hn
    refine le_trans ?_ (hle (c * (1 + c) ^ (4 * q)) (by
      rw [hKdef]; nlinarith [mul_pos hc0 (pow_pos (by linarith : 0 < 1 + c) (4 * q))]))
    refine (mul_le_mul_of_nonneg_left ((hoff n).trans
      (mul_le_mul_of_nonneg_right (hpow n hn) hP)) (by positivity)).trans_eq (by ring)
  -- the two two-step returns
  have hA : ∀ l ∈ Finset.Ico 1 N, pathProb P (2 * q) (fun Y =>
      (posY (2 * q) v Y 2 = v ∧ posY (2 * q) v Y 3 = v) ∧ posY (2 * q) v Y l = w) ≤ M := by
    intro l hl1
    rw [Finset.mem_Ico] at hl1
    rcases eq_or_lt_of_le hl1.1 with rfl | hl2
    · have e1 : pathProb P (2 * q) (fun Y => posY (2 * q) v Y 1 = w) = P v w := by
        rw [hone V P ε c h (2 * q) v 1 (by omega) w, Nat.size_one, hstep1]
      have e2 := prob_step (D := 2 * q) hstep h v (l := 2) (by omega) (by omega)
        (fun Y => posY (2 * q) v Y 1 = w)
        (fun Y Y' hY => by simp only [posY_congr v hY (by omega : 1 < 2)]) w v fun _ a => a
      have e3 := prob_step (D := 2 * q) hstep h v (l := 3) (by omega) (by omega)
        (fun Y => posY (2 * q) v Y 1 = w ∧ posY (2 * q) v Y 2 = v)
        (fun Y Y' hY => by
          simp only [posY_congr v hY (by omega : 1 < 3), posY_congr v hY (by omega : 2 < 3)])
        w v fun _ a => a.1
      rw [prob_congr (F := fun Y => (posY (2 * q) v Y 1 = w ∧ posY (2 * q) v Y 2 = v) ∧
        posY (2 * q) v Y 3 = v) fun Y => by tauto, e3, e2, e1, h.symm w v]
      have h1 : (1 : ℝ) ≤ K := by
        rw [hKdef]
        nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 1 + c) (by linarith) (n := 4 * q)]
      refine le_trans ?_ (hle 1 h1)
      rw [one_mul, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (h.le v w) (h.le v w) hP hε) hP
    · have hs : Nat.size l ≤ 2 * q := Nat.size_le.2 hl1.2
      rw [hsib V P ε c h (2 * q) v l (by omega) hl1.2 w]
      have h3 : ∑ a, P v a ^ 3 ≤ 1 * (2 * c * ε ^ 2) := by
        refine sum_cube_le h.nonneg (fun x y => ?_) v (hw.2.2.2.2.2 V P ε c h hc v)
        rw [← h.sum x]
        exact Finset.single_le_sum (fun z _ => h.nonneg x z) (Finset.mem_univ y)
      have h4 := (hoff (Nat.size l - 2)).trans
        (mul_le_mul_of_nonneg_right (hpow _ (by omega)) hP)
      have h5 : 0 ≤ walkPow P (Nat.size l - 2) v w := walkPow_nonneg h.nonneg _ _ _
      refine (mul_le_mul h3 h4 h5 (by positivity)).trans (le_of_eq ?_)
      rw [hMdef, hKdef]; ring
  -- a late return, with the visit at another address
  have hB : ∀ k ∈ Finset.Ico 4 N, ∀ l ∈ Finset.Ico 1 N, pathProb P (2 * q) (fun Y =>
      posY (2 * q) v Y k = v ∧ posY (2 * q) v Y l = w) ≤ M := by
    intro k hk l hl1
    rw [Finset.mem_Ico] at hk hl1
    by_cases hkl : k = l
    · subst hkl
      rw [prob_congr (F := fun _ => False) fun Y =>
        ⟨fun a => hvw (a.1.symm.trans a.2), False.elim⟩, prob_false]
      exact hM
    obtain ⟨m, a, b, hma, hmb, _, e⟩ := htwo V P ε c h (2 * q) v k l hk.2 hl1.2 hkl
    have hk3 : 2 < Nat.size k := Nat.lt_size.2 hk.1
    have hkq : Nat.size k ≤ 2 * q := Nat.size_le.2 hk.2
    have hlq : Nat.size l ≤ 2 * q := Nat.size_le.2 hl1.2
    have hnn : ∀ n x y, 0 ≤ walkPow P n x y := walkPow_nonneg h.nonneg
    rw [e v w]
    by_cases hm : 2 ≤ m
    · refine le_trans ?_ (htail (a + b) (by omega))
      rw [← hcomp a b v w, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hsymm a z v, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw.2.2.1 V P ε c h m hm v z)
        (mul_nonneg (hnn _ _ _) (hnn _ _ _))
    · refine le_trans ?_ (htail (m + b) (by omega))
      rw [← hcomp m b v w, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [mul_right_comm, mul_comm (c * ε ^ 2)]
      exact mul_le_mul_of_nonneg_left (hw.2.2.1 V P ε c h a (by omega) z v)
        (mul_nonneg (hnn _ _ _) (hnn _ _ _))
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ) (B : ℝ), s.card ≤ N → 0 ≤ B → (∀ i ∈ s, f i ≤ B) →
      ∑ i ∈ s, f i ≤ N * B := by
    intro s f B hs hB0 hf
    refine (Finset.sum_le_card_nsmul _ _ _ hf).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB0
  have hcard : ∀ a : ℕ, (Finset.Ico a N).card ≤ N := fun a =>
    (Nat.card_Ico _ _).le.trans (Nat.sub_le _ _)
  refine (prob_mono h.nonneg (F := fun Y =>
    (∃ l ∈ Finset.Ico 1 N, (posY (2 * q) v Y 2 = v ∧ posY (2 * q) v Y 3 = v) ∧
      posY (2 * q) v Y l = w) ∨
    ∃ k ∈ Finset.Ico 4 N, ∃ l ∈ Finset.Ico 1 N,
      posY (2 * q) v Y k = v ∧ posY (2 * q) v Y l = w) ?_).trans ?_
  · rintro Y ⟨hlate, l, hl1, hlw⟩
    rcases hlate with h23 | ⟨k, hk, hkv⟩
    · exact Or.inl ⟨l, hl1, h23, hlw⟩
    · exact Or.inr ⟨k, hk, l, hl1, hkv, hlw⟩
  refine (prob_or_le h.nonneg _ _).trans ?_
  have h1 := (prob_exists_le h.nonneg _ _).trans (hsum _ _ M (hcard 1) hM hA)
  have h2 := (prob_exists_le h.nonneg _ _).trans (hsum _ _ (N * M) (hcard 4) (by positivity)
    fun k hk => (prob_exists_le h.nonneg _ _).trans (hsum _ _ M (hcard 1) hM (hB k hk)))
  refine (add_le_add h1 h2).trans_eq ?_
  rw [hMdef]; ring

end Release
end StageB
end ArwLongrange
