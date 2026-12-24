/-
The weight of a release from a root which returns to the root at address `k` (lines 217-221): a
closed path through the ancestors of `k`, with all other addresses grown from their parents and `k`
a copy of the root. It lies in a class of weights whose constants depend on the depth and on the
kernel constant only.
-/
import LongRange.StageBReleaseStep
import LongRange.Release.SlotTools

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

/-- The weight of a release from a root which returns to the root at address `k`. -/
def retW (P : V → V → ℝ) (D : ℕ) (k : Fin (2 ^ D)) (z : Fin (2 ^ D) → V) : ℝ :=
  (if z k = z 0 then 1 else 0) * ∏ l ∈ Finset.univ.erase 0, P (z (halfAddr l)) (z l)

/-- The ancestors of `k`, from the root: the labels of the closed path. -/
lemma address_chain {D : ℕ} (k : Fin (2 ^ D)) (n : ℕ) (hk : Nat.size k.val = n + 2) :
    ∃ β : Fin (n + 2) ↪ Fin (2 ^ D), β 0 = 0 ∧
      (∀ i : Fin (n + 1), halfAddr (β i.succ) = β i.castSucc) ∧
      β (Fin.last (n + 1)) = halfAddr k ∧ k ∉ Set.range β := by
  have hlo : 2 ^ (n + 1) ≤ k.val := Nat.lt_size.1 (by omega)
  have hhi : k.val < 2 ^ (n + 2) := hk ▸ Nat.lt_size_self _
  have hk0 : 0 < k.val := lt_of_lt_of_le (Nat.two_pow_pos _) hlo
  let f : Fin (n + 2) → Fin (2 ^ D) := fun i =>
    ⟨k.val / 2 ^ (n + 2 - i.val), lt_of_le_of_lt (Nat.div_le_self _ _) k.isLt⟩
  have hf : StrictMono f := by
    intro a b hab
    have hab' : a.val < b.val := hab
    have hb := b.isLt
    show k.val / 2 ^ (n + 2 - a.val) < k.val / 2 ^ (n + 2 - b.val)
    rw [show n + 2 - a.val = (n + 2 - b.val) + (b.val - a.val) by omega, pow_add,
      ← Nat.div_div_eq_div_mul]
    refine Nat.div_lt_self (Nat.div_pos ?_ (Nat.two_pow_pos _)) (Nat.one_lt_two_pow (by omega))
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlo
  refine ⟨⟨f, hf.injective⟩, ?_, ?_, ?_, ?_⟩
  · exact Fin.ext (Nat.div_eq_of_lt (by simpa using hhi))
  · intro i
    apply Fin.ext
    show k.val / 2 ^ (n + 2 - (i.val + 1)) / 2 = k.val / 2 ^ (n + 2 - i.val)
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    congr 2
    omega
  · apply Fin.ext
    show k.val / 2 ^ (n + 2 - (n + 1)) = k.val / 2
    rw [show n + 2 - (n + 1) = 1 by omega, pow_one]
  · rintro ⟨i, hi⟩
    have hlt : (f i).val < k.val :=
      Nat.div_lt_self hk0 (Nat.one_lt_two_pow (by have := i.isLt; omega))
    rw [show f i = k from hi] at hlt
    exact lt_irrefl _ hlt

omit [Fintype V] [AddCommGroup V] in
/-- The return weight is the closed path through the ancestors, grown to all addresses. -/
lemma retW_eq (P : V → V → ℝ) {D n : ℕ} (k : Fin (2 ^ D))
    (β : Fin (n + 2) ↪ Fin (2 ^ D)) (h0 : β 0 = 0)
    (hsucc : ∀ i : Fin (n + 1), halfAddr (β i.succ) = β i.castSucc)
    (hlast : β (Fin.last (n + 1)) = halfAddr k) (hk : k ∉ Set.range β)
    (z : Fin (2 ^ D) → V) :
    retW P D k z = forestW P β (fun l => if l = k then 0 else halfAddr l)
      (fun l => decide (l = k)) (fun x : Fin (n + 2) → V => ∏ i, P (x i) (x (i + 1))) z := by
  set T := Finset.univ.image (fun i : Fin (n + 1) => β i.succ) with hT
  set U := Finset.univ \ Finset.univ.map β with hU
  have hkU : k ∈ U := by
    simp only [hU, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and]
    exact fun ⟨i, hi⟩ => hk ⟨i, hi⟩
  have hsub : T ⊆ Finset.univ.erase 0 := fun l hl => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
    exact Finset.mem_erase.2
      ⟨fun h => Fin.succ_ne_zero i (β.injective (h.trans h0.symm)), Finset.mem_univ _⟩
  have hdiff : Finset.univ.erase 0 \ T = U := by
    ext l
    simp only [hT, hU, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_image, true_and, Finset.mem_map, ne_eq]
    constructor
    · rintro ⟨hl0, hlT⟩ ⟨i, hi⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact hl0 (hi.symm.trans h0)
      · exact hlT ⟨j, hi⟩
    · intro h
      exact ⟨fun hl => h ⟨0, h0.trans hl.symm⟩, fun ⟨j, hj⟩ => h ⟨j.succ, hj⟩⟩
  have hTprod : ∏ l ∈ T, P (z (halfAddr l)) (z l) =
      ∏ i : Fin (n + 1), P (z (β i.castSucc)) (z (β i.succ)) := by
    rw [hT, Finset.prod_image fun a _ b _ h => Fin.succ_injective _ (β.injective h)]
    exact Finset.prod_congr rfl fun i _ => by rw [hsucc]
  have hrest : ∏ l ∈ U.erase k, (if decide (l = k) then
        (if z l = z (if l = k then 0 else halfAddr l) then (1 : ℝ) else 0)
        else P (z (if l = k then 0 else halfAddr l)) (z l)) =
      ∏ l ∈ U.erase k, P (z (halfAddr l)) (z l) :=
    Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
  have hm : ∏ i : Fin (n + 2), P (z (β i)) (z (β (i + 1))) =
      (∏ i : Fin (n + 1), P (z (β i.castSucc)) (z (β i.succ))) * P (z (halfAddr k)) (z 0) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coeSucc_eq_succ, Fin.last_add_one, hlast, h0]
  unfold retW forestW
  rw [← Finset.prod_sdiff hsub, hdiff, hTprod, ← Finset.mul_prod_erase U _ hkU,
    ← Finset.mul_prod_erase U _ hkU, hrest]
  simp only [Function.comp, decide_true, ite_true, hm]
  split_ifs with h
  · rw [h]
    ring
  · ring

/-- Each return weight has its class, with a constant which depends on `D` and `c` only. -/
lemma retW_class (hF : ForestClass) (hCyc : CyclePiece) (D : ℕ) (c : ℝ) (hc : 1 ≤ c) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε : ℝ),
      Kernel P ε c → ∀ k : Fin (2 ^ D), k ≠ 0 →
        Slots P (C * ε ^ 2) (C * ε ^ 2) C (retW P D k) := by
  choose Cc hCc0 hCc using fun n => hCyc c hc n
  set S := ∑ n ∈ Finset.range (D + 1), Cc n with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun n _ => (hCc0 n).le
  set C := (1 + 2 * c) ^ (2 ^ D) * (c + S + 1) with hCdef
  have h1 : (1 : ℝ) ≤ (1 + 2 * c) ^ (2 ^ D) := one_le_pow₀ (by linarith)
  have hC : c + S + 1 ≤ C := le_mul_of_one_le_left (by linarith) h1
  refine ⟨C, by linarith, ?_⟩
  intro V _ _ _ P ε hK k hk
  have hC0 : 0 ≤ C := by linarith
  have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
  have hsize : 0 < Nat.size k.val := Nat.size_pos.2 hk0
  have hsD : Nat.size k.val ≤ D := Nat.size_le.2 k.isLt
  obtain h | ⟨n, hn⟩ : Nat.size k.val = 1 ∨ ∃ n, Nat.size k.val = n + 2 := by
    rcases Nat.lt_or_ge (Nat.size k.val) 2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr ⟨Nat.size k.val - 2, by omega⟩
  · -- the address one: its weight is zero, since a step does not stay
    have hk1 : k.val < 2 := by
      have := Nat.lt_size_self k.val
      rwa [h, pow_one] at this
    have hhalf : halfAddr k = 0 := Fin.ext (show k.val / 2 = 0 by omega)
    have hz : retW P D k = fun _ => 0 := by
      funext z
      unfold retW
      split_ifs with hz
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩), mul_zero]
        rw [hhalf, hz, hK.diag]
      · rw [zero_mul]
    rw [hz]
    refine ⟨fun _ => le_rfl, fun _ _ => ?_, fun _ _ z w _ _ => ?_⟩
    · rw [Finset.sum_const_zero]
      positivity
    · rw [Finset.sum_const_zero]
      have := hK.nonneg z w
      positivity
  · obtain ⟨β, h0, hsucc, hlast, hkβ⟩ := address_chain k n hn
    have hCn0 := hCc0 n
    have hrank : ∀ l : Fin (2 ^ D), l ∉ Set.range β →
        (if l = k then 0 else halfAddr l) ∈ Set.range β ∨
          (if l = k then 0 else halfAddr l).val < l.val := by
      intro l hl
      by_cases h : l = k
      · rw [ite_eq_left h]
        exact Or.inl ⟨0, h0⟩
      · rw [ite_eq_right h]
        have : l.val ≠ 0 := fun h' => hl ⟨0, h0.trans (Fin.ext h'.symm)⟩
        exact Or.inr (show l.val / 2 < l.val by omega)
    have hcl := hF V P ε c hK hc (n + 2) (2 ^ D) β (fun l => if l = k then 0 else halfAddr l)
      (fun l => decide (l = k)) (fun l => l.val) hrank _ (c * ε ^ 2) (Cc n * ε ^ 2) 1
      (by positivity) (by positivity) zero_le_one (hCc n V P ε hK)
    rw [show retW P D k = _ from funext fun z => retW_eq P k β h0 hsucc hlast hkβ z]
    refine slots_mono V P _ _ _ _ _ _ _ _ hK.nonneg hcl
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)) ?_ (by linarith)
    have hCn : Cc n ≤ S :=
      Finset.single_le_sum (fun i _ => (hCc0 i).le) (Finset.mem_range.2 (by omega))
    calc _ ≤ (1 + 2 * c) ^ (2 ^ D) * ((c + S + 1) * ε ^ 2) := by
          refine mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) ?_ (by positivity)
            (by positivity)
          nlinarith [sq_nonneg ε]
      _ = C * ε ^ 2 := by rw [hCdef]; ring

end

end Release
end StageB
end ArwLongrange
