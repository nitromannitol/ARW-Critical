/-
`LinkExplorePiece`: from the state which belongs to a tree, the mean of a function of the numbers
of processed words at the depths below `N` is the mean over the visits of the tree.
-/
import LongRange.Seed.LinkExploreSums
import LongRange.Seed.LinkExploreTracksStep

open MeasureTheory ArwMonotonicity ArwLongrange.TreeMark ArwLongrange.TreeVisits
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Link

variable {d h : ℕ} {K : Set (Site d)} {c : Site d → ℝ} {lam α r p : ℝ}

/-! ## The visits -/

/-- **The visits of the tree.** -/
theorem walk (g : Good d lam α r) (ht : Thins d α K p c) (hc : Weights c)
    (hprob : IsProbabilityMeasure (stepLaw d α)) (N : ℕ) (F : (ℕ → ℕ) → ℝ)
    (hF : ∀ a a' : ℕ → ℕ, (∀ n < N, a n = a' n) → F a = F a') {B : ℝ}
    (hB : ∀ done : List (Visit d), |F (cnt done)| ≤ B) (n m : ℕ) (t : ℕ → TCell (Site d))
    (e : ℕ → List (Fin 2)) (hmn : m + n = 2 ^ N) (hm2 : 2 ≤ m) (hT : Tracks t e m) (S : ℕ)
    (hS : n ≤ S) :
    V K h lam α r c (fun done => F (cnt done)) S (doneT t e m) (pendT t e m m)
      = visitsBack c (sOf lam) r p h (List.range' m n) (fun t => F (lvl t)) t := by
  have := prob_markLaw g
  induction n generalizing m t e S with
  | zero =>
    have hm1 : 1 ≤ m := by omega
    obtain rfl : m = 2 ^ N := by omega
    show _ = F (lvl t)
    have hlong : ∀ q ∈ pendT t e (2 ^ N) (2 ^ N), N ≤ q.1.length := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
      rw [List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hj
      rw [hT.len j hj.2 (by omega), length_addr hj.2.1]
      exact ((Nat.log2_eq_iff (by omega)).2
        ⟨hj.1.1, by rw [pow_succ]; omega⟩).ge
    unfold V
    rw [Av_congr _ (g := fun _ => F (cnt (doneT t e (2 ^ N)))) fun q hq => ?_, Av_const hc]
    · exact hF _ _ fun k hk => cnt_doneT hT hk
    · have hq' : ∀ a ∈ q, N ≤ a.1.length := by
        intro a ha
        have : a.1 ∈ (pendT t e (2 ^ N) (2 ^ N)).map Prod.fst := hq ▸ List.mem_map_of_mem ha
        obtain ⟨b, hb, e'⟩ := List.mem_map.1 this
        exact e' ▸ hlong b hb
      rw [integral_congr_ae (g := fun _ => F (cnt (doneT t e (2 ^ N)))) (ae_of_all _ fun ω => ?_),
        integral_const, probReal_univ, one_smul]
      exact cnt_tail N F hF ω S (doneT t e (2 ^ N), q) hq'
  | succ n ih =>
    have hm1 : 1 ≤ m := by omega
    rw [List.range'_succ]
    change _ = visitBack c (sOf lam) r p h m
      (visitsBack c (sOf lam) r p h (List.range' (m + 1) n) fun t => F (lvl t)) t
    by_cases hm : Present t m
    swap
    · have hkid : ∀ j < 2, ¬ Present t (2 * m + j) := fun j hj H =>
        hm ((present_child t hm1 hj).1 H).1
      have hlt : ∀ j, Present t j → j < 2 * (m + 1) → j < 2 * m := by
        intro j hj hjm
        by_contra hge
        obtain ⟨s, hs, rfl⟩ : ∃ s < 2, j = 2 * m + s := ⟨j - 2 * m, by omega, by omega⟩
        exact hkid s hs hj
      have hdone : doneT t e (m + 1) = doneT t e m := by
        have hr : List.range' 1 (m + 1 - 1) = List.range' 1 (m - 1) ++ [m] := by
          conv_lhs => rw [show m + 1 - 1 = (m - 1) + 1 by omega]
          rw [List.range'_1_concat, show 1 + (m - 1) = m by omega]
        unfold doneT
        rw [hr, List.filter_append]
        simp [hm]
      have hpend : pendT t e (m + 1) (m + 1) = pendT t e m m := by
        unfold pendT
        have e1 : (List.range' m m).filter (fun j => decide (Present t j))
            = (List.range' (m + 1) (m - 1)).filter fun j => decide (Present t j) := by
          conv_lhs => arg 2; arg 2; rw [show m = (m - 1) + 1 by omega]
          rw [List.range'_succ, List.filter_cons, ite_eq_right (by simpa using hm)]
        have k0 : ¬ Present t (2 * m) := hkid 0 two_pos
        have k1 : ¬ Present t (2 * m + 1) := hkid 1 one_lt_two
        rw [e1, range_waiting hm1, List.filter_append]
        simp [k0, k1]
      have hT' : Tracks t e (m + 1) :=
        ⟨fun j hj hjm => hT.len j hj (hlt j hj hjm),
          fun i j hi hj him hjm => hT.pre i j hi hj (hlt i hi him) (hlt j hj hjm)⟩
      rw [visitBack, ite_eq_right hm, ← hdone, ← hpend]
      exact ih (m + 1) t e (by omega) (by omega) hT' S (by omega)
    · obtain ⟨S, rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
      rw [visitBack, ite_eq_left hm]
      have hpend : pendT t e m m
          = (e m, posOf t (m / 2)) :: pendT t e (m + 1) (m - 1) := by
        unfold pendT
        rw [waiting_cons hm, List.map_cons]
      rw [hpend]
      unfold V
      refine tsum_congr fun z => ?_
      dsimp only
      set x := posOf t (m / 2) + z with hx
      set rest := pendT t e (m + 1) (m - 1) with hrest
      congr 1
      have hinc : ∀ q ∈ rest, ¬ q.1 <+: e m ∧ ¬ e m <+: q.1 := by
        intro q hq
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
        rw [List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hj
        have hj2 : j < 2 * m := by omega
        have hm2 : m < 2 * m := by omega
        refine ⟨fun H => ?_, fun H => ?_⟩
        · have := le_of_addr_prefix hj.2.1 hm1 ((hT.pre j m hj.2 hm hj2 hm2).1 H)
          omega
        · have H' := (hT.pre m j hm hj.2 hm2 hj2).1 H
          have h1 := not_below hm1 hj.2.1 hj2 H'
          have h2 := H'.eq_of_length_le h1
          have : m = j := by rw [← heap_addr hm1, ← heap_addr hj.2.1, h2]
          omega
      set o := lastBitBack h t m x with ho
      set W : Bool → Bool → Fin 3 → ℝ := fun nf b j =>
        visitsBack c (sOf lam) r p h (List.range' (m + 1) n) (fun t => F (lvl t))
          (Function.update t m ⟨z, b, nf, j⟩) with hW
      set E : Bool → List (List (Fin 2) × Site d) → ℝ := fun b q =>
        ∫ ω, F (cnt ((exploreKeep K h ω)^[S] (⟨e m, x, b⟩ :: doneT t e m, q)).1)
          ∂markLaw d lam α r with hE
      have hEB : ∀ b q, |E b q| ≤ B := fun b q =>
        abs_mean_le g (G := fun done => F (cnt done)) hB S _
      set cn : Bool → Bool → ℕ := fun a b => 1 + (o.getD a).toNat - b.toNat with hcn
      have hcn2 : ∀ a b, cn a b ≤ 2 := fun a b => by
        have := Bool.toNat_le (o.getD a)
        simp only [hcn]
        omega
      set Φ : Bool → Bool → List (List (Fin 2) × Site d) → ℝ := fun a b q =>
        keptSum p (cn a b) fun k => Av c (born (e m) x k) fun l => E b (q ++ l) with hΦ
      have hΦB : ∀ a b q, |Φ a b q| ≤ ((List.range (cn a b)).sublists.map fun k =>
          |p ^ k.length * (1 - p) ^ (cn a b - k.length)| * B).sum := fun a b q =>
        abs_keptSum_le _ _ _ fun k => abs_Av_le hc _ fun l => hEB _ _
      have hz : m = 1 → z = 0 := fun h1 => by omega
      have val : ∀ a b, Av c rest (Φ a b)
          = ∑ j : Fin 3, binw p (cn a b) j * W o.isNone b j := by
        intro a b
        simp only [hΦ]
        rw [Av_keptSum hc rest p (cn a b)
          (fun k q => Av c (born (e m) x k) fun l => E b (q ++ l)) (B := B)
          fun k q => abs_Av_le hc _ fun l => hEB _ _]
        refine keptSum_length (hcn2 a b) (W o.isNone b) _ fun k hk j hkj => ?_
        have hks : k.Sublist (List.range 2) := hk.trans (List.range_sublist.2 (hcn2 a b))
        rw [← Av_append]
        have := ih (m + 1) (Function.update t m ⟨z, b, o.isNone, j⟩) (newE e m k) (by omega)
          (by omega) (tracks_step hT hm hkj.symm hks) S (by omega)
        rw [done_step hm hz] at this
        rw [show pendT (Function.update t m ⟨z, b, o.isNone, j⟩) (newE e m k) (m + 1) (m + 1)
          = rest ++ born (e m) x k from pend_step hm hz hkj.symm hks] at this
        exact this
      have step : ∀ q, q.map Prod.fst = rest.map Prod.fst →
          (∫ ω, F (cnt ((exploreKeep K h ω)^[S + 1] (doneT t e m, (e m, x) :: q)).1)
              ∂markLaw d lam α r)
            = ∑ a, bern r a * ∑ b, bern (sOf lam) b * Φ a b q := by
        intro q hq
        have hs := V_succ (K := K) (h := h) g ht hc hprob (G := fun done => F (cnt done)) hB S
          (doneT t e m) (e m) x rest hinc id measurable_id q hq
        simp only [id_eq, Function.update_eq_self] at hs
        rw [hs]
        simp only [memBit_doneT hT hm, ← ho]
        exact integral_mark_bits g fun a b => Φ a b q
      rw [Av_congr _ (g := fun q => ∑ a, bern r a * ∑ b, bern (sOf lam) b * Φ a b q) step,
        Av_bits hc rest _ _ Φ hΦB]
      simp only [val]
      have em : ∀ a nf : Bool, emitSum (sOf lam) p a (fun b k => W nf b k)
          = ∑ b, bern (sOf lam) b * ∑ j : Fin 3, binw p (1 + a.toNat - b.toNat) j * W nf b j := by
        intro a nf
        simp only [emitSum, Finset.mul_sum, mul_assoc, RCLike.ofReal_real_eq_id, id_eq]
      change _ = oldSum r o fun a nf => emitSum (sOf lam) p a fun b k => W nf b k
      simp only [em, hcn]
      rcases ho' : o with _ | v
      · simp only [oldSum, Option.getD_none, Option.isNone_none]
        rw [Fintype.sum_bool]
        rfl
      · simp only [oldSum, Option.getD_some, Option.isNone_some]
        have : ∑ a, bern r a = 1 := by simp [bern]
        rw [← Finset.sum_mul, this, one_mul]

end Link
end StageB
end ArwLongrange
