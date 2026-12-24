/-
Lemma 7(a) at level one: every site processed by the exploration of a box of level one lies in
the box of its entrance, at offset at most a quarter of the side from the centre.
-/
import LongRange.ShortPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

variable {d : ℕ}

/-- A coordinate of a site is at most its Euclidean norm. -/
private lemma abs_le_euclNorm (y : Site d) (i : Fin d) : |(y i : ℝ)| ≤ euclNorm y := by
  unfold euclNorm
  exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ((y j : ℝ)) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- Every jump emitted by a processed site starts at that site. -/
private lemma emit_fst {ξ : Marks d} {x : Site d} {γ : Bool} {p : Site d × ℕ}
    (hp : p ∈ emit ξ x γ) : p.1 = x := by
  unfold emit at hp
  split_ifs at hp <;> aesop

/-- The invariant of the exploration from `e`: every queued jump starts at a processed site, at
most `K` sites are processed, and every processed site differs from `e` by at most
`(m - 1) cut_1` in every coordinate, where `m` is the number of processed sites. -/
private structure Confined (d : ℕ) (sc : Scale) (e : Site d) (s : State1 d) : Prop where
  /-- Queued jumps start at processed sites. -/
  queue_done : ∀ q ∈ s.queue, q.1 ∈ s.done
  /-- At most `K` sites are processed. -/
  length_le : s.done.length - 1 ≤ sc.K - 1
  /-- The processed sites are near `e`. -/
  dist_le : ∀ x ∈ s.done, ∀ i,
    |((x i - e i : ℤ) : ℝ)| ≤ ((s.done.length - 1 : ℕ) : ℝ) * cut d sc 1

private lemma confined_init (sc : Scale) (ξ : Marks d) (e : Site d) :
    Confined d sc e ⟨[e], (emit ξ e false).filter (fun p => decide (cat ξ 1 p = 0)),
      emit ξ e false⟩ := by
  refine ⟨fun p hp => ?_, by simp, ?_⟩
  · rw [emit_fst (List.mem_of_mem_filter hp)]
    simp
  · simp

/-- One step of the exploration keeps the invariant: a new site is one local step, of length at
most `cut_1`, away from a processed site. -/
private lemma confined_step {sc : Scale} {ξ : Marks d} {e : Site d} (hG : Good d sc ξ)
    {s : State1 d} (hs : Confined d sc e s) : Confined d sc e (step1 sc ξ s) := by
  obtain ⟨done, queue, out⟩ := s
  obtain ⟨hq, hlen, hd⟩ := hs
  dsimp only at hq hlen hd
  unfold step1
  dsimp only
  split_ifs with hK
  · cases queue with
    | nil => exact ⟨hq, hlen, hd⟩
    | cons q rest =>
      dsimp only
      split_ifs
      · exact ⟨fun p hp => hq p (List.mem_cons_of_mem _ hp), hlen, hd⟩
      · have hqd : q.1 ∈ done := hq q (by simp)
        have hpos : 0 < done.length := List.length_pos_of_mem hqd
        have hL : ((done.length - 1 : ℕ) : ℝ) + 1 = done.length := by
          exact_mod_cast Nat.sub_add_cancel hpos
        have hc : 0 ≤ cut d sc 1 := by unfold cut; positivity
        refine ⟨fun p hp => ?_, ?_, fun y hy i => ?_⟩
        · simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · exact List.mem_cons_of_mem _ (hq p (List.mem_cons_of_mem _ hp))
          · rw [emit_fst (List.mem_of_mem_filter hp)]
            simp
        · simp only [List.length_cons]
          omega
        · simp only [List.length_cons, Nat.add_sub_cancel, List.mem_cons] at hy ⊢
          rcases hy with rfl | hy
          · have h1 := hd q.1 hqd i
            have h2 : euclNorm (vv ξ 1 q) ≤ cut d sc 1 := ((hG q.1).2 q.2).2 1 le_rfl |>.2
            have h3 : (((q.1 + vv ξ 1 q) i - e i : ℤ) : ℝ) =
                ((q.1 i - e i : ℤ) : ℝ) + (vv ξ 1 q i : ℝ) := by
              push_cast [Pi.add_apply]
              ring
            have h4 := (abs_le_euclNorm (vv ξ 1 q) i).trans h2
            rw [h3, ← hL, add_mul, one_mul]
            calc _ ≤ |((q.1 i - e i : ℤ) : ℝ)| + |(vv ξ 1 q i : ℝ)| := abs_add_le _ _
              _ ≤ _ := by linarith
          · have h1 := hd y hy i
            rw [← hL, add_mul, one_mul]
            linarith
  · exact ⟨hq, hlen, hd⟩

private lemma confined_iterate {sc : Scale} {ξ : Marks d} {e : Site d} (hG : Good d sc ξ)
    (n : ℕ) (s : State1 d) (hs : Confined d sc e s) :
    Confined d sc e ((step1 sc ξ)^[n] s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (confined_step hG hs)

/-- `K` local steps of level one have total length at most `M_1 / 100`. -/
private lemma K_mul_cut (d : ℕ) (sc : Scale) :
    (sc.K : ℝ) * cut d sc 1 ≤ (side d sc 1 : ℝ) / 100 := by
  have hk : kn sc 1 = sc.K := by simp [kn]
  unfold cut
  rw [hk]
  rcases Nat.eq_zero_or_pos sc.K with h | h
  · rw [h, Nat.cast_zero, zero_mul]
    positivity
  · have h' : (sc.K : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    refine le_of_eq ?_
    rw [← mul_div_assoc, mul_comm (100 : ℝ), mul_div_mul_left _ _ h']

/-- The arithmetic of one coordinate: if `e = M b + w` with `|w| ≤ M / 8` and `|x - e| ≤ M / 100`,
for odd `M = 2 t + 1`, then `x` lies in the same box `b`, at offset at most `M / 4`. -/
private lemma box_arith (M t e x b : ℤ) (hM : M = 2 * t + 1) (he : 8 * |e - M * b| ≤ M)
    (hx : 100 * |x - e| ≤ M) : (x + t) / M = b ∧ 4 * |x - M * b| ≤ M := by
  have h1 := le_abs_self (e - M * b)
  have h2 := neg_abs_le (e - M * b)
  have h3 := le_abs_self (x - e)
  have h4 := neg_abs_le (x - e)
  have hr0 : 0 ≤ x + t - M * b := by omega
  have hr1 : x + t - M * b < M := by omega
  refine ⟨?_, ?_⟩
  · rw [show x + t = (x + t - M * b) + M * b by ring, Int.add_mul_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt hr0 hr1, zero_add]
  · rcases abs_cases (x - M * b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega

/-- Lemma 7(a) at level one: every site processed by the exploration of a box of level one from a
central entrance `e` lies in the box of `e`, at offset at most a quarter of the side. -/
theorem ConfineOnePiece_holds : ConfineOnePiece := by
  intro d lam c₀ C₀ α _ sc e he ξ hG x hx
  obtain ⟨-, hlen, hd⟩ : Confined d sc e (run1 sc ξ e) :=
    confined_iterate hG _ _ (confined_init sc ξ e)
  have hK := K_mul_cut d sc
  have hc : 0 ≤ cut d sc 1 := by unfold cut; positivity
  have hxe : ∀ i, 100 * |x i - e i| ≤ (side d sc 1 : ℤ) := by
    intro i
    have h1 := hd x hx i
    have h2 : (((run1 sc ξ e).done.length - 1 : ℕ) : ℝ) ≤ sc.K := by
      exact_mod_cast (by omega : (run1 sc ξ e).done.length - 1 ≤ sc.K)
    have h3 := mul_le_mul_of_nonneg_right h2 hc
    have h4 : 100 * |((x i - e i : ℤ) : ℝ)| ≤ (side d sc 1 : ℝ) := by linarith
    exact_mod_cast h4
  have hodd : (side d sc 1 : ℤ) = 2 * ((side d sc 1 : ℤ) / 2) + 1 := by
    have : side d sc 1 % 2 = 1 := by unfold side; omega
    omega
  have hz : ∀ i, 8 * |e i - (side d sc 1 : ℤ) * boxAt d sc 1 e i| ≤ (side d sc 1 : ℤ) :=
    he 1 le_rfl le_rfl
  have key : ∀ i, (x i + (side d sc 1 : ℤ) / 2) / (side d sc 1 : ℤ) = boxAt d sc 1 e i ∧
      4 * |x i - (side d sc 1 : ℤ) * boxAt d sc 1 e i| ≤ (side d sc 1 : ℤ) :=
    fun i => box_arith _ _ (e i) _ _ hodd (hz i) (hxe i)
  have hbx : ∀ i, boxAt d sc 1 x i = boxAt d sc 1 e i := fun i => (key i).1
  refine ⟨funext hbx, ?_⟩
  show ∀ i, 4 * |x i - (side d sc 1 : ℤ) * boxAt d sc 1 x i| ≤ (side d sc 1 : ℤ)
  intro i
  rw [hbx i]
  exact (key i).2

end Short
end ArwLongrange
